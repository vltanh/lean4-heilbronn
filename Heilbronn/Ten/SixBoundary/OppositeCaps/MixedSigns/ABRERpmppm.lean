module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the AB/RE route rpmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rpmppm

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

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (2,5,7) false, Bracket.fact (2,4,7) false, Bracket.fact (0,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (5,7,0) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf4 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (6,8,5) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (6,8,1) true) :: tb5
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

def seeds : List Endpoint := [⟨areaIndex (4,5,9), false, (27134527/55220000)⟩, ⟨areaIndex (4,5,8), false, (27134527/55220000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (279/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((27134527/55220000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (27134527/55220000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := earSupportTerms (8,0,1,5,4) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨4,0,2,3,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨4,0,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 7 8 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨7,0,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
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
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C19.terms (by simpa [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 8 0 1 5 4 false (66/125) (38/125) (351/1000) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,5,4) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 1 5 4 true
              [(1,[3, 4]), (-1,[4, 5]), (-1,[]), (1,[5])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 46, 27], ⟨areaIndex (0,3,7), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [7, 39, 16], ⟨areaIndex (0,4,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [8, 48, 17], ⟨areaIndex (0,7,8), false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [62, 48, 61, 51, 12], ⟨areaIndex (0,2,8), true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [57, 48, 55, 51, 12], ⟨areaIndex (0,4,1), true, (6239/50000)⟩⟩, ⟨.polynomial 4, [58, 45, 55, 51, 4], ⟨areaIndex (0,4,6), true, (112027/1000000)⟩⟩, ⟨.polynomial 5, [59, 45, 54, 0, 12], ⟨areaIndex (0,3,6), true, (1991/20000)⟩⟩, ⟨.polynomial 6, [53, 46, 52, 47, 4], ⟨areaIndex (0,4,6), true, (129087/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,6), true, (129087/1000000)⟩, ⟨areaIndex (0,3,6), true, (1991/20000)⟩, ⟨areaIndex (0,4,6), true, (112027/1000000)⟩, ⟨areaIndex (0,4,1), true, (6239/50000)⟩, ⟨areaIndex (0,2,8), true, (107811/1000000)⟩, ⟨areaIndex (0,7,8), false, (566989/1000000)⟩, ⟨areaIndex (0,4,7), false, (380989/1000000)⟩, ⟨areaIndex (0,3,7), false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [45, 34, 43, 36, 12], ⟨areaIndex (3,1,8), true, (99119/1000000)⟩⟩, ⟨.polynomial 8, [67, 36, 62, 42, 13], ⟨areaIndex (0,4,7), true, (68553/500000)⟩⟩, ⟨.polynomial 9, [61, 24, 51, 35, 12], ⟨areaIndex (0,5,1), true, (11851/125000)⟩⟩, ⟨.polynomial 10, [65, 38, 60, 44, 9], ⟨areaIndex (2,3,7), true, (8513/62500)⟩⟩, ⟨.polynomial 11, [8, 38, 57, 47, 15], ⟨areaIndex (0,3,8), true, (14123/125000)⟩⟩, ⟨.polynomial 12, [36, 58, 34, 8, 4, 5, 22], ⟨areaIndex (1,6,8), true, (105967/1000000)⟩⟩, ⟨.polynomial 13, [67, 46, 43, 69, 61, 50, 22], ⟨areaIndex (2,4,6), true, (25947/250000)⟩⟩, ⟨.polynomial 14, [7, 21, 54], ⟨areaIndex (4,6,8), false, (265451/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,6,8), false, (265451/500000)⟩, ⟨areaIndex (2,4,6), true, (25947/250000)⟩, ⟨areaIndex (1,6,8), true, (105967/1000000)⟩, ⟨areaIndex (0,3,8), true, (14123/125000)⟩, ⟨areaIndex (2,3,7), true, (8513/62500)⟩, ⟨areaIndex (0,5,1), true, (11851/125000)⟩, ⟨areaIndex (0,4,7), true, (68553/500000)⟩, ⟨areaIndex (3,1,8), true, (99119/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [6, 22, 31], ⟨areaIndex (0,7,8), false, (522883/1000000)⟩⟩, ⟨.polynomial 16, [59, 56, 3], ⟨areaIndex (0,1,8), true, (291967/1000000)⟩⟩, ⟨.polynomial 17, [6, 51, 45], ⟨areaIndex (2,3,4), true, (10069/31250)⟩⟩, ⟨.polynomial 18, [73, 2], ⟨areaIndex (0,2,8), true, (27279/200000)⟩⟩, ⟨.polynomial 19, [1], ⟨areaIndex (2,3,1), true, (10069/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [32, 6, 13, 76, 8, 56, 47], ⟨areaIndex (3,6,8), true, (19201/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [32, 54, 65, 77, 12, 55, 40], ⟨areaIndex (4,6,7), true, (1546/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [30, 46, 65, 16, 70, 52, 42], ⟨areaIndex (4,5,6), true, (64371/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,5,6), true, (64371/500000)⟩, ⟨areaIndex (4,6,7), true, (1546/15625)⟩, ⟨areaIndex (3,6,8), true, (19201/200000)⟩, ⟨areaIndex (2,3,1), true, (10069/31250)⟩, ⟨areaIndex (0,2,8), true, (27279/200000)⟩, ⟨areaIndex (2,3,4), true, (10069/31250)⟩, ⟨areaIndex (0,1,8), true, (291967/1000000)⟩, ⟨areaIndex (0,7,8), false, (522883/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [30, 40, 63, 16, 77, 11], ⟨areaIndex (0,3,6), true, (105083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [31, 40, 63, 15, 84, 6, 60], ⟨areaIndex (2,3,7), true, (177927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [9, 39, 65, 66, 16, 71], ⟨areaIndex (0,4,6), true, (7391/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [31, 54, 60, 1, 39, 38], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [32, 55, 61, 2, 85, 80, 75], ⟨areaIndex (0,5,7), true, (214509/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [13, 42, 44, 6, 2, 74], ⟨areaIndex (0,4,7), true, (77617/500000)⟩⟩, ⟨.polynomial 20, [75, 31], ⟨areaIndex (0,5,8), true, (225161/500000)⟩⟩, ⟨.polynomial 21, [86, 4, 16], ⟨areaIndex (0,2,4), true, (10769/31250)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,4), true, (10769/31250)⟩, ⟨areaIndex (0,5,8), true, (225161/500000)⟩, ⟨areaIndex (0,4,7), true, (77617/500000)⟩, ⟨areaIndex (0,5,7), true, (214509/1000000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (0,4,6), true, (7391/50000)⟩, ⟨areaIndex (2,3,7), true, (177927/1000000)⟩, ⟨areaIndex (0,3,6), true, (105083/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 22, [7, 74, 55], ⟨areaIndex (0,3,1), true, (291083/1000000)⟩⟩, ⟨.polynomial 23, [8, 73, 55], ⟨areaIndex (0,3,7), true, (291083/1000000)⟩⟩, ⟨.polynomial 24, [40, 7, 73], ⟨areaIndex (4,6,8), false, (512169/1000000)⟩⟩, ⟨.polynomial 1, [41, 5, 50], ⟨areaIndex (0,7,8), false, (100951/200000)⟩⟩, ⟨.polynomial 25, [10, 69, 63], ⟨areaIndex (2,3,4), true, (363927/1000000)⟩⟩, ⟨.polynomial 5, [90, 76, 24, 10, 43], ⟨areaIndex (0,3,6), true, (53947/500000)⟩⟩, ⟨.polynomial 26, [85, 20, 83, 27, 43], ⟨areaIndex (0,4,1), true, (32147/250000)⟩⟩, ⟨.polynomial 6, [9, 78, 84, 79, 3], ⟨areaIndex (0,4,6), true, (156469/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,6), true, (156469/1000000)⟩, ⟨areaIndex (0,4,1), true, (32147/250000)⟩, ⟨areaIndex (0,3,6), true, (53947/500000)⟩, ⟨areaIndex (2,3,4), true, (363927/1000000)⟩, ⟨areaIndex (0,7,8), false, (100951/200000)⟩, ⟨areaIndex (4,6,8), false, (512169/1000000)⟩, ⟨areaIndex (0,3,7), true, (291083/1000000)⟩, ⟨areaIndex (0,3,1), true, (291083/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [11, 79, 9, 80, 4], ⟨areaIndex (0,5,6), true, (122493/1000000)⟩⟩, ⟨.polynomial 7, [20, 67, 76, 69, 45], ⟨areaIndex (3,1,8), true, (13151/125000)⟩⟩, ⟨.polynomial 28, [10, 68, 87, 5, 51], ⟨areaIndex (2,4,8), true, (42387/125000)⟩⟩, ⟨.polynomial 29, [13, 69, 88, 70, 52], ⟨areaIndex (4,7,8), true, (94097/1000000)⟩⟩, ⟨.polynomial 30, [4, 0, 89, 21, 9], ⟨areaIndex (0,4,7), true, (81409/500000)⟩⟩, ⟨.polynomial 9, [12, 59, 86, 70, 47], ⟨areaIndex (0,5,1), true, (96437/1000000)⟩⟩, ⟨.polynomial 11, [26, 72, 91, 81, 49], ⟨areaIndex (0,3,8), true, (29253/250000)⟩⟩, ⟨.polynomial 12, [70, 92, 25, 8, 5, 7, 56], ⟨areaIndex (1,6,8), true, (55609/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,6,8), true, (55609/500000)⟩, ⟨areaIndex (0,3,8), true, (29253/250000)⟩, ⟨areaIndex (0,5,1), true, (96437/1000000)⟩, ⟨areaIndex (0,4,7), true, (81409/500000)⟩, ⟨areaIndex (4,7,8), true, (94097/1000000)⟩, ⟨areaIndex (2,4,8), true, (42387/125000)⟩, ⟨areaIndex (3,1,8), true, (13151/125000)⟩, ⟨areaIndex (0,5,6), true, (122493/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [82, 87, 24, 28, 80, 93, 53], ⟨areaIndex (2,4,6), true, (55359/500000)⟩⟩, ⟨.polynomial 32, [11, 82, 89, 12, 15, 0, 60], ⟨areaIndex (3,6,7), true, (1103/10000)⟩⟩, ⟨.polynomial 33, [90, 7, 88, 1, 89, 83, 61], ⟨areaIndex (6,7,8), true, (103007/1000000)⟩⟩, ⟨.polynomial 34, [110, 7, 14, 89, 19, 71, 60], ⟨areaIndex (2,7,8), true, (84791/500000)⟩⟩, ⟨.polynomial 35, [107, 11, 84], ⟨areaIndex (0,2,5), true, (308493/1000000)⟩⟩, ⟨.polynomial 36, [15, 93, 3], ⟨areaIndex (0,3,7), true, (155597/500000)⟩⟩, ⟨.polynomial 14, [14, 60, 93], ⟨areaIndex (4,6,8), false, (3147/6250)⟩⟩, ⟨.polynomial 15, [10, 61, 11], ⟨areaIndex (0,7,8), false, (248037/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,7,8), false, (248037/500000)⟩, ⟨areaIndex (4,6,8), false, (3147/6250)⟩, ⟨areaIndex (0,3,7), true, (155597/500000)⟩, ⟨areaIndex (0,2,5), true, (308493/1000000)⟩, ⟨areaIndex (2,7,8), true, (84791/500000)⟩, ⟨areaIndex (6,7,8), true, (103007/1000000)⟩, ⟨areaIndex (3,6,7), true, (1103/10000)⟩, ⟨areaIndex (2,4,6), true, (55359/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 16, [98, 95, 8], ⟨areaIndex (0,1,8), true, (148609/500000)⟩⟩, ⟨.polynomial 37, [97, 96, 6], ⟨areaIndex (0,7,8), true, (289007/1000000)⟩⟩, ⟨.polynomial 38, [35, 14, 7], ⟨areaIndex (4,6,8), true, (18503/62500)⟩⟩, ⟨.polynomial 18, [113, 3], ⟨areaIndex (0,2,8), true, (143707/1000000)⟩⟩, ⟨.polynomial 19, [23], ⟨areaIndex (2,3,1), true, (363927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [71, 93, 20, 116, 16, 94, 79], ⟨areaIndex (4,6,7), true, (10241/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [34, 92, 102, 117, 15, 97, 82], ⟨areaIndex (3,6,8), true, (97011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [72, 90, 18, 9, 108, 89], ⟨areaIndex (4,7,8), true, (94937/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,7,8), true, (94937/1000000)⟩, ⟨areaIndex (3,6,8), true, (97011/1000000)⟩, ⟨areaIndex (4,6,7), true, (10241/100000)⟩, ⟨areaIndex (2,3,1), true, (363927/1000000)⟩, ⟨areaIndex (0,2,8), true, (143707/1000000)⟩, ⟨areaIndex (4,6,8), true, (18503/62500)⟩, ⟨areaIndex (0,7,8), true, (289007/1000000)⟩, ⟨areaIndex (0,1,8), true, (148609/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [70, 5, 103, 24, 117, 17], ⟨areaIndex (0,3,6), true, (110029/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [71, 1, 7, 20, 71], ⟨areaIndex (0,7,8), false, (247617/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [72, 2, 8, 21, 125, 29, 101], ⟨areaIndex (2,3,7), true, (39397/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 16, 106, 107, 22, 112], ⟨areaIndex (0,4,6), true, (160901/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [71, 4, 16, 101, 15, 115, 37], ⟨areaIndex (0,5,7), true, (222749/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [14, 18, 5, 7, 1, 114], ⟨areaIndex (0,4,7), true, (5359/31250)⟩⟩, ⟨.polynomial 21, [125, 2, 21], ⟨areaIndex (0,2,4), true, (364619/1000000)⟩⟩, ⟨.polynomial 22, [6, 113, 94], ⟨areaIndex (0,3,1), true, (296029/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,1), true, (296029/1000000)⟩, ⟨areaIndex (0,2,4), true, (364619/1000000)⟩, ⟨areaIndex (0,4,7), true, (5359/31250)⟩, ⟨areaIndex (0,5,7), true, (222749/1000000)⟩, ⟨areaIndex (0,4,6), true, (160901/1000000)⟩, ⟨areaIndex (2,3,7), true, (39397/200000)⟩, ⟨areaIndex (0,7,8), false, (247617/500000)⟩, ⟨areaIndex (0,3,6), true, (110029/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 23, [7, 112, 22], ⟨areaIndex (0,3,7), true, (313329/1000000)⟩⟩, ⟨.polynomial 24, [79, 5, 112], ⟨areaIndex (4,6,8), false, (31193/62500)⟩⟩, ⟨.polynomial 1, [80, 4, 10], ⟨areaIndex (0,7,8), false, (121641/250000)⟩⟩, ⟨.polynomial 25, [8, 108, 102], ⟨areaIndex (2,3,4), true, (76597/200000)⟩⟩, ⟨.polynomial 39, [109, 24, 12], ⟨areaIndex (2,4,8), true, (357519/1000000)⟩⟩, ⟨.polynomial 5, [130, 116, 30, 9, 83], ⟨areaIndex (0,3,6), true, (55359/500000)⟩⟩, ⟨.polynomial 26, [125, 21, 123, 32, 83], ⟨areaIndex (0,4,1), true, (130841/1000000)⟩⟩, ⟨.polynomial 6, [9, 118, 124, 119, 4], ⟨areaIndex (0,4,6), true, (82713/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,6), true, (82713/500000)⟩, ⟨areaIndex (0,4,1), true, (130841/1000000)⟩, ⟨areaIndex (0,3,6), true, (55359/500000)⟩, ⟨areaIndex (2,4,8), true, (357519/1000000)⟩, ⟨areaIndex (2,3,4), true, (76597/200000)⟩, ⟨areaIndex (0,7,8), false, (121641/250000)⟩, ⟨areaIndex (4,6,8), false, (31193/62500)⟩, ⟨areaIndex (0,3,7), true, (313329/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 27, [11, 119, 49, 120, 5], ⟨areaIndex (0,5,6), true, (16081/125000)⟩⟩, ⟨.polynomial 7, [20, 107, 116, 109, 85], ⟨areaIndex (3,1,8), true, (55543/500000)⟩⟩, ⟨.polynomial 29, [12, 108, 127, 109, 91], ⟨areaIndex (4,7,8), true, (47949/500000)⟩⟩, ⟨.polynomial 30, [3, 0, 128, 21, 9], ⟨areaIndex (0,4,7), true, (17419/100000)⟩⟩, ⟨.polynomial 9, [12, 98, 125, 109, 86], ⟨areaIndex (0,5,1), true, (97103/1000000)⟩⟩, ⟨.polynomial 11, [25, 111, 130, 120, 88], ⟨areaIndex (0,3,8), true, (59021/500000)⟩⟩, ⟨.polynomial 12, [109, 131, 23, 7, 4, 6, 95], ⟨areaIndex (1,6,8), true, (56957/500000)⟩⟩, ⟨.polynomial 31, [121, 126, 63, 27, 119, 132, 92], ⟨areaIndex (2,4,6), true, (6987/62500)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,4,6), true, (6987/62500)⟩, ⟨areaIndex (1,6,8), true, (56957/500000)⟩, ⟨areaIndex (0,3,8), true, (59021/500000)⟩, ⟨areaIndex (0,5,1), true, (97103/1000000)⟩, ⟨areaIndex (0,4,7), true, (17419/100000)⟩, ⟨areaIndex (4,7,8), true, (47949/500000)⟩, ⟨areaIndex (3,1,8), true, (55543/500000)⟩, ⟨areaIndex (0,5,6), true, (16081/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [10, 121, 128, 12, 15, 0, 99], ⟨areaIndex (3,6,7), true, (117307/1000000)⟩⟩, ⟨.polynomial 33, [129, 12, 31, 1, 128, 122, 100], ⟨areaIndex (6,7,8), true, (53773/500000)⟩⟩, ⟨.polynomial 34, [149, 7, 14, 32, 19, 110, 99], ⟨areaIndex (2,7,8), true, (1829/10000)⟩⟩, ⟨.polynomial 35, [146, 10, 123], ⟨areaIndex (0,2,5), true, (39331/125000)⟩⟩, ⟨.polynomial 36, [14, 132, 3], ⟨areaIndex (0,3,7), true, (12841/40000)⟩⟩, ⟨.polynomial 14, [13, 99, 132], ⟨areaIndex (4,6,8), false, (494563/1000000)⟩⟩, ⟨.polynomial 15, [10, 100, 11], ⟨areaIndex (0,7,8), false, (482901/1000000)⟩⟩, ⟨.polynomial 16, [137, 134, 8], ⟨areaIndex (0,1,8), true, (149957/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,1,8), true, (149957/500000)⟩, ⟨areaIndex (0,7,8), false, (482901/1000000)⟩, ⟨areaIndex (4,6,8), false, (494563/1000000)⟩, ⟨areaIndex (0,3,7), true, (12841/40000)⟩, ⟨areaIndex (0,2,5), true, (39331/125000)⟩, ⟨areaIndex (2,7,8), true, (1829/10000)⟩, ⟨areaIndex (6,7,8), true, (53773/500000)⟩, ⟨areaIndex (3,6,7), true, (117307/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [136, 135, 6], ⟨areaIndex (0,7,8), true, (146773/500000)⟩⟩, ⟨.polynomial 38, [35, 14, 7], ⟨areaIndex (4,6,8), true, (152927/500000)⟩⟩, ⟨.polynomial 18, [152, 3], ⟨areaIndex (0,2,8), true, (147299/1000000)⟩⟩, ⟨.polynomial 19, [23], ⟨areaIndex (2,3,1), true, (76597/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [110, 132, 19, 155, 16, 133, 118], ⟨areaIndex (4,6,7), true, (103943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [73, 131, 141, 156, 15, 136, 121], ⟨areaIndex (3,6,8), true, (3037/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [111, 129, 18, 9, 147, 128], ⟨areaIndex (4,7,8), true, (96197/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [109, 5, 142, 23, 156, 17], ⟨areaIndex (0,3,6), true, (111647/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,3,6), true, (111647/1000000)⟩, ⟨areaIndex (4,7,8), true, (96197/1000000)⟩, ⟨areaIndex (3,6,8), true, (3037/31250)⟩, ⟨areaIndex (4,6,7), true, (103943/1000000)⟩, ⟨areaIndex (2,3,1), true, (76597/200000)⟩, ⟨areaIndex (0,2,8), true, (147299/1000000)⟩, ⟨areaIndex (4,6,8), true, (152927/500000)⟩, ⟨areaIndex (0,7,8), true, (146773/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [110, 1, 7, 20, 110], ⟨areaIndex (0,7,8), false, (241301/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [111, 2, 8, 21, 164, 29, 140], ⟨areaIndex (2,3,7), true, (6439/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 16, 145, 146, 22, 151], ⟨areaIndex (0,4,6), true, (20913/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [110, 4, 16, 140, 15, 154, 76], ⟨areaIndex (0,5,7), true, (27991/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [14, 18, 5, 7, 1, 153], ⟨areaIndex (0,4,7), true, (178401/1000000)⟩⟩, ⟨.polynomial 21, [164, 2, 21], ⟨areaIndex (0,2,4), true, (5814/15625)⟩⟩, ⟨.polynomial 22, [6, 152, 133], ⟨areaIndex (0,3,1), true, (297647/1000000)⟩⟩, ⟨.polynomial 23, [7, 151, 22], ⟨areaIndex (0,3,7), true, (160977/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,7), true, (160977/500000)⟩, ⟨areaIndex (0,3,1), true, (297647/1000000)⟩, ⟨areaIndex (0,2,4), true, (5814/15625)⟩, ⟨areaIndex (0,4,7), true, (178401/1000000)⟩, ⟨areaIndex (0,5,7), true, (27991/125000)⟩, ⟨areaIndex (0,4,6), true, (20913/125000)⟩, ⟨areaIndex (2,3,7), true, (6439/31250)⟩, ⟨areaIndex (0,7,8), false, (241301/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 24, [118, 5, 151], ⟨areaIndex (4,6,8), false, (98537/200000)⟩⟩, ⟨.polynomial 1, [119, 4, 10], ⟨areaIndex (0,7,8), false, (478391/1000000)⟩⟩, ⟨.polynomial 25, [8, 147, 141], ⟨areaIndex (2,3,4), true, (24503/62500)⟩⟩, ⟨.polynomial 39, [148, 24, 12], ⟨areaIndex (2,4,8), true, (372097/1000000)⟩⟩, ⟨.polynomial 5, [169, 155, 30, 9, 122], ⟨areaIndex (0,3,6), true, (111941/1000000)⟩⟩, ⟨.polynomial 26, [164, 21, 162, 32, 122], ⟨areaIndex (0,4,1), true, (65931/500000)⟩⟩, ⟨.polynomial 6, [9, 157, 163, 158, 4], ⟨areaIndex (0,4,6), true, (42399/250000)⟩⟩, ⟨.polynomial 27, [11, 158, 88, 159, 5], ⟨areaIndex (0,5,6), true, (5243/40000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,5,6), true, (5243/40000)⟩, ⟨areaIndex (0,4,6), true, (42399/250000)⟩, ⟨areaIndex (0,4,1), true, (65931/500000)⟩, ⟨areaIndex (0,3,6), true, (111941/1000000)⟩, ⟨areaIndex (2,4,8), true, (372097/1000000)⟩, ⟨areaIndex (2,3,4), true, (24503/62500)⟩, ⟨areaIndex (0,7,8), false, (478391/1000000)⟩, ⟨areaIndex (4,6,8), false, (98537/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [20, 146, 155, 148, 124], ⟨areaIndex (3,1,8), true, (28443/250000)⟩⟩, ⟨.polynomial 29, [12, 147, 166, 148, 130], ⟨areaIndex (4,7,8), true, (12083/125000)⟩⟩, ⟨.polynomial 30, [3, 0, 167, 21, 9], ⟨areaIndex (0,4,7), true, (179689/1000000)⟩⟩, ⟨.polynomial 9, [12, 137, 164, 148, 125], ⟨areaIndex (0,5,1), true, (97321/1000000)⟩⟩, ⟨.polynomial 11, [25, 150, 169, 159, 127], ⟨areaIndex (0,3,8), true, (29637/250000)⟩⟩, ⟨.polynomial 12, [148, 170, 23, 7, 4, 6, 134], ⟨areaIndex (1,6,8), true, (115153/1000000)⟩⟩, ⟨.polynomial 31, [160, 165, 102, 27, 158, 171, 131], ⟨areaIndex (2,4,6), true, (351/3125)⟩⟩, ⟨.polynomial 32, [10, 160, 167, 12, 15, 0, 138], ⟨areaIndex (3,6,7), true, (120337/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,6,7), true, (120337/1000000)⟩, ⟨areaIndex (2,4,6), true, (351/3125)⟩, ⟨areaIndex (1,6,8), true, (115153/1000000)⟩, ⟨areaIndex (0,3,8), true, (29637/250000)⟩, ⟨areaIndex (0,5,1), true, (97321/1000000)⟩, ⟨areaIndex (0,4,7), true, (179689/1000000)⟩, ⟨areaIndex (4,7,8), true, (12083/125000)⟩, ⟨areaIndex (3,1,8), true, (28443/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 33, [168, 12, 31, 1, 167, 161, 139], ⟨areaIndex (6,7,8), true, (110471/1000000)⟩⟩, ⟨.polynomial 34, [188, 7, 14, 32, 19, 149, 138], ⟨areaIndex (2,7,8), true, (94527/500000)⟩⟩, ⟨.polynomial 35, [185, 10, 162], ⟨areaIndex (0,2,5), true, (12683/40000)⟩⟩, ⟨.polynomial 36, [14, 171, 3], ⟨areaIndex (0,3,7), true, (162639/500000)⟩⟩, ⟨.polynomial 14, [13, 138, 171], ⟨areaIndex (4,6,8), false, (490393/1000000)⟩⟩, ⟨.polynomial 15, [10, 139, 11], ⟨areaIndex (0,7,8), false, (119159/250000)⟩⟩, ⟨.polynomial 16, [176, 173, 8], ⟨areaIndex (0,1,8), true, (301153/1000000)⟩⟩, ⟨.polynomial 37, [175, 174, 6], ⟨areaIndex (0,7,8), true, (296471/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,7,8), true, (296471/1000000)⟩, ⟨areaIndex (0,1,8), true, (301153/1000000)⟩, ⟨areaIndex (0,7,8), false, (119159/250000)⟩, ⟨areaIndex (4,6,8), false, (490393/1000000)⟩, ⟨areaIndex (0,3,7), true, (162639/500000)⟩, ⟨areaIndex (0,2,5), true, (12683/40000)⟩, ⟨areaIndex (2,7,8), true, (94527/500000)⟩, ⟨areaIndex (6,7,8), true, (110471/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [35, 14, 7], ⟨areaIndex (4,6,8), true, (155539/500000)⟩⟩, ⟨.polynomial 18, [191, 3], ⟨areaIndex (0,2,8), true, (9313/62500)⟩⟩, ⟨.polynomial 19, [23], ⟨areaIndex (2,3,1), true, (24503/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [149, 171, 19, 194, 16, 172, 157], ⟨areaIndex (4,6,7), true, (26171/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [112, 170, 180, 195, 15, 175, 160], ⟨areaIndex (3,6,8), true, (24317/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [150, 168, 18, 9, 186, 167], ⟨areaIndex (4,7,8), true, (96807/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [148, 5, 181, 23, 195, 17], ⟨areaIndex (0,3,6), true, (22483/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [149, 1, 7, 20, 149], ⟨areaIndex (0,7,8), false, (476493/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,7,8), false, (476493/1000000)⟩, ⟨areaIndex (0,3,6), true, (22483/200000)⟩, ⟨areaIndex (4,7,8), true, (96807/1000000)⟩, ⟨areaIndex (3,6,8), true, (24317/250000)⟩, ⟨areaIndex (4,6,7), true, (26171/250000)⟩, ⟨areaIndex (2,3,1), true, (24503/62500)⟩, ⟨areaIndex (0,2,8), true, (9313/62500)⟩, ⟨areaIndex (4,6,8), true, (155539/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [150, 2, 8, 21, 203, 29, 179], ⟨areaIndex (2,3,7), true, (105371/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 16, 184, 185, 22, 190], ⟨areaIndex (0,4,6), true, (170523/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [149, 4, 16, 179, 15, 193, 115], ⟨areaIndex (0,5,7), true, (112213/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [14, 18, 5, 7, 1, 192], ⟨areaIndex (0,4,7), true, (18181/100000)⟩⟩, ⟨.polynomial 21, [203, 2, 21], ⟨areaIndex (0,2,4), true, (375843/1000000)⟩⟩, ⟨.polynomial 22, [6, 191, 172], ⟨areaIndex (0,3,1), true, (59683/200000)⟩⟩, ⟨.polynomial 23, [7, 190, 22], ⟨areaIndex (0,3,7), true, (40719/125000)⟩⟩, ⟨.polynomial 24, [157, 5, 190], ⟨areaIndex (4,6,8), false, (244733/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,6,8), false, (244733/500000)⟩, ⟨areaIndex (0,3,7), true, (40719/125000)⟩, ⟨areaIndex (0,3,1), true, (59683/200000)⟩, ⟨areaIndex (0,2,4), true, (375843/1000000)⟩, ⟨areaIndex (0,4,7), true, (18181/100000)⟩, ⟨areaIndex (0,5,7), true, (112213/500000)⟩, ⟨areaIndex (0,4,6), true, (170523/1000000)⟩, ⟨areaIndex (2,3,7), true, (105371/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 1, [158, 4, 10], ⟨areaIndex (0,7,8), false, (118593/250000)⟩⟩, ⟨.polynomial 25, [8, 186, 180], ⟨areaIndex (2,3,4), true, (198371/500000)⟩⟩, ⟨.polynomial 39, [187, 24, 12], ⟨areaIndex (2,4,8), true, (378861/1000000)⟩⟩, ⟨.polynomial 5, [208, 194, 30, 9, 161], ⟨areaIndex (0,3,6), true, (112561/1000000)⟩⟩, ⟨.polynomial 26, [203, 21, 201, 32, 161], ⟨areaIndex (0,4,1), true, (66131/500000)⟩⟩, ⟨.polynomial 6, [9, 196, 202, 197, 4], ⟨areaIndex (0,4,6), true, (171701/1000000)⟩⟩, ⟨.polynomial 27, [11, 197, 127, 198, 5], ⟨areaIndex (0,5,6), true, (132283/1000000)⟩⟩, ⟨.polynomial 7, [20, 185, 194, 187, 163], ⟨areaIndex (3,1,8), true, (115049/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,1,8), true, (115049/1000000)⟩, ⟨areaIndex (0,5,6), true, (132283/1000000)⟩, ⟨areaIndex (0,4,6), true, (171701/1000000)⟩, ⟨areaIndex (0,4,1), true, (66131/500000)⟩, ⟨areaIndex (0,3,6), true, (112561/1000000)⟩, ⟨areaIndex (2,4,8), true, (378861/1000000)⟩, ⟨areaIndex (2,3,4), true, (198371/500000)⟩, ⟨areaIndex (0,7,8), false, (118593/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [12, 186, 205, 187, 169], ⟨areaIndex (4,7,8), true, (48521/500000)⟩⟩, ⟨.polynomial 30, [3, 0, 206, 21, 9], ⟨areaIndex (0,4,7), true, (18247/100000)⟩⟩, ⟨.polynomial 9, [12, 176, 203, 187, 164], ⟨areaIndex (0,5,1), true, (3897/40000)⟩⟩, ⟨.polynomial 11, [25, 189, 208, 198, 166], ⟨areaIndex (0,3,8), true, (118789/1000000)⟩⟩, ⟨.polynomial 12, [187, 209, 23, 7, 4, 6, 173], ⟨areaIndex (1,6,8), true, (1447/12500)⟩⟩, ⟨.polynomial 31, [199, 204, 141, 27, 197, 210, 170], ⟨areaIndex (2,4,6), true, (112571/1000000)⟩⟩, ⟨.polynomial 32, [10, 199, 206, 12, 15, 0, 177], ⟨areaIndex (3,6,7), true, (12179/100000)⟩⟩, ⟨.polynomial 33, [207, 12, 31, 1, 206, 200, 178], ⟨areaIndex (6,7,8), true, (55983/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (6,7,8), true, (55983/500000)⟩, ⟨areaIndex (3,6,7), true, (12179/100000)⟩, ⟨areaIndex (2,4,6), true, (112571/1000000)⟩, ⟨areaIndex (1,6,8), true, (1447/12500)⟩, ⟨areaIndex (0,3,8), true, (118789/1000000)⟩, ⟨areaIndex (0,5,1), true, (3897/40000)⟩, ⟨areaIndex (0,4,7), true, (18247/100000)⟩, ⟨areaIndex (4,7,8), true, (48521/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [227, 7, 14, 32, 19, 188, 177], ⟨areaIndex (2,7,8), true, (38507/200000)⟩⟩, ⟨.polynomial 35, [224, 10, 201], ⟨areaIndex (0,2,5), true, (318283/1000000)⟩⟩, ⟨.polynomial 36, [14, 210, 3], ⟨areaIndex (0,3,7), true, (327351/1000000)⟩⟩, ⟨.polynomial 14, [13, 177, 210], ⟨areaIndex (4,6,8), false, (15259/31250)⟩⟩, ⟨.polynomial 15, [10, 178, 11], ⟨areaIndex (0,7,8), false, (473477/1000000)⟩⟩, ⟨.polynomial 16, [215, 212, 8], ⟨areaIndex (0,1,8), true, (943/3125)⟩⟩, ⟨.polynomial 37, [214, 213, 6], ⟨areaIndex (0,7,8), true, (148983/500000)⟩⟩, ⟨.polynomial 38, [35, 14, 7], ⟨areaIndex (4,6,8), true, (78423/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,6,8), true, (78423/250000)⟩, ⟨areaIndex (0,7,8), true, (148983/500000)⟩, ⟨areaIndex (0,1,8), true, (943/3125)⟩, ⟨areaIndex (0,7,8), false, (473477/1000000)⟩, ⟨areaIndex (4,6,8), false, (15259/31250)⟩, ⟨areaIndex (0,3,7), true, (327351/1000000)⟩, ⟨areaIndex (0,2,5), true, (318283/1000000)⟩, ⟨areaIndex (2,7,8), true, (38507/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 18, [230, 3], ⟨areaIndex (0,2,8), true, (149869/1000000)⟩⟩, ⟨.polynomial 19, [23], ⟨areaIndex (2,3,1), true, (198371/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [188, 210, 19, 233, 16, 211, 196], ⟨areaIndex (4,6,7), true, (105059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [151, 209, 219, 234, 15, 214, 199], ⟨areaIndex (3,6,8), true, (24327/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [189, 207, 18, 9, 225, 206], ⟨areaIndex (4,7,8), true, (19423/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [187, 5, 220, 23, 234, 17], ⟨areaIndex (0,3,6), true, (112801/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [188, 1, 7, 20, 188], ⟨areaIndex (0,7,8), false, (118351/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [189, 2, 8, 21, 242, 29, 218], ⟨areaIndex (2,3,7), true, (106597/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,3,7), true, (106597/500000)⟩, ⟨areaIndex (0,7,8), false, (118351/250000)⟩, ⟨areaIndex (0,3,6), true, (112801/1000000)⟩, ⟨areaIndex (4,7,8), true, (19423/200000)⟩, ⟨areaIndex (3,6,8), true, (24327/250000)⟩, ⟨areaIndex (4,6,7), true, (105059/1000000)⟩, ⟨areaIndex (2,3,1), true, (198371/500000)⟩, ⟨areaIndex (0,2,8), true, (149869/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 16, 223, 224, 22, 229], ⟨areaIndex (0,4,6), true, (86091/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [188, 4, 16, 218, 15, 232, 154], ⟨areaIndex (0,5,7), true, (224677/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [14, 18, 5, 7, 1, 231], ⟨areaIndex (0,4,7), true, (45891/250000)⟩⟩, ⟨.polynomial 21, [242, 2, 21], ⟨areaIndex (0,2,4), true, (377753/1000000)⟩⟩, ⟨.polynomial 22, [6, 230, 211], ⟨areaIndex (0,3,1), true, (298801/1000000)⟩⟩, ⟨.polynomial 23, [7, 229, 22], ⟨areaIndex (0,3,7), true, (327591/1000000)⟩⟩, ⟨.polynomial 24, [196, 5, 229], ⟨areaIndex (4,6,8), false, (487807/1000000)⟩⟩, ⟨.polynomial 1, [197, 4, 10], ⟨areaIndex (0,7,8), false, (47231/100000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,7,8), false, (47231/100000)⟩, ⟨areaIndex (4,6,8), false, (487807/1000000)⟩, ⟨areaIndex (0,3,7), true, (327591/1000000)⟩, ⟨areaIndex (0,3,1), true, (298801/1000000)⟩, ⟨areaIndex (0,2,4), true, (377753/1000000)⟩, ⟨areaIndex (0,4,7), true, (45891/250000)⟩, ⟨areaIndex (0,5,7), true, (224677/1000000)⟩, ⟨areaIndex (0,4,6), true, (86091/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [8, 225, 219], ⟨areaIndex (2,3,4), true, (199597/500000)⟩⟩, ⟨.polynomial 39, [226, 24, 12], ⟨areaIndex (2,4,8), true, (7653/20000)⟩⟩, ⟨.polynomial 5, [247, 233, 30, 9, 200], ⟨areaIndex (0,3,6), true, (112877/1000000)⟩⟩, ⟨.polynomial 26, [242, 21, 240, 32, 200], ⟨areaIndex (0,4,1), true, (26491/200000)⟩⟩, ⟨.polynomial 6, [9, 235, 241, 236, 4], ⟨areaIndex (0,4,6), true, (43199/250000)⟩⟩, ⟨.polynomial 27, [11, 236, 166, 237, 5], ⟨areaIndex (0,5,6), true, (13291/100000)⟩⟩, ⟨.polynomial 7, [20, 224, 233, 226, 202], ⟨areaIndex (3,1,8), true, (11571/100000)⟩⟩, ⟨.polynomial 29, [12, 225, 244, 226, 208], ⟨areaIndex (4,7,8), true, (24309/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,7,8), true, (24309/250000)⟩, ⟨areaIndex (3,1,8), true, (11571/100000)⟩, ⟨areaIndex (0,5,6), true, (13291/100000)⟩, ⟨areaIndex (0,4,6), true, (43199/250000)⟩, ⟨areaIndex (0,4,1), true, (26491/200000)⟩, ⟨areaIndex (0,3,6), true, (112877/1000000)⟩, ⟨areaIndex (2,4,8), true, (7653/20000)⟩, ⟨areaIndex (2,3,4), true, (199597/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [3, 0, 245, 21, 9], ⟨areaIndex (0,4,7), true, (18391/100000)⟩⟩, ⟨.polynomial 9, [12, 215, 242, 226, 203], ⟨areaIndex (0,5,1), true, (97477/1000000)⟩⟩, ⟨.polynomial 11, [25, 228, 247, 237, 205], ⟨areaIndex (0,3,8), true, (11891/100000)⟩⟩, ⟨.polynomial 12, [226, 248, 23, 7, 4, 6, 212], ⟨areaIndex (1,6,8), true, (58037/500000)⟩⟩, ⟨.polynomial 31, [238, 243, 180, 27, 236, 249, 209], ⟨areaIndex (2,4,6), true, (112697/1000000)⟩⟩, ⟨.polynomial 32, [10, 238, 245, 12, 15, 0, 216], ⟨areaIndex (3,6,7), true, (122523/1000000)⟩⟩, ⟨.polynomial 33, [246, 12, 31, 1, 245, 239, 217], ⟨areaIndex (6,7,8), true, (4511/40000)⟩⟩, ⟨.polynomial 34, [266, 7, 14, 32, 19, 227, 216], ⟨areaIndex (2,7,8), true, (38869/200000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,7,8), true, (38869/200000)⟩, ⟨areaIndex (6,7,8), true, (4511/40000)⟩, ⟨areaIndex (3,6,7), true, (122523/1000000)⟩, ⟨areaIndex (2,4,6), true, (112697/1000000)⟩, ⟨areaIndex (1,6,8), true, (58037/500000)⟩, ⟨areaIndex (0,3,8), true, (11891/100000)⟩, ⟨areaIndex (0,5,1), true, (97477/1000000)⟩, ⟨areaIndex (0,4,7), true, (18391/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 35, [263, 10, 240], ⟨areaIndex (0,2,5), true, (31891/100000)⟩⟩, ⟨.polynomial 36, [14, 249, 3], ⟨areaIndex (0,3,7), true, (821/2500)⟩⟩, ⟨.polynomial 14, [13, 216, 249], ⟨areaIndex (4,6,8), false, (487193/1000000)⟩⟩, ⟨.polynomial 15, [10, 217, 11], ⟨areaIndex (0,7,8), false, (471843/1000000)⟩⟩, ⟨.polynomial 16, [254, 251, 8], ⟨areaIndex (0,1,8), true, (151037/500000)⟩⟩, ⟨.polynomial 37, [253, 252, 6], ⟨areaIndex (0,7,8), true, (11951/40000)⟩⟩, ⟨.polynomial 38, [35, 14, 7], ⟨areaIndex (4,6,8), true, (31507/100000)⟩⟩, ⟨.polynomial 18, [269, 3], ⟨areaIndex (0,2,8), true, (30063/200000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,2,8), true, (30063/200000)⟩, ⟨areaIndex (4,6,8), true, (31507/100000)⟩, ⟨areaIndex (0,7,8), true, (11951/40000)⟩, ⟨areaIndex (0,1,8), true, (151037/500000)⟩, ⟨areaIndex (0,7,8), false, (471843/1000000)⟩, ⟨areaIndex (4,6,8), false, (487193/1000000)⟩, ⟨areaIndex (0,3,7), true, (821/2500)⟩, ⟨areaIndex (0,2,5), true, (31891/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 19, [23], ⟨areaIndex (2,3,1), true, (199597/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [227, 249, 19, 272, 16, 250, 235], ⟨areaIndex (4,6,7), true, (105253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [190, 248, 258, 273, 15, 253, 238], ⟨areaIndex (3,6,8), true, (97329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [228, 246, 18, 9, 264, 245], ⟨areaIndex (4,7,8), true, (48637/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [226, 5, 259, 23, 273, 17], ⟨areaIndex (0,3,6), true, (56501/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [227, 1, 7, 20, 227], ⟨areaIndex (0,4,7), false, (17847/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [228, 2, 8, 21, 228], ⟨areaIndex (0,7,8), false, (94361/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [229, 3, 9, 22, 282, 30, 258], ⟨areaIndex (2,3,7), true, (214493/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,7), true, (214493/1000000)⟩, ⟨areaIndex (0,7,8), false, (94361/200000)⟩, ⟨areaIndex (0,4,7), false, (17847/50000)⟩, ⟨areaIndex (0,3,6), true, (56501/500000)⟩, ⟨areaIndex (4,7,8), true, (48637/500000)⟩, ⟨areaIndex (3,6,8), true, (97329/1000000)⟩, ⟨areaIndex (4,6,7), true, (105253/1000000)⟩, ⟨areaIndex (2,3,1), true, (199597/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 17, 263, 264, 23, 269], ⟨areaIndex (0,4,6), true, (173049/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [228, 5, 17, 258, 16, 272, 194], ⟨areaIndex (0,5,7), true, (28101/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [15, 19, 6, 8, 1, 271], ⟨areaIndex (0,4,7), true, (92241/500000)⟩⟩, ⟨.polynomial 21, [282, 2, 22], ⟨areaIndex (0,2,4), true, (189373/500000)⟩⟩, ⟨.polynomial 22, [7, 270, 251], ⟨areaIndex (0,3,1), true, (149501/500000)⟩⟩, ⟨.polynomial 23, [8, 269, 23], ⟨areaIndex (0,3,7), true, (13141/40000)⟩⟩, ⟨.polynomial 24, [236, 5, 269], ⟨areaIndex (4,6,8), false, (24347/50000)⟩⟩, ⟨.polynomial 1, [237, 4, 11], ⟨areaIndex (0,7,8), false, (471233/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,7,8), false, (471233/1000000)⟩, ⟨areaIndex (4,6,8), false, (24347/50000)⟩, ⟨areaIndex (0,3,7), true, (13141/40000)⟩, ⟨areaIndex (0,3,1), true, (149501/500000)⟩, ⟨areaIndex (0,2,4), true, (189373/500000)⟩, ⟨areaIndex (0,4,7), true, (92241/500000)⟩, ⟨areaIndex (0,5,7), true, (28101/125000)⟩, ⟨areaIndex (0,4,6), true, (173049/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 25, [8, 265, 259], ⟨areaIndex (2,3,4), true, (400493/1000000)⟩⟩, ⟨.polynomial 5, [286, 272, 30, 8, 239], ⟨areaIndex (0,3,6), true, (113041/1000000)⟩⟩, ⟨.polynomial 26, [281, 21, 279, 32, 239], ⟨areaIndex (0,4,1), true, (66277/500000)⟩⟩, ⟨.polynomial 6, [8, 274, 280, 275, 3], ⟨areaIndex (0,4,6), true, (43343/250000)⟩⟩, ⟨.polynomial 27, [10, 275, 205, 276, 4], ⟨areaIndex (0,5,6), true, (3331/25000)⟩⟩, ⟨.polynomial 7, [20, 263, 272, 265, 241], ⟨areaIndex (3,1,8), true, (14507/125000)⟩⟩, ⟨.polynomial 29, [11, 264, 283, 265, 247], ⟨areaIndex (4,7,8), true, (48669/500000)⟩⟩, ⟨.polynomial 30, [3, 0, 284, 21, 8], ⟨areaIndex (0,4,7), true, (92333/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,4,7), true, (92333/500000)⟩, ⟨areaIndex (4,7,8), true, (48669/500000)⟩, ⟨areaIndex (3,1,8), true, (14507/125000)⟩, ⟨areaIndex (0,5,6), true, (3331/25000)⟩, ⟨areaIndex (0,4,6), true, (43343/250000)⟩, ⟨areaIndex (0,4,1), true, (66277/500000)⟩, ⟨areaIndex (0,3,6), true, (113041/1000000)⟩, ⟨areaIndex (2,3,4), true, (400493/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 9, [11, 254, 281, 265, 242], ⟨areaIndex (0,5,1), true, (3047/31250)⟩⟩, ⟨.polynomial 40, [281, 2, 27, 23, 19], ⟨areaIndex (6,7,8), true, (56731/500000)⟩⟩, ⟨.polynomial 11, [26, 268, 287, 277, 245], ⟨areaIndex (0,3,8), true, (118973/1000000)⟩⟩, ⟨.polynomial 12, [266, 288, 24, 8, 5, 7, 252], ⟨areaIndex (1,6,8), true, (1453/12500)⟩⟩, ⟨.polynomial 31, [278, 283, 220, 28, 276, 289, 249], ⟨areaIndex (2,4,6), true, (112763/1000000)⟩⟩, ⟨.polynomial 32, [11, 278, 285, 12, 15, 0, 256], ⟨areaIndex (3,6,7), true, (15363/125000)⟩⟩, ⟨.polynomial 34, [305, 7, 13, 32, 18, 266, 255], ⟨areaIndex (2,7,8), true, (97657/500000)⟩⟩, ⟨.polynomial 35, [302, 10, 279], ⟨areaIndex (0,2,5), true, (7981/25000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,2,5), true, (7981/25000)⟩, ⟨areaIndex (2,7,8), true, (97657/500000)⟩, ⟨areaIndex (3,6,7), true, (15363/125000)⟩, ⟨areaIndex (2,4,6), true, (112763/1000000)⟩, ⟨areaIndex (1,6,8), true, (1453/12500)⟩, ⟨areaIndex (0,3,8), true, (118973/1000000)⟩, ⟨areaIndex (6,7,8), true, (56731/500000)⟩, ⟨areaIndex (0,5,1), true, (3047/31250)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [14, 288, 2], ⟨areaIndex (0,3,7), true, (65789/200000)⟩⟩, ⟨.polynomial 14, [13, 255, 288], ⟨areaIndex (4,6,8), false, (486617/1000000)⟩⟩, ⟨.polynomial 15, [10, 256, 11], ⟨areaIndex (0,7,8), false, (94197/200000)⟩⟩, ⟨.polynomial 16, [293, 290, 7], ⟨areaIndex (0,1,8), true, (1889/6250)⟩⟩, ⟨.polynomial 37, [292, 291, 10], ⟨areaIndex (0,7,8), true, (149731/500000)⟩⟩, ⟨.polynomial 38, [35, 14, 11], ⟨areaIndex (4,6,8), true, (316053/1000000)⟩⟩, ⟨.polynomial 18, [308, 3], ⟨areaIndex (0,2,8), true, (150549/1000000)⟩⟩, ⟨.polynomial 19, [22], ⟨areaIndex (2,3,1), true, (400493/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,3,1), true, (400493/1000000)⟩, ⟨areaIndex (0,2,8), true, (150549/1000000)⟩, ⟨areaIndex (4,6,8), true, (316053/1000000)⟩, ⟨areaIndex (0,7,8), true, (149731/500000)⟩, ⟨areaIndex (0,1,8), true, (1889/6250)⟩, ⟨areaIndex (0,7,8), false, (94197/200000)⟩, ⟨areaIndex (4,6,8), false, (486617/1000000)⟩, ⟨areaIndex (0,3,7), true, (65789/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [266, 288, 19, 311, 16, 289, 274], ⟨areaIndex (4,6,7), true, (52677/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [229, 287, 297, 312, 14, 292, 277], ⟨areaIndex (3,6,8), true, (97339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [267, 285, 18, 9, 303, 284], ⟨areaIndex (4,7,8), true, (48679/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [265, 5, 298, 23, 312, 16], ⟨areaIndex (0,3,6), true, (113107/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [266, 1, 7, 20, 266], ⟨areaIndex (0,4,7), false, (356169/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [267, 2, 8, 21, 267], ⟨areaIndex (0,7,8), false, (94193/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [268, 3, 9, 22, 321, 29, 297], ⟨areaIndex (2,3,7), true, (215289/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 21, 302, 303, 23, 308], ⟨areaIndex (0,4,6), true, (173507/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,4,6), true, (173507/1000000)⟩, ⟨areaIndex (2,3,7), true, (215289/1000000)⟩, ⟨areaIndex (0,7,8), false, (94193/200000)⟩, ⟨areaIndex (0,4,7), false, (356169/1000000)⟩, ⟨areaIndex (0,3,6), true, (113107/1000000)⟩, ⟨areaIndex (4,7,8), true, (48679/500000)⟩, ⟨areaIndex (3,6,8), true, (97339/1000000)⟩, ⟨areaIndex (4,6,7), true, (52677/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [267, 5, 17, 297, 16, 311, 233], ⟨areaIndex (0,5,7), true, (56219/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [15, 23, 6, 8, 1, 310], ⟨areaIndex (0,4,7), true, (92483/500000)⟩⟩, ⟨.polynomial 21, [321, 2, 21], ⟨areaIndex (0,2,4), true, (37927/100000)⟩⟩, ⟨.polynomial 22, [7, 309, 290], ⟨areaIndex (0,3,1), true, (299107/1000000)⟩⟩, ⟨.polynomial 23, [8, 308, 22], ⟨areaIndex (0,3,7), true, (329011/1000000)⟩⟩, ⟨.polynomial 24, [275, 5, 308], ⟨areaIndex (4,6,8), false, (243241/500000)⟩⟩, ⟨.polynomial 1, [276, 4, 11], ⟨areaIndex (0,7,8), false, (94133/200000)⟩⟩, ⟨.polynomial 25, [8, 304, 298], ⟨areaIndex (2,3,4), true, (401289/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,3,4), true, (401289/1000000)⟩, ⟨areaIndex (0,7,8), false, (94133/200000)⟩, ⟨areaIndex (4,6,8), false, (243241/500000)⟩, ⟨areaIndex (0,3,7), true, (329011/1000000)⟩, ⟨areaIndex (0,3,1), true, (299107/1000000)⟩, ⟨areaIndex (0,2,4), true, (37927/100000)⟩, ⟨areaIndex (0,4,7), true, (92483/500000)⟩, ⟨areaIndex (0,5,7), true, (56219/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 5, [325, 311, 29, 8, 278], ⟨areaIndex (0,3,6), true, (14141/125000)⟩⟩, ⟨.polynomial 26, [320, 21, 318, 32, 278], ⟨areaIndex (0,4,1), true, (66303/500000)⟩⟩, ⟨.polynomial 6, [8, 313, 319, 314, 3], ⟨areaIndex (0,4,6), true, (173677/1000000)⟩⟩, ⟨.polynomial 27, [10, 314, 244, 315, 4], ⟨areaIndex (0,5,6), true, (66707/500000)⟩⟩, ⟨.polynomial 7, [20, 302, 311, 304, 280], ⟨areaIndex (3,1,8), true, (116239/1000000)⟩⟩, ⟨.polynomial 29, [11, 303, 322, 304, 286], ⟨areaIndex (4,7,8), true, (97391/1000000)⟩⟩, ⟨.polynomial 30, [3, 0, 323, 21, 8], ⟨areaIndex (0,4,7), true, (185063/1000000)⟩⟩, ⟨.polynomial 9, [11, 293, 320, 304, 281], ⟨areaIndex (0,5,1), true, (48759/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,5,1), true, (48759/500000)⟩, ⟨areaIndex (0,4,7), true, (185063/1000000)⟩, ⟨areaIndex (4,7,8), true, (97391/1000000)⟩, ⟨areaIndex (3,1,8), true, (116239/1000000)⟩, ⟨areaIndex (0,5,6), true, (66707/500000)⟩, ⟨areaIndex (0,4,6), true, (173677/1000000)⟩, ⟨areaIndex (0,4,1), true, (66303/500000)⟩, ⟨areaIndex (0,3,6), true, (14141/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 40, [320, 2, 27, 23, 19], ⟨areaIndex (6,7,8), true, (11401/100000)⟩⟩, ⟨.polynomial 11, [26, 307, 326, 316, 284], ⟨areaIndex (0,3,8), true, (59503/500000)⟩⟩, ⟨.polynomial 12, [305, 327, 24, 8, 5, 7, 291], ⟨areaIndex (1,6,8), true, (14541/125000)⟩⟩, ⟨.polynomial 31, [317, 322, 259, 28, 315, 328, 288], ⟨areaIndex (2,4,6), true, (112797/1000000)⟩⟩, ⟨.polynomial 32, [11, 317, 324, 12, 15, 0, 295], ⟨areaIndex (3,6,7), true, (123119/1000000)⟩⟩, ⟨.polynomial 34, [344, 7, 13, 32, 18, 305, 294], ⟨areaIndex (2,7,8), true, (19599/100000)⟩⟩, ⟨.polynomial 35, [341, 10, 318], ⟨areaIndex (0,2,5), true, (159707/500000)⟩⟩, ⟨.polynomial 36, [14, 327, 2], ⟨areaIndex (0,3,7), true, (329247/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,3,7), true, (329247/1000000)⟩, ⟨areaIndex (0,2,5), true, (159707/500000)⟩, ⟨areaIndex (2,7,8), true, (19599/100000)⟩, ⟨areaIndex (3,6,7), true, (123119/1000000)⟩, ⟨areaIndex (2,4,6), true, (112797/1000000)⟩, ⟨areaIndex (1,6,8), true, (14541/125000)⟩, ⟨areaIndex (0,3,8), true, (59503/500000)⟩, ⟨areaIndex (6,7,8), true, (11401/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 14, [13, 294, 327], ⟨areaIndex (4,6,8), false, (60789/125000)⟩⟩, ⟨.polynomial 15, [10, 295, 11], ⟨areaIndex (0,7,8), false, (94107/200000)⟩⟩, ⟨.polynomial 16, [332, 329, 7], ⟨areaIndex (0,1,8), true, (37791/125000)⟩⟩, ⟨.polynomial 37, [331, 330, 10], ⟨areaIndex (0,7,8), true, (30001/100000)⟩⟩, ⟨.polynomial 38, [35, 14, 11], ⟨areaIndex (4,6,8), true, (63351/200000)⟩⟩, ⟨.polynomial 18, [347, 3], ⟨areaIndex (0,2,8), true, (9417/62500)⟩⟩, ⟨.polynomial 19, [22], ⟨areaIndex (2,3,1), true, (401289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [305, 327, 19, 350, 16, 328, 313], ⟨areaIndex (4,6,7), true, (1647/15625)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (4,6,7), true, (1647/15625)⟩, ⟨areaIndex (2,3,1), true, (401289/1000000)⟩, ⟨areaIndex (0,2,8), true, (9417/62500)⟩, ⟨areaIndex (4,6,8), true, (63351/200000)⟩, ⟨areaIndex (0,7,8), true, (30001/100000)⟩, ⟨areaIndex (0,1,8), true, (37791/125000)⟩, ⟨areaIndex (0,7,8), false, (94107/200000)⟩, ⟨areaIndex (4,6,8), false, (60789/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [268, 326, 336, 351, 14, 331, 316], ⟨areaIndex (3,6,8), true, (19469/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [306, 324, 18, 9, 342, 323], ⟨areaIndex (4,7,8), true, (48701/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [304, 5, 337, 23, 351, 16], ⟨areaIndex (0,3,6), true, (113163/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [305, 1, 7, 20, 305], ⟨areaIndex (0,4,7), false, (355577/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [306, 2, 8, 21, 306], ⟨areaIndex (0,7,8), false, (117631/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [307, 3, 9, 22, 360, 29, 336], ⟨areaIndex (2,3,7), true, (21583/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 21, 341, 342, 23, 347], ⟨areaIndex (0,4,6), true, (43437/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [306, 5, 17, 336, 16, 350, 272], ⟨areaIndex (0,5,7), true, (224913/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,5,7), true, (224913/1000000)⟩, ⟨areaIndex (0,4,6), true, (43437/250000)⟩, ⟨areaIndex (2,3,7), true, (21583/100000)⟩, ⟨areaIndex (0,7,8), false, (117631/250000)⟩, ⟨areaIndex (0,4,7), false, (355577/1000000)⟩, ⟨areaIndex (0,3,6), true, (113163/1000000)⟩, ⟨areaIndex (4,7,8), true, (48701/500000)⟩, ⟨areaIndex (3,6,8), true, (19469/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [15, 23, 6, 8, 1, 349], ⟨areaIndex (0,4,7), true, (185223/1000000)⟩⟩, ⟨.polynomial 21, [360, 2, 21], ⟨areaIndex (0,2,4), true, (75909/200000)⟩⟩, ⟨.polynomial 22, [7, 348, 329], ⟨areaIndex (0,3,1), true, (299163/1000000)⟩⟩, ⟨.polynomial 23, [8, 347, 22], ⟨areaIndex (0,3,7), true, (164641/500000)⟩⟩, ⟨.polynomial 24, [314, 5, 347], ⟨areaIndex (4,6,8), false, (486241/1000000)⟩⟩, ⟨.polynomial 1, [315, 4, 11], ⟨areaIndex (0,7,8), false, (117591/250000)⟩⟩, ⟨.polynomial 25, [8, 343, 337], ⟨areaIndex (2,3,4), true, (40183/100000)⟩⟩, ⟨.polynomial 5, [364, 350, 29, 8, 317], ⟨areaIndex (0,3,6), true, (56587/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,3,6), true, (56587/500000)⟩, ⟨areaIndex (2,3,4), true, (40183/100000)⟩, ⟨areaIndex (0,7,8), false, (117591/250000)⟩, ⟨areaIndex (4,6,8), false, (486241/1000000)⟩, ⟨areaIndex (0,3,7), true, (164641/500000)⟩, ⟨areaIndex (0,3,1), true, (299163/1000000)⟩, ⟨areaIndex (0,2,4), true, (75909/200000)⟩, ⟨areaIndex (0,4,7), true, (185223/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 26, [359, 21, 357, 32, 317], ⟨areaIndex (0,4,1), true, (132633/1000000)⟩⟩, ⟨.polynomial 6, [8, 352, 358, 353, 3], ⟨areaIndex (0,4,6), true, (173839/1000000)⟩⟩, ⟨.polynomial 27, [10, 353, 283, 354, 4], ⟨areaIndex (0,5,6), true, (66753/500000)⟩⟩, ⟨.polynomial 7, [20, 341, 350, 343, 319], ⟨areaIndex (3,1,8), true, (116351/1000000)⟩⟩, ⟨.polynomial 29, [11, 342, 361, 343, 325], ⟨areaIndex (4,7,8), true, (4871/50000)⟩⟩, ⟨.polynomial 30, [3, 0, 362, 21, 8], ⟨areaIndex (0,4,7), true, (7411/40000)⟩⟩, ⟨.polynomial 9, [11, 332, 359, 343, 320], ⟨areaIndex (0,5,1), true, (48763/500000)⟩⟩, ⟨.polynomial 40, [359, 2, 27, 23, 19], ⟨areaIndex (6,7,8), true, (22883/200000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (6,7,8), true, (22883/200000)⟩, ⟨areaIndex (0,5,1), true, (48763/500000)⟩, ⟨areaIndex (0,4,7), true, (7411/40000)⟩, ⟨areaIndex (4,7,8), true, (4871/50000)⟩, ⟨areaIndex (3,1,8), true, (116351/1000000)⟩, ⟨areaIndex (0,5,6), true, (66753/500000)⟩, ⟨areaIndex (0,4,6), true, (173839/1000000)⟩, ⟨areaIndex (0,4,1), true, (132633/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 11, [26, 346, 365, 355, 323], ⟨areaIndex (0,3,8), true, (119023/1000000)⟩⟩, ⟨.polynomial 12, [344, 366, 24, 8, 5, 7, 330], ⟨areaIndex (1,6,8), true, (58189/500000)⟩⟩, ⟨.polynomial 31, [356, 361, 298, 28, 354, 367, 327], ⟨areaIndex (2,4,6), true, (22563/200000)⟩⟩, ⟨.polynomial 32, [11, 356, 363, 12, 15, 0, 334], ⟨areaIndex (3,6,7), true, (123251/1000000)⟩⟩, ⟨.polynomial 34, [383, 7, 13, 32, 18, 344, 333], ⟨areaIndex (2,7,8), true, (196479/1000000)⟩⟩, ⟨.polynomial 35, [380, 10, 357], ⟨areaIndex (0,2,5), true, (159753/500000)⟩⟩, ⟨.polynomial 36, [14, 366, 2], ⟨areaIndex (0,3,7), true, (13177/40000)⟩⟩, ⟨.polynomial 14, [13, 333, 366], ⟨areaIndex (4,6,8), false, (9723/20000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,6,8), false, (9723/20000)⟩, ⟨areaIndex (0,3,7), true, (13177/40000)⟩, ⟨areaIndex (0,2,5), true, (159753/500000)⟩, ⟨areaIndex (2,7,8), true, (196479/1000000)⟩, ⟨areaIndex (3,6,7), true, (123251/1000000)⟩, ⟨areaIndex (2,4,6), true, (22563/200000)⟩, ⟨areaIndex (1,6,8), true, (58189/500000)⟩, ⟨areaIndex (0,3,8), true, (119023/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 15, [10, 334, 11], ⟨areaIndex (0,7,8), false, (235147/500000)⟩⟩, ⟨.polynomial 16, [371, 368, 7], ⟨areaIndex (0,1,8), true, (151189/500000)⟩⟩, ⟨.polynomial 37, [370, 369, 10], ⟨areaIndex (0,7,8), true, (60083/200000)⟩⟩, ⟨.polynomial 38, [35, 14, 11], ⟨areaIndex (4,6,8), true, (317243/1000000)⟩⟩, ⟨.polynomial 18, [386, 3], ⟨areaIndex (0,2,8), true, (75369/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [343, 365, 18, 388, 15, 366, 351], ⟨areaIndex (4,6,7), true, (105437/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [343, 361, 16, 7, 379, 360], ⟨areaIndex (4,7,8), true, (48713/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [341, 3, 374, 21, 388, 14], ⟨areaIndex (0,3,6), true, (14149/125000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,3,6), true, (14149/125000)⟩, ⟨areaIndex (4,7,8), true, (48713/500000)⟩, ⟨areaIndex (4,6,7), true, (105437/1000000)⟩, ⟨areaIndex (0,2,8), true, (75369/500000)⟩, ⟨areaIndex (4,6,8), true, (317243/1000000)⟩, ⟨areaIndex (0,7,8), true, (60083/200000)⟩, ⟨areaIndex (0,1,8), true, (151189/500000)⟩, ⟨areaIndex (0,7,8), false, (235147/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [342, 1, 5, 18, 342], ⟨areaIndex (0,4,7), false, (88787/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [343, 2, 6, 19, 343], ⟨areaIndex (0,7,8), false, (29393/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [344, 3, 7, 20, 397, 27, 373], ⟨areaIndex (2,3,7), true, (54053/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 19, 378, 379, 21, 384], ⟨areaIndex (0,4,6), true, (173877/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 0,5, true⟩, [343, 5, 15, 373, 14, 387, 309], ⟨areaIndex (0,5,7), true, (56233/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [13, 21, 6, 7, 1, 386], ⟨areaIndex (0,4,7), true, (185361/1000000)⟩⟩, ⟨.polynomial 23, [6, 382, 18], ⟨areaIndex (0,3,7), true, (329443/1000000)⟩⟩, ⟨.polynomial 24, [349, 3, 382], ⟨areaIndex (4,6,8), false, (15191/31250)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (4,6,8), false, (15191/31250)⟩, ⟨areaIndex (0,3,7), true, (329443/1000000)⟩, ⟨areaIndex (0,4,7), true, (185361/1000000)⟩, ⟨areaIndex (0,5,7), true, (56233/250000)⟩, ⟨areaIndex (0,4,6), true, (173877/1000000)⟩, ⟨areaIndex (2,3,7), true, (54053/250000)⟩, ⟨areaIndex (0,7,8), false, (29393/62500)⟩, ⟨areaIndex (0,4,7), false, (88787/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 1, [350, 2, 9], ⟨areaIndex (0,7,8), false, (235101/500000)⟩⟩, ⟨.polynomial 25, [6, 378, 372], ⟨areaIndex (2,3,4), true, (100553/250000)⟩⟩, ⟨.polynomial 5, [399, 385, 25, 6, 352], ⟨areaIndex (0,3,6), true, (56599/500000)⟩⟩, ⟨.polynomial 26, [394, 17, 392, 28, 352], ⟨areaIndex (0,4,1), true, (132649/1000000)⟩⟩, ⟨.polynomial 6, [6, 387, 393, 388, 3], ⟨areaIndex (0,4,6), true, (86963/500000)⟩⟩, ⟨.polynomial 27, [8, 388, 318, 389, 4], ⟨areaIndex (0,5,6), true, (33389/250000)⟩⟩, ⟨.polynomial 29, [8, 376, 395, 377, 359], ⟨areaIndex (4,7,8), true, (19487/200000)⟩⟩, ⟨.polynomial 30, [2, 0, 396, 17, 7], ⟨areaIndex (0,4,7), true, (46347/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,4,7), true, (46347/250000)⟩, ⟨areaIndex (4,7,8), true, (19487/200000)⟩, ⟨areaIndex (0,5,6), true, (33389/250000)⟩, ⟨areaIndex (0,4,6), true, (86963/500000)⟩, ⟨areaIndex (0,4,1), true, (132649/1000000)⟩, ⟨areaIndex (0,3,6), true, (56599/500000)⟩, ⟨areaIndex (2,3,4), true, (100553/250000)⟩, ⟨areaIndex (0,7,8), false, (235101/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 40, [392, 1, 21, 18, 15], ⟨areaIndex (6,7,8), true, (57351/500000)⟩⟩, ⟨.polynomial 31, [387, 392, 329, 20, 385, 398, 358], ⟨areaIndex (2,4,6), true, (4513/40000)⟩⟩, ⟨.polynomial 32, [7, 387, 394, 8, 11, 0, 365], ⟨areaIndex (3,6,7), true, (123337/1000000)⟩⟩, ⟨.polynomial 41, [8, 397, 378], ⟨areaIndex (0,3,1), true, (149599/500000)⟩⟩, ⟨.polynomial 36, [9, 396, 1], ⟨areaIndex (0,3,7), true, (65907/200000)⟩⟩, ⟨.polynomial 14, [8, 363, 396], ⟨areaIndex (4,6,8), false, (486063/1000000)⟩⟩, ⟨.polynomial 15, [6, 364, 7], ⟨areaIndex (0,7,8), false, (235083/500000)⟩⟩, ⟨.polynomial 37, [399, 398, 6], ⟨areaIndex (0,7,8), true, (150351/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,7,8), true, (150351/500000)⟩, ⟨areaIndex (0,7,8), false, (235083/500000)⟩, ⟨areaIndex (4,6,8), false, (486063/1000000)⟩, ⟨areaIndex (0,3,7), true, (65907/200000)⟩, ⟨areaIndex (0,3,1), true, (149599/500000)⟩, ⟨areaIndex (3,6,7), true, (123337/1000000)⟩, ⟨areaIndex (2,4,6), true, (4513/40000)⟩, ⟨areaIndex (6,7,8), true, (57351/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 38, [26, 9, 7], ⟨areaIndex (4,6,8), true, (158787/500000)⟩⟩, ⟨.polynomial 18, [415, 2], ⟨areaIndex (0,2,8), true, (37693/250000)⟩⟩, ⟨.polynomial 19, [16], ⟨areaIndex (2,3,1), true, (100553/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [373, 395, 13, 418, 11, 396, 381], ⟨areaIndex (4,6,7), true, (26363/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [373, 391, 12, 7, 409, 390], ⟨areaIndex (4,7,8), true, (48719/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [371, 4, 404, 16, 424, 19, 400], ⟨areaIndex (2,3,6), true, (13119/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [372, 5, 405, 17, 375, 392], ⟨areaIndex (3,4,6), false, (130079/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [373, 6, 406, 18, 375, 396, 391], ⟨areaIndex (3,5,6), false, (132263/250000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,5,6), false, (132263/250000)⟩, ⟨areaIndex (3,4,6), false, (130079/250000)⟩, ⟨areaIndex (2,3,6), true, (13119/100000)⟩, ⟨areaIndex (4,7,8), true, (48719/500000)⟩, ⟨areaIndex (4,6,7), true, (26363/250000)⟩, ⟨areaIndex (2,3,1), true, (100553/250000)⟩, ⟨areaIndex (0,2,8), true, (37693/250000)⟩, ⟨areaIndex (4,6,8), true, (158787/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [374, 3, 8, 16, 374], ⟨areaIndex (0,7,8), false, (470163/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [375, 4, 9, 17, 428, 23, 404], ⟨areaIndex (2,3,7), true, (108241/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 17, 409, 410, 18, 415], ⟨areaIndex (0,4,6), true, (86973/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [13, 18, 6, 7, 0, 416], ⟨areaIndex (0,4,7), true, (92717/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 3,4, true⟩, [14, 19, 7, 8, 5, 398], ⟨areaIndex (3,4,7), false, (33059/125000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 4,8, false⟩, [15, 20, 8, 9, 15], ⟨areaIndex (4,7,8), false, (265909/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (4,7,8), false, (265909/1000000)⟩, ⟨areaIndex (3,4,7), false, (33059/125000)⟩, ⟨areaIndex (0,4,7), true, (92717/500000)⟩, ⟨areaIndex (0,4,6), true, (86973/500000)⟩, ⟨areaIndex (2,3,7), true, (108241/500000)⟩, ⟨areaIndex (0,7,8), false, (470163/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-149599/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-100553/250000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-13119/100000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-158787/500000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-86973/500000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-108241/500000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-48719/500000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((265909/1000000),[])]
def factor14 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((33059/125000),[])]
def factor15 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-92717/500000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-65907/200000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-150351/500000),[])]
def factor21 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation26
def terms : SignedPoly := earSupportTerms (9,1,0,4,5) true (114468601/100000000)
end CoordinateRelation26
def factor26 : Polynomial := [((-180375172361/276100000000),[4, 13]), ((27134527/55220000),[5, 12]), ((180375172361/276100000000),[4, 5]), ((180375172361/276100000000),[12]), ((114468601/100000000),[13]), ((-114468601/100000000),[5]), ((-114468601/100000000),[3, 12])]
def factor27 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-37693/250000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10]), ((486063/1000000),[])]
def factor32 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3]), ((130079/250000),[])]
def factor34 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((132263/250000),[])]
def factor36 : Polynomial := [(1,[2]),(-1,[4])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation43
def rel : Relation := Relation.quad (0,3,8,7) [6] false
end CoordinateRelation43
def factor43 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,4), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (149599/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((149599/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (100553/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((100553/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨areaIndex (2,3,6), true, (13119/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((13119/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (158787/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((158787/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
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
  · have he := hb (⟨areaIndex (0,4,6), true, (86973/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((86973/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (108241/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((108241/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (48719/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((48719/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), false, (265909/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((265909/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), false, (33059/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((33059/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (92717/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((92717/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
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
  · have he := hb (⟨areaIndex (0,3,7), true, (65907/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((65907/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,8), true, (150351/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((150351/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation25.terms (by simpa [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 9 1 0 4 5 true (3049/10000) (1821/5000) (501/1250) (114468601/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (9,1,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,0,4) true (1821/5000) (132649/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (1,0,4), true, (132649/1000000)⟩) (by decide +kernel)))
      (square_floor hs (0,4,5) true (501/1250) (556731883/3465055000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (4,5,9), false, (27134527/55220000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((27134527/55220000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (5,1,9)) :=
      Bracket.read_sound (b := (5,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (5,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,8), true, (37693/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((37693/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), false, (486063/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,6,8)) ≤ (((486063/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), false, (130079/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((130079/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,6), false, (132263/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((132263/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,3,8,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation43.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation43.rel.index facts true).getD [] = (CoordinateRelation43.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.rel.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((33097/250000),(534847/1000000)), ((5001/40000),(73217/200000)), ((3271/4000),(219103/250000)), ((3271/4000),(219059/250000)), ((3271/4000),(219103/250000)), ((3271/4000),(219059/250000)), ((288453/1000000),(129731/250000)), ((44169/200000),(481727/1000000)), ((165389/250000),(859303/1000000)), ((431817/1000000),(78631/125000)), ((474709/500000),1), ((123771/1000000),(45559/250000)), ((5001/40000),(91531/250000)), ((949653/1000000),1)]

def box0 : Box := [((31/251),(535137/1000000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((464863/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((165439/200000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(355343/500000)⟩, ⟨1,0,false,(535137/1000000)⟩, ⟨1,5,true,(464863/1000000)⟩, ⟨2,3,true,(163501/200000)⟩, ⟨2,10,true,(165439/200000)⟩, ⟨2,11,false,(36499/200000)⟩, ⟨3,1,false,(91723/250000)⟩, ⟨3,2,true,(158277/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(535137/1000000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((267077/500000),(220/251)), ((31/251),(578249/1000000)), ((6969/40000),(558581/1000000)), ((31/251),(220/251)), ((287497/1000000),(220/251)), ((165439/200000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((7059/10000),1)]
def cutGroup1 : List Cut := [⟨4,5,true,(267077/500000)⟩, ⟨5,13,true,(662149/1000000)⟩, ⟨6,13,true,(7059/10000)⟩, ⟨7,7,true,(6969/40000)⟩, ⟨8,6,false,(578249/1000000)⟩, ⟨9,7,false,(161721/250000)⟩, ⟨10,7,false,(558581/1000000)⟩, ⟨11,9,true,(287497/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(535137/1000000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((267077/500000),(220/251)), ((150901/1000000),(558547/1000000)), ((43301/200000),(558581/1000000)), ((438623/1000000),(54643/62500)), ((63329/200000),(162037/250000)), ((165439/200000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((7059/10000),1)]
def cutGroup2 : List Cut := [⟨12,8,false,(54643/62500)⟩, ⟨13,8,true,(437021/1000000)⟩, ⟨14,8,true,(438623/1000000)⟩, ⟨15,9,false,(162037/250000)⟩, ⟨16,7,true,(43301/200000)⟩, ⟨17,6,false,(558547/1000000)⟩, ⟨18,6,true,(150901/1000000)⟩, ⟨19,9,true,(63329/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(535137/1000000)), ((31/251),(91723/250000)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((150901/1000000),(558547/1000000)), ((43301/200000),(558581/1000000)), ((653817/1000000),(54643/62500)), ((424207/1000000),(322339/500000)), ((165439/200000),1), ((31/251),(36499/200000)), ((31/251),(91723/250000)), ((7059/10000),1)]
def cutGroup3 : List Cut := [⟨20,9,true,(424207/1000000)⟩, ⟨21,8,true,(653817/1000000)⟩, ⟨21,9,false,(322339/500000)⟩, ⟨22,5,true,(163501/200000)⟩, ⟨23,4,true,(158277/250000)⟩, ⟨23,12,false,(91723/250000)⟩, ⟨24,4,true,(163501/200000)⟩, ⟨25,2,true,(163501/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((33097/250000),(535137/1000000)), ((62491/500000),(91723/250000)), ((163501/200000),(876453/1000000)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((150901/1000000),(558547/1000000)), ((43301/200000),(558581/1000000)), ((653817/1000000),(54643/62500)), ((424207/1000000),(322339/500000)), ((1519/1600),1), ((99/800),(36499/200000)), ((62491/500000),(91723/250000)), ((182101/200000),1)]
def cutGroup4 : List Cut := [⟨26,13,true,(370521/500000)⟩, ⟨27,0,true,(33097/250000)⟩, ⟨28,1,true,(62491/500000)⟩, ⟨29,12,true,(62491/500000)⟩, ⟨3,11,true,(99/800)⟩, ⟨30,2,false,(876453/1000000)⟩, ⟨30,10,true,(1519/1600)⟩, ⟨5,13,true,(182101/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((33097/250000),(535137/1000000)), ((62491/500000),(91723/250000)), ((163501/200000),(876453/1000000)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(701/800)), ((46661/250000),(138441/250000)), ((43301/200000),(550223/1000000)), ((653817/1000000),(43061/50000)), ((424207/1000000),(643687/1000000)), ((1519/1600),1), ((99/800),(36499/200000)), ((62491/500000),(91723/250000)), ((14838/15625),1)]
def cutGroup5 : List Cut := [⟨6,5,false,(701/800)⟩, ⟨6,13,true,(14838/15625)⟩, ⟨31,6,true,(46661/250000)⟩, ⟨9,6,false,(138441/250000)⟩, ⟨10,7,false,(550223/1000000)⟩, ⟨12,8,false,(870557/1000000)⟩, ⟨32,8,false,(43061/50000)⟩, ⟨15,9,false,(643687/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((33097/250000),(535137/1000000)), ((62491/500000),(91723/250000)), ((163501/200000),(876453/1000000)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(701/800)), ((288453/1000000),(527139/1000000)), ((55151/250000),(496949/1000000)), ((656019/1000000),(43061/50000)), ((8513/20000),(631197/1000000)), ((1519/1600),1), ((99/800),(36499/200000)), ((62491/500000),(91723/250000)), ((14838/15625),1)]
def cutGroup6 : List Cut := [⟨33,6,true,(28671/125000)⟩, ⟨34,7,false,(496949/1000000)⟩, ⟨16,7,true,(55151/250000)⟩, ⟨17,6,false,(527139/1000000)⟩, ⟨35,6,true,(288453/1000000)⟩, ⟨20,9,true,(8513/20000)⟩, ⟨21,8,true,(656019/1000000)⟩, ⟨21,9,false,(631197/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((33097/250000),(535137/1000000)), ((62491/500000),(7337/20000)), ((163501/200000),(219103/250000)), ((163501/200000),(219059/250000)), ((163501/200000),(219103/250000)), ((163501/200000),(219059/250000)), ((288453/1000000),(527139/1000000)), ((55151/250000),(496949/1000000)), ((656019/1000000),(43061/50000)), ((8513/20000),(631197/1000000)), ((1519/1600),1), ((99/800),(36499/200000)), ((62491/500000),(366809/1000000)), ((14838/15625),1)]
def cutGroup7 : List Cut := [⟨22,3,false,(701/800)⟩, ⟨36,4,false,(876453/1000000)⟩, ⟨37,1,false,(7337/20000)⟩, ⟨38,2,false,(219103/250000)⟩, ⟨39,4,false,(219103/250000)⟩, ⟨23,3,false,(219059/250000)⟩, ⟨23,12,false,(366809/1000000)⟩, ⟨40,5,false,(219059/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((33097/250000),(534847/1000000)), ((5001/40000),(73217/200000)), ((163501/200000),(219103/250000)), ((3271/4000),(219059/250000)), ((163501/200000),(219103/250000)), ((163501/200000),(219059/250000)), ((288453/1000000),(527139/1000000)), ((55151/250000),(496949/1000000)), ((656019/1000000),(43061/50000)), ((53877/125000),(631197/1000000)), ((1519/1600),1), ((123771/1000000),(45559/250000)), ((5001/40000),(366809/1000000)), ((14838/15625),1)]
def cutGroup8 : List Cut := [⟨41,12,true,(5001/40000)⟩, ⟨42,1,true,(5001/40000)⟩, ⟨43,9,true,(53877/125000)⟩, ⟨1,0,false,(534847/1000000)⟩, ⟨2,3,true,(3271/4000)⟩, ⟨2,11,false,(45559/250000)⟩, ⟨3,1,false,(73217/200000)⟩, ⟨3,11,true,(123771/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((33097/250000),(534847/1000000)), ((5001/40000),(73217/200000)), ((163501/200000),(219103/250000)), ((3271/4000),(219059/250000)), ((163501/200000),(219103/250000)), ((163501/200000),(219059/250000)), ((288453/1000000),(129731/250000)), ((44169/200000),(481727/1000000)), ((165389/250000),(859303/1000000)), ((53877/125000),(78631/125000)), ((474709/500000),1), ((123771/1000000),(45559/250000)), ((5001/40000),(366809/1000000)), ((949653/1000000),1)]
def cutGroup9 : List Cut := [⟨30,10,true,(474709/500000)⟩, ⟨6,13,true,(949653/1000000)⟩, ⟨9,7,false,(481727/1000000)⟩, ⟨32,8,false,(859303/1000000)⟩, ⟨16,7,true,(44169/200000)⟩, ⟨17,6,false,(129731/250000)⟩, ⟨21,8,true,(165389/250000)⟩, ⟨21,9,false,(78631/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨22,5,true,(3271/4000)⟩, ⟨23,12,false,(91531/250000)⟩, ⟨24,4,true,(3271/4000)⟩, ⟨43,9,true,(431817/1000000)⟩, ⟨25,2,true,(3271/4000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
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

def facts : List SFact := [Bracket.fact (2,4,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-65883628393/250000000000))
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
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((6987450929/125000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-135444473/976562500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-107841149009/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-32560480679/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-59982037803/250000000000))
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
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((3193647337/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-79940627339/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((77650787353/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-280570388691/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-149413/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((41553/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((49923328697/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-343439581/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,7,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-336023/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,1,6) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-34556535347/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-138172025343/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-78152278607/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-12432564299/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,7,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((20548036991/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (1,6,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-229701/15625000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb21 := (Bracket.fact (1,7,8) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-2417633/40000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (6,8,9) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 4) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb23 := (Bracket.fact (2,4,7) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨areaIndex (4,6,8), false, (107082842671/200000000000)⟩, ⟨areaIndex (4,1,7), false, (444419/1000000)⟩, ⟨areaIndex (3,5,1), false, (219103/250000)⟩, ⟨areaIndex (3,4,1), false, (219059/250000)⟩, ⟨areaIndex (2,1,7), false, (1410249109/1953125000)⟩, ⟨areaIndex (2,5,9), false, (751387/1000000)⟩, ⟨areaIndex (2,5,1), false, (203312972293/250000000000)⟩, ⟨areaIndex (2,4,9), false, (34999/40000)⟩, ⟨areaIndex (2,4,8), false, (5267104507/8000000000)⟩, ⟨areaIndex (2,4,5), false, (49359861/160000000)⟩, ⟨areaIndex (2,3,5), false, (751387/1000000)⟩, ⟨areaIndex (0,7,8), false, (504064613951/1000000000000)⟩, ⟨areaIndex (0,5,8), false, (218791010551/250000000000)⟩, ⟨areaIndex (0,4,8), false, (150493/200000)⟩, ⟨areaIndex (0,3,7), false, (137260047371/250000000000)⟩, ⟨areaIndex (0,3,5), false, (219103/250000)⟩, ⟨areaIndex (0,3,4), false, (208511104067/250000000000)⟩, ⟨areaIndex (0,2,7), false, (247040602363/500000000000)⟩, ⟨areaIndex (0,2,5), false, (639031864969/1000000000000)⟩, ⟨areaIndex (5,1,8), true, (85627783669/125000000000)⟩, ⟨areaIndex (5,1,6), true, (130941347/400000000)⟩, ⟨areaIndex (4,1,8), true, (317757/500000)⟩, ⟨areaIndex (4,1,6), true, (336023/1000000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (30941/250000)⟩, ⟨areaIndex (3,1,8), true, (21021880769/125000000000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (3271/4000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (3271/4000)⟩, ⟨areaIndex (3,4,5), true, (30897/250000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (4749214653/40000000000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (122583262207/250000000000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (601965108291/1000000000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (3271/4000)⟩, ⟨areaIndex (2,4,5), true, (46687027707/250000000000)⟩, ⟨areaIndex (2,3,9), true, (85785004449/200000000000)⟩, ⟨areaIndex (2,3,5), true, (90333/200000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (182493069051/250000000000)⟩, ⟨areaIndex (0,4,9), true, (72453823441/250000000000)⟩, ⟨areaIndex (0,4,8), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (41488895933/250000000000)⟩, ⟨areaIndex (0,3,8), true, (5906975399/50000000000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (3271/4000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,8), true, (122536995739/1000000000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,8) true (107082842671/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((107082842671/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (444419/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((444419/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (219103/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((219103/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (219059/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((219059/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (1410249109/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((1410249109/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (751387/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((751387/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (203312972293/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((203312972293/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (34999/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((34999/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (5267104507/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((5267104507/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (49359861/160000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((49359861/160000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (751387/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((751387/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (504064613951/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((504064613951/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (218791010551/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((218791010551/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (150493/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((150493/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (137260047371/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((137260047371/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (219103/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((219103/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (208511104067/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((208511104067/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (247040602363/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((247040602363/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (639031864969/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((639031864969/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    floor_seed hs (5,1,8) true (85627783669/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-85627783669/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (130941347/400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-130941347/400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,1,8) true (317757/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 false
              [(1,[11]), (1,[5, 10]), (-1,[5]), (-1,[3, 10])] ((-317757/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,1,6) true (336023/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
              [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-336023/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (30941/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-30941/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,8) false (21021880769/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-21021880769/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (3271/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-3271/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (3271/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-3271/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (30897/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-30897/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (4749214653/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-4749214653/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (122583262207/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-122583262207/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (601965108291/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-601965108291/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (3271/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-3271/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (46687027707/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-46687027707/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,9) true (85785004449/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-85785004449/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (90333/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-90333/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (182493069051/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-182493069051/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,9) true (72453823441/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-72453823441/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (41488895933/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-41488895933/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (5906975399/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-5906975399/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (3271/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3271/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (122536995739/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-122536995739/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 4 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [57, 52, 55, 53, 16], ⟨areaIndex (0,5,7), true, (146697/1000000)⟩⟩, ⟨.polynomial 1, [59, 49, 57, 53, 15], ⟨areaIndex (0,4,6), true, (133307/1000000)⟩⟩, ⟨.polynomial 2, [60, 49, 56, 0, 15], ⟨areaIndex (0,3,6), true, (106703/1000000)⟩⟩, ⟨.polynomial 3, [60, 51, 0, 2, 17], ⟨areaIndex (0,5,6), true, (6681/40000)⟩⟩, ⟨.polynomial 4, [61, 51, 58, 0, 16], ⟨areaIndex (0,3,6), true, (21889/200000)⟩⟩, ⟨.polynomial 5, [62, 51, 59, 4, 17], ⟨areaIndex (0,3,7), true, (280499/1000000)⟩⟩, ⟨.polynomial 6, [58, 53, 57, 54, 17], ⟨areaIndex (0,4,6), true, (145201/1000000)⟩⟩, ⟨.polynomial 7, [69, 48, 67, 49, 11], ⟨areaIndex (0,2,4), true, (327957/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,2,4), true, (327957/1000000)⟩, ⟨areaIndex (0,4,6), true, (145201/1000000)⟩, ⟨areaIndex (0,3,7), true, (280499/1000000)⟩, ⟨areaIndex (0,3,6), true, (21889/200000)⟩, ⟨areaIndex (0,5,6), true, (6681/40000)⟩, ⟨areaIndex (0,3,6), true, (106703/1000000)⟩, ⟨areaIndex (0,4,6), true, (133307/1000000)⟩, ⟨areaIndex (0,5,7), true, (146697/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 42, 52, 47, 13], ⟨areaIndex (2,3,6), true, (108991/1000000)⟩⟩, ⟨.polynomial 9, [52, 46, 51, 48, 15], ⟨areaIndex (2,4,6), true, (11487/100000)⟩⟩, ⟨.polynomial 10, [52, 44, 0, 46, 17], ⟨areaIndex (2,1,6), true, (12813/125000)⟩⟩, ⟨.polynomial 11, [44, 38, 42, 41, 14], ⟨areaIndex (3,5,8), true, (6907/62500)⟩⟩, ⟨.polynomial 12, [54, 37, 53, 38, 13], ⟨areaIndex (2,4,5), true, (197023/1000000)⟩⟩, ⟨.polynomial 12, [55, 38, 54, 39, 22], ⟨areaIndex (4,1,7), true, (70957/250000)⟩⟩, ⟨.polynomial 13, [55, 37, 54, 39, 23], ⟨areaIndex (4,7,9), true, (209503/1000000)⟩⟩, ⟨.polynomial 14, [43, 34, 42, 35, 17], ⟨areaIndex (1,6,8), true, (67753/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,6,8), true, (67753/500000)⟩, ⟨areaIndex (4,7,9), true, (209503/1000000)⟩, ⟨areaIndex (4,1,7), true, (70957/250000)⟩, ⟨areaIndex (2,4,5), true, (197023/1000000)⟩, ⟨areaIndex (3,5,8), true, (6907/62500)⟩, ⟨areaIndex (2,1,6), true, (12813/125000)⟩, ⟨areaIndex (2,4,6), true, (11487/100000)⟩, ⟨areaIndex (2,3,6), true, (108991/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [9, 0, 63, 38, 16], ⟨areaIndex (0,1,6), true, (47557/500000)⟩⟩, ⟨.polynomial 16, [59, 65, 3, 78, 58, 0, 21], ⟨areaIndex (0,4,6), true, (77067/500000)⟩⟩, ⟨.polynomial 17, [5, 64, 43, 77, 59, 67, 31], ⟨areaIndex (2,5,7), true, (178417/1000000)⟩⟩, ⟨.polynomial 18, [52, 65, 44, 73, 48, 70, 31], ⟨areaIndex (3,4,7), true, (62851/500000)⟩⟩, ⟨.polynomial 19, [15, 1, 68, 65, 14, 59, 38], ⟨areaIndex (3,6,7), true, (13711/100000)⟩⟩, ⟨.polynomial 20, [69, 59, 67, 60, 68, 2, 39], ⟨areaIndex (6,7,8), true, (17241/125000)⟩⟩, ⟨.polynomial 21, [55, 11, 48, 13, 54, 61, 24], ⟨areaIndex (2,4,6), true, (116621/1000000)⟩⟩, ⟨.polynomial 22, [15, 52, 64, 80, 83, 56, 33], ⟨areaIndex (0,4,7), true, (37539/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,7), true, (37539/200000)⟩, ⟨areaIndex (2,4,6), true, (116621/1000000)⟩, ⟨areaIndex (6,7,8), true, (17241/125000)⟩, ⟨areaIndex (3,6,7), true, (13711/100000)⟩, ⟨areaIndex (3,4,7), true, (62851/500000)⟩, ⟨areaIndex (2,5,7), true, (178417/1000000)⟩, ⟨areaIndex (0,4,6), true, (77067/500000)⟩, ⟨areaIndex (0,1,6), true, (47557/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [84, 12, 70, 69, 83, 53, 39], ⟨areaIndex (2,7,8), true, (5999/31250)⟩⟩, ⟨.polynomial 24, [1, 13, 71, 58, 76, 54, 40], ⟨areaIndex (4,7,8), true, (68327/500000)⟩⟩, ⟨.polynomial 25, [8, 53, 73, 58, 77, 54, 26], ⟨areaIndex (0,3,1), true, (311/1000)⟩⟩, ⟨.polynomial 26, [43, 3, 7], ⟨areaIndex (0,3,7), false, (65081/125000)⟩⟩, ⟨.polynomial 27, [43, 1, 58], ⟨areaIndex (0,5,1), true, (126169/500000)⟩⟩, ⟨.polynomial 28, [24, 77, 8], ⟨areaIndex (0,3,7), true, (67911/200000)⟩⟩, ⟨.polynomial 29, [6, 43, 4], ⟨areaIndex (0,7,8), false, (107029/250000)⟩⟩, ⟨.polynomial 30, [79, 78, 9], ⟨areaIndex (0,7,8), true, (40491/125000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,7,8), true, (40491/125000)⟩, ⟨areaIndex (0,7,8), false, (107029/250000)⟩, ⟨areaIndex (0,3,7), true, (67911/200000)⟩, ⟨areaIndex (0,5,1), true, (126169/500000)⟩, ⟨areaIndex (0,3,7), false, (65081/125000)⟩, ⟨areaIndex (0,3,1), true, (311/1000)⟩, ⟨areaIndex (4,7,8), true, (68327/500000)⟩, ⟨areaIndex (2,7,8), true, (5999/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [73, 7, 6], ⟨areaIndex (2,4,8), true, (210811/500000)⟩⟩, ⟨.polynomial 32, [93, 2], ⟨areaIndex (0,2,8), true, (162241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,9, false⟩, [51, 69, 82, 95, 84, 74, 19], ⟨areaIndex (4,6,9), true, (74623/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [51, 15, 11, 5, 92, 88], ⟨areaIndex (0,5,7), true, (251591/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [52, 16, 12, 6, 7, 66, 62], ⟨areaIndex (5,1,7), true, (299317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [52, 66, 1, 7, 88, 68, 61], ⟨areaIndex (4,7,8), true, (78387/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [10, 17, 86, 33, 9, 68, 1], ⟨areaIndex (5,1,6), true, (363209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [52, 1, 7, 15, 52], ⟨areaIndex (0,4,7), false, (271763/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,7), false, (271763/1000000)⟩, ⟨areaIndex (5,1,6), true, (363209/1000000)⟩, ⟨areaIndex (4,7,8), true, (78387/500000)⟩, ⟨areaIndex (5,1,7), true, (299317/1000000)⟩, ⟨areaIndex (0,5,7), true, (251591/1000000)⟩, ⟨areaIndex (4,6,9), true, (74623/250000)⟩, ⟨areaIndex (0,2,8), true, (162241/1000000)⟩, ⟨areaIndex (2,4,8), true, (210811/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [53, 2, 8, 16, 53], ⟨areaIndex (0,7,8), false, (101999/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,8, false⟩, [54, 3, 9, 17, 7, 8], ⟨areaIndex (2,7,8), true, (107653/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,7, false⟩, [1, 20, 89, 90, 2, 4], ⟨areaIndex (4,6,7), false, (22427/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [51, 5, 1, 84, 85, 64], ⟨areaIndex (4,1,7), true, (284489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [51, 9, 78, 21, 86, 80], ⟨areaIndex (2,1,6), true, (51371/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [51, 6, 0, 84, 86, 70, 1], ⟨areaIndex (4,6,7), true, (114897/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,6,7), true, (114897/1000000)⟩, ⟨areaIndex (2,1,6), true, (51371/500000)⟩, ⟨areaIndex (4,1,7), true, (284489/1000000)⟩, ⟨areaIndex (4,6,7), false, (22427/200000)⟩, ⟨areaIndex (2,7,8), true, (107653/500000)⟩, ⟨areaIndex (0,7,8), false, (101999/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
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
  exact false_of_endpoints (index := areaIndex (4,6,7))
    (l := 0) (u := 3) (low := (114897/1000000)) (high := (22427/200000))
    hstate5 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hbox := Stage0.phaseOne_box p hc hACP hAPR hBEP hBFP hBHP
  exact Stage1.excluded p hc hbox hACP hAPR hBEP hBFP hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rpmppm
