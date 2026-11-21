module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the AB/RE route rpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rpmppp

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,7) false, Bracket.fact (0,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (5,7,0) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,1)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,8,1)) (sg := true) ht5 (by decide))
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
  have hf10 : SFact.Holds W (Bracket.fact (6,9,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 6) (p.vertex_edge_nonneg 1 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,2)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (1,6,2)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,9,2) false
    exact h
  let tb11 := (Bracket.fact (6,9,2) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb12 := (Bracket.fact (6,9,3) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb13 := (Bracket.fact (6,9,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb14 := (Bracket.fact (6,9,4) false) :: tb13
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

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨2,0,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨2,0,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 3 4 0 2 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 5 0 2 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 1 6 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 1 6 0 2 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 7 8 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,8)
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
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (8,0,1,5,4) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,4) 6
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
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨0,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,0,3,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,0,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 0 8 2 4 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 2 3 0 4 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 3 6 0 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,0,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,0,5,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,2,3,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,2,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,0,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.six 0 3 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 2 4 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C94

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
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
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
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
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 50, 25], ⟨areaIndex (0,1,6), false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [10, 42, 23], ⟨areaIndex (0,3,7), false, (65333/100000)⟩⟩, ⟨.polynomial 2, [7, 35, 16], ⟨areaIndex (0,4,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [8, 44, 17], ⟨areaIndex (0,7,8), false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [56, 46, 55, 52, 11], ⟨areaIndex (0,2,4), true, (153241/500000)⟩⟩, ⟨.polynomial 3, [57, 47, 56, 53, 17], ⟨areaIndex (0,3,1), true, (9161/31250)⟩⟩, ⟨.polynomial 4, [58, 46, 1, 50, 15], ⟨areaIndex (0,2,8), true, (13857/125000)⟩⟩, ⟨.polynomial 5, [2, 46, 58, 50, 18], ⟨areaIndex (0,4,1), true, (4251/40000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,1), true, (4251/40000)⟩, ⟨areaIndex (0,2,8), true, (13857/125000)⟩, ⟨areaIndex (0,3,1), true, (9161/31250)⟩, ⟨areaIndex (0,2,4), true, (153241/500000)⟩, ⟨areaIndex (0,7,8), false, (566989/1000000)⟩, ⟨areaIndex (0,4,7), false, (380989/1000000)⟩, ⟨areaIndex (0,3,7), false, (65333/100000)⟩, ⟨areaIndex (0,1,6), false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [59, 48, 1, 0, 20], ⟨areaIndex (0,1,8), true, (297691/1000000)⟩⟩, ⟨.polynomial 7, [57, 44, 55, 50, 7], ⟨areaIndex (0,4,6), true, (112027/1000000)⟩⟩, ⟨.polynomial 8, [58, 44, 54, 0, 15], ⟨areaIndex (0,3,6), true, (1991/20000)⟩⟩, ⟨.polynomial 9, [54, 2, 51, 50, 15], ⟨areaIndex (0,4,1), true, (64103/500000)⟩⟩, ⟨.polynomial 10, [53, 46, 52, 47, 8], ⟨areaIndex (0,4,6), true, (129087/1000000)⟩⟩, ⟨.polynomial 11, [65, 41, 64, 45, 25], ⟨areaIndex (2,3,1), true, (170017/1000000)⟩⟩, ⟨.polynomial 12, [65, 41, 63, 42, 26], ⟨areaIndex (2,1,7), true, (3269/15625)⟩⟩, ⟨.polynomial 13, [65, 0, 64, 40, 25], ⟨areaIndex (2,6,7), true, (104761/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,6,7), true, (104761/1000000)⟩, ⟨areaIndex (2,1,7), true, (3269/15625)⟩, ⟨areaIndex (2,3,1), true, (170017/1000000)⟩, ⟨areaIndex (0,4,6), true, (129087/1000000)⟩, ⟨areaIndex (0,4,1), true, (64103/500000)⟩, ⟨areaIndex (0,3,6), true, (1991/20000)⟩, ⟨areaIndex (0,4,6), true, (112027/1000000)⟩, ⟨areaIndex (0,1,8), true, (297691/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [11, 38, 64, 43, 19], ⟨areaIndex (0,4,7), true, (140979/1000000)⟩⟩, ⟨.polynomial 15, [45, 39, 44, 40, 20], ⟨areaIndex (4,1,7), true, (11961/100000)⟩⟩, ⟨.polynomial 16, [6, 43, 55, 46, 28], ⟨areaIndex (4,1,6), true, (118581/1000000)⟩⟩, ⟨.polynomial 17, [13, 32, 55, 39, 20], ⟨areaIndex (0,5,1), true, (19343/200000)⟩⟩, ⟨.polynomial 18, [69, 42, 65, 47, 17], ⟨areaIndex (2,3,7), true, (8513/62500)⟩⟩, ⟨.polynomial 19, [14, 42, 61, 51, 23], ⟨areaIndex (0,3,8), true, (113413/1000000)⟩⟩, ⟨.polynomial 20, [50, 11, 3, 74, 47, 70, 29], ⟨areaIndex (2,4,6), true, (178519/1000000)⟩⟩, ⟨.polynomial 21, [51, 56, 5, 16, 50, 14, 28], ⟨areaIndex (2,1,7), true, (211633/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,1,7), true, (211633/1000000)⟩, ⟨areaIndex (2,4,6), true, (178519/1000000)⟩, ⟨areaIndex (0,3,8), true, (113413/1000000)⟩, ⟨areaIndex (2,3,7), true, (8513/62500)⟩, ⟨areaIndex (0,5,1), true, (19343/200000)⟩, ⟨areaIndex (4,1,6), true, (118581/1000000)⟩, ⟨areaIndex (4,1,7), true, (11961/100000)⟩, ⟨areaIndex (0,4,7), true, (140979/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [45, 75, 64, 10, 2, 52, 33], ⟨areaIndex (2,1,8), true, (228841/1000000)⟩⟩, ⟨.polynomial 23, [14, 1, 60, 11, 70, 50, 35], ⟨areaIndex (3,6,7), true, (453/3125)⟩⟩, ⟨.polynomial 24, [61, 1, 59, 51, 60, 2, 36], ⟨areaIndex (6,7,8), true, (9649/62500)⟩⟩, ⟨.polynomial 25, [74, 52, 47, 77, 7, 58, 34], ⟨areaIndex (2,5,6), true, (66619/500000)⟩⟩, ⟨.polynomial 26, [53, 76, 65, 60, 78, 51, 38], ⟨areaIndex (3,4,6), true, (18741/62500)⟩⟩, ⟨.polynomial 27, [54, 72, 66, 58, 79, 45, 39], ⟨areaIndex (4,5,6), true, (47727/500000)⟩⟩, ⟨.polynomial 28, [50, 17, 10, 1, 24, 0, 38], ⟨areaIndex (4,1,6), true, (127519/1000000)⟩⟩, ⟨.polynomial 29, [83, 0, 63, 68, 79, 56, 43], ⟨areaIndex (3,1,6), true, (14833/100000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,1,6), true, (14833/100000)⟩, ⟨areaIndex (4,1,6), true, (127519/1000000)⟩, ⟨areaIndex (4,5,6), true, (47727/500000)⟩, ⟨areaIndex (3,4,6), true, (18741/62500)⟩, ⟨areaIndex (2,5,6), true, (66619/500000)⟩, ⟨areaIndex (6,7,8), true, (9649/62500)⟩, ⟨areaIndex (3,6,7), true, (453/3125)⟩, ⟨areaIndex (2,1,8), true, (228841/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [58, 69, 72, 57, 25, 1, 44], ⟨areaIndex (1,6,8), true, (15163/100000)⟩⟩, ⟨.polynomial 31, [85, 47, 65, 66, 28, 50, 42], ⟨areaIndex (2,7,8), true, (27401/200000)⟩⟩, ⟨.polynomial 32, [84, 72, 6], ⟨areaIndex (0,2,5), true, (159619/500000)⟩⟩, ⟨.polynomial 33, [85, 70, 19], ⟨areaIndex (0,2,7), true, (290761/1000000)⟩⟩, ⟨.polynomial 34, [45, 19, 58], ⟨areaIndex (0,3,7), false, (605351/1000000)⟩⟩, ⟨.polynomial 35, [26, 72, 11], ⟨areaIndex (0,3,7), true, (33751/100000)⟩⟩, ⟨.polynomial 36, [21, 43, 52], ⟨areaIndex (0,7,8), false, (51901/100000)⟩⟩, ⟨.polynomial 37, [76, 73, 6], ⟨areaIndex (0,1,8), true, (33763/100000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,1,8), true, (33763/100000)⟩, ⟨areaIndex (0,7,8), false, (51901/100000)⟩, ⟨areaIndex (0,3,7), true, (33751/100000)⟩, ⟨areaIndex (0,3,7), false, (605351/1000000)⟩, ⟨areaIndex (0,2,7), true, (290761/1000000)⟩, ⟨areaIndex (0,2,5), true, (159619/500000)⟩, ⟨areaIndex (2,7,8), true, (27401/200000)⟩, ⟨areaIndex (1,6,8), true, (15163/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [75, 74, 13], ⟨areaIndex (0,7,8), true, (10637/31250)⟩⟩, ⟨.polynomial 39, [20, 68, 63], ⟨areaIndex (2,3,4), true, (10069/31250)⟩⟩, ⟨.polynomial 40, [69, 8, 56], ⟨areaIndex (2,4,8), true, (64601/200000)⟩⟩, ⟨.polynomial 41, [7, 4], ⟨areaIndex (0,2,8), true, (28649/200000)⟩⟩, ⟨.polynomial 42, [2], ⟨areaIndex (2,3,1), true, (10069/31250)⟩⟩, ⟨.polynomial 43, [96], ⟨areaIndex (0,5,1), true, (279/1000)⟩⟩, ⟨.polynomial 44, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩, ⟨.polynomial 45, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (2,3,1), true, (10069/31250)⟩, ⟨areaIndex (0,2,8), true, (28649/200000)⟩, ⟨areaIndex (2,4,8), true, (64601/200000)⟩, ⟨areaIndex (2,3,4), true, (10069/31250)⟩, ⟨areaIndex (0,7,8), true, (10637/31250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [60, 25, 35, 98, 26, 78, 69], ⟨areaIndex (3,6,8), true, (98281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [59, 74, 86, 99, 13, 25], ⟨areaIndex (2,6,7), true, (107803/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [60, 75, 87, 100, 98, 8, 73], ⟨areaIndex (3,4,6), true, (423919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [61, 76, 88, 101, 13, 30, 69], ⟨areaIndex (3,6,7), true, (77369/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [62, 77, 89, 102, 35, 79, 34], ⟨areaIndex (4,6,7), true, (21801/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [62, 2, 40, 42, 93, 74], ⟨areaIndex (4,6,8), true, (18241/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, true⟩, [17, 2, 89, 43, 102, 37], ⟨areaIndex (0,4,6), true, (129803/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [60, 1, 89, 0, 103, 33], ⟨areaIndex (0,3,6), true, (21053/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,3,6), true, (21053/200000)⟩, ⟨areaIndex (0,4,6), true, (129803/1000000)⟩, ⟨areaIndex (4,6,8), true, (18241/50000)⟩, ⟨areaIndex (4,6,7), true, (21801/200000)⟩, ⟨areaIndex (3,6,7), true, (77369/500000)⟩, ⟨areaIndex (3,4,6), true, (423919/1000000)⟩, ⟨areaIndex (2,6,7), true, (107803/1000000)⟩, ⟨areaIndex (3,6,8), true, (98281/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [61, 2, 90, 1, 108, 14, 86], ⟨areaIndex (2,3,6), true, (121309/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [62, 3, 91, 2, 65, 81, 76], ⟨areaIndex (3,5,6), false, (585861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [63, 4, 92, 3, 64, 58], ⟨areaIndex (4,1,6), false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [64, 5, 93, 4, 64], ⟨areaIndex (4,6,8), false, (265093/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [65, 74, 19, 43, 112, 18, 90], ⟨areaIndex (2,3,7), true, (49153/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,4, true⟩, [66, 75, 20, 44, 70, 82], ⟨areaIndex (3,4,7), false, (285359/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [23, 35, 96, 97, 45, 102], ⟨areaIndex (0,4,6), true, (149617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,4, true⟩, [24, 36, 97, 98, 75, 90, 20], ⟨areaIndex (2,4,6), false, (368179/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,4,6), false, (368179/1000000)⟩, ⟨areaIndex (0,4,6), true, (149617/1000000)⟩, ⟨areaIndex (3,4,7), false, (285359/1000000)⟩, ⟨areaIndex (2,3,7), true, (49153/250000)⟩, ⟨areaIndex (4,6,8), false, (265093/500000)⟩, ⟨areaIndex (4,1,6), false, (659989/1000000)⟩, ⟨areaIndex (3,5,6), false, (585861/1000000)⟩, ⟨areaIndex (2,3,6), true, (121309/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,4, true⟩, [25, 37, 98, 99, 73, 2, 85], ⟨areaIndex (3,4,6), false, (143251/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [68, 87, 92, 4, 30, 112, 108], ⟨areaIndex (0,5,7), true, (220179/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [6, 39, 80, 13, 3, 106], ⟨areaIndex (0,4,7), true, (168929/1000000)⟩⟩, ⟨.polynomial 46, [107, 19], ⟨areaIndex (0,5,8), true, (285261/500000)⟩⟩, ⟨.polynomial 47, [118, 5, 45], ⟨areaIndex (0,2,4), true, (26321/62500)⟩⟩, ⟨.polynomial 48, [119, 104, 19], ⟨areaIndex (0,2,7), true, (293803/1000000)⟩⟩, ⟨.polynomial 49, [14, 107, 38], ⟨areaIndex (0,3,1), true, (69319/200000)⟩⟩, ⟨.polynomial 50, [15, 106, 19], ⟨areaIndex (0,3,7), true, (353003/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,7), true, (353003/1000000)⟩, ⟨areaIndex (0,3,1), true, (69319/200000)⟩, ⟨areaIndex (0,2,7), true, (293803/1000000)⟩, ⟨areaIndex (0,2,4), true, (26321/62500)⟩, ⟨areaIndex (0,5,8), true, (285261/500000)⟩, ⟨areaIndex (0,4,7), true, (168929/1000000)⟩, ⟨areaIndex (0,5,7), true, (220179/1000000)⟩, ⟨areaIndex (3,4,6), false, (143251/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 51, [77, 9, 106], ⟨areaIndex (4,6,8), false, (127593/250000)⟩⟩, ⟨.polynomial 2, [78, 6, 87], ⟨areaIndex (0,7,8), false, (24553/50000)⟩⟩, ⟨.polynomial 52, [13, 101, 96], ⟨areaIndex (2,3,4), true, (95653/250000)⟩⟩, ⟨.polynomial 53, [126, 9, 5, 29, 86], ⟨areaIndex (0,1,7), true, (207827/1000000)⟩⟩, ⟨.polynomial 54, [124, 30, 5, 119, 84], ⟨areaIndex (0,4,1), true, (71111/250000)⟩⟩, ⟨.polynomial 10, [10, 111, 117, 112, 3], ⟨areaIndex (0,4,6), true, (81713/500000)⟩⟩, ⟨.polynomial 55, [12, 112, 10, 113, 4], ⟨areaIndex (0,5,6), true, (149747/1000000)⟩⟩, ⟨.polynomial 56, [3, 113, 39, 114, 5], ⟨areaIndex (0,1,6), true, (51651/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,1,6), true, (51651/500000)⟩, ⟨areaIndex (0,5,6), true, (149747/1000000)⟩, ⟨areaIndex (0,4,6), true, (81713/500000)⟩, ⟨areaIndex (0,4,1), true, (71111/250000)⟩, ⟨areaIndex (0,1,7), true, (207827/1000000)⟩, ⟨areaIndex (2,3,4), true, (95653/250000)⟩, ⟨areaIndex (0,7,8), false, (24553/50000)⟩, ⟨areaIndex (4,6,8), false, (127593/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 57, [35, 101, 110, 103, 83], ⟨areaIndex (3,1,8), true, (13151/125000)⟩⟩, ⟨.polynomial 58, [4, 30, 3, 104, 90], ⟨areaIndex (4,1,6), true, (113151/500000)⟩⟩, ⟨.polynomial 59, [15, 103, 122, 104, 91], ⟨areaIndex (4,7,8), true, (47807/500000)⟩⟩, ⟨.polynomial 60, [5, 0, 123, 30, 10], ⟨areaIndex (0,4,7), true, (4471/25000)⟩⟩, ⟨.polynomial 61, [6, 35, 118, 33, 11], ⟨areaIndex (0,3,6), true, (108717/1000000)⟩⟩, ⟨.polynomial 19, [41, 106, 125, 115, 87], ⟨areaIndex (0,3,8), true, (117977/1000000)⟩⟩, ⟨.polynomial 20, [114, 1, 4, 138, 111, 134, 93], ⟨areaIndex (2,4,6), true, (199593/1000000)⟩⟩, ⟨.polynomial 62, [42, 9, 112, 135, 30, 10, 99], ⟨areaIndex (3,1,6), true, (109931/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,1,6), true, (109931/500000)⟩, ⟨areaIndex (2,4,6), true, (199593/1000000)⟩, ⟨areaIndex (0,3,8), true, (117977/1000000)⟩, ⟨areaIndex (0,3,6), true, (108717/1000000)⟩, ⟨areaIndex (0,4,7), true, (4471/25000)⟩, ⟨areaIndex (4,7,8), true, (47807/500000)⟩, ⟨areaIndex (4,1,6), true, (113151/500000)⟩, ⟨areaIndex (3,1,8), true, (13151/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [0, 128, 39, 11, 7, 10, 97], ⟨areaIndex (1,6,8), true, (3681/15625)⟩⟩, ⟨.polynomial 64, [112, 10, 1, 132, 38, 43, 97], ⟨areaIndex (4,1,6), true, (247753/1000000)⟩⟩, ⟨.polynomial 65, [118, 124, 0, 46, 115, 130, 26], ⟨areaIndex (0,1,8), true, (378897/1000000)⟩⟩, ⟨.polynomial 21, [119, 50, 73, 47, 118, 0, 96], ⟨areaIndex (2,1,7), true, (130703/500000)⟩⟩, ⟨.polynomial 66, [5, 51, 39, 48, 119, 126, 97], ⟨areaIndex (2,6,7), true, (122447/1000000)⟩⟩, ⟨.polynomial 67, [9, 123, 10, 145, 52, 18, 98], ⟨areaIndex (2,3,7), true, (103427/500000)⟩⟩, ⟨.polynomial 68, [142, 119, 16, 49, 9, 122, 29], ⟨areaIndex (0,2,1), true, (14253/50000)⟩⟩, ⟨.polynomial 22, [116, 0, 135, 50, 9, 123, 104], ⟨areaIndex (2,1,8), true, (357659/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,1,8), true, (357659/1000000)⟩, ⟨areaIndex (0,2,1), true, (14253/50000)⟩, ⟨areaIndex (2,3,7), true, (103427/500000)⟩, ⟨areaIndex (2,6,7), true, (122447/1000000)⟩, ⟨areaIndex (2,1,7), true, (130703/500000)⟩, ⟨areaIndex (0,1,8), true, (378897/1000000)⟩, ⟨areaIndex (4,1,6), true, (247753/1000000)⟩, ⟨areaIndex (1,6,8), true, (3681/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [11, 4, 131, 51, 24, 121, 106], ⟨areaIndex (3,6,7), true, (105229/500000)⟩⟩, ⟨.polynomial 69, [19, 1, 131, 125, 137, 122, 24], ⟨areaIndex (0,2,1), true, (79581/250000)⟩⟩, ⟨.polynomial 24, [133, 2, 57, 123, 132, 6, 108], ⟨areaIndex (6,7,8), true, (205877/1000000)⟩⟩, ⟨.polynomial 70, [147, 124, 122, 149, 22, 42, 106], ⟨areaIndex (2,4,6), true, (209879/1000000)⟩⟩, ⟨.polynomial 71, [22, 19, 134, 123, 140, 12, 27], ⟨areaIndex (0,3,1), true, (51249/125000)⟩⟩, ⟨.polynomial 72, [144, 13, 117, 16, 55, 50, 43], ⟨areaIndex (0,4,1), true, (142547/500000)⟩⟩, ⟨.polynomial 73, [122, 18, 56, 124, 1, 117, 110], ⟨areaIndex (4,1,7), true, (159703/1000000)⟩⟩, ⟨.polynomial 31, [155, 20, 28, 62, 34, 120, 112], ⟨areaIndex (2,7,8), true, (106211/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,7,8), true, (106211/500000)⟩, ⟨areaIndex (4,1,7), true, (159703/1000000)⟩, ⟨areaIndex (0,4,1), true, (142547/500000)⟩, ⟨areaIndex (0,3,1), true, (51249/125000)⟩, ⟨areaIndex (2,4,6), true, (209879/1000000)⟩, ⟨areaIndex (6,7,8), true, (205877/1000000)⟩, ⟨areaIndex (0,2,1), true, (79581/250000)⟩, ⟨areaIndex (3,6,7), true, (105229/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 74, [57, 6, 111], ⟨areaIndex (2,3,1), false, (295333/500000)⟩⟩, ⟨.polynomial 33, [155, 140, 12], ⟨areaIndex (0,2,7), true, (308447/1000000)⟩⟩, ⟨.polynomial 75, [21, 28, 55], ⟨areaIndex (0,3,4), true, (348031/500000)⟩⟩, ⟨.polynomial 35, [22, 142, 10], ⟨areaIndex (0,3,7), true, (16487/40000)⟩⟩, ⟨.polynomial 76, [30, 107, 49], ⟨areaIndex (0,4,1), false, (74397/100000)⟩⟩, ⟨.polynomial 77, [31, 114, 143], ⟨areaIndex (4,6,8), false, (496563/1000000)⟩⟩, ⟨.polynomial 36, [26, 115, 27], ⟨areaIndex (0,7,8), false, (95707/200000)⟩⟩, ⟨.polynomial 37, [31, 145, 22], ⟨areaIndex (0,1,8), true, (215943/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,1,8), true, (215943/500000)⟩, ⟨areaIndex (0,7,8), false, (95707/200000)⟩, ⟨areaIndex (4,6,8), false, (496563/1000000)⟩, ⟨areaIndex (0,4,1), false, (74397/100000)⟩, ⟨areaIndex (0,3,7), true, (16487/40000)⟩, ⟨areaIndex (0,3,4), true, (348031/500000)⟩, ⟨areaIndex (0,2,7), true, (308447/1000000)⟩, ⟨areaIndex (2,3,1), false, (295333/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [147, 146, 13], ⟨areaIndex (0,7,8), true, (391877/1000000)⟩⟩, ⟨.polynomial 39, [19, 140, 135], ⟨areaIndex (2,3,4), true, (196427/500000)⟩⟩, ⟨.polynomial 40, [141, 10, 31], ⟨areaIndex (2,4,8), true, (100259/250000)⟩⟩, ⟨.polynomial 78, [62, 5, 16], ⟨areaIndex (4,7,8), false, (181681/1000000)⟩⟩, ⟨.polynomial 78, [63, 33, 17], ⟨areaIndex (4,6,8), true, (6414/15625)⟩⟩, ⟨.polynomial 41, [11, 6], ⟨areaIndex (0,2,8), true, (82081/500000)⟩⟩, ⟨.polynomial 42, [4], ⟨areaIndex (2,3,1), true, (196427/500000)⟩⟩, ⟨.polynomial 42, [14], ⟨areaIndex (2,3,4), false, (295333/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,4), false, (295333/500000)⟩, ⟨areaIndex (2,3,1), true, (196427/500000)⟩, ⟨areaIndex (0,2,8), true, (82081/500000)⟩, ⟨areaIndex (4,6,8), true, (6414/15625)⟩, ⟨areaIndex (4,7,8), false, (181681/1000000)⟩, ⟨areaIndex (2,4,8), true, (100259/250000)⟩, ⟨areaIndex (2,3,4), true, (196427/500000)⟩, ⟨areaIndex (0,7,8), true, (391877/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [22], ⟨areaIndex (0,5,1), true, (79581/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [133, 21, 43, 171, 23, 19], ⟨areaIndex (0,1,6), true, (5691/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [132, 147, 0, 172, 15, 8, 145], ⟨areaIndex (3,4,6), true, (464689/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [133, 148, 1, 173, 37, 153, 42], ⟨areaIndex (3,6,8), true, (100979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [134, 149, 2, 174, 40, 151, 21], ⟨areaIndex (4,6,7), true, (31433/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [134, 2, 47, 40, 134], ⟨areaIndex (0,3,6), false, (42243/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,8, true⟩, [135, 3, 48, 41, 40, 131], ⟨areaIndex (0,6,8), false, (41629/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [136, 4, 49, 42, 6, 147, 143], ⟨areaIndex (5,1,6), true, (72489/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,1,6), true, (72489/250000)⟩, ⟨areaIndex (0,6,8), false, (41629/250000)⟩, ⟨areaIndex (0,3,6), false, (42243/200000)⟩, ⟨areaIndex (4,6,7), true, (31433/250000)⟩, ⟨areaIndex (3,6,8), true, (100979/1000000)⟩, ⟨areaIndex (3,4,6), true, (464689/1000000)⟩, ⟨areaIndex (0,1,6), true, (5691/50000)⟩, ⟨areaIndex (0,5,1), true, (79581/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [137, 150, 44, 20, 168, 149], ⟨areaIndex (4,7,8), true, (96713/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [134, 12, 163, 51, 22, 43], ⟨areaIndex (0,3,6), true, (55787/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [135, 13, 164, 52, 182, 16, 160], ⟨areaIndex (2,3,6), true, (65017/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [136, 14, 165, 53, 139, 155, 150], ⟨areaIndex (3,5,6), false, (542571/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,1, true⟩, [137, 15, 166, 54, 139, 155, 51], ⟨areaIndex (3,1,6), false, (359981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,4, false⟩, [138, 4, 20, 49, 138], ⟨areaIndex (0,4,7), false, (264399/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,1, true⟩, [139, 5, 21, 50, 32, 22], ⟨areaIndex (0,1,7), true, (250947/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [140, 6, 22, 51, 140], ⟨areaIndex (0,7,8), false, (119359/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,7,8), false, (119359/250000)⟩, ⟨areaIndex (0,1,7), true, (250947/1000000)⟩, ⟨areaIndex (0,4,7), false, (264399/1000000)⟩, ⟨areaIndex (3,1,6), false, (359981/1000000)⟩, ⟨areaIndex (3,5,6), false, (542571/1000000)⟩, ⟨areaIndex (2,3,6), true, (65017/500000)⟩, ⟨areaIndex (0,3,6), true, (55787/500000)⟩, ⟨areaIndex (4,7,8), true, (96713/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 3,4, true⟩, [141, 7, 23, 52, 145, 157], ⟨areaIndex (3,4,7), false, (45271/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [142, 8, 24, 53, 11, 14, 13], ⟨areaIndex (3,6,7), true, (214693/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,1, true⟩, [143, 9, 25, 54, 29, 138], ⟨areaIndex (4,1,7), false, (359953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [3, 40, 173, 174, 55, 179], ⟨areaIndex (0,4,6), true, (8501/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [4, 41, 174, 175, 5, 28], ⟨areaIndex (0,1,6), true, (133009/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,4, true⟩, [5, 42, 175, 176, 153, 168, 26], ⟨areaIndex (2,4,6), false, (81239/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,4, true⟩, [6, 43, 176, 177, 151, 5, 163], ⟨areaIndex (3,4,6), false, (529501/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,7, false⟩, [7, 44, 177, 178, 9, 14], ⟨areaIndex (4,6,7), false, (35639/250000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,6,7), false, (35639/250000)⟩, ⟨areaIndex (3,4,6), false, (529501/1000000)⟩, ⟨areaIndex (2,4,6), false, (81239/250000)⟩, ⟨areaIndex (0,1,6), true, (133009/1000000)⟩, ⟨areaIndex (0,4,6), true, (8501/50000)⟩, ⟨areaIndex (4,1,7), false, (359953/1000000)⟩, ⟨areaIndex (3,6,7), true, (214693/1000000)⟩, ⟨areaIndex (3,4,7), false, (45271/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,8, false⟩, [8, 45, 178, 179, 149, 28], ⟨areaIndex (4,6,8), false, (123757/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,8, true⟩, [2, 20, 7, 167, 59, 150, 18], ⟨areaIndex (0,7,8), false, (13849/31250)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [1, 47, 17, 21, 6, 186], ⟨areaIndex (0,4,7), true, (41897/200000)⟩⟩, ⟨.polynomial 79, [17, 7, 24], ⟨areaIndex (0,3,4), true, (746283/1000000)⟩⟩, ⟨.polynomial 49, [18, 7, 60], ⟨areaIndex (0,3,1), true, (92889/200000)⟩⟩, ⟨.polynomial 51, [154, 9, 183], ⟨areaIndex (4,6,8), false, (489969/1000000)⟩⟩, ⟨.polynomial 2, [3, 37, 21], ⟨areaIndex (0,4,8), true, (27923/40000)⟩⟩, ⟨.polynomial 80, [5, 186, 185], ⟨areaIndex (6,7,8), false, (16073/62500)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (6,7,8), false, (16073/62500)⟩, ⟨areaIndex (0,4,8), true, (27923/40000)⟩, ⟨areaIndex (4,6,8), false, (489969/1000000)⟩, ⟨areaIndex (0,3,1), true, (92889/200000)⟩, ⟨areaIndex (0,3,4), true, (746283/1000000)⟩, ⟨areaIndex (0,4,7), true, (41897/200000)⟩, ⟨areaIndex (0,7,8), false, (13849/31250)⟩, ⟨areaIndex (4,6,8), false, (123757/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 81, [27, 23, 53], ⟨areaIndex (4,6,8), true, (214161/500000)⟩⟩, ⟨.polynomial 54, [5, 32, 4, 196, 161], ⟨areaIndex (0,4,1), true, (356171/1000000)⟩⟩, ⟨.polynomial 10, [7, 188, 3, 189, 8], ⟨areaIndex (0,4,6), true, (190453/1000000)⟩⟩, ⟨.polynomial 82, [207, 176, 7, 185, 35], ⟨areaIndex (0,3,8), true, (8259/62500)⟩⟩, ⟨.polynomial 83, [8, 176, 7, 180, 164], ⟨areaIndex (3,4,1), true, (426811/1000000)⟩⟩, ⟨.polynomial 58, [3, 34, 2, 0, 166], ⟨areaIndex (4,1,6), true, (294039/1000000)⟩⟩, ⟨.polynomial 84, [10, 33, 3, 180, 15], ⟨areaIndex (0,4,7), true, (105329/500000)⟩⟩, ⟨.polynomial 85, [5, 174, 0, 175, 20], ⟨areaIndex (0,4,5), true, (164303/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,4,5), true, (164303/1000000)⟩, ⟨areaIndex (0,4,7), true, (105329/500000)⟩, ⟨areaIndex (4,1,6), true, (294039/1000000)⟩, ⟨areaIndex (3,4,1), true, (426811/1000000)⟩, ⟨areaIndex (0,3,8), true, (8259/62500)⟩, ⟨areaIndex (0,4,6), true, (190453/1000000)⟩, ⟨areaIndex (0,4,1), true, (356171/1000000)⟩, ⟨areaIndex (4,6,8), true, (214161/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 86, [0, 35, 5, 175, 26], ⟨areaIndex (4,5,6), true, (72561/500000)⟩⟩, ⟨.polynomial 87, [61, 183, 188, 38, 17], ⟨areaIndex (2,3,4), true, (440071/1000000)⟩⟩, ⟨.polynomial 88, [62, 177, 189, 1, 18], ⟨areaIndex (2,4,5), true, (231593/1000000)⟩⟩, ⟨.polynomial 89, [44, 35, 188, 183, 30], ⟨areaIndex (2,5,1), true, (426081/1000000)⟩⟩, ⟨.polynomial 61, [9, 40, 198, 41, 14], ⟨areaIndex (0,3,6), true, (31863/250000)⟩⟩, ⟨.polynomial 90, [200, 12, 199, 40, 13], ⟨areaIndex (0,4,6), true, (200363/1000000)⟩⟩, ⟨.polynomial 91, [35, 8, 191, 43, 24], ⟨areaIndex (3,1,6), true, (62663/250000)⟩⟩, ⟨.polynomial 92, [44, 39, 0, 6, 35], ⟨areaIndex (4,1,6), true, (315377/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (4,1,6), true, (315377/1000000)⟩, ⟨areaIndex (3,1,6), true, (62663/250000)⟩, ⟨areaIndex (0,4,6), true, (200363/1000000)⟩, ⟨areaIndex (0,3,6), true, (31863/250000)⟩, ⟨areaIndex (2,5,1), true, (426081/1000000)⟩, ⟨areaIndex (2,4,5), true, (231593/1000000)⟩, ⟨areaIndex (2,3,4), true, (440071/1000000)⟩, ⟨areaIndex (4,5,6), true, (72561/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 93, [5, 19, 184, 220, 4, 20, 176], ⟨areaIndex (2,4,1), true, (249303/500000)⟩⟩, ⟨.polynomial 20, [0, 4, 1, 221, 194, 21, 27], ⟨areaIndex (0,3,1), true, (499399/1000000)⟩⟩, ⟨.polynomial 62, [51, 4, 195, 22, 39, 16, 37], ⟨areaIndex (0,2,4), true, (540117/1000000)⟩⟩, ⟨.polynomial 65, [2, 205, 3, 53, 196, 20, 29], ⟨areaIndex (0,1,8), true, (125451/250000)⟩⟩, ⟨.polynomial 21, [3, 59, 69, 54, 199, 0, 177], ⟨areaIndex (2,1,7), true, (356283/1000000)⟩⟩, ⟨.polynomial 94, [193, 2, 52, 11, 3, 10, 181], ⟨areaIndex (2,4,1), true, (110663/200000)⟩⟩, ⟨.polynomial 68, [26, 199, 8, 55, 9, 0, 31], ⟨areaIndex (0,2,1), true, (206457/500000)⟩⟩, ⟨.polynomial 22, [196, 0, 24, 56, 19, 1, 184], ⟨areaIndex (2,1,8), true, (114901/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,1,8), true, (114901/250000)⟩, ⟨areaIndex (0,2,1), true, (206457/500000)⟩, ⟨areaIndex (2,4,1), true, (110663/200000)⟩, ⟨areaIndex (2,1,7), true, (356283/1000000)⟩, ⟨areaIndex (0,1,8), true, (125451/250000)⟩, ⟨areaIndex (0,2,4), true, (540117/1000000)⟩, ⟨areaIndex (0,3,1), true, (499399/1000000)⟩, ⟨areaIndex (2,4,1), true, (249303/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 24, [24, 186, 63, 201, 210, 3, 0], ⟨areaIndex (0,6,7), false, (91121/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,6,7), false, (91121/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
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
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 212) (u := 0) (low := (93/1000)) (high := (91121/1000000))
    hstate22 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rpmppp
