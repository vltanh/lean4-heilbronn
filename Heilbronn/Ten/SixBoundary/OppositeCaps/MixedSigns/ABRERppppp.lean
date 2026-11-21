module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the AB/RE route rppppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rppppp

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,7) false, Bracket.fact (0,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (5,7,0) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (1,6,8) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p hc⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 1 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 4 5 0 2 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 1 6 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨0,2,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨0,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,0,3,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 0 3 2 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 2 7 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (8,0,1,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,3,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.six 2 4 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,4,8)
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 0 3 2 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 4 7 2 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (0,3,4,1)
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 0 3 2 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 2 1 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 3 6 0 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.affine (3,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def terms : SignedPoly := [((1221/1000),[]), (-1,[(0,2,3)]), (-1,[(2,3,8)]), (-1,[(3,8,4)]), (-1,[(8,4,5)]), (-1,[(4,5,9)]), (-1,[(5,9,1)]), (-1,[(9,1,0)]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,3,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C96

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause]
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
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (8,0,1,5,4) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    signed_clause hs C94.terms (by
      have hcap := p.sum_ear_areas_lt (p.interior 2).2.1 (p.interior 3).2.2.2
      norm_num [C94.terms,SignedPoly.evaluate,Bracket.eval,Fin.sum_univ_succ,earArea,octagonXY,
        vertices,sixConfig,nConfig] at hcap ⊢
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 42, 22], ⟨areaIndex (0,4,7), false, (46733/100000)⟩⟩, ⟨.polynomial 1, [4, 44, 34], ⟨areaIndex (3,6,8), false, (194791/500000)⟩⟩, ⟨.polynomial 2, [52, 41, 51, 47, 6], ⟨areaIndex (0,2,4), true, (153241/500000)⟩⟩, ⟨.polynomial 2, [53, 42, 52, 48, 13], ⟨areaIndex (0,3,1), true, (9161/31250)⟩⟩, ⟨.polynomial 3, [49, 41, 0, 44, 9], ⟨areaIndex (0,4,1), true, (63687/500000)⟩⟩, ⟨.polynomial 4, [50, 38, 48, 43, 8], ⟨areaIndex (0,4,6), true, (157213/1000000)⟩⟩, ⟨.polynomial 5, [56, 34, 55, 37, 16], ⟨areaIndex (2,3,1), true, (170017/1000000)⟩⟩, ⟨.polynomial 6, [56, 34, 54, 35, 17], ⟨areaIndex (2,1,7), true, (3269/15625)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,1,7), true, (3269/15625)⟩, ⟨areaIndex (2,3,1), true, (170017/1000000)⟩, ⟨areaIndex (0,4,6), true, (157213/1000000)⟩, ⟨areaIndex (0,4,1), true, (63687/500000)⟩, ⟨areaIndex (0,3,1), true, (9161/31250)⟩, ⟨areaIndex (0,2,4), true, (153241/500000)⟩, ⟨areaIndex (3,6,8), false, (194791/500000)⟩, ⟨areaIndex (0,4,7), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [57, 34, 54, 36, 18], ⟨areaIndex (2,1,8), true, (11377/40000)⟩⟩, ⟨.polynomial 8, [57, 1, 56, 34, 17], ⟨areaIndex (2,6,7), true, (104761/1000000)⟩⟩, ⟨.polynomial 9, [58, 1, 56, 35, 18], ⟨areaIndex (2,6,8), true, (120899/1000000)⟩⟩, ⟨.polynomial 10, [42, 31, 4, 35, 12], ⟨areaIndex (2,3,5), true, (31811/200000)⟩⟩, ⟨.polynomial 11, [9, 34, 57, 39, 14], ⟨areaIndex (0,4,7), true, (140979/1000000)⟩⟩, ⟨.polynomial 12, [41, 35, 40, 36, 15], ⟨areaIndex (4,1,7), true, (11961/100000)⟩⟩, ⟨.polynomial 13, [10, 26, 49, 34, 14], ⟨areaIndex (0,5,1), true, (19343/200000)⟩⟩, ⟨.polynomial 14, [62, 37, 57, 42, 14], ⟨areaIndex (2,3,7), true, (111043/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,3,7), true, (111043/1000000)⟩, ⟨areaIndex (0,5,1), true, (19343/200000)⟩, ⟨areaIndex (4,1,7), true, (11961/100000)⟩, ⟨areaIndex (0,4,7), true, (140979/1000000)⟩, ⟨areaIndex (2,3,5), true, (31811/200000)⟩, ⟨areaIndex (2,6,8), true, (120899/1000000)⟩, ⟨areaIndex (2,6,7), true, (104761/1000000)⟩, ⟨areaIndex (2,1,8), true, (11377/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [40, 52, 33, 59, 36, 10, 17], ⟨areaIndex (0,5,6), true, (20467/200000)⟩⟩, ⟨.polynomial 16, [62, 42, 11, 10, 60, 45, 25], ⟨areaIndex (3,4,6), true, (301661/1000000)⟩⟩, ⟨.polynomial 17, [61, 10, 52, 11, 60, 43, 26], ⟨areaIndex (3,6,7), true, (141243/1000000)⟩⟩, ⟨.polynomial 18, [62, 10, 52, 12, 60, 44, 27], ⟨areaIndex (3,6,8), true, (157381/1000000)⟩⟩, ⟨.polynomial 19, [65, 45, 43, 68, 15, 50, 24], ⟨areaIndex (2,4,6), true, (87773/500000)⟩⟩, ⟨.polynomial 20, [65, 46, 41, 69, 6, 51, 25], ⟨areaIndex (2,5,6), true, (66619/500000)⟩⟩, ⟨.polynomial 21, [47, 62, 58, 51, 70, 39, 30], ⟨areaIndex (4,5,6), true, (47727/500000)⟩⟩, ⟨.polynomial 22, [43, 17, 8, 5, 19, 0, 28], ⟨areaIndex (4,1,6), true, (141337/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,1,6), true, (141337/1000000)⟩, ⟨areaIndex (4,5,6), true, (47727/500000)⟩, ⟨areaIndex (2,5,6), true, (66619/500000)⟩, ⟨areaIndex (2,4,6), true, (87773/500000)⟩, ⟨areaIndex (3,6,8), true, (157381/1000000)⟩, ⟨areaIndex (3,6,7), true, (141243/1000000)⟩, ⟨areaIndex (3,4,6), true, (301661/1000000)⟩, ⟨areaIndex (0,5,6), true, (20467/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [74, 0, 55, 60, 69, 49, 34], ⟨areaIndex (3,1,6), true, (150193/1000000)⟩⟩, ⟨.polynomial 24, [73, 19, 4], ⟨areaIndex (0,2,4), true, (425759/1000000)⟩⟩, ⟨.polynomial 25, [74, 9, 4], ⟨areaIndex (0,2,5), true, (328573/1000000)⟩⟩, ⟨.polynomial 26, [75, 61, 17], ⟨areaIndex (0,2,7), true, (290761/1000000)⟩⟩, ⟨.polynomial 27, [76, 61, 17], ⟨areaIndex (0,2,8), true, (306899/1000000)⟩⟩, ⟨.polynomial 28, [72, 65, 4], ⟨areaIndex (0,3,1), true, (336193/1000000)⟩⟩, ⟨.polynomial 29, [73, 64, 11], ⟨areaIndex (0,3,7), true, (327243/1000000)⟩⟩, ⟨.polynomial 30, [74, 64, 11], ⟨areaIndex (0,3,8), true, (343381/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,8), true, (343381/1000000)⟩, ⟨areaIndex (0,3,7), true, (327243/1000000)⟩, ⟨areaIndex (0,3,1), true, (336193/1000000)⟩, ⟨areaIndex (0,2,8), true, (306899/1000000)⟩, ⟨areaIndex (0,2,7), true, (290761/1000000)⟩, ⟨areaIndex (0,2,5), true, (328573/1000000)⟩, ⟨areaIndex (0,2,4), true, (425759/1000000)⟩, ⟨areaIndex (3,1,6), true, (150193/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [19, 64, 45], ⟨areaIndex (0,4,8), true, (326979/1000000)⟩⟩, ⟨.polynomial 32, [17, 60, 55], ⟨areaIndex (2,3,4), true, (297043/1000000)⟩⟩, ⟨.polynomial 33, [0], ⟨areaIndex (2,3,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 34, [84], ⟨areaIndex (0,5,1), true, (279/1000)⟩⟩, ⟨.polynomial 35, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩, ⟨.polynomial 36, [], ⟨areaIndex (2,3,8), false, (249/1000)⟩⟩, ⟨.polynomial 37, [], ⟨areaIndex (3,4,8), false, (249/1000)⟩⟩, ⟨.polynomial 38, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (3,4,8), false, (249/1000)⟩, ⟨areaIndex (2,3,8), false, (249/1000)⟩, ⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (2,3,1), true, (297043/1000000)⟩, ⟨areaIndex (2,3,4), true, (297043/1000000)⟩, ⟨areaIndex (0,4,8), true, (326979/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [48, 65, 76, 88, 14, 68], ⟨areaIndex (2,4,6), true, (18243/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [49, 66, 77, 89, 13, 33], ⟨areaIndex (2,6,7), true, (26821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [50, 67, 78, 90, 13, 33], ⟨areaIndex (2,6,8), true, (25377/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [51, 68, 79, 91, 88, 9, 66], ⟨areaIndex (3,4,6), true, (409553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [52, 69, 80, 92, 88, 32, 64], ⟨areaIndex (3,5,6), true, (272937/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [53, 70, 81, 93, 14, 29, 63], ⟨areaIndex (3,6,7), true, (29427/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [54, 71, 82, 94, 33, 73, 32], ⟨areaIndex (4,6,7), true, (21801/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,3, true⟩, [54, 4, 80, 95, 10, 9], ⟨areaIndex (2,3,6), false, (3262/15625)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,3,6), false, (3262/15625)⟩, ⟨areaIndex (4,6,7), true, (21801/200000)⟩, ⟨areaIndex (3,6,7), true, (29427/200000)⟩, ⟨areaIndex (3,5,6), true, (272937/1000000)⟩, ⟨areaIndex (3,4,6), true, (409553/1000000)⟩, ⟨areaIndex (2,6,8), true, (25377/200000)⟩, ⟨areaIndex (2,6,7), true, (26821/250000)⟩, ⟨areaIndex (2,4,6), true, (18243/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 3,1, true⟩, [54, 4, 42, 91, 52, 71], ⟨areaIndex (3,1,6), false, (416213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,8, false⟩, [55, 5, 43, 92, 17, 70], ⟨areaIndex (3,6,8), true, (88929/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 6, 44, 93, 14, 70, 67], ⟨areaIndex (5,1,6), true, (127871/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,4, false⟩, [57, 73, 38, 20, 57], ⟨areaIndex (0,4,7), false, (419087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [55, 2, 85, 95, 97, 19], ⟨areaIndex (0,4,6), true, (32993/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,4, true⟩, [56, 3, 86, 96, 63, 19, 79], ⟨areaIndex (2,4,6), false, (5843/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [57, 4, 87, 97, 60, 75], ⟨areaIndex (3,4,6), false, (553073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [58, 5, 88, 98, 60, 74], ⟨areaIndex (3,5,6), false, (144557/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,5,6), false, (144557/250000)⟩, ⟨areaIndex (3,4,6), false, (553073/1000000)⟩, ⟨areaIndex (2,4,6), false, (5843/15625)⟩, ⟨areaIndex (0,4,6), true, (32993/200000)⟩, ⟨areaIndex (0,4,7), false, (419087/1000000)⟩, ⟨areaIndex (5,1,6), true, (127871/500000)⟩, ⟨areaIndex (3,6,8), true, (88929/500000)⟩, ⟨areaIndex (3,1,6), false, (416213/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [1, 9, 10, 78, 101, 3], ⟨areaIndex (0,4,7), true, (164519/1000000)⟩⟩, ⟨.polynomial 39, [105, 4, 16], ⟨areaIndex (0,2,4), true, (88079/200000)⟩⟩, ⟨.polynomial 40, [106, 92, 16], ⟨areaIndex (0,2,7), true, (73321/250000)⟩⟩, ⟨.polynomial 41, [102, 42, 14], ⟨areaIndex (0,3,5), true, (29267/62500)⟩⟩, ⟨.polynomial 42, [103, 94, 14], ⟨areaIndex (0,3,7), true, (66627/200000)⟩⟩, ⟨.polynomial 1, [104, 94, 11], ⟨areaIndex (0,3,8), true, (181929/500000)⟩⟩, ⟨.polynomial 43, [5, 94, 75], ⟨areaIndex (0,4,8), true, (350519/1000000)⟩⟩, ⟨.polynomial 44, [5, 27, 112, 103, 72], ⟨areaIndex (0,4,1), true, (243039/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,1), true, (243039/1000000)⟩, ⟨areaIndex (0,4,8), true, (350519/1000000)⟩, ⟨areaIndex (0,3,8), true, (181929/500000)⟩, ⟨areaIndex (0,3,7), true, (66627/200000)⟩, ⟨areaIndex (0,3,5), true, (29267/62500)⟩, ⟨areaIndex (0,2,7), true, (73321/250000)⟩, ⟨areaIndex (0,2,4), true, (88079/200000)⟩, ⟨areaIndex (0,4,7), true, (164519/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [113, 11, 112, 0, 74], ⟨areaIndex (0,1,6), true, (4973/50000)⟩⟩, ⟨.polynomial 3, [110, 29, 35, 105, 70], ⟨areaIndex (0,4,1), true, (282537/1000000)⟩⟩, ⟨.polynomial 46, [6, 3, 4, 106, 72], ⟨areaIndex (0,5,8), true, (265211/1000000)⟩⟩, ⟨.polynomial 4, [112, 100, 110, 4, 70], ⟨areaIndex (0,4,6), true, (2637/15625)⟩⟩, ⟨.polynomial 47, [8, 101, 111, 1, 71], ⟨areaIndex (0,5,6), true, (7407/62500)⟩⟩, ⟨.polynomial 6, [118, 96, 10, 97, 79], ⟨areaIndex (2,1,7), true, (109001/500000)⟩⟩, ⟨.polynomial 8, [118, 0, 11, 95, 78], ⟨areaIndex (2,6,7), true, (109711/1000000)⟩⟩, ⟨.polynomial 48, [5, 27, 3, 94, 77], ⟨areaIndex (4,1,6), true, (55801/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,1,6), true, (55801/250000)⟩, ⟨areaIndex (2,6,7), true, (109711/1000000)⟩, ⟨areaIndex (2,1,7), true, (109001/500000)⟩, ⟨areaIndex (0,5,6), true, (7407/62500)⟩, ⟨areaIndex (0,4,6), true, (2637/15625)⟩, ⟨areaIndex (0,5,8), true, (265211/1000000)⟩, ⟨areaIndex (0,4,1), true, (282537/1000000)⟩, ⟨areaIndex (0,1,6), true, (4973/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [117, 25, 4, 94, 17], ⟨areaIndex (0,4,7), true, (82579/500000)⟩⟩, ⟨.polynomial 50, [96, 26, 95, 1, 18], ⟨areaIndex (4,1,7), true, (6059/50000)⟩⟩, ⟨.polynomial 14, [15, 96, 13, 101, 22], ⟨areaIndex (2,3,7), true, (139009/1000000)⟩⟩, ⟨.polynomial 51, [104, 14, 91, 125, 102, 15, 81], ⟨areaIndex (2,5,7), true, (125961/1000000)⟩⟩, ⟨.polynomial 52, [104, 15, 2, 126, 103, 46, 82], ⟨areaIndex (2,1,7), true, (54783/250000)⟩⟩, ⟨.polynomial 53, [42, 9, 102, 122, 107, 11, 87], ⟨areaIndex (3,1,6), true, (102137/500000)⟩⟩, ⟨.polynomial 54, [99, 127, 15, 43, 16, 106, 84], ⟨areaIndex (2,1,8), true, (169477/500000)⟩⟩, ⟨.polynomial 17, [122, 2, 113, 44, 18, 104, 87], ⟨areaIndex (3,6,7), true, (45561/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,6,7), true, (45561/250000)⟩, ⟨areaIndex (2,1,8), true, (169477/500000)⟩, ⟨areaIndex (3,1,6), true, (102137/500000)⟩, ⟨areaIndex (2,1,7), true, (54783/250000)⟩, ⟨areaIndex (2,5,7), true, (125961/1000000)⟩, ⟨areaIndex (2,3,7), true, (139009/1000000)⟩, ⟨areaIndex (4,1,7), true, (6059/50000)⟩, ⟨areaIndex (0,4,7), true, (82579/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 18, [123, 1, 113, 45, 18, 105, 88], ⟨areaIndex (3,6,8), true, (53637/250000)⟩⟩, ⟨.polynomial 19, [126, 106, 104, 129, 15, 111, 27], ⟨areaIndex (0,3,1), true, (34841/100000)⟩⟩, ⟨.polynomial 19, [127, 107, 105, 130, 16, 112, 86], ⟨areaIndex (2,4,6), true, (19741/100000)⟩⟩, ⟨.polynomial 20, [23, 108, 103, 131, 47, 113, 87], ⟨areaIndex (2,5,6), true, (10319/62500)⟩⟩, ⟨.polynomial 55, [104, 25, 48, 9, 2, 8, 89], ⟨areaIndex (2,1,7), true, (236333/1000000)⟩⟩, ⟨.polynomial 56, [135, 101, 25, 112, 58, 107, 33], ⟨areaIndex (2,3,5), true, (98733/500000)⟩⟩, ⟨.polynomial 57, [106, 39, 35, 108, 8, 102, 30], ⟨areaIndex (4,1,7), true, (38499/250000)⟩⟩, ⟨.polynomial 24, [135, 19, 4], ⟨areaIndex (0,2,4), true, (229589/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,2,4), true, (229589/500000)⟩, ⟨areaIndex (4,1,7), true, (38499/250000)⟩, ⟨areaIndex (2,3,5), true, (98733/500000)⟩, ⟨areaIndex (2,1,7), true, (236333/1000000)⟩, ⟨areaIndex (2,5,6), true, (10319/62500)⟩, ⟨areaIndex (2,4,6), true, (19741/100000)⟩, ⟨areaIndex (0,3,1), true, (34841/100000)⟩, ⟨areaIndex (3,6,8), true, (53637/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 25, [136, 19, 4], ⟨areaIndex (0,2,5), true, (47077/125000)⟩⟩, ⟨.polynomial 58, [137, 24, 114], ⟨areaIndex (0,2,1), true, (14273/50000)⟩⟩, ⟨.polynomial 26, [138, 124, 19], ⟨areaIndex (0,2,7), true, (295711/1000000)⟩⟩, ⟨.polynomial 59, [134, 22, 46], ⟨areaIndex (0,3,5), true, (484449/1000000)⟩⟩, ⟨.polynomial 28, [135, 27, 14], ⟨areaIndex (0,3,1), true, (198367/500000)⟩⟩, ⟨.polynomial 29, [136, 127, 13], ⟨areaIndex (0,3,7), true, (92061/250000)⟩⟩, ⟨.polynomial 30, [137, 127, 13], ⟨areaIndex (0,3,8), true, (100137/250000)⟩⟩, ⟨.polynomial 31, [22, 127, 108], ⟨areaIndex (0,4,8), true, (175579/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,8), true, (175579/500000)⟩, ⟨areaIndex (0,3,8), true, (100137/250000)⟩, ⟨areaIndex (0,3,7), true, (92061/250000)⟩, ⟨areaIndex (0,3,1), true, (198367/500000)⟩, ⟨areaIndex (0,3,5), true, (484449/1000000)⟩, ⟨areaIndex (0,2,7), true, (295711/1000000)⟩, ⟨areaIndex (0,2,1), true, (14273/50000)⟩, ⟨areaIndex (0,2,5), true, (47077/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 32, [21, 123, 118], ⟨areaIndex (2,3,4), true, (325009/1000000)⟩⟩, ⟨.polynomial 60, [49, 122, 48], ⟨areaIndex (2,3,1), false, (531981/1000000)⟩⟩, ⟨.polynomial 61, [2, 58], ⟨areaIndex (0,5,8), true, (53137/200000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (2,3,1), true, (325009/1000000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (2,3,4), false, (531981/1000000)⟩⟩, ⟨.polynomial 34, [11], ⟨areaIndex (0,5,1), true, (14273/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [112, 19, 34, 150, 12, 36], ⟨areaIndex (0,1,6), true, (53951/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [111, 128, 0, 151, 12, 18], ⟨areaIndex (2,6,7), true, (22833/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,6,7), true, (22833/200000)⟩, ⟨areaIndex (0,1,6), true, (53951/500000)⟩, ⟨areaIndex (0,5,1), true, (14273/50000)⟩, ⟨areaIndex (2,3,4), false, (531981/1000000)⟩, ⟨areaIndex (2,3,1), true, (325009/1000000)⟩, ⟨areaIndex (0,5,8), true, (53137/200000)⟩, ⟨areaIndex (2,3,1), false, (531981/1000000)⟩, ⟨areaIndex (2,3,4), true, (325009/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [112, 129, 1, 152, 149, 7, 127], ⟨areaIndex (3,4,6), true, (425517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [113, 130, 2, 153, 13, 19, 125], ⟨areaIndex (3,5,6), true, (61549/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [114, 131, 3, 154, 33, 133, 19], ⟨areaIndex (4,6,7), true, (30393/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [113, 2, 39, 150, 14, 41], ⟨areaIndex (0,1,6), true, (111079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, true⟩, [114, 3, 40, 151, 112, 131], ⟨areaIndex (3,1,6), false, (407127/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,4, false⟩, [115, 131, 36, 15, 115], ⟨areaIndex (0,4,7), false, (189043/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, false⟩, [116, 132, 37, 16, 160, 13], ⟨areaIndex (2,3,7), true, (152897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [114, 30, 144, 154, 156, 15], ⟨areaIndex (0,4,6), true, (21109/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,6), true, (21109/125000)⟩, ⟨areaIndex (2,3,7), true, (152897/1000000)⟩, ⟨areaIndex (0,4,7), false, (189043/500000)⟩, ⟨areaIndex (3,1,6), false, (407127/1000000)⟩, ⟨areaIndex (0,1,6), true, (111079/1000000)⟩, ⟨areaIndex (4,6,7), true, (30393/250000)⟩, ⟨areaIndex (3,5,6), true, (61549/200000)⟩, ⟨areaIndex (3,4,6), true, (425517/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [115, 31, 145, 155, 20, 13], ⟨areaIndex (0,5,6), true, (121203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,3, true⟩, [12, 135, 140, 2, 163, 119], ⟨areaIndex (0,3,7), false, (132403/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,4, true⟩, [13, 136, 141, 3, 26, 159], ⟨areaIndex (0,4,7), true, (50399/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [14, 137, 142, 4, 26, 23, 155], ⟨areaIndex (0,5,7), true, (15939/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,1, true⟩, [15, 138, 143, 5, 26, 23, 50], ⟨areaIndex (0,1,7), true, (303011/1000000)⟩⟩, ⟨.polynomial 39, [165, 5, 34], ⟨areaIndex (0,2,4), true, (229641/500000)⟩⟩, ⟨.polynomial 62, [166, 5, 34], ⟨areaIndex (0,2,5), true, (379307/1000000)⟩⟩, ⟨.polynomial 63, [167, 11, 144], ⟨areaIndex (0,2,1), true, (297079/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,1), true, (297079/1000000)⟩, ⟨areaIndex (0,2,5), true, (379307/1000000)⟩, ⟨areaIndex (0,2,4), true, (229641/500000)⟩, ⟨areaIndex (0,1,7), true, (303011/1000000)⟩, ⟨areaIndex (0,5,7), true, (15939/62500)⟩, ⟨areaIndex (0,4,7), true, (50399/250000)⟩, ⟨areaIndex (0,3,7), false, (132403/250000)⟩, ⟨areaIndex (0,5,6), true, (121203/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [168, 154, 16], ⟨areaIndex (0,2,7), true, (60033/200000)⟩⟩, ⟨.polynomial 41, [164, 8, 15], ⟨areaIndex (0,3,5), true, (130487/250000)⟩⟩, ⟨.polynomial 64, [165, 14, 44], ⟨areaIndex (0,3,1), true, (408353/1000000)⟩⟩, ⟨.polynomial 43, [8, 155, 136], ⟨areaIndex (0,4,8), true, (96899/250000)⟩⟩, ⟨.polynomial 65, [17, 137, 135], ⟨areaIndex (4,6,8), true, (76893/250000)⟩⟩, ⟨.polynomial 3, [170, 23, 2, 165, 130], ⟨areaIndex (0,4,1), true, (300879/1000000)⟩⟩, ⟨.polynomial 66, [4, 160, 169, 10, 12], ⟨areaIndex (0,5,6), true, (34109/250000)⟩⟩, ⟨.polynomial 67, [4, 161, 170, 10, 13], ⟨areaIndex (0,1,6), true, (24983/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,1,6), true, (24983/200000)⟩, ⟨areaIndex (0,5,6), true, (34109/250000)⟩, ⟨areaIndex (0,4,1), true, (300879/1000000)⟩, ⟨areaIndex (4,6,8), true, (76893/250000)⟩, ⟨areaIndex (0,4,8), true, (96899/250000)⟩, ⟨areaIndex (0,3,1), true, (408353/1000000)⟩, ⟨areaIndex (0,3,5), true, (130487/250000)⟩, ⟨areaIndex (0,2,7), true, (60033/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 8, [176, 43, 7, 153, 136], ⟨areaIndex (2,6,7), true, (115121/1000000)⟩⟩, ⟨.polynomial 68, [7, 150, 34, 153, 135], ⟨areaIndex (3,5,8), true, (116773/1000000)⟩⟩, ⟨.polynomial 11, [12, 152, 175, 157, 29], ⟨areaIndex (0,4,7), true, (100807/500000)⟩⟩, ⟨.polynomial 69, [174, 6, 164, 26, 129], ⟨areaIndex (0,4,6), true, (175001/1000000)⟩⟩, ⟨.polynomial 14, [11, 154, 38, 159, 22], ⟨areaIndex (2,3,7), true, (41103/250000)⟩⟩, ⟨.polynomial 51, [162, 39, 149, 183, 160, 11, 139], ⟨areaIndex (2,5,7), true, (138629/1000000)⟩⟩, ⟨.polynomial 52, [162, 40, 47, 184, 161, 11, 140], ⟨areaIndex (2,1,7), true, (248517/1000000)⟩⟩, ⟨.polynomial 53, [35, 3, 160, 180, 165, 9, 145], ⟨areaIndex (3,1,6), true, (108261/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,1,6), true, (108261/500000)⟩, ⟨areaIndex (2,1,7), true, (248517/1000000)⟩, ⟨areaIndex (2,5,7), true, (138629/1000000)⟩, ⟨areaIndex (2,3,7), true, (41103/250000)⟩, ⟨areaIndex (0,4,6), true, (175001/1000000)⟩, ⟨areaIndex (0,4,7), true, (100807/500000)⟩, ⟨areaIndex (3,5,8), true, (116773/1000000)⟩, ⟨areaIndex (2,6,7), true, (115121/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [157, 16, 12, 36, 41, 164, 142], ⟨areaIndex (2,1,8), true, (192773/500000)⟩⟩, ⟨.polynomial 17, [180, 2, 171, 37, 43, 162, 145], ⟨areaIndex (3,6,7), true, (50521/250000)⟩⟩, ⟨.polynomial 18, [181, 1, 171, 38, 43, 163, 146], ⟨areaIndex (3,6,8), true, (238419/1000000)⟩⟩, ⟨.polynomial 19, [184, 164, 162, 187, 13, 169, 143], ⟨areaIndex (2,4,6), true, (39999/200000)⟩⟩, ⟨.polynomial 20, [18, 165, 160, 188, 38, 170, 144], ⟨areaIndex (2,5,6), true, (86789/500000)⟩⟩, ⟨.polynomial 55, [161, 20, 39, 8, 18, 7, 146], ⟨areaIndex (2,1,7), true, (263479/1000000)⟩⟩, ⟨.polynomial 56, [192, 158, 20, 169, 23, 164, 32], ⟨areaIndex (2,3,5), true, (122281/500000)⟩⟩, ⟨.polynomial 70, [163, 12, 41, 165, 20, 159, 148], ⟨areaIndex (4,1,7), true, (85621/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,1,7), true, (85621/500000)⟩, ⟨areaIndex (2,3,5), true, (122281/500000)⟩, ⟨areaIndex (2,1,7), true, (263479/1000000)⟩, ⟨areaIndex (2,5,6), true, (86789/500000)⟩, ⟨areaIndex (2,4,6), true, (39999/200000)⟩, ⟨areaIndex (3,6,8), true, (238419/1000000)⟩, ⟨areaIndex (3,6,7), true, (50521/250000)⟩, ⟨areaIndex (2,1,8), true, (192773/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [192, 12, 4], ⟨areaIndex (0,2,4), true, (116999/250000)⟩⟩, ⟨.polynomial 25, [193, 18, 4], ⟨areaIndex (0,2,5), true, (201507/500000)⟩⟩, ⟨.polynomial 58, [194, 18, 171], ⟨areaIndex (0,2,1), true, (62183/200000)⟩⟩, ⟨.polynomial 26, [195, 181, 18], ⟨areaIndex (0,2,7), true, (301121/1000000)⟩⟩, ⟨.polynomial 59, [191, 21, 42], ⟨areaIndex (0,3,5), true, (537181/1000000)⟩⟩, ⟨.polynomial 28, [192, 21, 13], ⟨areaIndex (0,3,1), true, (434437/1000000)⟩⟩, ⟨.polynomial 29, [193, 184, 12], ⟨areaIndex (0,3,7), true, (97021/250000)⟩⟩, ⟨.polynomial 30, [194, 184, 12], ⟨areaIndex (0,3,8), true, (424419/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,3,8), true, (424419/1000000)⟩, ⟨areaIndex (0,3,7), true, (97021/250000)⟩, ⟨areaIndex (0,3,1), true, (434437/1000000)⟩, ⟨areaIndex (0,3,5), true, (537181/1000000)⟩, ⟨areaIndex (0,2,7), true, (301121/1000000)⟩, ⟨areaIndex (0,2,1), true, (62183/200000)⟩, ⟨areaIndex (0,2,5), true, (201507/500000)⟩, ⟨areaIndex (0,2,4), true, (116999/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 32, [19, 179, 174], ⟨areaIndex (2,3,4), true, (87603/250000)⟩⟩, ⟨.polynomial 60, [105, 178, 44], ⟨areaIndex (2,3,1), false, (104579/200000)⟩⟩, ⟨.polynomial 33, [1], ⟨areaIndex (2,3,1), true, (87603/250000)⟩⟩, ⟨.polynomial 33, [1], ⟨areaIndex (2,3,4), false, (104579/200000)⟩⟩, ⟨.polynomial 34, [9], ⟨areaIndex (0,5,1), true, (62183/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,3, false⟩, [165, 182, 29, 205, 207, 2], ⟨areaIndex (2,3,6), true, (95147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [166, 183, 30, 206, 10, 16], ⟨areaIndex (2,6,7), true, (121151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [167, 184, 31, 207, 204, 6, 182], ⟨areaIndex (3,4,6), true, (440019/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,6), true, (440019/1000000)⟩, ⟨areaIndex (2,6,7), true, (121151/1000000)⟩, ⟨areaIndex (2,3,6), true, (95147/1000000)⟩, ⟨areaIndex (0,5,1), true, (62183/200000)⟩, ⟨areaIndex (2,3,4), false, (104579/200000)⟩, ⟨areaIndex (2,3,1), true, (87603/250000)⟩, ⟨areaIndex (2,3,1), false, (104579/200000)⟩, ⟨areaIndex (2,3,4), true, (87603/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [168, 185, 32, 208, 11, 17, 180], ⟨areaIndex (3,5,6), true, (69189/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [169, 186, 33, 209, 201, 190, 178], ⟨areaIndex (4,5,6), true, (8887/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [170, 187, 34, 210, 31, 189, 18], ⟨areaIndex (4,6,7), true, (26619/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, true⟩, [169, 3, 31, 206, 167, 186], ⟨areaIndex (3,1,6), false, (201113/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,4, false⟩, [170, 186, 33, 13, 170], ⟨areaIndex (0,4,7), false, (179123/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, false⟩, [171, 187, 34, 14, 215, 12], ⟨areaIndex (2,3,7), true, (6893/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [172, 188, 35, 15, 9, 186, 183], ⟨areaIndex (5,1,7), true, (216553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, true⟩, [53, 29, 201, 210, 18, 51], ⟨areaIndex (0,5,6), true, (139111/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,5,6), true, (139111/1000000)⟩, ⟨areaIndex (5,1,7), true, (216553/1000000)⟩, ⟨areaIndex (2,3,7), true, (6893/40000)⟩, ⟨areaIndex (0,4,7), false, (179123/500000)⟩, ⟨areaIndex (3,1,6), false, (201113/500000)⟩, ⟨areaIndex (4,6,7), true, (26619/200000)⟩, ⟨areaIndex (4,5,6), true, (8887/62500)⟩, ⟨areaIndex (3,5,6), true, (69189/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,1, true⟩, [54, 30, 202, 211, 18, 51], ⟨areaIndex (0,1,6), true, (16187/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [55, 31, 203, 212, 12, 189, 2], ⟨areaIndex (5,1,6), true, (289059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [173, 31, 203, 213, 175, 40], ⟨areaIndex (3,5,6), false, (574387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,3, true⟩, [15, 193, 198, 5, 221, 177], ⟨areaIndex (0,3,7), false, (52423/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,4, true⟩, [16, 194, 199, 6, 27, 217], ⟨areaIndex (0,4,7), true, (206667/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [17, 195, 200, 7, 27, 24, 213], ⟨areaIndex (0,5,7), true, (270737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,1, true⟩, [18, 196, 201, 8, 27, 24, 48], ⟨areaIndex (0,1,7), true, (163209/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [19, 197, 202, 9, 34, 14, 13], ⟨areaIndex (5,6,7), true, (46003/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (5,6,7), true, (46003/250000)⟩, ⟨areaIndex (0,1,7), true, (163209/500000)⟩, ⟨areaIndex (0,5,7), true, (270737/1000000)⟩, ⟨areaIndex (0,4,7), true, (206667/1000000)⟩, ⟨areaIndex (0,3,7), false, (52423/100000)⟩, ⟨areaIndex (3,5,6), false, (574387/1000000)⟩, ⟨areaIndex (5,1,6), true, (289059/1000000)⟩, ⟨areaIndex (0,1,6), true, (16187/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 3,6, false⟩, [121, 13, 38, 198, 121], ⟨areaIndex (3,6,7), false, (163489/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [122, 14, 39, 199, 197, 194, 7], ⟨areaIndex (5,1,7), true, (223757/1000000)⟩⟩, ⟨.polynomial 62, [226, 10, 37], ⟨areaIndex (0,2,5), true, (405689/1000000)⟩⟩, ⟨.polynomial 63, [227, 10, 204], ⟨areaIndex (0,2,1), true, (39437/125000)⟩⟩, ⟨.polynomial 40, [228, 214, 21], ⟨areaIndex (0,2,7), true, (307151/1000000)⟩⟩, ⟨.polynomial 71, [224, 49, 21], ⟨areaIndex (0,3,4), true, (35401/50000)⟩⟩, ⟨.polynomial 41, [225, 14, 21], ⟨areaIndex (0,3,5), true, (72257/125000)⟩⟩, ⟨.polynomial 64, [226, 14, 47], ⟨areaIndex (0,3,1), true, (219509/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,3,1), true, (219509/500000)⟩, ⟨areaIndex (0,3,5), true, (72257/125000)⟩, ⟨areaIndex (0,3,4), true, (35401/50000)⟩, ⟨areaIndex (0,2,7), true, (307151/1000000)⟩, ⟨areaIndex (0,2,1), true, (39437/125000)⟩, ⟨areaIndex (0,2,5), true, (405689/1000000)⟩, ⟨areaIndex (5,1,7), true, (223757/1000000)⟩, ⟨areaIndex (3,6,7), false, (163489/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [11, 216, 197], ⟨areaIndex (0,4,8), true, (392667/1000000)⟩⟩, ⟨.polynomial 72, [19, 212, 207], ⟨areaIndex (2,3,4), true, (14333/40000)⟩⟩, ⟨.polynomial 65, [23, 199, 197], ⟨areaIndex (4,6,8), true, (63819/200000)⟩⟩, ⟨.polynomial 3, [5, 30, 3, 227, 192], ⟨areaIndex (0,4,1), true, (331629/1000000)⟩⟩, ⟨.polynomial 67, [4, 222, 231, 13, 16], ⟨areaIndex (0,1,6), true, (13579/100000)⟩⟩, ⟨.polynomial 8, [237, 47, 8, 214, 197], ⟨areaIndex (2,6,7), true, (24489/200000)⟩⟩, ⟨.polynomial 68, [7, 211, 38, 214, 196], ⟨areaIndex (3,5,8), true, (63251/500000)⟩⟩, ⟨.polynomial 11, [46, 213, 9, 218, 35], ⟨areaIndex (0,4,7), true, (209161/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,4,7), true, (209161/1000000)⟩, ⟨areaIndex (3,5,8), true, (63251/500000)⟩, ⟨areaIndex (2,6,7), true, (24489/200000)⟩, ⟨areaIndex (0,1,6), true, (13579/100000)⟩, ⟨areaIndex (0,4,1), true, (331629/1000000)⟩, ⟨areaIndex (4,6,8), true, (63819/200000)⟩, ⟨areaIndex (2,3,4), true, (14333/40000)⟩, ⟨areaIndex (0,4,8), true, (392667/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 73, [47, 208, 232, 219, 27], ⟨areaIndex (2,4,5), true, (102/625)⟩⟩, ⟨.polynomial 69, [236, 6, 226, 33, 191], ⟨areaIndex (0,4,6), true, (181213/1000000)⟩⟩, ⟨.polynomial 74, [237, 18, 228, 33, 17], ⟨areaIndex (0,5,6), true, (150731/1000000)⟩⟩, ⟨.polynomial 14, [14, 217, 44, 222, 30], ⟨areaIndex (2,3,7), true, (180481/1000000)⟩⟩, ⟨.polynomial 75, [15, 212, 22, 223, 31], ⟨areaIndex (2,5,7), true, (75009/500000)⟩⟩, ⟨.polynomial 52, [225, 46, 53, 247, 224, 13, 203], ⟨areaIndex (2,1,7), true, (131929/500000)⟩⟩, ⟨.polynomial 53, [43, 4, 223, 16, 40, 10, 208], ⟨areaIndex (3,1,6), true, (116593/500000)⟩⟩, ⟨.polynomial 76, [219, 54, 42, 13, 15, 6, 204], ⟨areaIndex (2,4,1), true, (54433/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,4,1), true, (54433/125000)⟩, ⟨areaIndex (3,1,6), true, (116593/500000)⟩, ⟨areaIndex (2,1,7), true, (131929/500000)⟩, ⟨areaIndex (2,5,7), true, (75009/500000)⟩, ⟨areaIndex (2,3,7), true, (180481/1000000)⟩, ⟨areaIndex (0,5,6), true, (150731/1000000)⟩, ⟨areaIndex (0,4,6), true, (181213/1000000)⟩, ⟨areaIndex (2,4,5), true, (102/625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 54, [221, 20, 15, 45, 48, 0, 206], ⟨areaIndex (2,1,8), true, (419091/1000000)⟩⟩, ⟨.polynomial 17, [244, 3, 235, 46, 50, 226, 209], ⟨areaIndex (3,6,7), true, (53771/250000)⟩⟩, ⟨.polynomial 18, [245, 1, 235, 47, 50, 227, 210], ⟨areaIndex (3,6,8), true, (25619/100000)⟩⟩, ⟨.polynomial 19, [21, 228, 226, 251, 15, 45, 207], ⟨areaIndex (2,4,6), true, (103691/500000)⟩⟩, ⟨.polynomial 20, [21, 229, 224, 252, 47, 46, 208], ⟨areaIndex (2,5,6), true, (93041/500000)⟩⟩, ⟨.polynomial 55, [225, 24, 48, 9, 21, 8, 210], ⟨areaIndex (2,1,7), true, (287891/1000000)⟩⟩, ⟨.polynomial 56, [256, 222, 23, 233, 27, 228, 41], ⟨areaIndex (2,3,5), true, (279521/1000000)⟩⟩, ⟨.polynomial 57, [227, 44, 37, 229, 8, 223, 36], ⟨areaIndex (4,1,7), true, (91451/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,1,7), true, (91451/500000)⟩, ⟨areaIndex (2,3,5), true, (279521/1000000)⟩, ⟨areaIndex (2,1,7), true, (287891/1000000)⟩, ⟨areaIndex (2,5,6), true, (93041/500000)⟩, ⟨areaIndex (2,4,6), true, (103691/500000)⟩, ⟨areaIndex (3,6,8), true, (25619/100000)⟩, ⟨areaIndex (3,6,7), true, (53771/250000)⟩, ⟨areaIndex (2,1,8), true, (419091/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 24, [256, 14, 4], ⟨areaIndex (0,2,4), true, (96319/200000)⟩⟩, ⟨.polynomial 58, [257, 20, 234], ⟨areaIndex (0,2,1), true, (32179/100000)⟩⟩, ⟨.polynomial 26, [258, 244, 20], ⟨areaIndex (0,2,7), true, (61689/200000)⟩⟩, ⟨.polynomial 77, [254, 17, 51], ⟨areaIndex (0,3,4), true, (89279/125000)⟩⟩, ⟨.polynomial 78, [218, 60, 173], ⟨areaIndex (0,4,8), false, (663911/1000000)⟩⟩, ⟨.polynomial 59, [256, 18, 52], ⟨areaIndex (0,3,5), true, (147419/250000)⟩⟩, ⟨.polynomial 28, [257, 25, 15], ⟨areaIndex (0,3,1), true, (57747/125000)⟩⟩, ⟨.polynomial 29, [258, 249, 13], ⟨areaIndex (0,3,7), true, (100271/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,3,7), true, (100271/250000)⟩, ⟨areaIndex (0,3,1), true, (57747/125000)⟩, ⟨areaIndex (0,3,5), true, (147419/250000)⟩, ⟨areaIndex (0,4,8), false, (663911/1000000)⟩, ⟨areaIndex (0,3,4), true, (89279/125000)⟩, ⟨areaIndex (0,2,7), true, (61689/200000)⟩, ⟨areaIndex (0,2,1), true, (32179/100000)⟩, ⟨areaIndex (0,2,4), true, (96319/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 30, [259, 249, 13], ⟨areaIndex (0,3,8), true, (44219/100000)⟩⟩, ⟨.polynomial 32, [21, 244, 239], ⟨areaIndex (2,3,4), true, (366481/1000000)⟩⟩, ⟨.polynomial 60, [170, 243, 54], ⟨areaIndex (2,3,1), false, (258997/500000)⟩⟩, ⟨.polynomial 60, [64, 171, 244], ⟨areaIndex (3,1,6), true, (58661/250000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (2,3,1), true, (366481/1000000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (2,3,4), false, (258997/500000)⟩⟩, ⟨.polynomial 34, [12], ⟨areaIndex (0,5,1), true, (32179/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,3, false⟩, [231, 248, 34, 271, 273, 2], ⟨areaIndex (2,3,6), true, (19719/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,6), true, (19719/200000)⟩, ⟨areaIndex (0,5,1), true, (32179/100000)⟩, ⟨areaIndex (2,3,4), false, (258997/500000)⟩, ⟨areaIndex (2,3,1), true, (366481/1000000)⟩, ⟨areaIndex (3,1,6), true, (58661/250000)⟩, ⟨areaIndex (2,3,1), false, (258997/500000)⟩, ⟨areaIndex (2,3,4), true, (366481/1000000)⟩, ⟨areaIndex (0,3,8), true, (44219/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [232, 249, 35, 272, 13, 18], ⟨areaIndex (2,6,7), true, (127961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [233, 250, 36, 273, 13, 7, 248], ⟨areaIndex (3,4,6), true, (453533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [234, 251, 37, 274, 12, 19, 246], ⟨areaIndex (3,5,6), true, (75433/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [235, 252, 38, 275, 267, 34, 244], ⟨areaIndex (4,5,6), true, (143917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [236, 253, 39, 276, 36, 255, 20], ⟨areaIndex (4,6,7), true, (2144/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, true⟩, [235, 3, 35, 272, 233, 252], ⟨areaIndex (3,1,6), false, (198671/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,4, false⟩, [236, 252, 38, 14, 236], ⟨areaIndex (0,4,7), false, (172623/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, false⟩, [237, 253, 39, 15, 281, 13], ⟨areaIndex (2,3,7), true, (23179/125000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,3,7), true, (23179/125000)⟩, ⟨areaIndex (0,4,7), false, (172623/500000)⟩, ⟨areaIndex (3,1,6), false, (198671/500000)⟩, ⟨areaIndex (4,6,7), true, (2144/15625)⟩, ⟨areaIndex (4,5,6), true, (143917/1000000)⟩, ⟨areaIndex (3,5,6), true, (75433/200000)⟩, ⟨areaIndex (3,4,6), true, (453533/1000000)⟩, ⟨areaIndex (2,6,7), true, (127961/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,5, true⟩, [60, 30, 266, 275, 18, 58], ⟨areaIndex (0,5,6), true, (152639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,1, true⟩, [61, 31, 267, 276, 18, 58], ⟨areaIndex (0,1,6), true, (139863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [62, 32, 268, 277, 11, 254, 56], ⟨areaIndex (5,1,6), true, (37447/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [238, 32, 268, 278, 240, 44], ⟨areaIndex (3,5,6), false, (114563/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,3, true⟩, [14, 258, 263, 4, 286, 242], ⟨areaIndex (0,3,7), false, (521249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,4, true⟩, [15, 259, 264, 5, 28, 25], ⟨areaIndex (0,4,7), true, (214697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,1, true⟩, [16, 260, 265, 6, 28, 23, 50], ⟨areaIndex (0,1,7), true, (4381/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [17, 261, 266, 7, 34, 12, 11], ⟨areaIndex (5,6,7), true, (48341/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (5,6,7), true, (48341/250000)⟩, ⟨areaIndex (0,1,7), true, (4381/12500)⟩, ⟨areaIndex (0,4,7), true, (214697/1000000)⟩, ⟨areaIndex (0,3,7), false, (521249/1000000)⟩, ⟨areaIndex (3,5,6), false, (114563/200000)⟩, ⟨areaIndex (5,1,6), true, (37447/125000)⟩, ⟨areaIndex (0,1,6), true, (139863/1000000)⟩, ⟨areaIndex (0,5,6), true, (152639/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 3,6, false⟩, [185, 11, 38, 262, 185], ⟨areaIndex (3,6,7), false, (322857/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [186, 12, 39, 263, 261, 258, 6], ⟨areaIndex (5,1,7), true, (227767/1000000)⟩⟩, ⟨.polynomial 62, [290, 9, 37], ⟨areaIndex (0,2,5), true, (431721/1000000)⟩⟩, ⟨.polynomial 63, [291, 9, 268], ⟨areaIndex (0,2,1), true, (325863/1000000)⟩⟩, ⟨.polynomial 40, [292, 278, 19], ⟨areaIndex (0,2,7), true, (313961/1000000)⟩⟩, ⟨.polynomial 71, [288, 51, 19], ⟨areaIndex (0,3,4), true, (363873/500000)⟩⟩, ⟨.polynomial 41, [289, 13, 19], ⟨areaIndex (0,3,5), true, (155701/250000)⟩⟩, ⟨.polynomial 64, [290, 13, 27], ⟨areaIndex (0,3,1), true, (467507/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,1), true, (467507/1000000)⟩, ⟨areaIndex (0,3,5), true, (155701/250000)⟩, ⟨areaIndex (0,3,4), true, (363873/500000)⟩, ⟨areaIndex (0,2,7), true, (313961/1000000)⟩, ⟨areaIndex (0,2,1), true, (325863/1000000)⟩, ⟨areaIndex (0,2,5), true, (431721/1000000)⟩, ⟨areaIndex (5,1,7), true, (227767/1000000)⟩, ⟨areaIndex (3,6,7), false, (322857/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 43, [10, 280, 261], ⟨areaIndex (0,4,8), true, (400697/1000000)⟩⟩, ⟨.polynomial 72, [17, 276, 271], ⟨areaIndex (2,3,4), true, (46429/125000)⟩⟩, ⟨.polynomial 65, [21, 263, 261], ⟨areaIndex (4,6,8), true, (20201/62500)⟩⟩, ⟨.polynomial 3, [5, 28, 3, 291, 256], ⟨areaIndex (0,4,1), true, (176439/500000)⟩⟩, ⟨.polynomial 67, [4, 286, 295, 13, 15], ⟨areaIndex (0,1,6), true, (145943/1000000)⟩⟩, ⟨.polynomial 8, [301, 47, 8, 278, 261], ⟨areaIndex (2,6,7), true, (16143/125000)⟩⟩, ⟨.polynomial 68, [7, 275, 37, 278, 260], ⟨areaIndex (3,5,8), true, (5363/40000)⟩⟩, ⟨.polynomial 11, [46, 277, 9, 282, 33], ⟨areaIndex (0,4,7), true, (217123/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,4,7), true, (217123/1000000)⟩, ⟨areaIndex (3,5,8), true, (5363/40000)⟩, ⟨areaIndex (2,6,7), true, (16143/125000)⟩, ⟨areaIndex (0,1,6), true, (145943/1000000)⟩, ⟨areaIndex (0,4,1), true, (176439/500000)⟩, ⟨areaIndex (4,6,8), true, (20201/62500)⟩, ⟨areaIndex (2,3,4), true, (46429/125000)⟩, ⟨areaIndex (0,4,8), true, (400697/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 73, [47, 272, 296, 283, 25], ⟨areaIndex (2,4,5), true, (173009/1000000)⟩⟩, ⟨.polynomial 79, [11, 272, 297, 278, 44], ⟨areaIndex (3,4,5), true, (3889/31250)⟩⟩, ⟨.polynomial 80, [14, 278, 35, 37, 262], ⟨areaIndex (2,5,1), true, (97059/250000)⟩⟩, ⟨.polynomial 69, [302, 8, 292, 33, 257], ⟨areaIndex (0,4,6), true, (185423/1000000)⟩⟩, ⟨.polynomial 74, [303, 20, 294, 33, 19], ⟨areaIndex (0,5,6), true, (82171/500000)⟩⟩, ⟨.polynomial 14, [16, 283, 45, 288, 30], ⟨areaIndex (2,3,7), true, (192613/1000000)⟩⟩, ⟨.polynomial 51, [5, 46, 278, 312, 289, 15, 268], ⟨areaIndex (2,5,7), true, (161987/1000000)⟩⟩, ⟨.polynomial 81, [4, 47, 21, 313, 0, 15, 268], ⟨areaIndex (2,1,7), true, (11529/40000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,1,7), true, (11529/40000)⟩, ⟨areaIndex (2,5,7), true, (161987/1000000)⟩, ⟨areaIndex (2,3,7), true, (192613/1000000)⟩, ⟨areaIndex (0,5,6), true, (82171/500000)⟩, ⟨areaIndex (0,4,6), true, (185423/1000000)⟩, ⟨areaIndex (2,5,1), true, (97059/250000)⟩, ⟨areaIndex (3,4,5), true, (3889/31250)⟩, ⟨areaIndex (2,4,5), true, (173009/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 53, [43, 4, 289, 18, 40, 12, 274], ⟨areaIndex (3,1,6), true, (123497/500000)⟩⟩, ⟨.polynomial 76, [285, 56, 42, 15, 17, 8, 270], ⟨areaIndex (2,4,1), true, (115461/250000)⟩⟩, ⟨.polynomial 54, [287, 22, 17, 45, 49, 0, 272], ⟨areaIndex (2,1,8), true, (454381/1000000)⟩⟩, ⟨.polynomial 17, [310, 3, 301, 46, 51, 292, 275], ⟨areaIndex (3,6,7), true, (4531/20000)⟩⟩, ⟨.polynomial 18, [311, 1, 301, 47, 51, 293, 276], ⟨areaIndex (3,6,8), true, (16939/62500)⟩⟩, ⟨.polynomial 19, [23, 294, 292, 317, 17, 45, 273], ⟨areaIndex (2,4,6), true, (53767/250000)⟩⟩, ⟨.polynomial 20, [23, 295, 290, 318, 47, 46, 274], ⟨areaIndex (2,5,6), true, (195637/1000000)⟩⟩, ⟨.polynomial 55, [291, 26, 48, 9, 23, 8, 276], ⟨areaIndex (2,1,7), true, (154571/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,1,7), true, (154571/500000)⟩, ⟨areaIndex (2,5,6), true, (195637/1000000)⟩, ⟨areaIndex (2,4,6), true, (53767/250000)⟩, ⟨areaIndex (3,6,8), true, (16939/62500)⟩, ⟨areaIndex (3,6,7), true, (4531/20000)⟩, ⟨areaIndex (2,1,8), true, (454381/1000000)⟩, ⟨areaIndex (2,4,1), true, (115461/250000)⟩, ⟨areaIndex (3,1,6), true, (123497/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 56, [322, 288, 25, 299, 29, 294, 41], ⟨areaIndex (2,3,5), true, (38639/125000)⟩⟩, ⟨.polynomial 57, [293, 44, 38, 295, 8, 289, 37], ⟨areaIndex (4,1,7), true, (95203/500000)⟩⟩, ⟨.polynomial 24, [322, 14, 4], ⟨areaIndex (0,2,4), true, (493491/1000000)⟩⟩, ⟨.polynomial 25, [323, 14, 4], ⟨areaIndex (0,2,5), true, (452979/1000000)⟩⟩, ⟨.polynomial 58, [324, 23, 301], ⟨areaIndex (0,2,1), true, (331943/1000000)⟩⟩, ⟨.polynomial 26, [325, 311, 23], ⟨areaIndex (0,2,7), true, (39393/125000)⟩⟩, ⟨.polynomial 77, [321, 18, 52], ⟨areaIndex (0,3,4), true, (182989/250000)⟩⟩, ⟨.polynomial 78, [285, 62, 240], ⟨areaIndex (0,4,8), false, (32307/50000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,4,8), false, (32307/50000)⟩, ⟨areaIndex (0,3,4), true, (182989/250000)⟩, ⟨areaIndex (0,2,7), true, (39393/125000)⟩, ⟨areaIndex (0,2,1), true, (331943/1000000)⟩, ⟨areaIndex (0,2,5), true, (452979/1000000)⟩, ⟨areaIndex (0,2,4), true, (493491/1000000)⟩, ⟨areaIndex (4,1,7), true, (95203/500000)⟩, ⟨areaIndex (2,3,5), true, (38639/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 59, [323, 19, 53], ⟨areaIndex (0,3,5), true, (634507/1000000)⟩⟩, ⟨.polynomial 28, [324, 28, 16], ⟨areaIndex (0,3,1), true, (485937/1000000)⟩⟩, ⟨.polynomial 29, [325, 316, 14], ⟨areaIndex (0,3,7), true, (8251/20000)⟩⟩, ⟨.polynomial 30, [326, 316, 14], ⟨areaIndex (0,3,8), true, (7141/15625)⟩⟩, ⟨.polynomial 32, [22, 311, 306], ⟨areaIndex (2,3,4), true, (378613/1000000)⟩⟩, ⟨.polynomial 60, [237, 310, 55], ⟨areaIndex (2,3,1), false, (51311/100000)⟩⟩, ⟨.polynomial 60, [65, 238, 311], ⟨areaIndex (3,1,6), true, (250713/1000000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (2,3,1), true, (378613/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,3,1), true, (378613/1000000)⟩, ⟨areaIndex (3,1,6), true, (250713/1000000)⟩, ⟨areaIndex (2,3,1), false, (51311/100000)⟩, ⟨areaIndex (2,3,4), true, (378613/1000000)⟩, ⟨areaIndex (0,3,8), true, (7141/15625)⟩, ⟨areaIndex (0,3,7), true, (8251/20000)⟩, ⟨areaIndex (0,3,1), true, (485937/1000000)⟩, ⟨areaIndex (0,3,5), true, (634507/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 33, [2], ⟨areaIndex (2,3,4), false, (51311/100000)⟩⟩, ⟨.polynomial 34, [12], ⟨areaIndex (0,5,1), true, (331943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,3, false⟩, [298, 315, 37, 338, 340, 2], ⟨areaIndex (2,3,6), true, (50599/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [299, 316, 38, 339, 13, 19], ⟨areaIndex (2,6,7), true, (66979/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [300, 317, 39, 340, 13, 7, 315], ⟨areaIndex (3,4,6), true, (464261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [301, 318, 40, 341, 12, 20, 313], ⟨areaIndex (3,5,6), true, (403677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [302, 319, 41, 342, 334, 37, 311], ⟨areaIndex (4,5,6), true, (2963/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [303, 320, 42, 343, 39, 322, 21], ⟨areaIndex (4,6,7), true, (28107/200000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (4,6,7), true, (28107/200000)⟩, ⟨areaIndex (4,5,6), true, (2963/20000)⟩, ⟨areaIndex (3,5,6), true, (403677/1000000)⟩, ⟨areaIndex (3,4,6), true, (464261/1000000)⟩, ⟨areaIndex (2,6,7), true, (66979/500000)⟩, ⟨areaIndex (2,3,6), true, (50599/500000)⟩, ⟨areaIndex (0,5,1), true, (331943/1000000)⟩, ⟨areaIndex (2,3,4), false, (51311/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [302, 3, 36, 339, 302], ⟨areaIndex (0,3,6), false, (94823/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, true⟩, [303, 4, 37, 340, 301, 320], ⟨areaIndex (3,1,6), false, (394031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,4, false⟩, [304, 320, 42, 15, 304], ⟨areaIndex (0,4,7), false, (16689/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, false⟩, [305, 321, 43, 16, 349, 14], ⟨areaIndex (2,3,7), true, (196401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,1, true⟩, [63, 32, 334, 343, 18, 61], ⟨areaIndex (0,1,6), true, (149231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [64, 33, 335, 344, 11, 321, 59], ⟨areaIndex (5,1,6), true, (30813/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [305, 33, 335, 345, 307, 47], ⟨areaIndex (3,5,6), false, (571591/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [306, 34, 336, 346, 4, 325, 316], ⟨areaIndex (4,6,7), false, (97933/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (4,6,7), false, (97933/500000)⟩, ⟨areaIndex (3,5,6), false, (571591/1000000)⟩, ⟨areaIndex (5,1,6), true, (30813/100000)⟩, ⟨areaIndex (0,1,6), true, (149231/1000000)⟩, ⟨areaIndex (2,3,7), true, (196401/1000000)⟩, ⟨areaIndex (0,4,7), false, (16689/50000)⟩, ⟨areaIndex (3,1,6), false, (394031/1000000)⟩, ⟨areaIndex (0,3,6), false, (94823/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,4, true⟩, [15, 326, 331, 4, 29, 25], ⟨areaIndex (0,4,7), true, (222109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [16, 327, 332, 5, 29, 24, 345], ⟨areaIndex (0,5,7), true, (74883/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,1, true⟩, [17, 328, 333, 6, 29, 24, 54], ⟨areaIndex (0,1,7), true, (367867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [18, 329, 334, 7, 36, 13, 12], ⟨areaIndex (5,6,7), true, (20307/100000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,3, true⟩, [253, 12, 40, 330, 314, 11], ⟨areaIndex (0,3,7), false, (516813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 3,6, false⟩, [254, 13, 41, 331, 254], ⟨areaIndex (3,6,7), false, (159769/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [255, 14, 42, 332, 330, 327, 8], ⟨areaIndex (5,1,7), true, (57753/250000)⟩⟩, ⟨.polynomial 63, [359, 10, 336], ⟨areaIndex (0,2,1), true, (335231/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,2,1), true, (335231/1000000)⟩, ⟨areaIndex (5,1,7), true, (57753/250000)⟩, ⟨areaIndex (3,6,7), false, (159769/500000)⟩, ⟨areaIndex (0,3,7), false, (516813/1000000)⟩, ⟨areaIndex (5,6,7), true, (20307/100000)⟩, ⟨areaIndex (0,1,7), true, (367867/1000000)⟩, ⟨areaIndex (0,5,7), true, (74883/250000)⟩, ⟨areaIndex (0,4,7), true, (222109/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 40, [360, 346, 20], ⟨areaIndex (0,2,7), true, (159979/500000)⟩⟩, ⟨.polynomial 71, [356, 53, 20], ⟨areaIndex (0,3,4), true, (185671/250000)⟩⟩, ⟨.polynomial 41, [357, 53, 20], ⟨areaIndex (0,3,5), true, (661019/1000000)⟩⟩, ⟨.polynomial 64, [358, 14, 28], ⟨areaIndex (0,3,1), true, (30809/62500)⟩⟩, ⟨.polynomial 43, [11, 348, 329], ⟨areaIndex (0,4,8), true, (408109/1000000)⟩⟩, ⟨.polynomial 72, [17, 344, 339], ⟨areaIndex (2,3,4), true, (382401/1000000)⟩⟩, ⟨.polynomial 65, [22, 331, 329], ⟨areaIndex (4,6,8), true, (65307/200000)⟩⟩, ⟨.polynomial 3, [5, 29, 3, 359, 324], ⟨areaIndex (0,4,1), true, (92907/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,4,1), true, (92907/250000)⟩, ⟨areaIndex (4,6,8), true, (65307/200000)⟩, ⟨areaIndex (2,3,4), true, (382401/1000000)⟩, ⟨areaIndex (0,4,8), true, (408109/1000000)⟩, ⟨areaIndex (0,3,1), true, (30809/62500)⟩, ⟨areaIndex (0,3,5), true, (661019/1000000)⟩, ⟨areaIndex (0,3,4), true, (185671/250000)⟩, ⟨areaIndex (0,2,7), true, (159979/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 67, [4, 354, 363, 13, 11], ⟨areaIndex (0,1,6), true, (77451/500000)⟩⟩, ⟨.polynomial 8, [369, 49, 8, 346, 329], ⟨areaIndex (2,6,7), true, (134991/1000000)⟩⟩, ⟨.polynomial 82, [8, 342, 6, 64, 327], ⟨areaIndex (3,4,1), true, (214807/500000)⟩⟩, ⟨.polynomial 11, [48, 345, 9, 350, 34], ⟨areaIndex (0,4,7), true, (224053/1000000)⟩⟩, ⟨.polynomial 73, [49, 340, 364, 351, 25], ⟨areaIndex (2,4,5), true, (91133/500000)⟩⟩, ⟨.polynomial 79, [11, 340, 365, 346, 45], ⟨areaIndex (3,4,5), true, (130021/1000000)⟩⟩, ⟨.polynomial 80, [14, 346, 36, 38, 330], ⟨areaIndex (2,5,1), true, (203/500)⟩⟩, ⟨.polynomial 69, [370, 8, 360, 34, 325], ⟨areaIndex (0,4,6), true, (23597/125000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,4,6), true, (23597/125000)⟩, ⟨areaIndex (2,5,1), true, (203/500)⟩, ⟨areaIndex (3,4,5), true, (130021/1000000)⟩, ⟨areaIndex (2,4,5), true, (91133/500000)⟩, ⟨areaIndex (0,4,7), true, (224053/1000000)⟩, ⟨areaIndex (3,4,1), true, (214807/500000)⟩, ⟨areaIndex (2,6,7), true, (134991/1000000)⟩, ⟨areaIndex (0,1,6), true, (77451/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 74, [371, 20, 362, 34, 18], ⟨areaIndex (0,5,6), true, (17659/100000)⟩⟩, ⟨.polynomial 14, [16, 351, 46, 356, 30], ⟨areaIndex (2,3,7), true, (3189/15625)⟩⟩, ⟨.polynomial 51, [5, 47, 346, 380, 357, 15, 336], ⟨areaIndex (2,5,7), true, (34627/200000)⟩⟩, ⟨.polynomial 81, [4, 48, 20, 381, 0, 15, 336], ⟨areaIndex (2,1,7), true, (15649/50000)⟩⟩, ⟨.polynomial 53, [44, 4, 357, 18, 41, 12, 342], ⟨areaIndex (3,1,6), true, (258189/1000000)⟩⟩, ⟨.polynomial 76, [353, 58, 43, 15, 17, 8, 338], ⟨areaIndex (2,4,1), true, (30393/62500)⟩⟩, ⟨.polynomial 16, [20, 359, 6, 46, 377, 0, 279], ⟨areaIndex (0,2,1), true, (167941/500000)⟩⟩, ⟨.polynomial 54, [356, 0, 18, 47, 51, 1, 341], ⟨areaIndex (2,1,8), true, (486099/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,1,8), true, (486099/1000000)⟩, ⟨areaIndex (0,2,1), true, (167941/500000)⟩, ⟨areaIndex (2,4,1), true, (30393/62500)⟩, ⟨areaIndex (3,1,6), true, (258189/1000000)⟩, ⟨areaIndex (2,1,7), true, (15649/50000)⟩, ⟨areaIndex (2,5,7), true, (34627/200000)⟩, ⟨areaIndex (2,3,7), true, (3189/15625)⟩, ⟨areaIndex (0,5,6), true, (17659/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 17, [379, 4, 370, 48, 53, 361, 344], ⟨areaIndex (3,6,7), true, (118463/500000)⟩⟩, ⟨.polynomial 18, [380, 1, 370, 49, 53, 362, 345], ⟨areaIndex (3,6,8), true, (283617/1000000)⟩⟩, ⟨.polynomial 19, [24, 363, 15, 386, 18, 47, 342], ⟨areaIndex (2,4,6), true, (55543/250000)⟩⟩, ⟨.polynomial 20, [24, 364, 359, 387, 49, 48, 343], ⟨areaIndex (2,5,6), true, (25481/125000)⟩⟩, ⟨.polynomial 55, [360, 27, 50, 10, 24, 9, 345], ⟨areaIndex (2,1,7), true, (329597/1000000)⟩⟩, ⟨.polynomial 83, [47, 368, 1, 363, 50, 357, 37], ⟨areaIndex (2,3,5), true, (336511/1000000)⟩⟩, ⟨.polynomial 57, [362, 46, 40, 364, 9, 358, 39], ⟨areaIndex (4,1,7), true, (49123/250000)⟩⟩, ⟨.polynomial 84, [363, 377, 53, 6, 27, 35, 348], ⟨areaIndex (1,6,7), true, (248967/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (1,6,7), true, (248967/1000000)⟩, ⟨areaIndex (4,1,7), true, (49123/250000)⟩, ⟨areaIndex (2,3,5), true, (336511/1000000)⟩, ⟨areaIndex (2,1,7), true, (329597/1000000)⟩, ⟨areaIndex (2,5,6), true, (25481/125000)⟩, ⟨areaIndex (2,4,6), true, (55543/250000)⟩, ⟨areaIndex (3,6,8), true, (283617/1000000)⟩, ⟨areaIndex (3,6,7), true, (118463/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 24, [392, 16, 5], ⟨areaIndex (0,2,4), true, (125987/250000)⟩⟩, ⟨.polynomial 58, [393, 24, 370], ⟨areaIndex (0,2,1), true, (170451/500000)⟩⟩, ⟨.polynomial 26, [394, 380, 24], ⟨areaIndex (0,2,7), true, (320991/1000000)⟩⟩, ⟨.polynomial 85, [33, 351, 27], ⟨areaIndex (3,4,1), true, (227161/500000)⟩⟩, ⟨.polynomial 77, [391, 20, 55], ⟨areaIndex (0,3,4), true, (746037/1000000)⟩⟩, ⟨.polynomial 78, [355, 65, 310], ⟨areaIndex (0,4,8), false, (315653/500000)⟩⟩, ⟨.polynomial 59, [393, 21, 56], ⟨areaIndex (0,3,5), true, (673267/1000000)⟩⟩, ⟨.polynomial 28, [394, 30, 18], ⟨areaIndex (0,3,1), true, (506091/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,3,1), true, (506091/1000000)⟩, ⟨areaIndex (0,3,5), true, (673267/1000000)⟩, ⟨areaIndex (0,4,8), false, (315653/500000)⟩, ⟨areaIndex (0,3,4), true, (746037/1000000)⟩, ⟨areaIndex (3,4,1), true, (227161/500000)⟩, ⟨areaIndex (0,2,7), true, (320991/1000000)⟩, ⟨areaIndex (0,2,1), true, (170451/500000)⟩, ⟨areaIndex (0,2,4), true, (125987/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 29, [395, 386, 15], ⟨areaIndex (0,3,7), true, (211463/500000)⟩⟩, ⟨.polynomial 30, [396, 386, 15], ⟨areaIndex (0,3,8), true, (469617/1000000)⟩⟩, ⟨.polynomial 32, [24, 381, 376], ⟨areaIndex (2,3,4), true, (24381/62500)⟩⟩, ⟨.polynomial 60, [307, 380, 57], ⟨areaIndex (2,3,1), false, (509799/1000000)⟩⟩, ⟨.polynomial 60, [68, 308, 381], ⟨areaIndex (3,1,6), true, (52569/200000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (2,3,1), true, (24381/62500)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (2,3,4), false, (509799/1000000)⟩⟩, ⟨.polynomial 34, [13], ⟨areaIndex (0,5,1), true, (170451/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,5,1), true, (170451/500000)⟩, ⟨areaIndex (2,3,4), false, (509799/1000000)⟩, ⟨areaIndex (2,3,1), true, (24381/62500)⟩, ⟨areaIndex (3,1,6), true, (52569/200000)⟩, ⟨areaIndex (2,3,1), false, (509799/1000000)⟩, ⟨areaIndex (2,3,4), true, (24381/62500)⟩, ⟨areaIndex (0,3,8), true, (469617/1000000)⟩, ⟨areaIndex (0,3,7), true, (211463/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,3, false⟩, [368, 385, 39, 408, 410, 2], ⟨areaIndex (2,3,6), true, (51831/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [369, 386, 40, 409, 14, 20], ⟨areaIndex (2,6,7), true, (69801/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [370, 387, 41, 410, 13, 7, 14], ⟨areaIndex (3,4,6), true, (96051/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [371, 388, 42, 411, 12, 21, 383], ⟨areaIndex (3,5,6), true, (213817/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [372, 389, 43, 412, 40, 391, 21], ⟨areaIndex (4,6,7), true, (4479/31250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [373, 390, 44, 413, 59, 34, 54], ⟨areaIndex (5,6,7), true, (53169/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [372, 3, 38, 409, 372], ⟨areaIndex (0,3,6), false, (170299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,5, true⟩, [373, 4, 39, 410, 372, 41], ⟨areaIndex (3,5,6), false, (113567/200000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,5,6), false, (113567/200000)⟩, ⟨areaIndex (0,3,6), false, (170299/1000000)⟩, ⟨areaIndex (5,6,7), true, (53169/250000)⟩, ⟨areaIndex (4,6,7), true, (4479/31250)⟩, ⟨areaIndex (3,5,6), true, (213817/500000)⟩, ⟨areaIndex (3,4,6), true, (96051/200000)⟩, ⟨areaIndex (2,6,7), true, (69801/500000)⟩, ⟨areaIndex (2,3,6), true, (51831/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 3,1, true⟩, [374, 5, 40, 411, 372, 20], ⟨areaIndex (3,1,6), false, (388081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,4, false⟩, [375, 391, 45, 16, 375], ⟨areaIndex (0,4,7), false, (80851/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, false⟩, [376, 392, 46, 17, 420, 15], ⟨areaIndex (2,3,7), true, (51717/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,1, true⟩, [62, 34, 405, 414, 19, 64], ⟨areaIndex (0,1,6), true, (157267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [63, 35, 406, 415, 12, 392, 61], ⟨areaIndex (5,1,6), true, (9881/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [376, 35, 406, 416, 3, 395, 386], ⟨areaIndex (4,6,7), false, (188843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,4, true⟩, [15, 396, 401, 3, 29, 25], ⟨areaIndex (0,4,7), true, (57007/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,1, true⟩, [16, 397, 402, 4, 29, 23, 55], ⟨areaIndex (0,1,7), true, (23969/62500)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,1,7), true, (23969/62500)⟩, ⟨areaIndex (0,4,7), true, (57007/250000)⟩, ⟨areaIndex (4,6,7), false, (188843/1000000)⟩, ⟨areaIndex (5,1,6), true, (9881/31250)⟩, ⟨areaIndex (0,1,6), true, (157267/1000000)⟩, ⟨areaIndex (2,3,7), true, (51717/250000)⟩, ⟨areaIndex (0,4,7), false, (80851/250000)⟩, ⟨areaIndex (3,1,6), false, (388081/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,3, true⟩, [321, 11, 39, 398, 382, 9], ⟨areaIndex (0,3,7), false, (509321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 3,6, false⟩, [322, 12, 40, 399, 322], ⟨areaIndex (3,6,7), false, (63349/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [323, 13, 41, 400, 398, 395, 5], ⟨areaIndex (5,1,7), true, (233887/1000000)⟩⟩, ⟨.polynomial 63, [427, 7, 404], ⟨areaIndex (0,2,1), true, (343267/1000000)⟩⟩, ⟨.polynomial 40, [428, 414, 18], ⟨areaIndex (0,2,7), true, (162801/500000)⟩⟩, ⟨.polynomial 71, [424, 53, 18], ⟨areaIndex (0,3,4), true, (762031/1000000)⟩⟩, ⟨.polynomial 41, [425, 53, 18], ⟨areaIndex (0,3,5), true, (87153/125000)⟩⟩, ⟨.polynomial 64, [426, 11, 26], ⟨areaIndex (0,3,1), true, (64139/125000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,3,1), true, (64139/125000)⟩, ⟨areaIndex (0,3,5), true, (87153/125000)⟩, ⟨areaIndex (0,3,4), true, (762031/1000000)⟩, ⟨areaIndex (0,2,7), true, (162801/500000)⟩, ⟨areaIndex (0,2,1), true, (343267/1000000)⟩, ⟨areaIndex (5,1,7), true, (233887/1000000)⟩, ⟨areaIndex (3,6,7), false, (63349/200000)⟩, ⟨areaIndex (0,3,7), false, (509321/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 43, [9, 416, 397], ⟨areaIndex (0,4,8), true, (103507/250000)⟩⟩, ⟨.polynomial 72, [14, 412, 407], ⟨areaIndex (2,3,4), true, (98217/250000)⟩⟩, ⟨.polynomial 65, [21, 399, 397], ⟨areaIndex (4,6,8), true, (20583/62500)⟩⟩, ⟨.polynomial 3, [5, 27, 3, 427, 392], ⟨areaIndex (0,4,1), true, (390441/1000000)⟩⟩, ⟨.polynomial 67, [4, 422, 431, 12, 11], ⟨areaIndex (0,1,6), true, (81859/500000)⟩⟩, ⟨.polynomial 11, [44, 411, 7, 416, 30], ⟨areaIndex (0,4,7), true, (115473/500000)⟩⟩, ⟨.polynomial 73, [45, 406, 430, 417, 20], ⟨areaIndex (2,4,5), true, (191121/1000000)⟩⟩, ⟨.polynomial 86, [9, 408, 3, 65, 392], ⟨areaIndex (0,4,5), true, (33059/200000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,4,5), true, (33059/200000)⟩, ⟨areaIndex (2,4,5), true, (191121/1000000)⟩, ⟨areaIndex (0,4,7), true, (115473/500000)⟩, ⟨areaIndex (0,1,6), true, (81859/500000)⟩, ⟨areaIndex (0,4,1), true, (390441/1000000)⟩, ⟨areaIndex (4,6,8), true, (20583/62500)⟩, ⟨areaIndex (2,3,4), true, (98217/250000)⟩, ⟨areaIndex (0,4,8), true, (103507/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 79, [10, 407, 0, 413, 42], ⟨areaIndex (3,4,5), true, (136607/1000000)⟩⟩, ⟨.polynomial 80, [13, 413, 33, 35, 397], ⟨areaIndex (2,5,1), true, (211119/500000)⟩⟩, ⟨.polynomial 69, [437, 7, 427, 31, 392], ⟨areaIndex (0,4,6), true, (193261/1000000)⟩⟩, ⟨.polynomial 74, [438, 29, 429, 31, 17], ⟨areaIndex (0,5,6), true, (94001/500000)⟩⟩, ⟨.polynomial 14, [15, 418, 43, 423, 26], ⟨areaIndex (2,3,7), true, (215251/1000000)⟩⟩, ⟨.polynomial 51, [6, 44, 413, 447, 424, 14, 403], ⟨areaIndex (2,5,7), true, (91931/500000)⟩⟩, ⟨.polynomial 81, [4, 45, 19, 448, 0, 14, 403], ⟨areaIndex (2,1,7), true, (33619/100000)⟩⟩, ⟨.polynomial 87, [424, 46, 55, 449, 0, 442, 403], ⟨areaIndex (2,6,7), true, (2841/20000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,6,7), true, (2841/20000)⟩, ⟨areaIndex (2,1,7), true, (33619/100000)⟩, ⟨areaIndex (2,5,7), true, (91931/500000)⟩, ⟨areaIndex (2,3,7), true, (215251/1000000)⟩, ⟨areaIndex (0,5,6), true, (94001/500000)⟩, ⟨areaIndex (0,4,6), true, (193261/1000000)⟩, ⟨areaIndex (2,5,1), true, (211119/500000)⟩, ⟨areaIndex (3,4,5), true, (136607/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 53, [42, 5, 425, 18, 39, 12, 410], ⟨areaIndex (3,1,6), true, (270627/1000000)⟩⟩, ⟨.polynomial 76, [421, 56, 41, 15, 17, 10, 406], ⟨areaIndex (2,4,1), true, (508709/1000000)⟩⟩, ⟨.polynomial 16, [20, 427, 7, 44, 445, 0, 347], ⟨areaIndex (0,2,1), true, (87497/250000)⟩⟩, ⟨.polynomial 54, [424, 0, 18, 45, 49, 1, 409], ⟨areaIndex (2,1,8), true, (515837/1000000)⟩⟩, ⟨.polynomial 17, [447, 5, 438, 46, 51, 429, 412], ⟨areaIndex (3,6,7), true, (246597/1000000)⟩⟩, ⟨.polynomial 18, [448, 1, 438, 47, 51, 430, 413], ⟨areaIndex (3,6,8), true, (73791/250000)⟩⟩, ⟨.polynomial 19, [24, 431, 58, 454, 18, 45, 410], ⟨areaIndex (2,4,6), true, (116361/500000)⟩⟩, ⟨.polynomial 20, [24, 432, 427, 455, 47, 46, 411], ⟨areaIndex (2,5,6), true, (52899/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,5,6), true, (52899/250000)⟩, ⟨areaIndex (2,4,6), true, (116361/500000)⟩, ⟨areaIndex (3,6,8), true, (73791/250000)⟩, ⟨areaIndex (3,6,7), true, (246597/1000000)⟩, ⟨areaIndex (2,1,8), true, (515837/1000000)⟩, ⟨areaIndex (0,2,1), true, (87497/250000)⟩, ⟨areaIndex (2,4,1), true, (508709/1000000)⟩, ⟨areaIndex (3,1,6), true, (270627/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 55, [428, 27, 48, 11, 24, 10, 413], ⟨areaIndex (2,1,7), true, (174509/500000)⟩⟩, ⟨.polynomial 83, [45, 436, 1, 431, 48, 425, 35], ⟨areaIndex (2,3,5), true, (365853/1000000)⟩⟩, ⟨.polynomial 57, [430, 45, 37, 432, 9, 426, 42], ⟨areaIndex (4,1,7), true, (203237/1000000)⟩⟩, ⟨.polynomial 24, [459, 16, 4], ⟨areaIndex (0,2,4), true, (518983/1000000)⟩⟩, ⟨.polynomial 26, [460, 446, 12], ⟨areaIndex (0,2,7), true, (6561/20000)⟩⟩, ⟨.polynomial 85, [31, 417, 25], ⟨areaIndex (3,4,1), true, (246241/500000)⟩⟩, ⟨.polynomial 77, [457, 19, 51], ⟨areaIndex (0,3,4), true, (191629/250000)⟩⟩, ⟨.polynomial 77, [421, 458, 20], ⟨areaIndex (3,4,6), false, (553069/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (3,4,6), false, (553069/1000000)⟩, ⟨areaIndex (0,3,4), true, (191629/250000)⟩, ⟨areaIndex (3,4,1), true, (246241/500000)⟩, ⟨areaIndex (0,2,7), true, (6561/20000)⟩, ⟨areaIndex (0,2,4), true, (518983/1000000)⟩, ⟨areaIndex (4,1,7), true, (203237/1000000)⟩, ⟨areaIndex (2,3,5), true, (365853/1000000)⟩, ⟨areaIndex (2,1,7), true, (174509/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 78, [422, 62, 377], ⟨areaIndex (0,4,8), false, (618713/1000000)⟩⟩, ⟨.polynomial 59, [460, 21, 53], ⟨areaIndex (0,3,5), true, (177159/250000)⟩⟩, ⟨.polynomial 28, [461, 29, 17], ⟨areaIndex (0,3,1), true, (105469/200000)⟩⟩, ⟨.polynomial 29, [462, 453, 14], ⟨areaIndex (0,3,7), true, (432597/1000000)⟩⟩, ⟨.polynomial 30, [463, 453, 14], ⟨areaIndex (0,3,8), true, (120291/250000)⟩⟩, ⟨.polynomial 32, [24, 448, 443], ⟨areaIndex (2,3,4), true, (401251/1000000)⟩⟩, ⟨.polynomial 60, [374, 447, 53], ⟨areaIndex (2,3,1), false, (503849/1000000)⟩⟩, ⟨.polynomial 60, [65, 375, 448], ⟨areaIndex (3,1,6), true, (34291/125000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,1,6), true, (34291/125000)⟩, ⟨areaIndex (2,3,1), false, (503849/1000000)⟩, ⟨areaIndex (2,3,4), true, (401251/1000000)⟩, ⟨areaIndex (0,3,8), true, (120291/250000)⟩, ⟨areaIndex (0,3,7), true, (432597/1000000)⟩, ⟨areaIndex (0,3,1), true, (105469/200000)⟩, ⟨areaIndex (0,3,5), true, (177159/250000)⟩, ⟨areaIndex (0,4,8), false, (618713/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 33, [2], ⟨areaIndex (2,3,1), true, (401251/1000000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (2,3,4), false, (503849/1000000)⟩⟩, ⟨.polynomial 34, [23], ⟨areaIndex (0,5,1), true, (87497/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,3, false⟩, [435, 452, 38, 475, 477, 2], ⟨areaIndex (2,3,6), true, (13257/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [436, 453, 39, 476, 15, 19], ⟨areaIndex (2,6,7), true, (36321/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [437, 454, 40, 477, 14, 7, 15], ⟨areaIndex (3,4,6), true, (99841/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [438, 455, 41, 478, 12, 20, 450], ⟨areaIndex (3,5,6), true, (225987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [439, 456, 42, 479, 41, 458, 20], ⟨areaIndex (4,6,7), true, (73127/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,6,7), true, (73127/500000)⟩, ⟨areaIndex (3,5,6), true, (225987/500000)⟩, ⟨areaIndex (3,4,6), true, (99841/200000)⟩, ⟨areaIndex (2,6,7), true, (36321/250000)⟩, ⟨areaIndex (2,3,6), true, (13257/125000)⟩, ⟨areaIndex (0,5,1), true, (87497/250000)⟩, ⟨areaIndex (2,3,4), false, (503849/1000000)⟩, ⟨areaIndex (2,3,1), true, (401251/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [438, 2, 37, 475, 438], ⟨areaIndex (0,3,6), false, (9179/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,4, false⟩, [439, 3, 38, 476, 439], ⟨areaIndex (0,4,6), false, (1977/8000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,5, true⟩, [440, 4, 39, 477, 439, 41], ⟨areaIndex (3,5,6), false, (281211/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, true⟩, [441, 5, 40, 478, 439, 21], ⟨areaIndex (3,1,6), false, (190163/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,8, false⟩, [442, 6, 41, 479, 15, 457], ⟨areaIndex (3,6,8), true, (74121/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [443, 7, 42, 480, 10, 457, 454], ⟨areaIndex (5,1,6), true, (40937/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,4, false⟩, [444, 460, 48, 18, 444], ⟨areaIndex (0,4,7), false, (313733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, false⟩, [445, 461, 49, 19, 489, 17], ⟨areaIndex (2,3,7), true, (27139/125000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,3,7), true, (27139/125000)⟩, ⟨areaIndex (0,4,7), false, (313733/1000000)⟩, ⟨areaIndex (5,1,6), true, (40937/125000)⟩, ⟨areaIndex (3,6,8), true, (74121/250000)⟩, ⟨areaIndex (3,1,6), false, (190163/500000)⟩, ⟨areaIndex (3,5,6), false, (281211/500000)⟩, ⟨areaIndex (0,4,6), false, (1977/8000)⟩, ⟨areaIndex (0,3,6), false, (9179/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,1, true⟩, [63, 35, 474, 483, 21, 64], ⟨areaIndex (0,1,6), true, (166317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,1, true⟩, [15, 463, 468, 1, 38, 22, 53], ⟨areaIndex (0,1,7), true, (80031/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,3, true⟩, [26, 10, 37, 464, 448, 9], ⟨areaIndex (0,3,7), false, (500937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [27, 11, 38, 465, 463, 460, 5], ⟨areaIndex (5,1,7), true, (11869/50000)⟩⟩, ⟨.polynomial 63, [492, 3, 469], ⟨areaIndex (0,2,1), true, (352317/1000000)⟩⟩, ⟨.polynomial 40, [493, 479, 16], ⟨areaIndex (0,2,7), true, (82821/250000)⟩⟩, ⟨.polynomial 71, [489, 51, 16], ⟨areaIndex (0,3,4), true, (392733/500000)⟩⟩, ⟨.polynomial 41, [490, 51, 16], ⟨areaIndex (0,3,5), true, (45811/62500)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,3,5), true, (45811/62500)⟩, ⟨areaIndex (0,3,4), true, (392733/500000)⟩, ⟨areaIndex (0,2,7), true, (82821/250000)⟩, ⟨areaIndex (0,2,1), true, (352317/1000000)⟩, ⟨areaIndex (5,1,7), true, (11869/50000)⟩, ⟨areaIndex (0,3,7), false, (500937/1000000)⟩, ⟨areaIndex (0,1,7), true, (80031/200000)⟩, ⟨areaIndex (0,1,6), true, (166317/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 64, [491, 7, 24], ⟨areaIndex (0,3,1), true, (106729/200000)⟩⟩, ⟨.polynomial 1, [492, 482, 12], ⟨areaIndex (0,3,8), true, (120621/250000)⟩⟩, ⟨.polynomial 72, [10, 477, 472], ⟨areaIndex (2,3,4), true, (50389/125000)⟩⟩, ⟨.polynomial 65, [19, 464, 462], ⟨areaIndex (4,6,8), true, (166127/500000)⟩⟩, ⟨.polynomial 3, [5, 25, 3, 60, 457], ⟨areaIndex (0,4,1), true, (207139/500000)⟩⟩, ⟨.polynomial 67, [4, 487, 496, 11, 10], ⟨areaIndex (0,1,6), true, (173361/1000000)⟩⟩, ⟨.polynomial 88, [4, 3, 417, 415, 460], ⟨areaIndex (2,3,8), true, (157857/1000000)⟩⟩, ⟨.polynomial 11, [43, 477, 8, 482, 29], ⟨areaIndex (0,4,7), true, (120387/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,4,7), true, (120387/500000)⟩, ⟨areaIndex (2,3,8), true, (157857/1000000)⟩, ⟨areaIndex (0,1,6), true, (173361/1000000)⟩, ⟨areaIndex (0,4,1), true, (207139/500000)⟩, ⟨areaIndex (4,6,8), true, (166127/500000)⟩, ⟨areaIndex (2,3,4), true, (50389/125000)⟩, ⟨areaIndex (0,3,8), true, (120621/250000)⟩, ⟨areaIndex (0,3,1), true, (106729/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 73, [44, 472, 64, 483, 17], ⟨areaIndex (2,4,5), true, (5071/25000)⟩⟩, ⟨.polynomial 86, [10, 474, 4, 64, 458], ⟨areaIndex (0,4,5), true, (175247/1000000)⟩⟩, ⟨.polynomial 79, [11, 473, 0, 479, 41], ⟨areaIndex (3,4,5), true, (72203/500000)⟩⟩, ⟨.polynomial 89, [34, 21, 484, 479, 23], ⟨areaIndex (2,5,1), true, (28081/62500)⟩⟩, ⟨.polynomial 69, [503, 8, 493, 30, 458], ⟨areaIndex (0,4,6), true, (198483/1000000)⟩⟩, ⟨.polynomial 69, [504, 9, 494, 31, 27], ⟨areaIndex (3,6,8), true, (312901/1000000)⟩⟩, ⟨.polynomial 14, [16, 484, 42, 489, 23], ⟨areaIndex (2,3,7), true, (226437/1000000)⟩⟩, ⟨.polynomial 51, [6, 43, 479, 513, 490, 15, 469], ⟨areaIndex (2,5,7), true, (39213/200000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,5,7), true, (39213/200000)⟩, ⟨areaIndex (2,3,7), true, (226437/1000000)⟩, ⟨areaIndex (3,6,8), true, (312901/1000000)⟩, ⟨areaIndex (0,4,6), true, (198483/1000000)⟩, ⟨areaIndex (2,5,1), true, (28081/62500)⟩, ⟨areaIndex (3,4,5), true, (72203/500000)⟩, ⟨areaIndex (0,4,5), true, (175247/1000000)⟩, ⟨areaIndex (2,4,5), true, (5071/25000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 81, [4, 44, 20, 514, 0, 15, 469], ⟨areaIndex (2,1,7), true, (366311/1000000)⟩⟩, ⟨.polynomial 53, [40, 4, 490, 18, 37, 12, 475], ⟨areaIndex (3,1,6), true, (56993/200000)⟩⟩, ⟨.polynomial 90, [19, 6, 7, 21, 8, 41, 471], ⟨areaIndex (2,4,1), true, (270453/500000)⟩⟩, ⟨.polynomial 16, [20, 492, 6, 42, 510, 0, 51], ⟨areaIndex (0,2,1), true, (45879/125000)⟩⟩, ⟨.polynomial 17, [511, 3, 502, 43, 48, 493, 476], ⟨areaIndex (3,6,7), true, (257529/1000000)⟩⟩, ⟨.polynomial 91, [11, 3, 486, 512, 42, 39, 34], ⟨areaIndex (0,4,1), true, (52483/125000)⟩⟩, ⟨.polynomial 57, [490, 38, 32, 492, 4, 486, 35], ⟨areaIndex (4,1,7), true, (211641/1000000)⟩⟩, ⟨.polynomial 92, [3, 475, 46], ⟨areaIndex (0,2,3), true, (108293/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,2,3), true, (108293/1000000)⟩, ⟨areaIndex (4,1,7), true, (211641/1000000)⟩, ⟨areaIndex (0,4,1), true, (52483/125000)⟩, ⟨areaIndex (3,6,7), true, (257529/1000000)⟩, ⟨areaIndex (0,2,1), true, (45879/125000)⟩, ⟨areaIndex (2,4,1), true, (270453/500000)⟩, ⟨areaIndex (3,1,6), true, (56993/200000)⟩, ⟨areaIndex (2,1,7), true, (366311/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 85, [25, 476, 2], ⟨areaIndex (3,4,1), true, (27267/50000)⟩⟩, ⟨.polynomial 77, [516, 12, 43], ⟨areaIndex (0,3,4), true, (24709/31250)⟩⟩, ⟨.polynomial 77, [480, 517, 13], ⟨areaIndex (3,4,6), false, (547847/1000000)⟩⟩, ⟨.polynomial 28, [518, 21, 9], ⟨areaIndex (0,3,1), true, (275663/500000)⟩⟩, ⟨.polynomial 29, [519, 510, 7], ⟨areaIndex (0,3,7), true, (443529/1000000)⟩⟩, ⟨.polynomial 32, [14, 504, 499], ⟨areaIndex (2,3,4), true, (412437/1000000)⟩⟩, ⟨.polynomial 60, [53, 430, 503], ⟨areaIndex (3,1,6), true, (285483/1000000)⟩⟩, ⟨.polynomial 93, [4, 17, 27], ⟨areaIndex (3,4,8), true, (24327/250000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (3,4,8), true, (24327/250000)⟩, ⟨areaIndex (3,1,6), true, (285483/1000000)⟩, ⟨areaIndex (2,3,4), true, (412437/1000000)⟩, ⟨areaIndex (0,3,7), true, (443529/1000000)⟩, ⟨areaIndex (0,3,1), true, (275663/500000)⟩, ⟨areaIndex (3,4,6), false, (547847/1000000)⟩, ⟨areaIndex (0,3,4), true, (24709/31250)⟩, ⟨areaIndex (3,4,1), true, (27267/50000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 33, [2], ⟨areaIndex (2,3,1), true, (412437/1000000)⟩⟩, ⟨.polynomial 34, [13], ⟨areaIndex (0,5,1), true, (45879/125000)⟩⟩, ⟨.polynomial 94, [14, 517, 27, 2, 497, 496, 494], ⟨areaIndex (0,2,3), false, (226803/1000000)⟩⟩, ⟨.polynomial 94, [11, 15, 518, 28, 498, 497, 495], ⟨areaIndex (3,4,8), false, (107909/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [492, 509, 30, 532, 10, 6, 11], ⟨areaIndex (3,4,6), true, (13053/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, true⟩, [493, 510, 31, 533, 29, 512, 14], ⟨areaIndex (4,6,7), true, (150167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [492, 1, 25, 529, 492], ⟨areaIndex (0,3,6), false, (118727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,4, false⟩, [493, 2, 26, 530, 493], ⟨areaIndex (0,4,6), false, (22421/100000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,4,6), false, (22421/100000)⟩, ⟨areaIndex (0,3,6), false, (118727/1000000)⟩, ⟨areaIndex (4,6,7), true, (150167/1000000)⟩, ⟨areaIndex (3,4,6), true, (13053/25000)⟩, ⟨areaIndex (3,4,8), false, (107909/500000)⟩, ⟨areaIndex (0,2,3), false, (226803/1000000)⟩, ⟨areaIndex (0,5,1), true, (45879/125000)⟩, ⟨areaIndex (2,3,1), true, (412437/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [494, 3, 27, 531, 12, 18], ⟨areaIndex (0,1,6), true, (88449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, true⟩, [495, 4, 28, 532, 493, 16], ⟨areaIndex (3,1,6), false, (370363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [496, 5, 29, 533, 8, 510, 507], ⟨areaIndex (5,1,6), true, (173077/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, false⟩, [497, 513, 35, 14, 19, 13], ⟨areaIndex (2,3,7), true, (28743/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,3, true⟩, [17, 6, 23, 514, 498, 5], ⟨areaIndex (0,3,7), false, (24347/50000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [18, 7, 24, 515, 19, 32], ⟨areaIndex (0,4,7), true, (31303/125000)⟩⟩, ⟨.polynomial 71, [537, 33, 9], ⟨areaIndex (0,3,4), true, (813603/1000000)⟩⟩, ⟨.polynomial 64, [538, 6, 16], ⟨areaIndex (0,3,1), true, (555381/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,3,1), true, (555381/1000000)⟩, ⟨areaIndex (0,3,4), true, (813603/1000000)⟩, ⟨areaIndex (0,4,7), true, (31303/125000)⟩, ⟨areaIndex (0,3,7), false, (24347/50000)⟩, ⟨areaIndex (2,3,7), true, (28743/125000)⟩, ⟨areaIndex (5,1,6), true, (173077/500000)⟩, ⟨areaIndex (3,1,6), false, (370363/1000000)⟩, ⟨areaIndex (0,1,6), true, (88449/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 42, [3, 539, 530], ⟨areaIndex (3,6,7), false, (15047/50000)⟩⟩, ⟨.polynomial 43, [3, 529, 510], ⟨areaIndex (0,4,8), true, (54553/125000)⟩⟩, ⟨.polynomial 72, [6, 525, 520], ⟨areaIndex (2,3,4), true, (51993/125000)⟩⟩, ⟨.polynomial 65, [13, 512, 510], ⟨areaIndex (4,6,8), true, (336167/1000000)⟩⟩, ⟨.polynomial 3, [5, 18, 4, 42, 505], ⟨areaIndex (0,4,1), true, (451739/1000000)⟩⟩, ⟨.polynomial 4, [6, 534, 544, 3, 13], ⟨areaIndex (0,3,8), true, (259249/500000)⟩⟩, ⟨.polynomial 4, [505, 14, 7, 535, 545], ⟨areaIndex (0,4,8), false, (114809/200000)⟩⟩, ⟨.polynomial 88, [1, 4, 20, 19, 509], ⟨areaIndex (2,3,8), true, (24829/125000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (2,3,8), true, (24829/125000)⟩, ⟨areaIndex (0,4,8), false, (114809/200000)⟩, ⟨areaIndex (0,3,8), true, (259249/500000)⟩, ⟨areaIndex (0,4,1), true, (451739/1000000)⟩, ⟨areaIndex (4,6,8), true, (336167/1000000)⟩, ⟨areaIndex (2,3,4), true, (51993/125000)⟩, ⟨areaIndex (0,4,8), true, (54553/125000)⟩, ⟨areaIndex (3,6,7), false, (15047/50000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 86, [9, 521, 3, 45, 505], ⟨areaIndex (0,4,5), true, (189069/1000000)⟩⟩, ⟨.polynomial 79, [10, 520, 0, 25, 2], ⟨areaIndex (3,4,5), true, (163859/1000000)⟩⟩, ⟨.polynomial 89, [25, 15, 531, 526, 16], ⟨areaIndex (2,5,1), true, (492051/1000000)⟩⟩, ⟨.polynomial 95, [550, 21, 541, 22, 10], ⟨areaIndex (0,4,6), true, (207757/1000000)⟩⟩, ⟨.polynomial 69, [551, 8, 541, 23, 20], ⟨areaIndex (3,6,8), true, (44501/125000)⟩⟩, ⟨.polynomial 96, [24, 520, 0, 23, 12], ⟨areaIndex (4,6,8), true, (338997/1000000)⟩⟩, ⟨.polynomial 90, [15, 3, 4, 42, 5, 29, 515], ⟨areaIndex (2,4,1), true, (614327/1000000)⟩⟩, ⟨.polynomial 16, [16, 536, 3, 30, 554, 0, 36], ⟨areaIndex (0,2,1), true, (79761/200000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,2,1), true, (79761/200000)⟩, ⟨areaIndex (2,4,1), true, (614327/1000000)⟩, ⟨areaIndex (4,6,8), true, (338997/1000000)⟩, ⟨areaIndex (3,6,8), true, (44501/125000)⟩, ⟨areaIndex (0,4,6), true, (207757/1000000)⟩, ⟨areaIndex (2,5,1), true, (492051/1000000)⟩, ⟨areaIndex (3,4,5), true, (163859/1000000)⟩, ⟨areaIndex (0,4,5), true, (189069/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 92, [0, 516, 31], ⟨areaIndex (0,2,3), true, (37813/250000)⟩⟩, ⟨.polynomial 77, [519, 556, 5], ⟨areaIndex (3,4,6), false, (538573/1000000)⟩⟩, ⟨.polynomial 93, [0, 5, 4], ⟨areaIndex (3,4,8), true, (9777/62500)⟩⟩, ⟨.polynomial 94, [3, 550, 11, 0, 530, 529, 527], ⟨areaIndex (0,2,3), false, (95131/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (0,2,3), false, (95131/1000000)⟩, ⟨areaIndex (3,4,8), true, (9777/62500)⟩, ⟨areaIndex (3,4,6), false, (538573/1000000)⟩, ⟨areaIndex (0,2,3), true, (37813/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  exact false_of_endpoints (index := areaIndex (0,2,3))
    (l := 3) (u := 0) (low := (37813/250000)) (high := (95131/1000000))
    hstate64 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rppppp
