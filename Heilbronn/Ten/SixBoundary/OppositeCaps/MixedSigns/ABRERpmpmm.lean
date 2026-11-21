module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the AB/RE route rpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rpmpmm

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

def facts : List SFact := [Bracket.fact (2,4,7) false, Bracket.fact (0,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (1,6,2) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,5) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,5) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb1 := (Bracket.fact (6,0,5) false) :: tb0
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
  have hf3 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) ((hP 5).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,5)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (6,7,5)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb4 := (Bracket.fact (7,0,5) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb5 := (Bracket.fact (7,2,5) false) :: tb4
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
  have hf7 : SFact.Holds W (Bracket.fact (1,6,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 1) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 6) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 1 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (5,1,2)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (1,6,2) false
    exact h
  let tb8 := (Bracket.fact (1,6,2) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb9 := (Bracket.fact (6,5,3) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,5,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,8)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,5,8) false
    exact h
  let tb10 := (Bracket.fact (6,5,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,9,0) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,9,2) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,9,0) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,9,2) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,9,3) true) :: tb14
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
  have hf16 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb17 := (Bracket.fact (6,9,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb18 := (Bracket.fact (6,9,4) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb19 := (Bracket.fact (7,9,4) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 0 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,8,7) true
    change 0 < sarea (W 0) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,8,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 4) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb21 := (Bracket.fact (2,4,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (279/1000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (279/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 2 5 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (2,4,5) 6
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
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 7 8 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 41, 24], ⟨areaIndex (0,3,7), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [8, 35, 14], ⟨areaIndex (0,4,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [9, 43, 15], ⟨areaIndex (0,7,8), false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [54, 43, 53, 45, 12], ⟨areaIndex (0,2,8), true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [50, 40, 48, 45, 3], ⟨areaIndex (0,4,6), true, (112027/1000000)⟩⟩, ⟨.polynomial 4, [51, 40, 47, 0, 12], ⟨areaIndex (0,3,6), true, (1991/20000)⟩⟩, ⟨.polynomial 5, [47, 41, 46, 42, 3], ⟨areaIndex (0,4,6), true, (129087/1000000)⟩⟩, ⟨.polynomial 6, [33, 27, 32, 29, 8], ⟨areaIndex (3,5,6), true, (164701/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,5,6), true, (164701/1000000)⟩, ⟨areaIndex (0,4,6), true, (129087/1000000)⟩, ⟨areaIndex (0,3,6), true, (1991/20000)⟩, ⟨areaIndex (0,4,6), true, (112027/1000000)⟩, ⟨areaIndex (0,2,8), true, (107811/1000000)⟩, ⟨areaIndex (0,7,8), false, (566989/1000000)⟩, ⟨areaIndex (0,4,7), false, (380989/1000000)⟩, ⟨areaIndex (0,3,7), false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [58, 32, 54, 38, 13], ⟨areaIndex (0,4,7), true, (68553/500000)⟩⟩, ⟨.polynomial 8, [54, 21, 46, 31, 9], ⟨areaIndex (0,5,1), true, (11851/125000)⟩⟩, ⟨.polynomial 9, [57, 34, 53, 40, 8], ⟨areaIndex (2,3,7), true, (8513/62500)⟩⟩, ⟨.polynomial 10, [7, 34, 51, 44, 13], ⟨areaIndex (0,3,8), true, (14123/125000)⟩⟩, ⟨.polynomial 11, [38, 50, 29, 0, 34, 52, 18], ⟨areaIndex (3,4,1), true, (22039/50000)⟩⟩, ⟨.polynomial 12, [0, 41, 33, 45, 38, 42, 17], ⟨areaIndex (4,1,6), true, (181981/1000000)⟩⟩, ⟨.polynomial 13, [46, 34, 42, 1, 45, 36, 17], ⟨areaIndex (4,5,6), true, (16123/100000)⟩⟩, ⟨.polynomial 14, [38, 54, 55, 35, 3, 1, 24], ⟨areaIndex (1,6,8), true, (55849/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,6,8), true, (55849/500000)⟩, ⟨areaIndex (4,5,6), true, (16123/100000)⟩, ⟨areaIndex (4,1,6), true, (181981/1000000)⟩, ⟨areaIndex (3,4,1), true, (22039/50000)⟩, ⟨areaIndex (0,3,8), true, (14123/125000)⟩, ⟨areaIndex (2,3,7), true, (8513/62500)⟩, ⟨areaIndex (0,5,1), true, (11851/125000)⟩, ⟨areaIndex (0,4,7), true, (68553/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [10, 55, 36], ⟨areaIndex (0,3,1), true, (5711/20000)⟩⟩, ⟨.polynomial 16, [10, 24, 52], ⟨areaIndex (4,6,8), false, (265451/500000)⟩⟩, ⟨.polynomial 17, [9, 25, 31], ⟨areaIndex (0,7,8), false, (522883/1000000)⟩⟩, ⟨.polynomial 18, [8, 49, 43], ⟨areaIndex (2,3,4), true, (10069/31250)⟩⟩, ⟨.polynomial 19, [51, 48, 5], ⟨areaIndex (2,4,5), true, (34723/100000)⟩⟩, ⟨.polynomial 20, [68, 2], ⟨areaIndex (0,2,8), true, (27279/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [29, 36, 57, 15, 68, 10], ⟨areaIndex (0,3,6), true, (105083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [30, 37, 58, 16, 74, 3, 56], ⟨areaIndex (2,3,6), true, (121309/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,3,6), true, (121309/1000000)⟩, ⟨areaIndex (0,3,6), true, (105083/1000000)⟩, ⟨areaIndex (0,2,8), true, (27279/200000)⟩, ⟨areaIndex (2,4,5), true, (34723/100000)⟩, ⟨areaIndex (2,3,4), true, (10069/31250)⟩, ⟨areaIndex (0,7,8), false, (522883/1000000)⟩, ⟨areaIndex (4,6,8), false, (265451/500000)⟩, ⟨areaIndex (0,3,1), true, (5711/20000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [31, 37, 58, 15, 75, 4, 57], ⟨areaIndex (2,3,7), true, (177927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [6, 36, 60, 61, 16, 65], ⟨areaIndex (0,4,6), true, (7391/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,8, true⟩, [31, 50, 56, 1, 4, 14, 33], ⟨areaIndex (0,7,8), false, (505639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [31, 19, 55, 3, 76, 10, 17], ⟨areaIndex (0,1,6), true, (7317/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [31, 48, 55, 4, 7, 54, 45], ⟨areaIndex (4,5,6), true, (88471/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [11, 40, 42, 44, 3, 69], ⟨areaIndex (0,4,7), true, (18433/125000)⟩⟩, ⟨.polynomial 21, [78, 4, 61], ⟨areaIndex (0,2,4), true, (16691/50000)⟩⟩, ⟨.polynomial 22, [8, 3, 51], ⟨areaIndex (0,3,1), true, (63031/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,1), true, (63031/200000)⟩, ⟨areaIndex (0,2,4), true, (16691/50000)⟩, ⟨areaIndex (0,4,7), true, (18433/125000)⟩, ⟨areaIndex (4,5,6), true, (88471/500000)⟩, ⟨areaIndex (0,1,6), true, (7317/62500)⟩, ⟨areaIndex (0,7,8), false, (505639/1000000)⟩, ⟨areaIndex (0,4,6), true, (7391/50000)⟩, ⟨areaIndex (2,3,7), true, (177927/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 23, [9, 68, 51], ⟨areaIndex (0,3,7), true, (291083/1000000)⟩⟩, ⟨.polynomial 24, [40, 7, 68], ⟨areaIndex (4,6,8), false, (512169/1000000)⟩⟩, ⟨.polynomial 25, [6, 69, 18], ⟨areaIndex (0,1,8), true, (32177/100000)⟩⟩, ⟨.polynomial 26, [10, 65, 59], ⟨areaIndex (2,3,4), true, (363927/1000000)⟩⟩, ⟨.polynomial 27, [67, 64, 7], ⟨areaIndex (2,4,5), true, (181471/500000)⟩⟩, ⟨.polynomial 4, [83, 72, 25, 11, 44], ⟨areaIndex (0,3,6), true, (53947/500000)⟩⟩, ⟨.polynomial 5, [8, 73, 78, 74, 11], ⟨areaIndex (0,4,6), true, (77383/500000)⟩⟩, ⟨.polynomial 28, [8, 62, 79, 3, 48], ⟨areaIndex (2,4,8), true, (337901/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,4,8), true, (337901/1000000)⟩, ⟨areaIndex (0,4,6), true, (77383/500000)⟩, ⟨areaIndex (0,3,6), true, (53947/500000)⟩, ⟨areaIndex (2,4,5), true, (181471/500000)⟩, ⟨areaIndex (2,3,4), true, (363927/1000000)⟩, ⟨areaIndex (0,1,8), true, (32177/100000)⟩, ⟨areaIndex (4,6,8), false, (512169/1000000)⟩, ⟨areaIndex (0,3,7), true, (291083/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 29, [10, 63, 80, 64, 49], ⟨areaIndex (4,7,8), true, (23309/250000)⟩⟩, ⟨.polynomial 30, [2, 0, 81, 56, 7], ⟨areaIndex (0,4,7), true, (15419/100000)⟩⟩, ⟨.polynomial 8, [10, 54, 79, 64, 42], ⟨areaIndex (0,5,1), true, (99681/1000000)⟩⟩, ⟨.polynomial 10, [21, 66, 83, 76, 45], ⟨areaIndex (0,3,8), true, (29253/250000)⟩⟩, ⟨.polynomial 11, [70, 9, 61, 0, 66, 84, 50], ⟨areaIndex (3,4,1), true, (227481/500000)⟩⟩, ⟨.polynomial 31, [7, 75, 81, 9, 12, 76, 55], ⟨areaIndex (3,6,7), true, (51413/500000)⟩⟩, ⟨.polynomial 32, [82, 6, 80, 77, 81, 76, 56], ⟨areaIndex (6,7,8), true, (47841/500000)⟩⟩, ⟨.polynomial 12, [2, 75, 67, 10, 72, 76, 51], ⟨areaIndex (4,1,6), true, (1941/10000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,1,6), true, (1941/10000)⟩, ⟨areaIndex (6,7,8), true, (47841/500000)⟩, ⟨areaIndex (3,6,7), true, (51413/500000)⟩, ⟨areaIndex (3,4,1), true, (227481/500000)⟩, ⟨areaIndex (0,3,8), true, (29253/250000)⟩, ⟨areaIndex (0,5,1), true, (99681/1000000)⟩, ⟨areaIndex (0,4,7), true, (15419/100000)⟩, ⟨areaIndex (4,7,8), true, (23309/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 14, [71, 20, 88, 68, 4, 0, 57], ⟨areaIndex (1,6,8), true, (1827/15625)⟩⟩, ⟨.polynomial 33, [100, 8, 13, 83, 18, 67, 58], ⟨areaIndex (2,7,8), true, (168291/1000000)⟩⟩, ⟨.polynomial 15, [12, 22, 70], ⟨areaIndex (0,3,1), true, (158983/500000)⟩⟩, ⟨.polynomial 34, [13, 87, 5], ⟨areaIndex (0,3,7), true, (7593/25000)⟩⟩, ⟨.polynomial 16, [13, 59, 87], ⟨areaIndex (4,6,8), false, (505223/1000000)⟩⟩, ⟨.polynomial 17, [11, 60, 12], ⟨areaIndex (0,7,8), false, (505563/1000000)⟩⟩, ⟨.polynomial 35, [90, 89, 7], ⟨areaIndex (0,7,8), true, (140841/500000)⟩⟩, ⟨.polynomial 36, [79, 9, 70], ⟨areaIndex (3,4,6), true, (144413/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,4,6), true, (144413/500000)⟩, ⟨areaIndex (0,7,8), true, (140841/500000)⟩, ⟨areaIndex (0,7,8), false, (505563/1000000)⟩, ⟨areaIndex (4,6,8), false, (505223/1000000)⟩, ⟨areaIndex (0,3,7), true, (7593/25000)⟩, ⟨areaIndex (0,3,1), true, (158983/500000)⟩, ⟨areaIndex (2,7,8), true, (168291/1000000)⟩, ⟨areaIndex (1,6,8), true, (1827/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [71, 15, 9], ⟨areaIndex (4,6,8), true, (140959/500000)⟩⟩, ⟨.polynomial 20, [104, 3], ⟨areaIndex (0,2,8), true, (141119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [67, 82, 16, 6, 98, 81], ⟨areaIndex (4,7,8), true, (93981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [66, 2, 94, 20, 105, 15], ⟨areaIndex (0,3,6), true, (27441/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [67, 3, 95, 21, 111, 24, 93], ⟨areaIndex (2,3,6), true, (126461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [68, 2, 6, 19, 68], ⟨areaIndex (0,7,8), false, (252409/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [69, 3, 7, 20, 113, 26, 95], ⟨areaIndex (2,3,7), true, (194349/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 16, 98, 99, 21, 103], ⟨areaIndex (0,4,6), true, (156257/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,6), true, (156257/1000000)⟩, ⟨areaIndex (2,3,7), true, (194349/1000000)⟩, ⟨areaIndex (0,7,8), false, (252409/500000)⟩, ⟨areaIndex (2,3,6), true, (126461/1000000)⟩, ⟨areaIndex (0,3,6), true, (27441/250000)⟩, ⟨areaIndex (4,7,8), true, (93981/1000000)⟩, ⟨areaIndex (0,2,8), true, (141119/1000000)⟩, ⟨areaIndex (4,6,8), true, (140959/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [68, 56, 92, 3, 113, 13, 21], ⟨areaIndex (0,1,6), true, (121907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [68, 85, 92, 4, 28, 91, 82], ⟨areaIndex (4,5,6), true, (44789/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [13, 19, 7, 81, 2, 106], ⟨areaIndex (0,4,7), true, (9801/62500)⟩⟩, ⟨.polynomial 21, [115, 3, 98], ⟨areaIndex (0,2,4), true, (342257/1000000)⟩⟩, ⟨.polynomial 22, [8, 3, 88], ⟨areaIndex (0,3,1), true, (324671/1000000)⟩⟩, ⟨.polynomial 23, [9, 105, 23], ⟨areaIndex (0,3,7), true, (30559/100000)⟩⟩, ⟨.polynomial 24, [77, 6, 105], ⟨areaIndex (4,6,8), false, (125933/250000)⟩⟩, ⟨.polynomial 1, [78, 4, 12], ⟨areaIndex (0,7,8), false, (31387/62500)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,7,8), false, (31387/62500)⟩, ⟨areaIndex (4,6,8), false, (125933/250000)⟩, ⟨areaIndex (0,3,7), true, (30559/100000)⟩, ⟨areaIndex (0,3,1), true, (324671/1000000)⟩, ⟨areaIndex (0,2,4), true, (342257/1000000)⟩, ⟨areaIndex (0,4,7), true, (9801/62500)⟩, ⟨areaIndex (4,5,6), true, (44789/250000)⟩, ⟨areaIndex (0,1,6), true, (121907/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 25, [7, 107, 23], ⟨areaIndex (0,1,8), true, (66367/200000)⟩⟩, ⟨.polynomial 26, [10, 103, 97], ⟨areaIndex (2,3,4), true, (380349/1000000)⟩⟩, ⟨.polynomial 27, [105, 102, 8], ⟨areaIndex (2,4,5), true, (91289/250000)⟩⟩, ⟨.polynomial 38, [105, 25, 16], ⟨areaIndex (2,4,8), true, (44409/125000)⟩⟩, ⟨.polynomial 4, [122, 111, 32, 12, 83], ⟨areaIndex (0,3,6), true, (27499/250000)⟩⟩, ⟨.polynomial 5, [10, 112, 117, 113, 5], ⟨areaIndex (0,4,6), true, (157561/1000000)⟩⟩, ⟨.polynomial 6, [104, 98, 22, 100, 79], ⟨areaIndex (3,5,6), true, (169459/1000000)⟩⟩, ⟨.polynomial 29, [12, 102, 119, 103, 88], ⟨areaIndex (4,7,8), true, (1473/15625)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,7,8), true, (1473/15625)⟩, ⟨areaIndex (3,5,6), true, (169459/1000000)⟩, ⟨areaIndex (0,4,6), true, (157561/1000000)⟩, ⟨areaIndex (0,3,6), true, (27499/250000)⟩, ⟨areaIndex (2,4,8), true, (44409/125000)⟩, ⟨areaIndex (2,4,5), true, (91289/250000)⟩, ⟨areaIndex (2,3,4), true, (380349/1000000)⟩, ⟨areaIndex (0,1,8), true, (66367/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 30, [2, 0, 120, 95, 9], ⟨areaIndex (0,4,7), true, (78807/500000)⟩⟩, ⟨.polynomial 8, [12, 93, 118, 103, 81], ⟨areaIndex (0,5,1), true, (25241/250000)⟩⟩, ⟨.polynomial 10, [24, 105, 122, 115, 84], ⟨areaIndex (0,3,8), true, (117677/1000000)⟩⟩, ⟨.polynomial 11, [109, 10, 100, 0, 105, 123, 89], ⟨areaIndex (3,4,1), true, (458259/1000000)⟩⟩, ⟨.polynomial 31, [7, 114, 120, 10, 14, 115, 94], ⟨areaIndex (3,6,7), true, (53639/500000)⟩⟩, ⟨.polynomial 32, [121, 9, 30, 116, 120, 115, 95], ⟨areaIndex (6,7,8), true, (19677/200000)⟩⟩, ⟨.polynomial 12, [2, 114, 106, 11, 30, 115, 90], ⟨areaIndex (4,1,6), true, (99029/500000)⟩⟩, ⟨.polynomial 39, [109, 135, 5, 26, 18, 115, 95], ⟨areaIndex (2,1,6), true, (2939/31250)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,1,6), true, (2939/31250)⟩, ⟨areaIndex (4,1,6), true, (99029/500000)⟩, ⟨areaIndex (6,7,8), true, (19677/200000)⟩, ⟨areaIndex (3,6,7), true, (53639/500000)⟩, ⟨areaIndex (3,4,1), true, (458259/1000000)⟩, ⟨areaIndex (0,3,8), true, (117677/1000000)⟩, ⟨areaIndex (0,5,1), true, (25241/250000)⟩, ⟨areaIndex (0,4,7), true, (78807/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 14, [111, 23, 128, 108, 5, 1, 97], ⟨areaIndex (1,6,8), true, (118173/1000000)⟩⟩, ⟨.polynomial 33, [140, 9, 15, 34, 21, 107, 98], ⟨areaIndex (2,7,8), true, (35203/200000)⟩⟩, ⟨.polynomial 15, [13, 25, 110], ⟨areaIndex (0,3,1), true, (324903/1000000)⟩⟩, ⟨.polynomial 34, [14, 127, 6], ⟨areaIndex (0,3,7), true, (155137/500000)⟩⟩, ⟨.polynomial 16, [14, 99, 127], ⟨areaIndex (4,6,8), false, (125607/250000)⟩⟩, ⟨.polynomial 17, [12, 100, 13], ⟨areaIndex (0,7,8), false, (501103/1000000)⟩⟩, ⟨.polynomial 35, [130, 129, 8], ⟨areaIndex (0,7,8), true, (56877/200000)⟩⟩, ⟨.polynomial 36, [119, 10, 110], ⟨areaIndex (3,4,6), true, (146639/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,6), true, (146639/500000)⟩, ⟨areaIndex (0,7,8), true, (56877/200000)⟩, ⟨areaIndex (0,7,8), false, (501103/1000000)⟩, ⟨areaIndex (4,6,8), false, (125607/250000)⟩, ⟨areaIndex (0,3,7), true, (155137/500000)⟩, ⟨areaIndex (0,3,1), true, (324903/1000000)⟩, ⟨areaIndex (2,7,8), true, (35203/200000)⟩, ⟨areaIndex (1,6,8), true, (118173/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [111, 16, 10], ⟨areaIndex (4,6,8), true, (285657/1000000)⟩⟩, ⟨.polynomial 20, [144, 3], ⟨areaIndex (0,2,8), true, (28467/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [107, 122, 17, 6, 138, 121], ⟨areaIndex (4,7,8), true, (94361/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [106, 2, 134, 21, 145, 16], ⟨areaIndex (0,3,6), true, (55169/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [107, 3, 135, 22, 151, 26, 133], ⟨areaIndex (2,3,6), true, (128489/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [108, 2, 6, 20, 108], ⟨areaIndex (0,7,8), false, (250507/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [109, 3, 7, 21, 153, 28, 135], ⟨areaIndex (2,3,7), true, (50381/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 17, 138, 139, 22, 143], ⟨areaIndex (0,4,6), true, (158079/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,4,6), true, (158079/1000000)⟩, ⟨areaIndex (2,3,7), true, (50381/250000)⟩, ⟨areaIndex (0,7,8), false, (250507/500000)⟩, ⟨areaIndex (2,3,6), true, (128489/1000000)⟩, ⟨areaIndex (0,3,6), true, (55169/500000)⟩, ⟨areaIndex (4,7,8), true, (94361/1000000)⟩, ⟨areaIndex (0,2,8), true, (28467/200000)⟩, ⟨areaIndex (4,6,8), true, (285657/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [108, 25, 132, 3, 153, 13, 22], ⟨areaIndex (0,1,6), true, (123/1000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [108, 125, 17, 4, 30, 131, 122], ⟨areaIndex (4,5,6), true, (89857/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [13, 20, 7, 121, 2, 146], ⟨areaIndex (0,4,7), true, (158149/1000000)⟩⟩, ⟨.polynomial 21, [155, 3, 138], ⟨areaIndex (0,2,4), true, (344079/1000000)⟩⟩, ⟨.polynomial 22, [8, 3, 128], ⟨areaIndex (0,3,1), true, (163169/500000)⟩⟩, ⟨.polynomial 23, [9, 145, 24], ⟨areaIndex (0,3,7), true, (38827/125000)⟩⟩, ⟨.polynomial 24, [117, 6, 145], ⟨areaIndex (4,6,8), false, (50191/100000)⟩⟩, ⟨.polynomial 1, [118, 4, 12], ⟨areaIndex (0,7,8), false, (500479/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,7,8), false, (500479/1000000)⟩, ⟨areaIndex (4,6,8), false, (50191/100000)⟩, ⟨areaIndex (0,3,7), true, (38827/125000)⟩, ⟨areaIndex (0,3,1), true, (163169/500000)⟩, ⟨areaIndex (0,2,4), true, (344079/1000000)⟩, ⟨areaIndex (0,4,7), true, (158149/1000000)⟩, ⟨areaIndex (4,5,6), true, (89857/500000)⟩, ⟨areaIndex (0,1,6), true, (123/1000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [7, 147, 23], ⟨areaIndex (0,1,8), true, (334173/1000000)⟩⟩, ⟨.polynomial 26, [10, 143, 137], ⟨areaIndex (2,3,4), true, (96881/250000)⟩⟩, ⟨.polynomial 27, [145, 142, 8], ⟨areaIndex (2,4,5), true, (182857/500000)⟩⟩, ⟨.polynomial 38, [145, 25, 16], ⟨areaIndex (2,4,8), true, (22711/62500)⟩⟩, ⟨.polynomial 4, [162, 151, 33, 12, 123], ⟨areaIndex (0,3,6), true, (110419/1000000)⟩⟩, ⟨.polynomial 5, [10, 152, 157, 153, 5], ⟨areaIndex (0,4,6), true, (39587/250000)⟩⟩, ⟨.polynomial 6, [144, 138, 22, 140, 119], ⟨areaIndex (3,5,6), true, (85807/500000)⟩⟩, ⟨.polynomial 29, [12, 142, 159, 143, 128], ⟨areaIndex (4,7,8), true, (4721/50000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (4,7,8), true, (4721/50000)⟩, ⟨areaIndex (3,5,6), true, (85807/500000)⟩, ⟨areaIndex (0,4,6), true, (39587/250000)⟩, ⟨areaIndex (0,3,6), true, (110419/1000000)⟩, ⟨areaIndex (2,4,8), true, (22711/62500)⟩, ⟨areaIndex (2,4,5), true, (182857/500000)⟩, ⟨areaIndex (2,3,4), true, (96881/250000)⟩, ⟨areaIndex (0,1,8), true, (334173/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 30, [2, 0, 160, 135, 9], ⟨areaIndex (0,4,7), true, (158381/1000000)⟩⟩, ⟨.polynomial 8, [12, 133, 158, 143, 121], ⟨areaIndex (0,5,1), true, (25297/250000)⟩⟩, ⟨.polynomial 10, [24, 145, 162, 155, 124], ⟨areaIndex (0,3,8), true, (117849/1000000)⟩⟩, ⟨.polynomial 11, [149, 10, 140, 0, 145, 163, 129], ⟨areaIndex (3,4,1), true, (114757/250000)⟩⟩, ⟨.polynomial 31, [7, 154, 160, 10, 14, 155, 134], ⟨areaIndex (3,6,7), true, (108979/1000000)⟩⟩, ⟨.polynomial 32, [161, 9, 30, 156, 160, 155, 135], ⟨areaIndex (6,7,8), true, (99841/1000000)⟩⟩, ⟨.polynomial 12, [2, 154, 146, 11, 30, 155, 130], ⟨areaIndex (4,1,6), true, (49927/250000)⟩⟩, ⟨.polynomial 39, [149, 175, 5, 26, 18, 155, 135], ⟨areaIndex (2,1,6), true, (23623/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,1,6), true, (23623/250000)⟩, ⟨areaIndex (4,1,6), true, (49927/250000)⟩, ⟨areaIndex (6,7,8), true, (99841/1000000)⟩, ⟨areaIndex (3,6,7), true, (108979/1000000)⟩, ⟨areaIndex (3,4,1), true, (114757/250000)⟩, ⟨areaIndex (0,3,8), true, (117849/1000000)⟩, ⟨areaIndex (0,5,1), true, (25297/250000)⟩, ⟨areaIndex (0,4,7), true, (158381/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 14, [151, 23, 168, 148, 5, 1, 137], ⟨areaIndex (1,6,8), true, (59283/500000)⟩⟩, ⟨.polynomial 33, [180, 9, 15, 34, 21, 147, 138], ⟨areaIndex (2,7,8), true, (179889/1000000)⟩⟩, ⟨.polynomial 15, [13, 25, 150], ⟨areaIndex (0,3,1), true, (326419/1000000)⟩⟩, ⟨.polynomial 34, [14, 167, 6], ⟨areaIndex (0,3,7), true, (156199/500000)⟩⟩, ⟨.polynomial 16, [14, 139, 167], ⟨areaIndex (4,6,8), false, (501641/1000000)⟩⟩, ⟨.polynomial 17, [12, 140, 13], ⟨areaIndex (0,7,8), false, (125047/250000)⟩⟩, ⟨.polynomial 35, [170, 169, 8], ⟨areaIndex (0,7,8), true, (285841/1000000)⟩⟩, ⟨.polynomial 36, [159, 10, 150], ⟨areaIndex (3,4,6), true, (294979/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,4,6), true, (294979/1000000)⟩, ⟨areaIndex (0,7,8), true, (285841/1000000)⟩, ⟨areaIndex (0,7,8), false, (125047/250000)⟩, ⟨areaIndex (4,6,8), false, (501641/1000000)⟩, ⟨areaIndex (0,3,7), true, (156199/500000)⟩, ⟨areaIndex (0,3,1), true, (326419/1000000)⟩, ⟨areaIndex (2,7,8), true, (179889/1000000)⟩, ⟨areaIndex (1,6,8), true, (59283/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 37, [151, 16, 10], ⟨areaIndex (4,6,8), true, (287261/1000000)⟩⟩, ⟨.polynomial 20, [184, 3], ⟨areaIndex (0,2,8), true, (28517/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [147, 162, 17, 6, 178, 161], ⟨areaIndex (4,7,8), true, (47223/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [146, 2, 174, 21, 185, 16], ⟨areaIndex (0,3,6), true, (110497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [147, 3, 175, 22, 191, 26, 173], ⟨areaIndex (2,3,6), true, (4043/31250)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [148, 2, 6, 20, 148], ⟨areaIndex (0,7,8), false, (250081/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [149, 3, 7, 21, 193, 28, 175], ⟨areaIndex (2,3,7), true, (204803/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 17, 178, 179, 22, 183], ⟨areaIndex (0,4,6), true, (158491/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,6), true, (158491/1000000)⟩, ⟨areaIndex (2,3,7), true, (204803/1000000)⟩, ⟨areaIndex (0,7,8), false, (250081/500000)⟩, ⟨areaIndex (2,3,6), true, (4043/31250)⟩, ⟨areaIndex (0,3,6), true, (110497/1000000)⟩, ⟨areaIndex (4,7,8), true, (47223/500000)⟩, ⟨areaIndex (0,2,8), true, (28517/200000)⟩, ⟨areaIndex (4,6,8), true, (287261/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [148, 25, 172, 3, 193, 13, 22], ⟨areaIndex (0,1,6), true, (24647/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [148, 165, 17, 4, 30, 171, 162], ⟨areaIndex (4,5,6), true, (89949/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [13, 20, 7, 161, 2, 186], ⟨areaIndex (0,4,7), true, (158501/1000000)⟩⟩, ⟨.polynomial 21, [195, 3, 178], ⟨areaIndex (0,2,4), true, (344491/1000000)⟩⟩, ⟨.polynomial 22, [8, 3, 168], ⟨areaIndex (0,3,1), true, (81683/250000)⟩⟩, ⟨.polynomial 23, [9, 185, 24], ⟨areaIndex (0,3,7), true, (78119/250000)⟩⟩, ⟨.polynomial 24, [157, 6, 185], ⟨areaIndex (4,6,8), false, (250749/500000)⟩⟩, ⟨.polynomial 1, [158, 4, 12], ⟨areaIndex (0,7,8), false, (250021/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,7,8), false, (250021/500000)⟩, ⟨areaIndex (4,6,8), false, (250749/500000)⟩, ⟨areaIndex (0,3,7), true, (78119/250000)⟩, ⟨areaIndex (0,3,1), true, (81683/250000)⟩, ⟨areaIndex (0,2,4), true, (344491/1000000)⟩, ⟨areaIndex (0,4,7), true, (158501/1000000)⟩, ⟨areaIndex (4,5,6), true, (89949/500000)⟩, ⟨areaIndex (0,1,6), true, (24647/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 25, [7, 187, 23], ⟨areaIndex (0,1,8), true, (334801/1000000)⟩⟩, ⟨.polynomial 26, [10, 183, 177], ⟨areaIndex (2,3,4), true, (390803/1000000)⟩⟩, ⟨.polynomial 27, [185, 182, 8], ⟨areaIndex (2,4,5), true, (182949/500000)⟩⟩, ⟨.polynomial 38, [185, 25, 16], ⟨areaIndex (2,4,8), true, (73467/200000)⟩⟩, ⟨.polynomial 4, [202, 191, 33, 12, 163], ⟨areaIndex (0,3,6), true, (110519/1000000)⟩⟩, ⟨.polynomial 5, [10, 192, 197, 193, 5], ⟨areaIndex (0,4,6), true, (158551/1000000)⟩⟩, ⟨.polynomial 6, [184, 178, 22, 180, 159], ⟨areaIndex (3,5,6), true, (86219/500000)⟩⟩, ⟨.polynomial 29, [12, 182, 199, 183, 168], ⟨areaIndex (4,7,8), true, (94459/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,7,8), true, (94459/1000000)⟩, ⟨areaIndex (3,5,6), true, (86219/500000)⟩, ⟨areaIndex (0,4,6), true, (158551/1000000)⟩, ⟨areaIndex (0,3,6), true, (110519/1000000)⟩, ⟨areaIndex (2,4,8), true, (73467/200000)⟩, ⟨areaIndex (2,4,5), true, (182949/500000)⟩, ⟨areaIndex (2,3,4), true, (390803/1000000)⟩, ⟨areaIndex (0,1,8), true, (334801/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 30, [2, 0, 200, 175, 9], ⟨areaIndex (0,4,7), true, (79281/500000)⟩⟩, ⟨.polynomial 8, [12, 173, 198, 183, 161], ⟨areaIndex (0,5,1), true, (101241/1000000)⟩⟩, ⟨.polynomial 10, [24, 185, 202, 195, 164], ⟨areaIndex (0,3,8), true, (29471/250000)⟩⟩, ⟨.polynomial 11, [189, 10, 180, 0, 185, 203, 169], ⟨areaIndex (3,4,1), true, (459233/1000000)⟩⟩, ⟨.polynomial 31, [7, 194, 200, 10, 14, 195, 174], ⟨areaIndex (3,6,7), true, (21937/200000)⟩⟩, ⟨.polynomial 32, [201, 9, 30, 196, 200, 195, 175], ⟨areaIndex (6,7,8), true, (100571/1000000)⟩⟩, ⟨.polynomial 12, [2, 194, 186, 11, 30, 195, 170], ⟨areaIndex (4,1,6), true, (200323/1000000)⟩⟩, ⟨.polynomial 39, [189, 215, 5, 26, 18, 195, 175], ⟨areaIndex (2,1,6), true, (23661/250000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,1,6), true, (23661/250000)⟩, ⟨areaIndex (4,1,6), true, (200323/1000000)⟩, ⟨areaIndex (6,7,8), true, (100571/1000000)⟩, ⟨areaIndex (3,6,7), true, (21937/200000)⟩, ⟨areaIndex (3,4,1), true, (459233/1000000)⟩, ⟨areaIndex (0,3,8), true, (29471/250000)⟩, ⟨areaIndex (0,5,1), true, (101241/1000000)⟩, ⟨areaIndex (0,4,7), true, (79281/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 14, [191, 23, 208, 188, 5, 1, 177], ⟨areaIndex (1,6,8), true, (118687/1000000)⟩⟩, ⟨.polynomial 33, [220, 9, 15, 34, 21, 187, 178], ⟨areaIndex (2,7,8), true, (5679/31250)⟩⟩, ⟨.polynomial 15, [13, 25, 190], ⟨areaIndex (0,3,1), true, (163377/500000)⟩⟩, ⟨.polynomial 34, [14, 207, 6], ⟨areaIndex (0,3,7), true, (78301/250000)⟩⟩, ⟨.polynomial 16, [14, 179, 207], ⟨areaIndex (4,6,8), false, (250719/500000)⟩⟩, ⟨.polynomial 17, [12, 180, 13], ⟨areaIndex (0,7,8), false, (7812/15625)⟩⟩, ⟨.polynomial 35, [210, 209, 8], ⟨areaIndex (0,7,8), true, (286571/1000000)⟩⟩, ⟨.polynomial 36, [199, 10, 190], ⟨areaIndex (3,4,6), true, (59137/200000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,4,6), true, (59137/200000)⟩, ⟨areaIndex (0,7,8), true, (286571/1000000)⟩, ⟨areaIndex (0,7,8), false, (7812/15625)⟩, ⟨areaIndex (4,6,8), false, (250719/500000)⟩, ⟨areaIndex (0,3,7), true, (78301/250000)⟩, ⟨areaIndex (0,3,1), true, (163377/500000)⟩, ⟨areaIndex (2,7,8), true, (5679/31250)⟩, ⟨areaIndex (1,6,8), true, (118687/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [191, 16, 10], ⟨areaIndex (4,6,8), true, (28803/100000)⟩⟩, ⟨.polynomial 20, [224, 3], ⟨areaIndex (0,2,8), true, (28529/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [187, 202, 17, 6, 218, 201], ⟨areaIndex (4,7,8), true, (47233/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [186, 2, 214, 21, 225, 16], ⟨areaIndex (0,3,6), true, (13817/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [187, 3, 215, 22, 231, 26, 213], ⟨areaIndex (2,3,6), true, (129781/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [188, 2, 6, 20, 188], ⟨areaIndex (0,7,8), false, (499961/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [189, 3, 7, 21, 233, 28, 215], ⟨areaIndex (2,3,7), true, (206337/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 17, 218, 219, 22, 223], ⟨areaIndex (0,4,6), true, (39647/250000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,6), true, (39647/250000)⟩, ⟨areaIndex (2,3,7), true, (206337/1000000)⟩, ⟨areaIndex (0,7,8), false, (499961/1000000)⟩, ⟨areaIndex (2,3,6), true, (129781/1000000)⟩, ⟨areaIndex (0,3,6), true, (13817/125000)⟩, ⟨areaIndex (4,7,8), true, (47233/500000)⟩, ⟨areaIndex (0,2,8), true, (28529/200000)⟩, ⟨areaIndex (4,6,8), true, (28803/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [188, 25, 212, 3, 233, 13, 22], ⟨areaIndex (0,1,6), true, (12329/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [188, 205, 17, 4, 30, 211, 202], ⟨areaIndex (4,5,6), true, (179959/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [13, 20, 7, 201, 2, 226], ⟨areaIndex (0,4,7), true, (15859/100000)⟩⟩, ⟨.polynomial 21, [235, 3, 218], ⟨areaIndex (0,2,4), true, (86147/250000)⟩⟩, ⟨.polynomial 22, [8, 3, 208], ⟨areaIndex (0,3,1), true, (163413/500000)⟩⟩, ⟨.polynomial 23, [9, 225, 24], ⟨areaIndex (0,3,7), true, (313221/1000000)⟩⟩, ⟨.polynomial 24, [197, 6, 225], ⟨areaIndex (4,6,8), false, (501401/1000000)⟩⟩, ⟨.polynomial 1, [198, 4, 12], ⟨areaIndex (0,7,8), false, (499933/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,7,8), false, (499933/1000000)⟩, ⟨areaIndex (4,6,8), false, (501401/1000000)⟩, ⟨areaIndex (0,3,7), true, (313221/1000000)⟩, ⟨areaIndex (0,3,1), true, (163413/500000)⟩, ⟨areaIndex (0,2,4), true, (86147/250000)⟩, ⟨areaIndex (0,4,7), true, (15859/100000)⟩, ⟨areaIndex (4,5,6), true, (179959/1000000)⟩, ⟨areaIndex (0,1,6), true, (12329/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [7, 227, 23], ⟨areaIndex (0,1,8), true, (334977/1000000)⟩⟩, ⟨.polynomial 26, [10, 223, 217], ⟨areaIndex (2,3,4), true, (392337/1000000)⟩⟩, ⟨.polynomial 27, [225, 222, 8], ⟨areaIndex (2,4,5), true, (365959/1000000)⟩⟩, ⟨.polynomial 38, [225, 25, 16], ⟨areaIndex (2,4,8), true, (184597/500000)⟩⟩, ⟨.polynomial 4, [242, 231, 33, 12, 203], ⟨areaIndex (0,3,6), true, (55271/500000)⟩⟩, ⟨.polynomial 5, [10, 232, 237, 233, 5], ⟨areaIndex (0,4,6), true, (79301/500000)⟩⟩, ⟨.polynomial 6, [224, 218, 22, 220, 199], ⟨areaIndex (3,5,6), true, (8639/50000)⟩⟩, ⟨.polynomial 29, [12, 222, 239, 223, 208], ⟨areaIndex (4,7,8), true, (94469/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,7,8), true, (94469/1000000)⟩, ⟨areaIndex (3,5,6), true, (8639/50000)⟩, ⟨areaIndex (0,4,6), true, (79301/500000)⟩, ⟨areaIndex (0,3,6), true, (55271/500000)⟩, ⟨areaIndex (2,4,8), true, (184597/500000)⟩, ⟨areaIndex (2,4,5), true, (365959/1000000)⟩, ⟨areaIndex (2,3,4), true, (392337/1000000)⟩, ⟨areaIndex (0,1,8), true, (334977/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [2, 0, 240, 215, 9], ⟨areaIndex (0,4,7), true, (31721/200000)⟩⟩, ⟨.polynomial 8, [12, 213, 238, 223, 201], ⟨areaIndex (0,5,1), true, (50627/500000)⟩⟩, ⟨.polynomial 10, [24, 225, 242, 235, 204], ⟨areaIndex (0,3,8), true, (29473/250000)⟩⟩, ⟨.polynomial 11, [229, 10, 220, 0, 225, 243, 209], ⟨areaIndex (3,4,1), true, (45929/100000)⟩⟩, ⟨.polynomial 31, [7, 234, 240, 10, 14, 235, 214], ⟨areaIndex (3,6,7), true, (27499/250000)⟩⟩, ⟨.polynomial 32, [241, 9, 30, 236, 240, 235, 215], ⟨areaIndex (6,7,8), true, (2523/25000)⟩⟩, ⟨.polynomial 12, [2, 234, 226, 11, 30, 235, 210], ⟨areaIndex (4,1,6), true, (200573/1000000)⟩⟩, ⟨.polynomial 39, [229, 255, 5, 26, 18, 235, 215], ⟨areaIndex (2,1,6), true, (47351/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,1,6), true, (47351/500000)⟩, ⟨areaIndex (4,1,6), true, (200573/1000000)⟩, ⟨areaIndex (6,7,8), true, (2523/25000)⟩, ⟨areaIndex (3,6,7), true, (27499/250000)⟩, ⟨areaIndex (3,4,1), true, (45929/100000)⟩, ⟨areaIndex (0,3,8), true, (29473/250000)⟩, ⟨areaIndex (0,5,1), true, (50627/500000)⟩, ⟨areaIndex (0,4,7), true, (31721/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 14, [231, 23, 248, 228, 5, 1, 217], ⟨areaIndex (1,6,8), true, (11873/100000)⟩⟩, ⟨.polynomial 33, [260, 9, 15, 34, 21, 227, 218], ⟨areaIndex (2,7,8), true, (182603/1000000)⟩⟩, ⟨.polynomial 15, [13, 25, 230], ⟨areaIndex (0,3,1), true, (20427/62500)⟩⟩, ⟨.polynomial 34, [14, 247, 6], ⟨areaIndex (0,3,7), true, (156769/500000)⟩⟩, ⟨.polynomial 16, [14, 219, 247], ⟨areaIndex (4,6,8), false, (501387/1000000)⟩⟩, ⟨.polynomial 17, [12, 220, 13], ⟨areaIndex (0,7,8), false, (99983/200000)⟩⟩, ⟨.polynomial 35, [250, 249, 8], ⟨areaIndex (0,7,8), true, (7173/25000)⟩⟩, ⟨.polynomial 36, [239, 10, 230], ⟨areaIndex (3,4,6), true, (73999/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,4,6), true, (73999/250000)⟩, ⟨areaIndex (0,7,8), true, (7173/25000)⟩, ⟨areaIndex (0,7,8), false, (99983/200000)⟩, ⟨areaIndex (4,6,8), false, (501387/1000000)⟩, ⟨areaIndex (0,3,7), true, (156769/500000)⟩, ⟨areaIndex (0,3,1), true, (20427/62500)⟩, ⟨areaIndex (2,7,8), true, (182603/1000000)⟩, ⟨areaIndex (1,6,8), true, (11873/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [231, 16, 10], ⟨areaIndex (4,6,8), true, (288389/1000000)⟩⟩, ⟨.polynomial 20, [264, 3], ⟨areaIndex (0,2,8), true, (142659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [227, 242, 17, 6, 258, 241], ⟨areaIndex (4,7,8), true, (9447/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [226, 2, 254, 21, 265, 16], ⟨areaIndex (0,3,6), true, (55273/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [227, 3, 255, 22, 271, 26, 253], ⟨areaIndex (2,3,6), true, (12997/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [228, 2, 6, 20, 228], ⟨areaIndex (0,7,8), false, (249957/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [229, 3, 7, 21, 273, 28, 255], ⟨areaIndex (2,3,7), true, (207059/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 17, 258, 259, 22, 263], ⟨areaIndex (0,4,6), true, (158611/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,4,6), true, (158611/1000000)⟩, ⟨areaIndex (2,3,7), true, (207059/1000000)⟩, ⟨areaIndex (0,7,8), false, (249957/500000)⟩, ⟨areaIndex (2,3,6), true, (12997/100000)⟩, ⟨areaIndex (0,3,6), true, (55273/500000)⟩, ⟨areaIndex (4,7,8), true, (9447/100000)⟩, ⟨areaIndex (0,2,8), true, (142659/1000000)⟩, ⟨areaIndex (4,6,8), true, (288389/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [228, 25, 252, 3, 273, 13, 22], ⟨areaIndex (0,1,6), true, (15413/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [228, 245, 17, 4, 30, 251, 242], ⟨areaIndex (4,5,6), true, (89991/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [13, 20, 7, 241, 2, 266], ⟨areaIndex (0,4,7), true, (158611/1000000)⟩⟩, ⟨.polynomial 21, [275, 3, 258], ⟨areaIndex (0,2,4), true, (344611/1000000)⟩⟩, ⟨.polynomial 22, [8, 3, 248], ⟨areaIndex (0,3,1), true, (6537/20000)⟩⟩, ⟨.polynomial 23, [9, 265, 24], ⟨areaIndex (0,3,7), true, (156771/500000)⟩⟩, ⟨.polynomial 24, [237, 6, 265], ⟨areaIndex (4,6,8), false, (250689/500000)⟩⟩, ⟨.polynomial 1, [238, 4, 12], ⟨areaIndex (0,7,8), false, (124977/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,7,8), false, (124977/250000)⟩, ⟨areaIndex (4,6,8), false, (250689/500000)⟩, ⟨areaIndex (0,3,7), true, (156771/500000)⟩, ⟨areaIndex (0,3,1), true, (6537/20000)⟩, ⟨areaIndex (0,2,4), true, (344611/1000000)⟩, ⟨areaIndex (0,4,7), true, (158611/1000000)⟩, ⟨areaIndex (4,5,6), true, (89991/500000)⟩, ⟨areaIndex (0,1,6), true, (15413/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 25, [7, 267, 23], ⟨areaIndex (0,1,8), true, (167517/500000)⟩⟩, ⟨.polynomial 26, [10, 263, 257], ⟨areaIndex (2,3,4), true, (393059/1000000)⟩⟩, ⟨.polynomial 27, [265, 262, 8], ⟨areaIndex (2,4,5), true, (182991/500000)⟩⟩, ⟨.polynomial 38, [265, 25, 16], ⟨areaIndex (2,4,8), true, (370073/1000000)⟩⟩, ⟨.polynomial 4, [282, 271, 33, 12, 243], ⟨areaIndex (0,3,6), true, (110547/1000000)⟩⟩, ⟨.polynomial 5, [10, 272, 277, 273, 5], ⟨areaIndex (0,4,6), true, (79307/500000)⟩⟩, ⟨.polynomial 6, [264, 258, 22, 260, 239], ⟨areaIndex (3,5,6), true, (172931/1000000)⟩⟩, ⟨.polynomial 29, [12, 262, 279, 263, 248], ⟨areaIndex (4,7,8), true, (94471/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,7,8), true, (94471/1000000)⟩, ⟨areaIndex (3,5,6), true, (172931/1000000)⟩, ⟨areaIndex (0,4,6), true, (79307/500000)⟩, ⟨areaIndex (0,3,6), true, (110547/1000000)⟩, ⟨areaIndex (2,4,8), true, (370073/1000000)⟩, ⟨areaIndex (2,4,5), true, (182991/500000)⟩, ⟨areaIndex (2,3,4), true, (393059/1000000)⟩, ⟨areaIndex (0,1,8), true, (167517/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 30, [2, 0, 280, 255, 9], ⟨areaIndex (0,4,7), true, (31723/200000)⟩⟩, ⟨.polynomial 8, [12, 253, 278, 263, 241], ⟨areaIndex (0,5,1), true, (101257/1000000)⟩⟩, ⟨.polynomial 10, [24, 265, 282, 275, 244], ⟨areaIndex (0,3,8), true, (58947/500000)⟩⟩, ⟨.polynomial 11, [269, 10, 260, 0, 265, 283, 249], ⟨areaIndex (3,4,1), true, (114827/250000)⟩⟩, ⟨.polynomial 31, [7, 274, 280, 10, 14, 275, 254], ⟨areaIndex (3,6,7), true, (110137/1000000)⟩⟩, ⟨.polynomial 32, [281, 9, 30, 276, 280, 275, 255], ⟨areaIndex (6,7,8), true, (50543/500000)⟩⟩, ⟨.polynomial 12, [2, 274, 266, 11, 30, 275, 250], ⟨areaIndex (4,1,6), true, (100341/500000)⟩⟩, ⟨.polynomial 39, [269, 295, 5, 26, 18, 275, 255], ⟨areaIndex (2,1,6), true, (94727/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,1,6), true, (94727/1000000)⟩, ⟨areaIndex (4,1,6), true, (100341/500000)⟩, ⟨areaIndex (6,7,8), true, (50543/500000)⟩, ⟨areaIndex (3,6,7), true, (110137/1000000)⟩, ⟨areaIndex (3,4,1), true, (114827/250000)⟩, ⟨areaIndex (0,3,8), true, (58947/500000)⟩, ⟨areaIndex (0,5,1), true, (101257/1000000)⟩, ⟨areaIndex (0,4,7), true, (31723/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 14, [271, 23, 288, 268, 5, 1, 257], ⟨areaIndex (1,6,8), true, (118747/1000000)⟩⟩, ⟨.polynomial 33, [300, 9, 15, 34, 21, 267, 258], ⟨areaIndex (2,7,8), true, (22877/125000)⟩⟩, ⟨.polynomial 15, [13, 25, 270], ⟨areaIndex (0,3,1), true, (326851/1000000)⟩⟩, ⟨.polynomial 34, [14, 287, 6], ⟨areaIndex (0,3,7), true, (78421/250000)⟩⟩, ⟨.polynomial 16, [14, 259, 287], ⟨areaIndex (4,6,8), false, (4011/8000)⟩⟩, ⟨.polynomial 17, [12, 260, 13], ⟨areaIndex (0,7,8), false, (499903/1000000)⟩⟩, ⟨.polynomial 35, [290, 289, 8], ⟨areaIndex (0,7,8), true, (143543/500000)⟩⟩, ⟨.polynomial 36, [279, 10, 270], ⟨areaIndex (3,4,6), true, (296137/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,4,6), true, (296137/1000000)⟩, ⟨areaIndex (0,7,8), true, (143543/500000)⟩, ⟨areaIndex (0,7,8), false, (499903/1000000)⟩, ⟨areaIndex (4,6,8), false, (4011/8000)⟩, ⟨areaIndex (0,3,7), true, (78421/250000)⟩, ⟨areaIndex (0,3,1), true, (326851/1000000)⟩, ⟨areaIndex (2,7,8), true, (22877/125000)⟩, ⟨areaIndex (1,6,8), true, (118747/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 37, [271, 16, 10], ⟨areaIndex (4,6,8), true, (288557/1000000)⟩⟩, ⟨.polynomial 20, [304, 3], ⟨areaIndex (0,2,8), true, (71331/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [267, 282, 17, 6, 298, 281], ⟨areaIndex (4,7,8), true, (11809/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [266, 2, 294, 21, 305, 16], ⟨areaIndex (0,3,6), true, (27637/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [267, 3, 295, 22, 311, 26, 293], ⟨areaIndex (2,3,6), true, (130059/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [268, 2, 6, 20, 268], ⟨areaIndex (0,7,8), false, (249951/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [269, 3, 7, 21, 313, 28, 295], ⟨areaIndex (2,3,7), true, (207401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 17, 298, 299, 22, 303], ⟨areaIndex (0,4,6), true, (158617/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,4,6), true, (158617/1000000)⟩, ⟨areaIndex (2,3,7), true, (207401/1000000)⟩, ⟨areaIndex (0,7,8), false, (249951/500000)⟩, ⟨areaIndex (2,3,6), true, (130059/1000000)⟩, ⟨areaIndex (0,3,6), true, (27637/250000)⟩, ⟨areaIndex (4,7,8), true, (11809/125000)⟩, ⟨areaIndex (0,2,8), true, (71331/500000)⟩, ⟨areaIndex (4,6,8), true, (288557/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [268, 25, 292, 3, 313, 13, 22], ⟨areaIndex (0,1,6), true, (30827/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [268, 285, 17, 4, 30, 291, 282], ⟨areaIndex (4,5,6), true, (179991/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [13, 20, 7, 281, 2, 306], ⟨areaIndex (0,4,7), true, (158617/1000000)⟩⟩, ⟨.polynomial 21, [315, 3, 298], ⟨areaIndex (0,2,4), true, (344617/1000000)⟩⟩, ⟨.polynomial 22, [8, 3, 288], ⟨areaIndex (0,3,1), true, (40857/125000)⟩⟩, ⟨.polynomial 23, [9, 305, 24], ⟨areaIndex (0,3,7), true, (62737/200000)⟩⟩, ⟨.polynomial 24, [277, 6, 305], ⟨areaIndex (4,6,8), false, (125343/250000)⟩⟩, ⟨.polynomial 1, [278, 4, 12], ⟨areaIndex (0,7,8), false, (4999/10000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,7,8), false, (4999/10000)⟩, ⟨areaIndex (4,6,8), false, (125343/250000)⟩, ⟨areaIndex (0,3,7), true, (62737/200000)⟩, ⟨areaIndex (0,3,1), true, (40857/125000)⟩, ⟨areaIndex (0,2,4), true, (344617/1000000)⟩, ⟨areaIndex (0,4,7), true, (158617/1000000)⟩, ⟨areaIndex (4,5,6), true, (179991/1000000)⟩, ⟨areaIndex (0,1,6), true, (30827/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 25, [7, 307, 23], ⟨areaIndex (0,1,8), true, (67011/200000)⟩⟩, ⟨.polynomial 26, [10, 303, 297], ⟨areaIndex (2,3,4), true, (393401/1000000)⟩⟩, ⟨.polynomial 27, [305, 302, 8], ⟨areaIndex (2,4,5), true, (365991/1000000)⟩⟩, ⟨.polynomial 38, [305, 25, 16], ⟨areaIndex (2,4,8), true, (46311/125000)⟩⟩, ⟨.polynomial 5, [9, 311, 316, 312, 4], ⟨areaIndex (0,4,6), true, (79309/500000)⟩⟩, ⟨.polynomial 6, [303, 297, 21, 299, 278], ⟨areaIndex (3,5,6), true, (172999/1000000)⟩⟩, ⟨.polynomial 30, [1, 19, 318, 293, 7], ⟨areaIndex (0,4,7), true, (79309/500000)⟩⟩, ⟨.polynomial 8, [10, 291, 316, 301, 279], ⟨areaIndex (0,5,1), true, (50629/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,5,1), true, (50629/500000)⟩, ⟨areaIndex (0,4,7), true, (79309/500000)⟩, ⟨areaIndex (3,5,6), true, (172999/1000000)⟩, ⟨areaIndex (0,4,6), true, (79309/500000)⟩, ⟨areaIndex (2,4,8), true, (46311/125000)⟩, ⟨areaIndex (2,4,5), true, (365991/1000000)⟩, ⟨areaIndex (2,3,4), true, (393401/1000000)⟩, ⟨areaIndex (0,1,8), true, (67011/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 10, [22, 303, 320, 313, 282], ⟨areaIndex (0,3,8), true, (23579/200000)⟩⟩, ⟨.polynomial 11, [307, 8, 298, 0, 303, 321, 287], ⟨areaIndex (3,4,1), true, (91863/200000)⟩⟩, ⟨.polynomial 31, [22, 312, 318, 8, 12, 313, 292], ⟨areaIndex (3,6,7), true, (55101/500000)⟩⟩, ⟨.polynomial 32, [319, 7, 28, 314, 318, 313, 293], ⟨areaIndex (6,7,8), true, (25291/250000)⟩⟩, ⟨.polynomial 12, [2, 312, 304, 9, 28, 313, 288], ⟨areaIndex (4,1,6), true, (200731/1000000)⟩⟩, ⟨.polynomial 39, [307, 333, 5, 24, 16, 313, 293], ⟨areaIndex (2,1,6), true, (47369/500000)⟩⟩, ⟨.polynomial 14, [309, 21, 326, 306, 5, 1, 295], ⟨areaIndex (1,6,8), true, (23751/200000)⟩⟩, ⟨.polynomial 33, [338, 28, 13, 32, 19, 305, 296], ⟨areaIndex (2,7,8), true, (183211/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,7,8), true, (183211/1000000)⟩, ⟨areaIndex (1,6,8), true, (23751/200000)⟩, ⟨areaIndex (2,1,6), true, (47369/500000)⟩, ⟨areaIndex (4,1,6), true, (200731/1000000)⟩, ⟨areaIndex (6,7,8), true, (25291/250000)⟩, ⟨areaIndex (3,6,7), true, (55101/500000)⟩, ⟨areaIndex (3,4,1), true, (91863/200000)⟩, ⟨areaIndex (0,3,8), true, (23579/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 40, [336, 11, 319], ⟨areaIndex (0,2,4), true, (172309/500000)⟩⟩, ⟨.polynomial 16, [12, 296, 324], ⟨areaIndex (4,6,8), false, (501371/1000000)⟩⟩, ⟨.polynomial 35, [326, 325, 6], ⟨areaIndex (0,7,8), true, (71791/250000)⟩⟩, ⟨.polynomial 41, [321, 3, 32], ⟨areaIndex (2,4,8), true, (370683/1000000)⟩⟩, ⟨.polynomial 36, [316, 9, 307], ⟨areaIndex (3,4,6), true, (148101/500000)⟩⟩, ⟨.polynomial 37, [308, 34, 9], ⟨areaIndex (4,6,8), true, (72159/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [301, 0, 329, 17, 340, 13], ⟨areaIndex (0,3,6), true, (110549/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [302, 1, 330, 18, 346, 21, 328], ⟨areaIndex (2,3,6), true, (130101/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,3,6), true, (130101/1000000)⟩, ⟨areaIndex (0,3,6), true, (110549/1000000)⟩, ⟨areaIndex (4,6,8), true, (72159/250000)⟩, ⟨areaIndex (3,4,6), true, (148101/500000)⟩, ⟨areaIndex (2,4,8), true, (370683/1000000)⟩, ⟨areaIndex (0,7,8), true, (71791/250000)⟩, ⟨areaIndex (4,6,8), false, (501371/1000000)⟩, ⟨areaIndex (0,2,4), true, (172309/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [303, 37, 5, 17, 347, 22, 329], ⟨areaIndex (2,3,7), true, (103781/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [301, 19, 325, 1, 346, 28, 17], ⟨areaIndex (0,1,6), true, (123309/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [301, 318, 12, 2, 23, 324, 315], ⟨areaIndex (4,5,6), true, (35999/200000)⟩⟩, ⟨.polynomial 22, [4, 1, 319], ⟨areaIndex (0,3,1), true, (163429/500000)⟩⟩, ⟨.polynomial 23, [5, 336, 17], ⟨areaIndex (0,3,7), true, (313751/1000000)⟩⟩, ⟨.polynomial 25, [3, 336, 14], ⟨areaIndex (0,1,8), true, (41883/125000)⟩⟩, ⟨.polynomial 26, [5, 332, 326], ⟨areaIndex (2,3,4), true, (196781/500000)⟩⟩, ⟨.polynomial 27, [334, 331, 4], ⟨areaIndex (2,4,5), true, (73199/200000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,4,5), true, (73199/200000)⟩, ⟨areaIndex (2,3,4), true, (196781/500000)⟩, ⟨areaIndex (0,1,8), true, (41883/125000)⟩, ⟨areaIndex (0,3,7), true, (313751/1000000)⟩, ⟨areaIndex (0,3,1), true, (163429/500000)⟩, ⟨areaIndex (4,5,6), true, (35999/200000)⟩, ⟨areaIndex (0,1,6), true, (123309/1000000)⟩, ⟨areaIndex (2,3,7), true, (103781/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 6, [330, 324, 11, 326, 305], ⟨areaIndex (3,5,6), true, (17303/100000)⟩⟩, ⟨.polynomial 11, [331, 3, 322, 24, 327, 345, 311], ⟨areaIndex (3,4,1), true, (229659/500000)⟩⟩, ⟨.polynomial 31, [11, 336, 342, 3, 5, 337, 316], ⟨areaIndex (3,6,7), true, (110233/1000000)⟩⟩, ⟨.polynomial 32, [343, 15, 16, 338, 342, 337, 317], ⟨areaIndex (6,7,8), true, (101201/1000000)⟩⟩, ⟨.polynomial 12, [2, 336, 328, 4, 15, 337, 312], ⟨areaIndex (4,1,6), true, (100377/500000)⟩⟩, ⟨.polynomial 39, [331, 357, 29, 13, 9, 337, 317], ⟨areaIndex (2,1,6), true, (94743/1000000)⟩⟩, ⟨.polynomial 14, [333, 12, 350, 330, 29, 1, 319], ⟨areaIndex (1,6,8), true, (59379/500000)⟩⟩, ⟨.polynomial 33, [362, 52, 8, 20, 22, 329, 320], ⟨areaIndex (2,7,8), true, (183303/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,7,8), true, (183303/1000000)⟩, ⟨areaIndex (1,6,8), true, (59379/500000)⟩, ⟨areaIndex (2,1,6), true, (94743/1000000)⟩, ⟨areaIndex (4,1,6), true, (100377/500000)⟩, ⟨areaIndex (6,7,8), true, (101201/1000000)⟩, ⟨areaIndex (3,6,7), true, (110233/1000000)⟩, ⟨areaIndex (3,4,1), true, (229659/500000)⟩, ⟨areaIndex (3,5,6), true, (17303/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 34, [17, 348, 5], ⟨areaIndex (0,3,7), true, (156891/500000)⟩⟩, ⟨.polynomial 35, [349, 348, 5], ⟨areaIndex (0,7,8), true, (287201/1000000)⟩⟩, ⟨.polynomial 41, [344, 2, 55], ⟨areaIndex (2,4,8), true, (14831/40000)⟩⟩, ⟨.polynomial 36, [339, 8, 330], ⟨areaIndex (3,4,6), true, (296233/1000000)⟩⟩, ⟨.polynomial 37, [331, 57, 8], ⟨areaIndex (4,6,8), true, (288673/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [324, 0, 352, 40, 368, 14, 350], ⟨areaIndex (2,3,6), true, (130121/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [325, 59, 4, 39, 369, 15, 351], ⟨areaIndex (2,3,7), true, (103819/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [323, 14, 347, 1, 368, 19, 39], ⟨areaIndex (0,1,6), true, (12331/100000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,1,6), true, (12331/100000)⟩, ⟨areaIndex (2,3,7), true, (103819/500000)⟩, ⟨areaIndex (2,3,6), true, (130121/1000000)⟩, ⟨areaIndex (4,6,8), true, (288673/1000000)⟩, ⟨areaIndex (3,4,6), true, (296233/1000000)⟩, ⟨areaIndex (2,4,8), true, (14831/40000)⟩, ⟨areaIndex (0,7,8), true, (287201/1000000)⟩, ⟨areaIndex (0,3,7), true, (156891/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [323, 340, 10, 2, 16, 346, 337], ⟨areaIndex (4,5,6), true, (44999/250000)⟩⟩, ⟨.polynomial 22, [26, 1, 341], ⟨areaIndex (0,3,1), true, (326859/1000000)⟩⟩, ⟨.polynomial 25, [2, 357, 11], ⟨areaIndex (0,1,8), true, (83767/250000)⟩⟩, ⟨.polynomial 26, [4, 353, 347], ⟨areaIndex (2,3,4), true, (196819/500000)⟩⟩, ⟨.polynomial 27, [355, 352, 3], ⟨areaIndex (2,4,5), true, (91499/250000)⟩⟩, ⟨.polynomial 8, [3, 337, 362, 347, 325], ⟨areaIndex (0,5,1), true, (101259/1000000)⟩⟩, ⟨.polynomial 11, [352, 3, 343, 45, 348, 366, 332], ⟨areaIndex (3,4,1), true, (459319/1000000)⟩⟩, ⟨.polynomial 31, [32, 357, 363, 3, 14, 358, 337], ⟨areaIndex (3,6,7), true, (110247/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,6,7), true, (110247/1000000)⟩, ⟨areaIndex (3,4,1), true, (459319/1000000)⟩, ⟨areaIndex (0,5,1), true, (101259/1000000)⟩, ⟨areaIndex (2,4,5), true, (91499/250000)⟩, ⟨areaIndex (2,3,4), true, (196819/500000)⟩, ⟨areaIndex (0,1,8), true, (83767/250000)⟩, ⟨areaIndex (0,3,1), true, (326859/1000000)⟩, ⟨areaIndex (4,5,6), true, (44999/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 32, [364, 13, 14, 359, 363, 358, 338], ⟨areaIndex (6,7,8), true, (50609/500000)⟩⟩, ⟨.polynomial 12, [2, 357, 349, 4, 13, 358, 333], ⟨areaIndex (4,1,6), true, (50191/250000)⟩⟩, ⟨.polynomial 39, [352, 378, 4, 12, 8, 358, 338], ⟨areaIndex (2,1,6), true, (47373/500000)⟩⟩, ⟨.polynomial 14, [354, 11, 371, 351, 50, 1, 340], ⟨areaIndex (1,6,8), true, (2969/25000)⟩⟩, ⟨.polynomial 34, [37, 368, 4], ⟨areaIndex (0,3,7), true, (78449/250000)⟩⟩, ⟨.polynomial 35, [369, 368, 4], ⟨areaIndex (0,7,8), true, (143609/500000)⟩⟩, ⟨.polynomial 37, [349, 44, 5], ⟨areaIndex (4,7,8), false, (307153/1000000)⟩⟩, ⟨.polynomial 37, [350, 76, 6], ⟨areaIndex (4,6,8), true, (28869/100000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (4,6,8), true, (28869/100000)⟩, ⟨areaIndex (4,7,8), false, (307153/1000000)⟩, ⟨areaIndex (0,7,8), true, (143609/500000)⟩, ⟨areaIndex (0,3,7), true, (78449/250000)⟩, ⟨areaIndex (1,6,8), true, (2969/25000)⟩, ⟨areaIndex (2,1,6), true, (47373/500000)⟩, ⟨areaIndex (4,1,6), true, (50191/250000)⟩, ⟨areaIndex (6,7,8), true, (50609/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 42, [12], ⟨areaIndex (2,3,1), true, (196819/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [344, 1, 372, 60, 388, 13, 370], ⟨areaIndex (2,3,6), true, (130131/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [345, 79, 4, 59, 389, 14, 371], ⟨areaIndex (2,3,7), true, (103837/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [342, 359, 8, 1, 14, 365, 356], ⟨areaIndex (4,5,6), true, (179997/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (4,5,6), true, (179997/1000000)⟩, ⟨areaIndex (2,3,7), true, (103837/500000)⟩, ⟨areaIndex (2,3,6), true, (130131/1000000)⟩, ⟨areaIndex (2,3,1), true, (196819/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-326859/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-196819/500000),[])]
def factor5 : Polynomial := [((158501/250000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor6 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-130131/1000000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-28869/100000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((820003/1000000),[]), (1,[3, 6])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-12331/100000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-79309/500000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-103837/500000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((307153/1000000),[])]
def factor17 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-79309/500000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-78449/250000),[])]
def factor22 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-2969/25000),[])]
def factor23 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-143609/500000),[])]
def factor24 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5]),(-1,[3])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,4), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (326859/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((326859/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨areaIndex (2,3,1), true, (196819/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((196819/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,5), true, (91499/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((91499/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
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
  · have he := hb (⟨areaIndex (2,3,6), true, (130131/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((130131/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (28869/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((28869/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (179997/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((179997/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (12331/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((12331/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (79309/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((79309/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (103837/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((103837/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), false, (307153/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((307153/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (79309/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((79309/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,7), true, (78449/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((78449/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (1,6,8), true, (2969/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((2969/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,8), true, (143609/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((143609/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(446733/1000000)), ((25627/200000),(91723/250000)), ((158277/250000),(174373/200000)), ((163501/200000),(849299/1000000)), ((158277/250000),(740621/1000000)), ((163501/200000),(849299/1000000)), ((140827/500000),(3679/6250)), ((43301/200000),(542731/1000000)), ((640333/1000000),(220/251)), ((410723/1000000),(161721/250000)), ((841819/1000000),1), ((31/251),(36499/200000)), ((25627/200000),(115509/500000)), ((9099/12500),1)]

def box0 : Box := [((31/251),(251789/500000)), ((31/251),(91723/250000)), ((217041/500000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((248211/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((841819/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(355343/500000)⟩, ⟨1,0,false,(251789/500000)⟩, ⟨1,2,true,(217041/500000)⟩, ⟨1,5,true,(248211/500000)⟩, ⟨2,3,true,(163501/200000)⟩, ⟨2,10,true,(841819/1000000)⟩, ⟨2,11,false,(36499/200000)⟩, ⟨3,1,false,(91723/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(251789/500000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(740621/1000000)), ((522767/1000000),(849299/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((841819/1000000),1), ((31/251),(36499/200000)), ((31/251),(136437/250000)), ((9099/12500),1)]
def cutGroup1 : List Cut := [⟨3,2,true,(158277/250000)⟩, ⟨4,5,true,(522767/1000000)⟩, ⟨5,4,false,(149593/200000)⟩, ⟨6,4,false,(740621/1000000)⟩, ⟨7,13,true,(81521/125000)⟩, ⟨8,5,false,(849299/1000000)⟩, ⟨8,12,false,(136437/250000)⟩, ⟨8,13,true,(9099/12500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(251789/500000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(740621/1000000)), ((522767/1000000),(849299/1000000)), ((21237/125000),(3679/6250)), ((172819/1000000),(282237/500000)), ((31/251),(220/251)), ((275799/1000000),(220/251)), ((841819/1000000),1), ((31/251),(36499/200000)), ((31/251),(136437/250000)), ((9099/12500),1)]
def cutGroup2 : List Cut := [⟨9,7,true,(172819/1000000)⟩, ⟨10,6,false,(19269/31250)⟩, ⟨11,7,false,(391343/500000)⟩, ⟨12,6,true,(21237/125000)⟩, ⟨13,6,false,(3679/6250)⟩, ⟨13,7,false,(57857/100000)⟩, ⟨14,7,false,(282237/500000)⟩, ⟨15,9,true,(275799/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(251789/500000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(740621/1000000)), ((522767/1000000),(849299/1000000)), ((140827/500000),(3679/6250)), ((43301/200000),(542731/1000000)), ((292953/500000),(220/251)), ((410723/1000000),(671819/1000000)), ((841819/1000000),1), ((31/251),(36499/200000)), ((31/251),(136437/250000)), ((9099/12500),1)]
def cutGroup3 : List Cut := [⟨16,8,true,(381363/1000000)⟩, ⟨17,9,false,(671819/1000000)⟩, ⟨18,7,true,(43301/200000)⟩, ⟨19,6,true,(140827/500000)⟩, ⟨20,8,true,(292953/500000)⟩, ⟨21,9,true,(75513/250000)⟩, ⟨22,7,false,(542731/1000000)⟩, ⟨23,9,true,(410723/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(446733/1000000)), ((31/251),(91723/250000)), ((158277/250000),(174373/200000)), ((163501/200000),(849299/1000000)), ((158277/250000),(740621/1000000)), ((163501/200000),(849299/1000000)), ((140827/500000),(3679/6250)), ((43301/200000),(542731/1000000)), ((640333/1000000),(220/251)), ((410723/1000000),(161721/250000)), ((841819/1000000),1), ((31/251),(36499/200000)), ((31/251),(115509/500000)), ((9099/12500),1)]
def cutGroup4 : List Cut := [⟨24,8,true,(640333/1000000)⟩, ⟨24,9,false,(161721/250000)⟩, ⟨25,3,false,(849299/1000000)⟩, ⟨25,5,true,(163501/200000)⟩, ⟨26,2,false,(174373/200000)⟩, ⟨27,4,true,(158277/250000)⟩, ⟨27,12,false,(115509/500000)⟩, ⟨28,0,false,(446733/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨28,12,true,(25627/200000)⟩, ⟨29,1,true,(25627/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor30.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor30 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hACP hAPR hBEP hBFP hCFQ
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
  exact coordinate_false p hs hstate42

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rpmpmm
