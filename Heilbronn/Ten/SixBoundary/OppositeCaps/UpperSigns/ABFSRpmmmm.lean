module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/FS route rpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_FS.Rpmmmm

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.AB_FS (base)

def facts : List SFact := [Bracket.fact (5,0,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,4,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (6,0,3) true) :: tb1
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
  have hf3 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (7,0,4) true) :: tb3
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
  have hf6 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb7 := (Bracket.fact (6,2,1) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,7,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 7) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (3,7,5) false
    exact h
  let tb8 := (Bracket.fact (3,7,5) false) :: tb7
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
  have hf9 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,2,4) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,2,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,8,5) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,8,5) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,6,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,4,2) false
    exact h
  let tb14 := (Bracket.fact (6,4,2) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb15 := (Bracket.fact (7,8,0) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb16 := (Bracket.fact (7,8,1) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 0) (W 2) := ⟨Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,5,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb17 := (Bracket.fact (5,0,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨areaIndex (5,1,9), false, (5983173/13805000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (279/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,8), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 3 4 2 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (1,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨5,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 2 7 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 6 7 0 2 3 8
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 0 5 2 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 0 5 2 3 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.six 2 7 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 6 7 0 2 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 6 7 0 2 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.affine (0,2,5,1)
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C95

namespace C96
def rel : Relation := Relation.supportPent (1,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C96

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    signed_clause hs C25.terms (by simpa [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C26.terms (by
      have h := p.upper_area.1
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.2
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 60, 28], ⟨areaIndex (0,1,7), false, (47399/100000)⟩⟩, ⟨.polynomial 1, [7, 45, 29], ⟨areaIndex (2,5,7), false, (46733/100000)⟩⟩, ⟨.polynomial 1, [8, 48, 30], ⟨areaIndex (2,1,7), false, (65333/100000)⟩⟩, ⟨.polynomial 2, [7, 40, 31], ⟨areaIndex (3,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 3, [76, 51, 74, 57, 20], ⟨areaIndex (2,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [52, 48, 51, 50, 2], ⟨areaIndex (2,5,6), true, (112027/1000000)⟩⟩, ⟨.polynomial 5, [1, 42, 57, 44, 8], ⟨areaIndex (2,3,5), true, (21567/200000)⟩⟩, ⟨.polynomial 6, [78, 35, 67, 54, 16], ⟨areaIndex (2,5,7), true, (68553/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,5,7), true, (68553/500000)⟩, ⟨areaIndex (2,3,5), true, (21567/200000)⟩, ⟨areaIndex (2,5,6), true, (112027/1000000)⟩, ⟨areaIndex (2,3,1), true, (106073/1000000)⟩, ⟨areaIndex (3,1,7), false, (138099/200000)⟩, ⟨areaIndex (2,1,7), false, (65333/100000)⟩, ⟨areaIndex (2,5,7), false, (46733/100000)⟩, ⟨areaIndex (0,1,7), false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [74, 42, 69, 49, 12], ⟨areaIndex (0,4,5), true, (174411/1000000)⟩⟩, ⟨.polynomial 8, [75, 37, 69, 47, 18], ⟨areaIndex (3,5,7), true, (157597/1000000)⟩⟩, ⟨.polynomial 9, [5, 39, 57, 45, 14], ⟨areaIndex (2,1,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 10, [79, 39, 71, 55, 9], ⟨areaIndex (0,1,7), true, (111043/1000000)⟩⟩, ⟨.polynomial 11, [62, 70, 46, 81, 59, 75, 19], ⟨areaIndex (0,5,6), true, (120287/1000000)⟩⟩, ⟨.polynomial 12, [49, 83, 72, 8, 77, 60, 24], ⟨areaIndex (2,1,8), true, (29317/250000)⟩⟩, ⟨.polynomial 13, [55, 3, 48, 66, 54, 8, 18], ⟨areaIndex (2,4,6), true, (49491/500000)⟩⟩, ⟨.polynomial 14, [56, 1, 49, 66, 53, 63, 20], ⟨areaIndex (2,5,8), true, (119763/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,5,8), true, (119763/1000000)⟩, ⟨areaIndex (2,4,6), true, (49491/500000)⟩, ⟨areaIndex (2,1,8), true, (29317/250000)⟩, ⟨areaIndex (0,5,6), true, (120287/1000000)⟩, ⟨areaIndex (0,1,7), true, (111043/1000000)⟩, ⟨areaIndex (2,1,6), true, (107401/1000000)⟩, ⟨areaIndex (3,5,7), true, (157597/1000000)⟩, ⟨areaIndex (0,4,5), true, (174411/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [45, 70, 5, 57, 10, 56, 22], ⟨areaIndex (3,4,6), true, (20673/200000)⟩⟩, ⟨.polynomial 16, [42, 12, 60, 55, 9, 52, 13], ⟨areaIndex (2,5,6), true, (7889/62500)⟩⟩, ⟨.polynomial 17, [65, 81, 79, 3, 88, 51, 34], ⟨areaIndex (4,1,6), true, (146097/1000000)⟩⟩, ⟨.polynomial 18, [12, 40, 57, 62, 14, 44, 25], ⟨areaIndex (3,6,7), true, (50299/500000)⟩⟩, ⟨.polynomial 19, [89, 83, 5], ⟨areaIndex (0,2,4), true, (142491/500000)⟩⟩, ⟨.polynomial 20, [90, 8, 3], ⟨areaIndex (0,2,5), true, (339511/1000000)⟩⟩, ⟨.polynomial 21, [87, 85, 5], ⟨areaIndex (0,3,4), true, (57873/200000)⟩⟩, ⟨.polynomial 22, [83, 11, 51], ⟨areaIndex (0,5,1), true, (297043/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,5,1), true, (297043/1000000)⟩, ⟨areaIndex (0,3,4), true, (57873/200000)⟩, ⟨areaIndex (0,2,5), true, (339511/1000000)⟩, ⟨areaIndex (0,2,4), true, (142491/500000)⟩, ⟨areaIndex (3,6,7), true, (50299/500000)⟩, ⟨areaIndex (4,1,6), true, (146097/1000000)⟩, ⟨areaIndex (2,5,6), true, (7889/62500)⟩, ⟨areaIndex (3,4,6), true, (20673/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [11, 79, 48], ⟨areaIndex (0,5,8), true, (306287/1000000)⟩⟩, ⟨.polynomial 24, [14, 68, 46], ⟨areaIndex (2,1,7), true, (293401/1000000)⟩⟩, ⟨.polynomial 25, [2], ⟨areaIndex (0,3,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 26, [61], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.polynomial 27, [66], ⟨areaIndex (3,4,5), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [46, 14, 92, 98, 5, 76, 63], ⟨areaIndex (5,1,6), true, (337523/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [47, 15, 93, 99, 18, 4, 60], ⟨areaIndex (1,6,7), true, (61299/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [47, 13, 18, 100, 8, 85, 72], ⟨areaIndex (3,4,6), true, (133033/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,6), true, (133033/1000000)⟩, ⟨areaIndex (1,6,7), true, (61299/500000)⟩, ⟨areaIndex (5,1,6), true, (337523/1000000)⟩, ⟨areaIndex (3,4,5), false, (153/500)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (0,3,1), true, (297043/1000000)⟩, ⟨areaIndex (2,1,7), true, (293401/1000000)⟩, ⟨areaIndex (0,5,8), true, (306287/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [48, 14, 19, 101, 94, 80, 63], ⟨areaIndex (4,6,8), true, (5081/40000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [47, 76, 89, 102, 24, 83, 65], ⟨areaIndex (4,5,6), true, (56729/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,8, true⟩, [48, 77, 90, 103, 9, 18, 57], ⟨areaIndex (5,6,8), true, (62971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [47, 3, 98, 100, 95, 25, 67], ⟨areaIndex (5,6,7), true, (100157/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [45, 64, 24, 96, 52, 51], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [46, 65, 25, 97, 48, 47], ⟨areaIndex (0,3,7), false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [47, 66, 26, 98, 17, 88, 87], ⟨areaIndex (2,4,7), true, (26919/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [48, 67, 27, 99, 17, 86], ⟨areaIndex (2,5,7), true, (145633/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,7), true, (145633/1000000)⟩, ⟨areaIndex (2,4,7), true, (26919/125000)⟩, ⟨areaIndex (0,3,7), false, (722479/1000000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (5,6,7), true, (100157/1000000)⟩, ⟨areaIndex (5,6,8), true, (62971/500000)⟩, ⟨areaIndex (4,5,6), true, (56729/500000)⟩, ⟨areaIndex (4,6,8), true, (5081/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,1, false⟩, [49, 68, 28, 100, 110, 46], ⟨areaIndex (2,1,7), false, (589683/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [50, 69, 29, 101, 18, 82, 81], ⟨areaIndex (3,4,7), true, (189279/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [51, 70, 30, 102, 15, 46], ⟨areaIndex (3,1,7), false, (293811/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 71, 31, 103, 106, 9, 24], ⟨areaIndex (4,6,7), true, (25981/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 9, 99, 31, 116, 37, 95], ⟨areaIndex (2,3,6), true, (47287/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [4, 14, 88, 34, 92, 5], ⟨areaIndex (2,5,6), true, (16997/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [5, 15, 89, 35, 100, 86, 4], ⟨areaIndex (3,4,6), true, (40701/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [6, 16, 90, 36, 40, 85, 37], ⟨areaIndex (3,5,6), true, (209343/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,6), true, (209343/1000000)⟩, ⟨areaIndex (3,4,6), true, (40701/250000)⟩, ⟨areaIndex (2,5,6), true, (16997/125000)⟩, ⟨areaIndex (2,3,6), true, (47287/500000)⟩, ⟨areaIndex (4,6,7), true, (25981/250000)⟩, ⟨areaIndex (3,1,7), false, (293811/500000)⟩, ⟨areaIndex (3,4,7), true, (189279/1000000)⟩, ⟨areaIndex (2,1,7), false, (589683/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [7, 17, 91, 37, 98, 82, 80], ⟨areaIndex (4,5,6), true, (136403/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,8, true⟩, [8, 18, 92, 38, 33, 76, 72], ⟨areaIndex (5,6,8), true, (63949/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [54, 20, 85, 2, 23, 26], ⟨areaIndex (0,1,6), true, (145903/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [55, 21, 86, 3, 55], ⟨areaIndex (3,5,6), false, (111493/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [56, 22, 87, 4, 56], ⟨areaIndex (5,1,6), false, (71769/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [57, 23, 88, 5, 56, 53], ⟨areaIndex (5,6,9), false, (149191/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [11, 23, 34, 89, 126, 124, 122], ⟨areaIndex (0,2,6), true, (122437/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [56, 83, 85, 87, 118, 42, 4], ⟨areaIndex (0,6,7), true, (26489/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,6,7), true, (26489/250000)⟩, ⟨areaIndex (0,2,6), true, (122437/1000000)⟩, ⟨areaIndex (5,6,9), false, (149191/250000)⟩, ⟨areaIndex (5,1,6), false, (71769/125000)⟩, ⟨areaIndex (3,5,6), false, (111493/250000)⟩, ⟨areaIndex (0,1,6), true, (145903/1000000)⟩, ⟨areaIndex (5,6,8), true, (63949/500000)⟩, ⟨areaIndex (4,5,6), true, (136403/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [3, 25, 20, 84, 49, 51, 11], ⟨areaIndex (2,3,7), true, (99411/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [4, 26, 21, 85, 5, 92], ⟨areaIndex (3,6,7), false, (55943/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [4, 76, 80, 22, 34, 7, 115], ⟨areaIndex (0,1,7), true, (66521/500000)⟩⟩, ⟨.polynomial 28, [97, 61], ⟨areaIndex (5,1,8), true, (322933/1000000)⟩⟩, ⟨.polynomial 29, [5, 47, 14], ⟨areaIndex (0,2,5), true, (3787/10000)⟩⟩, ⟨.polynomial 30, [6, 5, 104], ⟨areaIndex (0,2,7), true, (321393/1000000)⟩⟩, ⟨.polynomial 31, [125, 117, 29], ⟨areaIndex (0,4,8), true, (12521/40000)⟩⟩, ⟨.polynomial 0, [123, 4, 91], ⟨areaIndex (0,5,1), true, (159521/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,5,1), true, (159521/500000)⟩, ⟨areaIndex (0,4,8), true, (12521/40000)⟩, ⟨areaIndex (0,2,7), true, (321393/1000000)⟩, ⟨areaIndex (0,2,5), true, (3787/10000)⟩, ⟨areaIndex (5,1,8), true, (322933/1000000)⟩, ⟨areaIndex (0,1,7), true, (66521/500000)⟩, ⟨areaIndex (3,6,7), false, (55943/200000)⟩, ⟨areaIndex (2,3,7), true, (99411/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 32, [51, 119, 14], ⟨areaIndex (0,5,8), true, (68237/200000)⟩⟩, ⟨.polynomial 33, [100, 45, 34], ⟨areaIndex (3,1,7), true, (79049/250000)⟩⟩, ⟨.polynomial 34, [138, 104, 39, 59, 77], ⟨areaIndex (2,3,1), true, (110181/1000000)⟩⟩, ⟨.polynomial 35, [40, 103, 131, 105, 78], ⟨areaIndex (3,1,8), true, (52577/500000)⟩⟩, ⟨.polynomial 36, [122, 106, 1, 109, 40], ⟨areaIndex (2,3,5), true, (108391/1000000)⟩⟩, ⟨.polynomial 37, [110, 1, 108, 107, 41], ⟨areaIndex (3,5,8), true, (10753/100000)⟩⟩, ⟨.polynomial 38, [110, 101, 109, 104, 41], ⟨areaIndex (4,1,8), true, (213783/1000000)⟩⟩, ⟨.polynomial 39, [10, 105, 7, 121, 77], ⟨areaIndex (0,4,5), true, (46739/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,4,5), true, (46739/250000)⟩, ⟨areaIndex (4,1,8), true, (213783/1000000)⟩, ⟨areaIndex (3,5,8), true, (10753/100000)⟩, ⟨areaIndex (2,3,5), true, (108391/1000000)⟩, ⟨areaIndex (3,1,8), true, (52577/500000)⟩, ⟨areaIndex (2,3,1), true, (110181/1000000)⟩, ⟨areaIndex (3,1,7), true, (79049/250000)⟩, ⟨areaIndex (0,5,8), true, (68237/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 6, [11, 100, 132, 119, 81], ⟨areaIndex (2,5,7), true, (30231/200000)⟩⟩, ⟨.polynomial 40, [133, 13, 8, 101, 82], ⟨areaIndex (5,7,8), true, (93581/1000000)⟩⟩, ⟨.polynomial 41, [47, 44, 10, 109, 78], ⟨areaIndex (0,1,6), true, (74119/500000)⟩⟩, ⟨.polynomial 42, [48, 103, 11, 9, 79], ⟨areaIndex (0,1,7), true, (36653/250000)⟩⟩, ⟨.polynomial 9, [9, 46, 123, 111, 80], ⟨areaIndex (2,1,6), true, (23213/200000)⟩⟩, ⟨.polynomial 43, [127, 1, 111, 15, 126, 137, 83], ⟨areaIndex (0,4,7), true, (7277/40000)⟩⟩, ⟨.polynomial 44, [7, 9, 10, 128, 117, 125, 50], ⟨areaIndex (2,5,8), true, (145089/1000000)⟩⟩, ⟨.polynomial 45, [52, 122, 114, 17, 4, 22, 38], ⟨areaIndex (0,3,6), true, (4901/40000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,6), true, (4901/40000)⟩, ⟨areaIndex (2,5,8), true, (145089/1000000)⟩, ⟨areaIndex (0,4,7), true, (7277/40000)⟩, ⟨areaIndex (2,1,6), true, (23213/200000)⟩, ⟨areaIndex (0,1,7), true, (36653/250000)⟩, ⟨areaIndex (0,1,6), true, (74119/500000)⟩, ⟨areaIndex (5,7,8), true, (93581/1000000)⟩, ⟨areaIndex (2,5,7), true, (30231/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 46, [118, 147, 16, 131, 53, 1, 91], ⟨areaIndex (2,1,8), true, (78329/500000)⟩⟩, ⟨.polynomial 47, [128, 120, 21, 135, 0, 122, 53], ⟨areaIndex (2,5,8), true, (79003/500000)⟩⟩, ⟨.polynomial 48, [10, 117, 33, 55, 145, 120, 54], ⟨areaIndex (0,5,6), true, (42457/250000)⟩⟩, ⟨.polynomial 49, [146, 17, 39, 56, 5, 118, 55], ⟨areaIndex (0,6,7), true, (53533/500000)⟩⟩, ⟨.polynomial 50, [40, 17, 127, 124, 45, 119, 41], ⟨areaIndex (2,4,6), true, (120739/1000000)⟩⟩, ⟨.polynomial 16, [49, 18, 128, 123, 12, 120, 42], ⟨areaIndex (2,5,6), true, (76269/500000)⟩⟩, ⟨.polynomial 51, [124, 149, 22, 39, 59, 37, 97], ⟨areaIndex (4,1,6), true, (179123/1000000)⟩⟩, ⟨.polynomial 52, [118, 21, 17, 117, 126, 115, 58], ⟨areaIndex (1,7,8), true, (39261/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,7,8), true, (39261/250000)⟩, ⟨areaIndex (4,1,6), true, (179123/1000000)⟩, ⟨areaIndex (2,5,6), true, (76269/500000)⟩, ⟨areaIndex (2,4,6), true, (120739/1000000)⟩, ⟨areaIndex (0,6,7), true, (53533/500000)⟩, ⟨areaIndex (0,5,6), true, (42457/250000)⟩, ⟨areaIndex (2,5,8), true, (79003/500000)⟩, ⟨areaIndex (2,1,8), true, (78329/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [160, 107, 139, 4, 152, 131, 30], ⟨areaIndex (0,2,8), true, (48719/500000)⟩⟩, ⟨.polynomial 18, [20, 58, 127, 132, 22, 53, 95], ⟨areaIndex (3,6,7), true, (105877/1000000)⟩⟩, ⟨.polynomial 19, [35, 153, 5], ⟨areaIndex (0,2,4), true, (21011/62500)⟩⟩, ⟨.polynomial 20, [36, 8, 5], ⟨areaIndex (0,2,5), true, (444803/1000000)⟩⟩, ⟨.polynomial 21, [12, 155, 45], ⟨areaIndex (0,3,4), true, (378329/1000000)⟩⟩, ⟨.polynomial 54, [13, 10, 45], ⟨areaIndex (0,3,5), true, (7839/15625)⟩⟩, ⟨.polynomial 22, [154, 18, 122], ⟨areaIndex (0,5,1), true, (83153/250000)⟩⟩, ⟨.polynomial 23, [12, 150, 45], ⟨areaIndex (0,5,8), true, (195363/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,8), true, (195363/500000)⟩, ⟨areaIndex (0,5,1), true, (83153/250000)⟩, ⟨areaIndex (0,3,5), true, (7839/15625)⟩, ⟨areaIndex (0,3,4), true, (378329/1000000)⟩, ⟨areaIndex (0,2,5), true, (444803/1000000)⟩, ⟨areaIndex (0,2,4), true, (21011/62500)⟩, ⟨areaIndex (3,6,7), true, (105877/1000000)⟩, ⟨areaIndex (0,2,8), true, (48719/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 55, [12, 151, 115], ⟨areaIndex (0,7,8), true, (146533/500000)⟩⟩, ⟨.polynomial 24, [20, 140, 66], ⟨areaIndex (2,1,7), true, (331663/1000000)⟩⟩, ⟨.polynomial 56, [51, 133, 11], ⟨areaIndex (3,4,1), true, (434927/1000000)⟩⟩, ⟨.polynomial 57, [134, 9, 68], ⟨areaIndex (3,1,7), true, (12859/40000)⟩⟩, ⟨.polynomial 58, [128, 26, 12], ⟨areaIndex (5,1,8), true, (2749/8000)⟩⟩, ⟨.polynomial 59, [4, 64], ⟨areaIndex (2,7,8), true, (16701/125000)⟩⟩, ⟨.polynomial 25, [7], ⟨areaIndex (0,3,1), true, (83153/250000)⟩⟩, ⟨.polynomial 26, [4], ⟨areaIndex (4,5,1), false, (565073/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,5,1), false, (565073/1000000)⟩, ⟨areaIndex (0,3,1), true, (83153/250000)⟩, ⟨areaIndex (2,7,8), true, (16701/125000)⟩, ⟨areaIndex (5,1,8), true, (2749/8000)⟩, ⟨areaIndex (3,1,7), true, (12859/40000)⟩, ⟨areaIndex (3,4,1), true, (434927/1000000)⟩, ⟨areaIndex (2,1,7), true, (331663/1000000)⟩, ⟨areaIndex (0,7,8), true, (146533/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [121, 19, 167, 49, 9, 151, 138], ⟨areaIndex (5,1,6), true, (86079/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [122, 20, 168, 50, 165, 32, 137], ⟨areaIndex (5,6,7), true, (50419/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [123, 21, 169, 51, 30, 8, 136], ⟨areaIndex (1,6,7), true, (33637/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,8, true⟩, [70, 150, 23, 52, 11, 25, 33], ⟨areaIndex (5,6,8), true, (7781/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [119, 60, 25, 28, 45, 147, 139], ⟨areaIndex (4,6,8), true, (145551/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [118, 137, 33, 169, 18, 159, 158], ⟨areaIndex (2,4,7), true, (111283/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [119, 138, 34, 170, 18, 157], ⟨areaIndex (2,5,7), true, (16047/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [120, 139, 35, 171, 18, 152, 12], ⟨areaIndex (3,4,7), true, (6353/31250)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,4,7), true, (6353/31250)⟩, ⟨areaIndex (2,5,7), true, (16047/100000)⟩, ⟨areaIndex (2,4,7), true, (111283/500000)⟩, ⟨areaIndex (4,6,8), true, (145551/1000000)⟩, ⟨areaIndex (5,6,8), true, (7781/50000)⟩, ⟨areaIndex (1,6,7), true, (33637/250000)⟩, ⟨areaIndex (5,6,7), true, (50419/500000)⟩, ⟨areaIndex (5,1,6), true, (86079/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [121, 140, 36, 172, 18, 150], ⟨areaIndex (3,5,7), true, (168487/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [122, 141, 37, 173, 10, 117], ⟨areaIndex (3,1,7), false, (58261/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [123, 142, 38, 174, 177, 65, 27], ⟨areaIndex (4,6,7), true, (114777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [124, 143, 39, 175, 52, 146, 44], ⟨areaIndex (4,7,8), true, (141023/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [125, 144, 40, 176, 20, 15], ⟨areaIndex (5,7,8), true, (51739/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [123, 145, 19, 6, 123], ⟨areaIndex (2,1,7), false, (29293/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [0, 11, 161, 41, 172, 19, 6], ⟨areaIndex (3,4,6), true, (21141/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [1, 12, 162, 42, 50, 157, 6], ⟨areaIndex (3,5,6), true, (26657/125000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,5,6), true, (26657/125000)⟩, ⟨areaIndex (3,4,6), true, (21141/125000)⟩, ⟨areaIndex (2,1,7), false, (29293/50000)⟩, ⟨areaIndex (5,7,8), true, (51739/500000)⟩, ⟨areaIndex (4,7,8), true, (141023/1000000)⟩, ⟨areaIndex (4,6,7), true, (114777/1000000)⟩, ⟨areaIndex (3,1,7), false, (58261/100000)⟩, ⟨areaIndex (3,5,7), true, (168487/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [2, 13, 163, 43, 170, 154, 152], ⟨areaIndex (4,5,6), true, (69033/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [125, 16, 156, 1, 193, 29, 191], ⟨areaIndex (0,2,6), true, (130327/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [126, 17, 157, 2, 28, 19], ⟨areaIndex (0,3,6), true, (67079/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [127, 18, 158, 3, 20, 28], ⟨areaIndex (0,1,6), true, (2593/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [128, 19, 159, 4, 57, 171], ⟨areaIndex (2,1,6), true, (116919/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [129, 20, 160, 5, 129], ⟨areaIndex (3,5,6), false, (439179/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [130, 21, 161, 6, 130], ⟨areaIndex (5,1,6), false, (570239/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [131, 155, 27, 14, 24, 32], ⟨areaIndex (0,1,7), true, (39321/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,1,7), true, (39321/250000)⟩, ⟨areaIndex (5,1,6), false, (570239/1000000)⟩, ⟨areaIndex (3,5,6), false, (439179/1000000)⟩, ⟨areaIndex (2,1,6), true, (116919/1000000)⟩, ⟨areaIndex (0,1,6), true, (2593/15625)⟩, ⟨areaIndex (0,3,6), true, (67079/500000)⟩, ⟨areaIndex (0,2,6), true, (130327/1000000)⟩, ⟨areaIndex (4,5,6), true, (69033/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 156, 158, 160, 191, 45, 4], ⟨areaIndex (0,6,7), true, (2353/20000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [2, 22, 23, 157, 3, 164], ⟨areaIndex (3,6,7), false, (136723/500000)⟩⟩, ⟨.polynomial 29, [8, 47, 44], ⟨areaIndex (0,2,5), true, (452693/1000000)⟩⟩, ⟨.polynomial 30, [9, 2, 174], ⟨areaIndex (0,2,7), true, (340977/1000000)⟩⟩, ⟨.polynomial 60, [9, 49, 12], ⟨areaIndex (0,3,5), true, (258621/500000)⟩⟩, ⟨.polynomial 31, [196, 188, 24], ⟨areaIndex (0,4,8), true, (331551/1000000)⟩⟩, ⟨.polynomial 0, [194, 6, 162], ⟨areaIndex (0,5,1), true, (85821/250000)⟩⟩, ⟨.polynomial 32, [52, 190, 27], ⟨areaIndex (0,5,8), true, (26153/62500)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,5,8), true, (26153/62500)⟩, ⟨areaIndex (0,5,1), true, (85821/250000)⟩, ⟨areaIndex (0,4,8), true, (331551/1000000)⟩, ⟨areaIndex (0,3,5), true, (258621/500000)⟩, ⟨areaIndex (0,2,7), true, (340977/1000000)⟩, ⟨areaIndex (0,2,5), true, (452693/1000000)⟩, ⟨areaIndex (3,6,7), false, (136723/500000)⟩, ⟨areaIndex (0,6,7), true, (2353/20000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 61, [11, 179, 29], ⟨areaIndex (2,1,7), true, (344467/1000000)⟩⟩, ⟨.polynomial 62, [18, 172, 50], ⟨areaIndex (3,4,1), true, (441251/1000000)⟩⟩, ⟨.polynomial 33, [173, 48, 31], ⟨areaIndex (3,1,7), true, (13337/40000)⟩⟩, ⟨.polynomial 63, [167, 22, 51], ⟨areaIndex (5,1,8), true, (176761/500000)⟩⟩, ⟨.polynomial 34, [212, 178, 37, 71, 151], ⟨areaIndex (2,3,1), true, (7173/62500)⟩⟩, ⟨.polynomial 64, [8, 176, 38, 21, 145], ⟨areaIndex (0,3,6), true, (2122/15625)⟩⟩, ⟨.polynomial 35, [39, 72, 206, 180, 153], ⟨areaIndex (3,1,8), true, (57221/500000)⟩⟩, ⟨.polynomial 5, [2, 73, 194, 181, 145], ⟨areaIndex (2,3,5), true, (1741/15625)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,5), true, (1741/15625)⟩, ⟨areaIndex (3,1,8), true, (57221/500000)⟩, ⟨areaIndex (0,3,6), true, (2122/15625)⟩, ⟨areaIndex (2,3,1), true, (7173/62500)⟩, ⟨areaIndex (5,1,8), true, (176761/500000)⟩, ⟨areaIndex (3,1,7), true, (13337/40000)⟩, ⟨areaIndex (3,4,1), true, (441251/1000000)⟩, ⟨areaIndex (2,1,7), true, (344467/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 37, [185, 1, 183, 182, 116], ⟨areaIndex (3,5,8), true, (109121/1000000)⟩⟩, ⟨.polynomial 38, [7, 176, 184, 179, 116], ⟨areaIndex (4,1,8), true, (218899/1000000)⟩⟩, ⟨.polynomial 39, [15, 180, 11, 196, 152], ⟨areaIndex (0,4,5), true, (3378/15625)⟩⟩, ⟨.polynomial 6, [16, 175, 207, 194, 156], ⟨areaIndex (2,5,7), true, (80791/500000)⟩⟩, ⟨.polynomial 40, [208, 8, 12, 176, 157], ⟨areaIndex (5,7,8), true, (108779/1000000)⟩⟩, ⟨.polynomial 65, [46, 183, 14, 11, 153], ⟨areaIndex (0,4,1), true, (278693/1000000)⟩⟩, ⟨.polynomial 41, [47, 45, 15, 185, 154], ⟨areaIndex (0,1,6), true, (33417/200000)⟩⟩, ⟨.polynomial 42, [48, 179, 16, 12, 155], ⟨areaIndex (0,1,7), true, (165879/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,1,7), true, (165879/1000000)⟩, ⟨areaIndex (0,1,6), true, (33417/200000)⟩, ⟨areaIndex (0,4,1), true, (278693/1000000)⟩, ⟨areaIndex (5,7,8), true, (108779/1000000)⟩, ⟨areaIndex (2,5,7), true, (80791/500000)⟩, ⟨areaIndex (0,4,5), true, (3378/15625)⟩, ⟨areaIndex (4,1,8), true, (218899/1000000)⟩, ⟨areaIndex (3,5,8), true, (109121/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 9, [11, 47, 199, 187, 156], ⟨areaIndex (2,1,6), true, (118721/1000000)⟩⟩, ⟨.polynomial 66, [0, 213, 196, 18, 16, 70, 169], ⟨areaIndex (1,6,7), true, (147053/1000000)⟩⟩, ⟨.polynomial 67, [197, 18, 52, 71, 196, 214, 170], ⟨areaIndex (6,7,8), true, (50909/500000)⟩⟩, ⟨.polynomial 43, [205, 3, 189, 23, 204, 215, 161], ⟨areaIndex (0,4,7), true, (192123/1000000)⟩⟩, ⟨.polynomial 68, [6, 70, 5, 206, 219, 203, 172], ⟨areaIndex (4,1,6), true, (24257/125000)⟩⟩, ⟨.polynomial 46, [195, 68, 22, 208, 54, 75, 168], ⟨areaIndex (2,1,8), true, (86767/500000)⟩⟩, ⟨.polynomial 47, [205, 197, 18, 212, 0, 199, 130], ⟨areaIndex (2,5,8), true, (164843/1000000)⟩⟩, ⟨.polynomial 69, [202, 56, 30, 18, 27, 194, 45], ⟨areaIndex (0,2,6), true, (65349/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,2,6), true, (65349/500000)⟩, ⟨areaIndex (2,5,8), true, (164843/1000000)⟩, ⟨areaIndex (2,1,8), true, (86767/500000)⟩, ⟨areaIndex (4,1,6), true, (24257/125000)⟩, ⟨areaIndex (0,4,7), true, (192123/1000000)⟩, ⟨areaIndex (6,7,8), true, (50909/500000)⟩, ⟨areaIndex (1,6,7), true, (147053/1000000)⟩, ⟨areaIndex (2,1,6), true, (118721/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 48, [13, 195, 39, 57, 223, 198, 132], ⟨areaIndex (0,5,6), true, (22637/125000)⟩⟩, ⟨.polynomial 49, [224, 22, 46, 58, 5, 196, 133], ⟨areaIndex (0,6,7), true, (60369/500000)⟩⟩, ⟨.polynomial 50, [47, 21, 205, 24, 52, 197, 48], ⟨areaIndex (2,4,6), true, (32143/250000)⟩⟩, ⟨.polynomial 16, [57, 22, 206, 201, 15, 198, 49], ⟨areaIndex (2,5,6), true, (156437/1000000)⟩⟩, ⟨.polynomial 52, [195, 25, 19, 194, 203, 192, 135], ⟨areaIndex (1,7,8), true, (162763/1000000)⟩⟩, ⟨.polynomial 53, [237, 10, 216, 3, 229, 208, 35], ⟨areaIndex (0,2,8), true, (107321/1000000)⟩⟩, ⟨.polynomial 18, [22, 12, 204, 209, 25, 60, 172], ⟨areaIndex (3,6,7), true, (110207/1000000)⟩⟩, ⟨.polynomial 19, [7, 230, 4], ⟨areaIndex (0,2,4), true, (35227/100000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,2,4), true, (35227/100000)⟩, ⟨areaIndex (3,6,7), true, (110207/1000000)⟩, ⟨areaIndex (0,2,8), true, (107321/1000000)⟩, ⟨areaIndex (1,7,8), true, (162763/1000000)⟩, ⟨areaIndex (2,5,6), true, (156437/1000000)⟩, ⟨areaIndex (2,4,6), true, (32143/250000)⟩, ⟨areaIndex (0,6,7), true, (60369/500000)⟩, ⟨areaIndex (0,5,6), true, (22637/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 20, [8, 7, 4], ⟨areaIndex (0,2,5), true, (468231/1000000)⟩⟩, ⟨.polynomial 70, [9, 7, 212], ⟨areaIndex (0,2,7), true, (86109/250000)⟩⟩, ⟨.polynomial 21, [28, 233, 51], ⟨areaIndex (0,3,4), true, (24871/62500)⟩⟩, ⟨.polynomial 54, [29, 10, 51], ⟨areaIndex (0,3,5), true, (6627/12500)⟩⟩, ⟨.polynomial 22, [232, 20, 200], ⟨areaIndex (0,5,1), true, (351879/1000000)⟩⟩, ⟨.polynomial 23, [12, 228, 65], ⟨areaIndex (0,5,8), true, (107429/250000)⟩⟩, ⟨.polynomial 55, [12, 229, 19], ⟨areaIndex (0,7,8), true, (78889/250000)⟩⟩, ⟨.polynomial 71, [12, 22, 18], ⟨areaIndex (2,4,1), true, (441349/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,4,1), true, (441349/1000000)⟩, ⟨areaIndex (0,7,8), true, (78889/250000)⟩, ⟨areaIndex (0,5,8), true, (107429/250000)⟩, ⟨areaIndex (0,5,1), true, (351879/1000000)⟩, ⟨areaIndex (0,3,5), true, (6627/12500)⟩, ⟨areaIndex (0,3,4), true, (24871/62500)⟩, ⟨areaIndex (0,2,7), true, (86109/250000)⟩, ⟨areaIndex (0,2,5), true, (468231/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 72, [182, 12, 23], ⟨areaIndex (5,1,6), false, (141043/250000)⟩⟩, ⟨.polynomial 24, [24, 220, 23], ⟨areaIndex (2,1,7), true, (179387/500000)⟩⟩, ⟨.polynomial 56, [59, 213, 21], ⟨areaIndex (3,4,1), true, (57023/125000)⟩⟩, ⟨.polynomial 57, [214, 12, 25], ⟨areaIndex (3,1,7), true, (17513/50000)⟩⟩, ⟨.polynomial 58, [208, 31, 15], ⟨areaIndex (5,1,8), true, (182271/500000)⟩⟩, ⟨.polynomial 73, [47, 198], ⟨areaIndex (2,4,8), true, (26981/250000)⟩⟩, ⟨.polynomial 59, [7, 145], ⟨areaIndex (2,7,8), true, (143861/1000000)⟩⟩, ⟨.polynomial 25, [10], ⟨areaIndex (0,3,1), true, (351879/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,3,1), true, (351879/1000000)⟩, ⟨areaIndex (2,7,8), true, (143861/1000000)⟩, ⟨areaIndex (2,4,8), true, (26981/250000)⟩, ⟨areaIndex (5,1,8), true, (182271/500000)⟩, ⟨areaIndex (3,1,7), true, (17513/50000)⟩, ⟨areaIndex (3,4,1), true, (57023/125000)⟩, ⟨areaIndex (2,1,7), true, (179387/500000)⟩, ⟨areaIndex (5,1,6), false, (141043/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 26, [5], ⟨areaIndex (4,5,1), false, (67977/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [202, 22, 248, 25, 12, 232, 219], ⟨areaIndex (5,1,6), true, (174257/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [203, 23, 249, 26, 246, 38, 218], ⟨areaIndex (5,6,7), true, (102243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [150, 230, 25, 27, 53, 5, 71], ⟨areaIndex (4,6,8), true, (153059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,8, true⟩, [151, 231, 26, 28, 14, 29, 39], ⟨areaIndex (5,6,8), true, (87281/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [198, 217, 37, 249, 21, 239, 13], ⟨areaIndex (2,4,7), true, (227219/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [199, 218, 38, 250, 21, 237], ⟨areaIndex (2,5,7), true, (163771/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [200, 219, 39, 251, 20, 232, 12], ⟨areaIndex (3,4,7), true, (104527/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,4,7), true, (104527/500000)⟩, ⟨areaIndex (2,5,7), true, (163771/1000000)⟩, ⟨areaIndex (2,4,7), true, (227219/1000000)⟩, ⟨areaIndex (5,6,8), true, (87281/500000)⟩, ⟨areaIndex (4,6,8), true, (153059/1000000)⟩, ⟨areaIndex (5,6,7), true, (102243/1000000)⟩, ⟨areaIndex (5,1,6), true, (174257/500000)⟩, ⟨areaIndex (4,5,1), false, (67977/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [201, 220, 40, 252, 20, 230], ⟨areaIndex (3,5,7), true, (86249/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [202, 221, 41, 253, 9, 197], ⟨areaIndex (3,1,7), false, (115979/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [203, 222, 42, 254, 257, 73, 37], ⟨areaIndex (4,6,7), true, (59283/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [204, 223, 43, 255, 61, 226, 49], ⟨areaIndex (4,7,8), true, (28871/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [205, 224, 44, 256, 22, 15], ⟨areaIndex (5,7,8), true, (111919/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [205, 8, 252, 36, 269, 53, 248], ⟨areaIndex (2,3,6), true, (47477/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [204, 226, 20, 7, 204], ⟨areaIndex (2,1,7), false, (582559/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [0, 45, 242, 46, 253, 20, 7], ⟨areaIndex (3,4,6), true, (174629/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,4,6), true, (174629/1000000)⟩, ⟨areaIndex (2,1,7), false, (582559/1000000)⟩, ⟨areaIndex (2,3,6), true, (47477/500000)⟩, ⟨areaIndex (5,7,8), true, (111919/1000000)⟩, ⟨areaIndex (4,7,8), true, (28871/200000)⟩, ⟨areaIndex (4,6,7), true, (59283/500000)⟩, ⟨areaIndex (3,1,7), false, (115979/200000)⟩, ⟨areaIndex (3,5,7), true, (86249/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [1, 46, 243, 47, 56, 238, 7], ⟨areaIndex (3,5,6), true, (216873/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [2, 47, 244, 48, 251, 235, 233], ⟨areaIndex (4,5,6), true, (69887/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [206, 16, 237, 1, 30, 18], ⟨areaIndex (0,3,6), true, (71659/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [207, 17, 238, 2, 19, 30], ⟨areaIndex (0,1,6), true, (177251/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [208, 18, 239, 3, 63, 251], ⟨areaIndex (2,1,6), true, (11927/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [209, 19, 240, 4, 209], ⟨areaIndex (3,5,6), false, (434981/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [210, 234, 26, 13, 22, 33], ⟨areaIndex (0,1,7), true, (5561/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [13, 53, 40, 242, 279, 277, 37], ⟨areaIndex (0,2,6), true, (133323/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,2,6), true, (133323/1000000)⟩, ⟨areaIndex (0,1,7), true, (5561/31250)⟩, ⟨areaIndex (3,5,6), false, (434981/1000000)⟩, ⟨areaIndex (2,1,6), true, (11927/100000)⟩, ⟨areaIndex (0,1,6), true, (177251/1000000)⟩, ⟨areaIndex (0,3,6), true, (71659/500000)⟩, ⟨areaIndex (4,5,6), true, (69887/500000)⟩, ⟨areaIndex (3,5,6), true, (216873/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [23, 236, 238, 240, 271, 47, 4], ⟨areaIndex (0,6,7), true, (122473/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [32, 55, 22, 237, 65, 68, 11], ⟨areaIndex (2,3,7), true, (102837/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [33, 56, 23, 238, 4, 245], ⟨areaIndex (3,6,7), false, (133797/500000)⟩⟩, ⟨.polynomial 29, [3, 50, 47], ⟨areaIndex (0,2,5), true, (58857/125000)⟩⟩, ⟨.polynomial 30, [4, 3, 255], ⟨areaIndex (0,2,7), true, (87199/250000)⟩⟩, ⟨.polynomial 60, [10, 52, 12], ⟨areaIndex (0,3,5), true, (541287/1000000)⟩⟩, ⟨.polynomial 31, [277, 269, 26], ⟨areaIndex (0,4,8), true, (339059/1000000)⟩⟩, ⟨.polynomial 0, [275, 8, 243], ⟨areaIndex (0,5,1), true, (22747/62500)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,5,1), true, (22747/62500)⟩, ⟨areaIndex (0,4,8), true, (339059/1000000)⟩, ⟨areaIndex (0,3,5), true, (541287/1000000)⟩, ⟨areaIndex (0,2,7), true, (87199/250000)⟩, ⟨areaIndex (0,2,5), true, (58857/125000)⟩, ⟨areaIndex (3,6,7), false, (133797/500000)⟩, ⟨areaIndex (2,3,7), true, (102837/1000000)⟩, ⟨areaIndex (0,6,7), true, (122473/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 32, [55, 271, 27], ⟨areaIndex (0,5,8), true, (224329/500000)⟩⟩, ⟨.polynomial 74, [54, 12, 60], ⟨areaIndex (2,4,1), true, (220949/500000)⟩⟩, ⟨.polynomial 61, [13, 261, 64], ⟨areaIndex (2,1,7), true, (359323/1000000)⟩⟩, ⟨.polynomial 62, [19, 254, 62], ⟨areaIndex (3,4,1), true, (92337/200000)⟩⟩, ⟨.polynomial 63, [248, 23, 55], ⟨areaIndex (5,1,8), true, (183841/500000)⟩⟩, ⟨.polynomial 34, [293, 259, 37, 77, 232], ⟨areaIndex (2,3,1), true, (118369/1000000)⟩⟩, ⟨.polynomial 64, [8, 257, 38, 21, 226], ⟨areaIndex (0,3,6), true, (144499/1000000)⟩⟩, ⟨.polynomial 35, [39, 78, 287, 261, 234], ⟨areaIndex (3,1,8), true, (29361/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,1,8), true, (29361/250000)⟩, ⟨areaIndex (0,3,6), true, (144499/1000000)⟩, ⟨areaIndex (2,3,1), true, (118369/1000000)⟩, ⟨areaIndex (5,1,8), true, (183841/500000)⟩, ⟨areaIndex (3,4,1), true, (92337/200000)⟩, ⟨areaIndex (2,1,7), true, (359323/1000000)⟩, ⟨areaIndex (2,4,1), true, (220949/500000)⟩, ⟨areaIndex (0,5,8), true, (224329/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 5, [2, 79, 275, 262, 226], ⟨areaIndex (2,3,5), true, (56129/500000)⟩⟩, ⟨.polynomial 37, [266, 1, 264, 263, 197], ⟨areaIndex (3,5,8), true, (21927/200000)⟩⟩, ⟨.polynomial 38, [6, 257, 265, 260, 197], ⟨areaIndex (4,1,8), true, (22511/100000)⟩⟩, ⟨.polynomial 39, [15, 261, 11, 277, 233], ⟨areaIndex (0,4,5), true, (113093/500000)⟩⟩, ⟨.polynomial 6, [16, 256, 288, 275, 237], ⟨areaIndex (2,5,7), true, (164141/1000000)⟩⟩, ⟨.polynomial 40, [289, 8, 12, 257, 238], ⟨areaIndex (5,7,8), true, (115031/1000000)⟩⟩, ⟨.polynomial 65, [46, 264, 14, 10, 234], ⟨areaIndex (0,4,1), true, (75929/250000)⟩⟩, ⟨.polynomial 41, [47, 45, 15, 266, 235], ⟨areaIndex (0,1,6), true, (44633/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,1,6), true, (44633/250000)⟩, ⟨areaIndex (0,4,1), true, (75929/250000)⟩, ⟨areaIndex (5,7,8), true, (115031/1000000)⟩, ⟨areaIndex (2,5,7), true, (164141/1000000)⟩, ⟨areaIndex (0,4,5), true, (113093/500000)⟩, ⟨areaIndex (4,1,8), true, (22511/100000)⟩, ⟨areaIndex (3,5,8), true, (21927/200000)⟩, ⟨areaIndex (2,3,5), true, (56129/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 42, [48, 260, 16, 52, 236], ⟨areaIndex (0,1,7), true, (22847/125000)⟩⟩, ⟨.polynomial 9, [11, 47, 280, 268, 237], ⟨areaIndex (2,1,6), true, (60351/500000)⟩⟩, ⟨.polynomial 75, [36, 294, 277, 20, 24, 73, 250], ⟨areaIndex (3,6,7), true, (14093/125000)⟩⟩, ⟨.polynomial 66, [1, 295, 278, 19, 16, 74, 251], ⟨areaIndex (1,6,7), true, (15963/100000)⟩⟩, ⟨.polynomial 67, [279, 19, 53, 75, 278, 296, 252], ⟨areaIndex (6,7,8), true, (110763/1000000)⟩⟩, ⟨.polynomial 43, [287, 4, 271, 24, 19, 297, 243], ⟨areaIndex (0,4,7), true, (99947/500000)⟩⟩, ⟨.polynomial 68, [7, 74, 6, 288, 301, 285, 254], ⟨areaIndex (4,1,6), true, (203969/1000000)⟩⟩, ⟨.polynomial 76, [33, 40, 277, 282, 274, 10, 53], ⟨areaIndex (2,3,7), false, (498101/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,3,7), false, (498101/1000000)⟩, ⟨areaIndex (4,1,6), true, (203969/1000000)⟩, ⟨areaIndex (0,4,7), true, (99947/500000)⟩, ⟨areaIndex (6,7,8), true, (110763/1000000)⟩, ⟨areaIndex (1,6,7), true, (15963/100000)⟩, ⟨areaIndex (3,6,7), true, (14093/125000)⟩, ⟨areaIndex (2,1,6), true, (60351/500000)⟩, ⟨areaIndex (0,1,7), true, (22847/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 46, [278, 74, 24, 291, 56, 81, 251], ⟨areaIndex (2,1,8), true, (18977/100000)⟩⟩, ⟨.polynomial 14, [282, 0, 275, 292, 279, 59, 213], ⟨areaIndex (2,5,8), true, (172377/1000000)⟩⟩, ⟨.polynomial 69, [285, 58, 33, 20, 29, 277, 48], ⟨areaIndex (0,2,6), true, (137369/1000000)⟩⟩, ⟨.polynomial 48, [15, 278, 41, 59, 306, 281, 215], ⟨areaIndex (0,5,6), true, (46727/250000)⟩⟩, ⟨.polynomial 49, [307, 64, 49, 60, 6, 279, 216], ⟨areaIndex (0,6,7), true, (32207/250000)⟩⟩, ⟨.polynomial 50, [50, 23, 288, 25, 55, 280, 51], ⟨areaIndex (2,4,6), true, (33671/250000)⟩⟩, ⟨.polynomial 16, [59, 24, 289, 284, 17, 281, 52], ⟨areaIndex (2,5,6), true, (158493/1000000)⟩⟩, ⟨.polynomial 52, [278, 67, 21, 277, 286, 275, 218], ⟨areaIndex (1,7,8), true, (42009/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,7,8), true, (42009/250000)⟩, ⟨areaIndex (2,5,6), true, (158493/1000000)⟩, ⟨areaIndex (2,4,6), true, (33671/250000)⟩, ⟨areaIndex (0,6,7), true, (32207/250000)⟩, ⟨areaIndex (0,5,6), true, (46727/250000)⟩, ⟨areaIndex (0,2,6), true, (137369/1000000)⟩, ⟨areaIndex (2,5,8), true, (172377/1000000)⟩, ⟨areaIndex (2,1,8), true, (18977/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 53, [320, 11, 299, 3, 312, 291, 37], ⟨areaIndex (0,2,8), true, (115589/1000000)⟩⟩, ⟨.polynomial 19, [6, 312, 3], ⟨areaIndex (0,2,4), true, (365053/1000000)⟩⟩, ⟨.polynomial 20, [7, 6, 3], ⟨areaIndex (0,2,5), true, (48277/100000)⟩⟩, ⟨.polynomial 70, [8, 6, 294], ⟨areaIndex (0,2,7), true, (359197/1000000)⟩⟩, ⟨.polynomial 21, [29, 315, 52], ⟨areaIndex (0,3,4), true, (12879/31250)⟩⟩, ⟨.polynomial 54, [30, 9, 52], ⟨areaIndex (0,3,5), true, (13707/25000)⟩⟩, ⟨.polynomial 22, [314, 21, 282], ⟨areaIndex (0,5,1), true, (46097/125000)⟩⟩, ⟨.polynomial 23, [11, 310, 66], ⟨areaIndex (0,5,8), true, (45447/100000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,5,8), true, (45447/100000)⟩, ⟨areaIndex (0,5,1), true, (46097/125000)⟩, ⟨areaIndex (0,3,5), true, (13707/25000)⟩, ⟨areaIndex (0,3,4), true, (12879/31250)⟩, ⟨areaIndex (0,2,7), true, (359197/1000000)⟩, ⟨areaIndex (0,2,5), true, (48277/100000)⟩, ⟨areaIndex (0,2,4), true, (365053/1000000)⟩, ⟨areaIndex (0,2,8), true, (115589/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 55, [11, 311, 19], ⟨areaIndex (0,7,8), true, (332591/1000000)⟩⟩, ⟨.polynomial 71, [11, 23, 18], ⟨areaIndex (2,4,1), true, (91871/200000)⟩⟩, ⟨.polynomial 72, [264, 11, 24], ⟨areaIndex (5,1,6), false, (112027/200000)⟩⟩, ⟨.polynomial 24, [25, 302, 23], ⟨areaIndex (2,1,7), true, (93333/250000)⟩⟩, ⟨.polynomial 56, [60, 295, 21], ⟨areaIndex (3,4,1), true, (235799/500000)⟩⟩, ⟨.polynomial 57, [296, 26, 25], ⟨areaIndex (3,1,7), true, (182687/500000)⟩⟩, ⟨.polynomial 77, [290, 75, 26], ⟨areaIndex (5,1,6), true, (354873/1000000)⟩⟩, ⟨.polynomial 58, [291, 33, 15], ⟨areaIndex (5,1,8), true, (376067/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (5,1,8), true, (376067/1000000)⟩, ⟨areaIndex (5,1,6), true, (354873/1000000)⟩, ⟨areaIndex (3,1,7), true, (182687/500000)⟩, ⟨areaIndex (3,4,1), true, (235799/500000)⟩, ⟨areaIndex (2,1,7), true, (93333/250000)⟩, ⟨areaIndex (5,1,6), false, (112027/200000)⟩, ⟨areaIndex (2,4,1), true, (91871/200000)⟩, ⟨areaIndex (0,7,8), true, (332591/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 73, [49, 281], ⟨areaIndex (2,4,8), true, (3449/31250)⟩⟩, ⟨.polynomial 59, [8, 228], ⟨areaIndex (2,7,8), true, (37907/250000)⟩⟩, ⟨.polynomial 25, [11], ⟨areaIndex (0,3,1), true, (46097/125000)⟩⟩, ⟨.polynomial 26, [6], ⟨areaIndex (4,5,1), false, (264201/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [285, 22, 331, 25, 328, 39, 300], ⟨areaIndex (5,6,7), true, (25647/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [232, 312, 24, 26, 54, 4, 73], ⟨areaIndex (4,6,8), true, (31393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,8, true⟩, [233, 313, 25, 27, 14, 28, 40], ⟨areaIndex (5,6,8), true, (185017/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [280, 299, 38, 331, 21, 321, 13], ⟨areaIndex (2,4,7), true, (115779/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,4,7), true, (115779/500000)⟩, ⟨areaIndex (5,6,8), true, (185017/1000000)⟩, ⟨areaIndex (4,6,8), true, (31393/200000)⟩, ⟨areaIndex (5,6,7), true, (25647/250000)⟩, ⟨areaIndex (4,5,1), false, (264201/500000)⟩, ⟨areaIndex (0,3,1), true, (46097/125000)⟩, ⟨areaIndex (2,7,8), true, (37907/250000)⟩, ⟨areaIndex (2,4,8), true, (3449/31250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [281, 300, 39, 332, 21, 319], ⟨areaIndex (2,5,7), true, (8291/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [282, 301, 40, 333, 20, 314, 12], ⟨areaIndex (3,4,7), true, (106613/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [283, 302, 41, 334, 20, 312], ⟨areaIndex (3,5,7), true, (175051/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [284, 303, 42, 335, 8, 279], ⟨areaIndex (3,1,7), false, (288757/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [285, 304, 43, 336, 339, 74, 37], ⟨areaIndex (4,6,7), true, (12159/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [286, 305, 44, 337, 62, 308, 50], ⟨areaIndex (4,7,8), true, (9143/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [287, 306, 45, 338, 22, 14], ⟨areaIndex (5,7,8), true, (14629/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [287, 8, 334, 35, 351, 54, 330], ⟨areaIndex (2,3,6), true, (95043/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,3,6), true, (95043/1000000)⟩, ⟨areaIndex (5,7,8), true, (14629/125000)⟩, ⟨areaIndex (4,7,8), true, (9143/62500)⟩, ⟨areaIndex (4,6,7), true, (12159/100000)⟩, ⟨areaIndex (3,1,7), false, (288757/500000)⟩, ⟨areaIndex (3,5,7), true, (175051/1000000)⟩, ⟨areaIndex (3,4,7), true, (106613/500000)⟩, ⟨areaIndex (2,5,7), true, (8291/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [286, 17, 46, 33, 331, 54, 56], ⟨areaIndex (3,6,8), true, (12501/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [287, 309, 21, 8, 287], ⟨areaIndex (2,1,7), false, (58051/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [0, 46, 325, 48, 336, 21, 8], ⟨areaIndex (3,4,6), true, (3573/20000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [1, 47, 326, 49, 58, 321, 8], ⟨areaIndex (3,5,6), true, (218511/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [2, 48, 327, 50, 334, 318, 316], ⟨areaIndex (4,5,6), true, (70703/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [289, 22, 320, 1, 31, 18], ⟨areaIndex (0,3,6), true, (150111/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [290, 23, 321, 2, 64, 333], ⟨areaIndex (2,1,6), true, (121561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [291, 24, 322, 3, 291], ⟨areaIndex (3,5,6), false, (214311/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,5,6), false, (214311/500000)⟩, ⟨areaIndex (2,1,6), true, (121561/1000000)⟩, ⟨areaIndex (0,3,6), true, (150111/1000000)⟩, ⟨areaIndex (4,5,6), true, (70703/500000)⟩, ⟨areaIndex (3,5,6), true, (218511/1000000)⟩, ⟨areaIndex (3,4,6), true, (3573/20000)⟩, ⟨areaIndex (2,1,7), false, (58051/100000)⟩, ⟨areaIndex (3,6,8), true, (12501/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [292, 316, 26, 13, 21, 33], ⟨areaIndex (0,1,7), true, (24107/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [21, 317, 319, 321, 36, 35, 22], ⟨areaIndex (0,3,7), true, (407999/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [31, 54, 21, 318, 65, 68, 10], ⟨areaIndex (2,3,7), true, (104221/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [32, 55, 22, 319, 3, 326], ⟨areaIndex (3,6,7), false, (261923/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [33, 56, 23, 320, 66, 68, 11], ⟨areaIndex (3,7,8), true, (13243/125000)⟩⟩, ⟨.polynomial 60, [7, 49, 9], ⟨areaIndex (0,3,5), true, (55553/100000)⟩⟩, ⟨.polynomial 31, [357, 349, 24], ⟨areaIndex (0,4,8), true, (68593/200000)⟩⟩, ⟨.polynomial 0, [355, 6, 323], ⟨areaIndex (0,5,1), true, (47357/125000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,5,1), true, (47357/125000)⟩, ⟨areaIndex (0,4,8), true, (68593/200000)⟩, ⟨areaIndex (0,3,5), true, (55553/100000)⟩, ⟨areaIndex (3,7,8), true, (13243/125000)⟩, ⟨areaIndex (3,6,7), false, (261923/1000000)⟩, ⟨areaIndex (2,3,7), true, (104221/1000000)⟩, ⟨areaIndex (0,3,7), true, (407999/1000000)⟩, ⟨areaIndex (0,1,7), true, (24107/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 32, [52, 351, 25], ⟨areaIndex (0,5,8), true, (18597/40000)⟩⟩, ⟨.polynomial 74, [51, 10, 58], ⟨areaIndex (2,4,1), true, (230107/500000)⟩⟩, ⟨.polynomial 61, [11, 341, 62], ⟨areaIndex (2,1,7), true, (374191/1000000)⟩⟩, ⟨.polynomial 62, [16, 334, 60], ⟨areaIndex (3,4,1), true, (475619/1000000)⟩⟩, ⟨.polynomial 78, [328, 31, 64], ⟨areaIndex (5,1,6), true, (177609/500000)⟩⟩, ⟨.polynomial 63, [329, 22, 53], ⟨areaIndex (5,1,8), true, (94517/250000)⟩⟩, ⟨.polynomial 34, [374, 340, 35, 77, 313], ⟨areaIndex (2,3,1), true, (120867/1000000)⟩⟩, ⟨.polynomial 79, [375, 10, 13, 354, 63], ⟨areaIndex (0,3,8), true, (95957/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,3,8), true, (95957/1000000)⟩, ⟨areaIndex (2,3,1), true, (120867/1000000)⟩, ⟨areaIndex (5,1,8), true, (94517/250000)⟩, ⟨areaIndex (5,1,6), true, (177609/500000)⟩, ⟨areaIndex (3,4,1), true, (475619/1000000)⟩, ⟨areaIndex (2,1,7), true, (374191/1000000)⟩, ⟨areaIndex (2,4,1), true, (230107/500000)⟩, ⟨areaIndex (0,5,8), true, (18597/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 64, [10, 339, 37, 20, 308], ⟨areaIndex (0,3,6), true, (943/6250)⟩⟩, ⟨.polynomial 35, [38, 79, 1, 343, 316], ⟨areaIndex (3,1,8), true, (24421/200000)⟩⟩, ⟨.polynomial 5, [3, 80, 357, 344, 308], ⟨areaIndex (2,3,5), true, (112743/1000000)⟩⟩, ⟨.polynomial 37, [348, 1, 346, 345, 279], ⟨areaIndex (3,5,8), true, (110433/1000000)⟩⟩, ⟨.polynomial 38, [8, 339, 347, 342, 279], ⟨areaIndex (4,1,8), true, (7167/31250)⟩⟩, ⟨.polynomial 39, [58, 343, 13, 359, 315], ⟨areaIndex (0,4,5), true, (232999/1000000)⟩⟩, ⟨.polynomial 40, [370, 8, 13, 338, 319], ⟨areaIndex (5,7,8), true, (118787/1000000)⟩⟩, ⟨.polynomial 65, [44, 345, 15, 11, 315], ⟨areaIndex (0,4,1), true, (40371/125000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,4,1), true, (40371/125000)⟩, ⟨areaIndex (5,7,8), true, (118787/1000000)⟩, ⟨areaIndex (0,4,5), true, (232999/1000000)⟩, ⟨areaIndex (4,1,8), true, (7167/31250)⟩, ⟨areaIndex (3,5,8), true, (110433/1000000)⟩, ⟨areaIndex (2,3,5), true, (112743/1000000)⟩, ⟨areaIndex (3,1,8), true, (24421/200000)⟩, ⟨areaIndex (0,3,6), true, (943/6250)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 41, [45, 11, 16, 347, 316], ⟨areaIndex (0,1,6), true, (47413/250000)⟩⟩, ⟨.polynomial 42, [46, 341, 17, 51, 317], ⟨areaIndex (0,1,7), true, (98529/500000)⟩⟩, ⟨.polynomial 9, [11, 13, 361, 349, 318], ⟨areaIndex (2,1,6), true, (6131/50000)⟩⟩, ⟨.polynomial 75, [35, 375, 358, 21, 24, 71, 331], ⟨areaIndex (3,6,7), true, (115917/1000000)⟩⟩, ⟨.polynomial 66, [1, 376, 359, 20, 17, 72, 332], ⟨areaIndex (1,6,7), true, (168951/1000000)⟩⟩, ⟨.polynomial 67, [360, 20, 51, 73, 359, 377, 333], ⟨areaIndex (6,7,8), true, (116271/1000000)⟩⟩, ⟨.polynomial 43, [368, 4, 352, 66, 20, 378, 324], ⟨areaIndex (0,4,7), true, (41623/200000)⟩⟩, ⟨.polynomial 68, [7, 72, 6, 369, 382, 366, 335], ⟨areaIndex (4,1,6), true, (105943/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (4,1,6), true, (105943/500000)⟩, ⟨areaIndex (0,4,7), true, (41623/200000)⟩, ⟨areaIndex (6,7,8), true, (116271/1000000)⟩, ⟨areaIndex (1,6,7), true, (168951/1000000)⟩, ⟨areaIndex (3,6,7), true, (115917/1000000)⟩, ⟨areaIndex (2,1,6), true, (6131/50000)⟩, ⟨areaIndex (0,1,7), true, (98529/500000)⟩, ⟨areaIndex (0,1,6), true, (47413/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 76, [32, 38, 358, 363, 355, 47, 19], ⟨areaIndex (2,3,7), false, (2971/6250)⟩⟩, ⟨.polynomial 46, [359, 72, 25, 372, 54, 79, 332], ⟨areaIndex (2,1,8), true, (102123/500000)⟩⟩, ⟨.polynomial 14, [363, 0, 356, 373, 360, 57, 294], ⟨areaIndex (2,5,8), true, (177209/1000000)⟩⟩, ⟨.polynomial 69, [366, 56, 78, 20, 71, 358, 47], ⟨areaIndex (0,2,6), true, (144191/1000000)⟩⟩, ⟨.polynomial 48, [14, 359, 39, 57, 387, 362, 296], ⟨areaIndex (0,5,6), true, (191897/1000000)⟩⟩, ⟨.polynomial 49, [388, 63, 48, 58, 6, 360, 297], ⟨areaIndex (0,6,7), true, (136163/1000000)⟩⟩, ⟨.polynomial 50, [49, 23, 369, 26, 54, 361, 50], ⟨areaIndex (2,4,6), true, (139327/1000000)⟩⟩, ⟨.polynomial 16, [58, 24, 370, 365, 54, 362, 51], ⟨areaIndex (2,5,6), true, (159931/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,5,6), true, (159931/1000000)⟩, ⟨areaIndex (2,4,6), true, (139327/1000000)⟩, ⟨areaIndex (0,6,7), true, (136163/1000000)⟩, ⟨areaIndex (0,5,6), true, (191897/1000000)⟩, ⟨areaIndex (0,2,6), true, (144191/1000000)⟩, ⟨areaIndex (2,5,8), true, (177209/1000000)⟩, ⟨areaIndex (2,1,8), true, (102123/500000)⟩, ⟨areaIndex (2,3,7), false, (2971/6250)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 52, [359, 66, 20, 358, 367, 356, 299], ⟨areaIndex (1,7,8), true, (21609/125000)⟩⟩, ⟨.polynomial 53, [401, 11, 380, 3, 25, 372, 37], ⟨areaIndex (0,2,8), true, (123701/1000000)⟩⟩, ⟨.polynomial 19, [6, 393, 3], ⟨areaIndex (0,2,4), true, (188259/500000)⟩⟩, ⟨.polynomial 20, [7, 6, 3], ⟨areaIndex (0,2,5), true, (496019/1000000)⟩⟩, ⟨.polynomial 70, [8, 6, 375], ⟨areaIndex (0,2,7), true, (186677/500000)⟩⟩, ⟨.polynomial 21, [28, 396, 50], ⟨areaIndex (0,3,4), true, (42253/100000)⟩⟩, ⟨.polynomial 54, [29, 9, 50], ⟨areaIndex (0,3,5), true, (70161/125000)⟩⟩, ⟨.polynomial 22, [395, 21, 363], ⟨areaIndex (0,5,1), true, (191529/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,5,1), true, (191529/500000)⟩, ⟨areaIndex (0,3,5), true, (70161/125000)⟩, ⟨areaIndex (0,3,4), true, (42253/100000)⟩, ⟨areaIndex (0,2,7), true, (186677/500000)⟩, ⟨areaIndex (0,2,5), true, (496019/1000000)⟩, ⟨areaIndex (0,2,4), true, (188259/500000)⟩, ⟨areaIndex (0,2,8), true, (123701/1000000)⟩, ⟨areaIndex (1,7,8), true, (21609/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 23, [11, 391, 65], ⟨areaIndex (0,5,8), true, (234957/500000)⟩⟩, ⟨.polynomial 55, [11, 392, 19], ⟨areaIndex (0,7,8), true, (172717/500000)⟩⟩, ⟨.polynomial 71, [11, 23, 18], ⟨areaIndex (2,4,1), true, (473833/1000000)⟩⟩, ⟨.polynomial 72, [345, 11, 24], ⟨areaIndex (5,1,6), false, (556779/1000000)⟩⟩, ⟨.polynomial 24, [25, 383, 23], ⟨areaIndex (2,1,7), true, (384571/1000000)⟩⟩, ⟨.polynomial 56, [58, 376, 21], ⟨areaIndex (3,4,1), true, (30221/62500)⟩⟩, ⟨.polynomial 57, [377, 26, 25], ⟨areaIndex (3,1,7), true, (94467/250000)⟩⟩, ⟨.polynomial 77, [371, 74, 26], ⟨areaIndex (5,1,6), true, (364539/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (5,1,6), true, (364539/1000000)⟩, ⟨areaIndex (3,1,7), true, (94467/250000)⟩, ⟨areaIndex (3,4,1), true, (30221/62500)⟩, ⟨areaIndex (2,1,7), true, (384571/1000000)⟩, ⟨areaIndex (5,1,6), false, (556779/1000000)⟩, ⟨areaIndex (2,4,1), true, (473833/1000000)⟩, ⟨areaIndex (0,7,8), true, (172717/500000)⟩, ⟨areaIndex (0,5,8), true, (234957/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 58, [372, 33, 15], ⟨areaIndex (5,1,8), true, (384659/1000000)⟩⟩, ⟨.polynomial 73, [50, 362], ⟨areaIndex (2,4,8), true, (111639/1000000)⟩⟩, ⟨.polynomial 59, [8, 309], ⟨areaIndex (2,7,8), true, (157483/1000000)⟩⟩, ⟨.polynomial 25, [11], ⟨areaIndex (0,3,1), true, (191529/500000)⟩⟩, ⟨.polynomial 26, [6], ⟨areaIndex (4,5,1), false, (32279/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [366, 22, 412, 25, 409, 76, 381], ⟨areaIndex (5,6,7), true, (51407/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [313, 393, 24, 26, 55, 4, 72], ⟨areaIndex (4,6,8), true, (31853/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,8, true⟩, [314, 394, 25, 27, 14, 28, 40], ⟨areaIndex (5,6,8), true, (38349/200000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (5,6,8), true, (38349/200000)⟩, ⟨areaIndex (4,6,8), true, (31853/200000)⟩, ⟨areaIndex (5,6,7), true, (51407/500000)⟩, ⟨areaIndex (4,5,1), false, (32279/62500)⟩, ⟨areaIndex (0,3,1), true, (191529/500000)⟩, ⟨areaIndex (2,7,8), true, (157483/1000000)⟩, ⟨areaIndex (2,4,8), true, (111639/1000000)⟩, ⟨areaIndex (5,1,8), true, (384659/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [361, 380, 38, 412, 21, 402, 13], ⟨areaIndex (2,4,7), true, (235213/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [362, 381, 39, 413, 21, 400], ⟨areaIndex (2,5,7), true, (167687/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [363, 382, 40, 414, 20, 395, 12], ⟨areaIndex (3,4,7), true, (108187/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [364, 383, 41, 415, 20, 393], ⟨areaIndex (3,5,7), true, (44221/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [365, 384, 42, 416, 8, 360], ⟨areaIndex (3,1,7), false, (575501/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [366, 385, 43, 417, 420, 72, 37], ⟨areaIndex (4,6,7), true, (24841/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [367, 386, 44, 418, 63, 389, 49], ⟨areaIndex (4,7,8), true, (29487/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [368, 387, 45, 419, 22, 14], ⟨areaIndex (5,7,8), true, (120419/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (5,7,8), true, (120419/1000000)⟩, ⟨areaIndex (4,7,8), true, (29487/200000)⟩, ⟨areaIndex (4,6,7), true, (24841/200000)⟩, ⟨areaIndex (3,1,7), false, (575501/1000000)⟩, ⟨areaIndex (3,5,7), true, (44221/250000)⟩, ⟨areaIndex (3,4,7), true, (108187/500000)⟩, ⟨areaIndex (2,5,7), true, (167687/1000000)⟩, ⟨areaIndex (2,4,7), true, (235213/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [368, 8, 415, 35, 432, 53, 411], ⟨areaIndex (2,3,6), true, (47547/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [367, 17, 46, 33, 412, 53, 55], ⟨areaIndex (3,6,8), true, (25273/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [368, 390, 21, 8, 368], ⟨areaIndex (2,1,7), false, (578643/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [0, 46, 406, 48, 417, 21, 8], ⟨areaIndex (3,4,6), true, (181911/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [1, 47, 407, 49, 57, 402, 8], ⟨areaIndex (3,5,6), true, (43951/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [2, 48, 408, 50, 415, 399, 397], ⟨areaIndex (4,5,6), true, (35663/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [370, 22, 401, 1, 31, 18], ⟨areaIndex (0,3,6), true, (31119/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [371, 23, 402, 2, 64, 414], ⟨areaIndex (2,1,6), true, (24781/200000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,1,6), true, (24781/200000)⟩, ⟨areaIndex (0,3,6), true, (31119/200000)⟩, ⟨areaIndex (4,5,6), true, (35663/250000)⟩, ⟨areaIndex (3,5,6), true, (43951/200000)⟩, ⟨areaIndex (3,4,6), true, (181911/1000000)⟩, ⟨areaIndex (2,1,7), false, (578643/1000000)⟩, ⟨areaIndex (3,6,8), true, (25273/250000)⟩, ⟨areaIndex (2,3,6), true, (47547/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [372, 24, 403, 3, 372], ⟨areaIndex (3,5,6), false, (104739/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [373, 397, 26, 13, 21, 33], ⟨areaIndex (0,1,7), true, (41157/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [21, 398, 400, 402, 36, 35, 22], ⟨areaIndex (0,3,7), true, (422259/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [31, 54, 21, 399, 64, 68, 10], ⟨areaIndex (2,3,7), true, (13151/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [32, 55, 22, 400, 3, 407], ⟨areaIndex (3,6,7), false, (6361/25000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [33, 56, 23, 401, 65, 67, 11], ⟨areaIndex (3,7,8), true, (53903/500000)⟩⟩, ⟨.polynomial 60, [7, 49, 9], ⟨areaIndex (0,3,5), true, (567247/1000000)⟩⟩, ⟨.polynomial 31, [438, 430, 24], ⟨areaIndex (0,4,8), true, (69053/200000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,4,8), true, (69053/200000)⟩, ⟨areaIndex (0,3,5), true, (567247/1000000)⟩, ⟨areaIndex (3,7,8), true, (53903/500000)⟩, ⟨areaIndex (3,6,7), false, (6361/25000)⟩, ⟨areaIndex (2,3,7), true, (13151/125000)⟩, ⟨areaIndex (0,3,7), true, (422259/1000000)⟩, ⟨areaIndex (0,1,7), true, (41157/200000)⟩, ⟨areaIndex (3,5,6), false, (104739/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 0, [436, 6, 404], ⟨areaIndex (0,5,1), true, (78357/200000)⟩⟩, ⟨.polynomial 32, [52, 432, 25], ⟨areaIndex (0,5,8), true, (238321/500000)⟩⟩, ⟨.polynomial 74, [51, 10, 58], ⟨areaIndex (2,4,1), true, (237559/500000)⟩⟩, ⟨.polynomial 61, [11, 422, 62], ⟨areaIndex (2,1,7), true, (6029/15625)⟩⟩, ⟨.polynomial 62, [16, 415, 60], ⟨areaIndex (3,4,1), true, (486797/1000000)⟩⟩, ⟨.polynomial 78, [409, 31, 64], ⟨areaIndex (5,1,6), true, (72953/200000)⟩⟩, ⟨.polynomial 63, [410, 22, 53], ⟨areaIndex (5,1,8), true, (386291/1000000)⟩⟩, ⟨.polynomial 34, [455, 421, 35, 76, 394], ⟨areaIndex (2,3,1), true, (122909/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,3,1), true, (122909/1000000)⟩, ⟨areaIndex (5,1,8), true, (386291/1000000)⟩, ⟨areaIndex (5,1,6), true, (72953/200000)⟩, ⟨areaIndex (3,4,1), true, (486797/1000000)⟩, ⟨areaIndex (2,1,7), true, (6029/15625)⟩, ⟨areaIndex (2,4,1), true, (237559/500000)⟩, ⟨areaIndex (0,5,8), true, (238321/500000)⟩, ⟨areaIndex (0,5,1), true, (78357/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 79, [456, 10, 13, 435, 63], ⟨areaIndex (0,3,8), true, (51851/500000)⟩⟩, ⟨.polynomial 35, [37, 77, 0, 423, 396], ⟨areaIndex (3,1,8), true, (130373/1000000)⟩⟩, ⟨.polynomial 5, [2, 78, 437, 424, 388], ⟨areaIndex (2,3,5), true, (11321/100000)⟩⟩, ⟨.polynomial 37, [428, 1, 426, 425, 359], ⟨areaIndex (3,5,8), true, (111849/1000000)⟩⟩, ⟨.polynomial 38, [7, 419, 427, 422, 359], ⟨areaIndex (4,1,8), true, (116371/500000)⟩⟩, ⟨.polynomial 39, [57, 423, 12, 439, 395], ⟨areaIndex (0,4,5), true, (239879/1000000)⟩⟩, ⟨.polynomial 40, [450, 7, 12, 418, 399], ⟨areaIndex (5,7,8), true, (121597/1000000)⟩⟩, ⟨.polynomial 65, [43, 425, 14, 10, 395], ⟨areaIndex (0,4,1), true, (169763/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,4,1), true, (169763/500000)⟩, ⟨areaIndex (5,7,8), true, (121597/1000000)⟩, ⟨areaIndex (0,4,5), true, (239879/1000000)⟩, ⟨areaIndex (4,1,8), true, (116371/500000)⟩, ⟨areaIndex (3,5,8), true, (111849/1000000)⟩, ⟨areaIndex (2,3,5), true, (11321/100000)⟩, ⟨areaIndex (3,1,8), true, (130373/1000000)⟩, ⟨areaIndex (0,3,8), true, (51851/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 41, [44, 10, 15, 427, 396], ⟨areaIndex (0,1,6), true, (40197/200000)⟩⟩, ⟨.polynomial 42, [45, 421, 16, 50, 397], ⟨areaIndex (0,1,7), true, (209547/1000000)⟩⟩, ⟨.polynomial 9, [10, 12, 441, 429, 398], ⟨areaIndex (2,1,6), true, (62393/500000)⟩⟩, ⟨.polynomial 75, [34, 455, 438, 20, 23, 70, 411], ⟨areaIndex (3,6,7), true, (118531/1000000)⟩⟩, ⟨.polynomial 66, [1, 456, 439, 19, 16, 71, 412], ⟨areaIndex (1,6,7), true, (35387/200000)⟩⟩, ⟨.polynomial 67, [440, 19, 50, 72, 439, 457, 413], ⟨areaIndex (6,7,8), true, (4823/40000)⟩⟩, ⟨.polynomial 43, [448, 4, 432, 65, 19, 458, 404], ⟨areaIndex (0,4,7), true, (216863/1000000)⟩⟩, ⟨.polynomial 68, [7, 71, 6, 449, 462, 446, 415], ⟨areaIndex (4,1,6), true, (54759/250000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (4,1,6), true, (54759/250000)⟩, ⟨areaIndex (0,4,7), true, (216863/1000000)⟩, ⟨areaIndex (6,7,8), true, (4823/40000)⟩, ⟨areaIndex (1,6,7), true, (35387/200000)⟩, ⟨areaIndex (3,6,7), true, (118531/1000000)⟩, ⟨areaIndex (2,1,6), true, (62393/500000)⟩, ⟨areaIndex (0,1,7), true, (209547/1000000)⟩, ⟨areaIndex (0,1,6), true, (40197/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 45, [52, 443, 435, 67, 7, 28, 37], ⟨areaIndex (0,3,6), true, (158113/1000000)⟩⟩, ⟨.polynomial 76, [32, 38, 439, 444, 436, 47, 19], ⟨areaIndex (2,3,7), false, (88983/200000)⟩⟩, ⟨.polynomial 46, [440, 72, 25, 453, 54, 79, 413], ⟨areaIndex (2,1,8), true, (216961/1000000)⟩⟩, ⟨.polynomial 14, [444, 0, 437, 454, 441, 57, 375], ⟨areaIndex (2,5,8), true, (18061/100000)⟩⟩, ⟨.polynomial 69, [447, 56, 78, 20, 71, 439, 47], ⟨areaIndex (0,2,6), true, (30263/200000)⟩⟩, ⟨.polynomial 48, [15, 440, 39, 57, 468, 443, 377], ⟨areaIndex (0,5,6), true, (196247/1000000)⟩⟩, ⟨.polynomial 49, [469, 63, 48, 58, 7, 441, 378], ⟨areaIndex (0,6,7), true, (142701/1000000)⟩⟩, ⟨.polynomial 50, [49, 23, 450, 26, 54, 442, 50], ⟨areaIndex (2,4,6), true, (143201/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,4,6), true, (143201/1000000)⟩, ⟨areaIndex (0,6,7), true, (142701/1000000)⟩, ⟨areaIndex (0,5,6), true, (196247/1000000)⟩, ⟨areaIndex (0,2,6), true, (30263/200000)⟩, ⟨areaIndex (2,5,8), true, (18061/100000)⟩, ⟨areaIndex (2,1,8), true, (216961/1000000)⟩, ⟨areaIndex (2,3,7), false, (88983/200000)⟩, ⟨areaIndex (0,3,6), true, (158113/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 16, [58, 24, 451, 446, 54, 443, 51], ⟨areaIndex (2,5,6), true, (32241/200000)⟩⟩, ⟨.polynomial 52, [440, 66, 21, 439, 448, 437, 380], ⟨areaIndex (1,7,8), true, (1771/10000)⟩⟩, ⟨.polynomial 53, [482, 12, 461, 3, 25, 453, 37], ⟨areaIndex (0,2,8), true, (134133/1000000)⟩⟩, ⟨.polynomial 80, [7, 4, 33, 454, 0, 61, 427], ⟨areaIndex (6,7,8), true, (60791/500000)⟩⟩, ⟨.polynomial 19, [7, 475, 4], ⟨areaIndex (0,2,4), true, (96879/250000)⟩⟩, ⟨.polynomial 20, [8, 7, 4], ⟨areaIndex (0,2,5), true, (508767/1000000)⟩⟩, ⟨.polynomial 70, [9, 7, 457], ⟨areaIndex (0,2,7), true, (48377/125000)⟩⟩, ⟨.polynomial 21, [14, 478, 51], ⟨areaIndex (0,3,4), true, (6766/15625)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,3,4), true, (6766/15625)⟩, ⟨areaIndex (0,2,7), true, (48377/125000)⟩, ⟨areaIndex (0,2,5), true, (508767/1000000)⟩, ⟨areaIndex (0,2,4), true, (96879/250000)⟩, ⟨areaIndex (6,7,8), true, (60791/500000)⟩, ⟨areaIndex (0,2,8), true, (134133/1000000)⟩, ⟨areaIndex (1,7,8), true, (1771/10000)⟩, ⟨areaIndex (2,5,6), true, (32241/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 54, [15, 10, 51], ⟨areaIndex (0,3,5), true, (114823/200000)⟩⟩, ⟨.polynomial 22, [477, 23, 445], ⟨areaIndex (0,5,1), true, (395547/1000000)⟩⟩, ⟨.polynomial 23, [12, 473, 66], ⟨areaIndex (0,5,8), true, (15031/31250)⟩⟩, ⟨.polynomial 55, [12, 474, 7], ⟨areaIndex (0,7,8), true, (357283/1000000)⟩⟩, ⟨.polynomial 71, [12, 25, 20], ⟨areaIndex (2,4,1), true, (487023/1000000)⟩⟩, ⟨.polynomial 72, [427, 12, 26], ⟨areaIndex (5,1,6), false, (553339/1000000)⟩⟩, ⟨.polynomial 24, [27, 465, 25], ⟨areaIndex (2,1,7), true, (394721/1000000)⟩⟩, ⟨.polynomial 56, [59, 458, 23], ⟨areaIndex (3,4,1), true, (493947/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,4,1), true, (493947/1000000)⟩, ⟨areaIndex (2,1,7), true, (394721/1000000)⟩, ⟨areaIndex (5,1,6), false, (553339/1000000)⟩, ⟨areaIndex (2,4,1), true, (487023/1000000)⟩, ⟨areaIndex (0,7,8), true, (357283/1000000)⟩, ⟨areaIndex (0,5,8), true, (15031/31250)⟩, ⟨areaIndex (0,5,1), true, (395547/1000000)⟩, ⟨areaIndex (0,3,5), true, (114823/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 57, [459, 28, 27], ⟨areaIndex (3,1,7), true, (194233/500000)⟩⟩, ⟨.polynomial 77, [453, 75, 28], ⟨areaIndex (5,1,6), true, (372749/1000000)⟩⟩, ⟨.polynomial 58, [454, 35, 16], ⟨areaIndex (5,1,8), true, (391697/1000000)⟩⟩, ⟨.polynomial 73, [51, 444], ⟨areaIndex (2,4,8), true, (28097/250000)⟩⟩, ⟨.polynomial 59, [8, 391], ⟨areaIndex (2,7,8), true, (32577/200000)⟩⟩, ⟨.polynomial 25, [11], ⟨areaIndex (0,3,1), true, (395547/1000000)⟩⟩, ⟨.polynomial 26, [6], ⟨areaIndex (4,5,1), false, (506053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [448, 23, 494, 26, 491, 77, 463], ⟨areaIndex (5,6,7), true, (51533/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (5,6,7), true, (51533/500000)⟩, ⟨areaIndex (4,5,1), false, (506053/1000000)⟩, ⟨areaIndex (0,3,1), true, (395547/1000000)⟩, ⟨areaIndex (2,7,8), true, (32577/200000)⟩, ⟨areaIndex (2,4,8), true, (28097/250000)⟩, ⟨areaIndex (5,1,8), true, (391697/1000000)⟩, ⟨areaIndex (5,1,6), true, (372749/1000000)⟩, ⟨areaIndex (3,1,7), true, (194233/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [395, 475, 25, 27, 56, 4, 73], ⟨areaIndex (4,6,8), true, (20103/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,8, true⟩, [396, 476, 26, 28, 14, 29, 42], ⟨areaIndex (5,6,8), true, (98387/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [443, 462, 40, 494, 21, 484, 13], ⟨areaIndex (2,4,7), true, (119311/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [444, 463, 41, 495, 21, 482], ⟨areaIndex (2,5,7), true, (169483/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [445, 464, 42, 496, 20, 477, 12], ⟨areaIndex (3,4,7), true, (219319/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [446, 465, 43, 497, 20, 475], ⟨areaIndex (3,5,7), true, (178691/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [447, 466, 44, 498, 8, 442], ⟨areaIndex (3,1,7), false, (286871/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [448, 467, 45, 499, 502, 73, 39], ⟨areaIndex (4,6,7), true, (31631/250000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (4,6,7), true, (31631/250000)⟩, ⟨areaIndex (3,1,7), false, (286871/500000)⟩, ⟨areaIndex (3,5,7), true, (178691/1000000)⟩, ⟨areaIndex (3,4,7), true, (219319/1000000)⟩, ⟨areaIndex (2,5,7), true, (169483/1000000)⟩, ⟨areaIndex (2,4,7), true, (119311/500000)⟩, ⟨areaIndex (5,6,8), true, (98387/500000)⟩, ⟨areaIndex (4,6,8), true, (20103/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [449, 468, 46, 500, 64, 471, 51], ⟨areaIndex (4,7,8), true, (74119/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [450, 469, 47, 501, 22, 14], ⟨areaIndex (5,7,8), true, (122971/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [450, 8, 497, 36, 514, 55, 493], ⟨areaIndex (2,3,6), true, (11893/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [449, 17, 48, 34, 494, 55, 57], ⟨areaIndex (3,6,8), true, (5149/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [450, 472, 21, 8, 450], ⟨areaIndex (2,1,7), false, (576847/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,5, false⟩, [0, 48, 488, 50, 461, 27, 505], ⟨areaIndex (0,5,6), false, (69121/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [1, 49, 489, 51, 500, 22, 9], ⟨areaIndex (3,4,6), true, (184967/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [2, 50, 490, 52, 60, 485, 9], ⟨areaIndex (3,5,6), true, (22101/100000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (3,5,6), true, (22101/100000)⟩, ⟨areaIndex (3,4,6), true, (184967/1000000)⟩, ⟨areaIndex (0,5,6), false, (69121/200000)⟩, ⟨areaIndex (2,1,7), false, (576847/1000000)⟩, ⟨areaIndex (3,6,8), true, (5149/50000)⟩, ⟨areaIndex (2,3,6), true, (11893/125000)⟩, ⟨areaIndex (5,7,8), true, (122971/1000000)⟩, ⟨areaIndex (4,7,8), true, (74119/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [3, 51, 491, 53, 498, 482, 480], ⟨areaIndex (4,5,6), true, (143743/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [453, 23, 484, 1, 32, 19], ⟨areaIndex (0,3,6), true, (80327/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [454, 24, 485, 2, 66, 497], ⟨areaIndex (2,1,6), true, (62953/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [455, 25, 486, 3, 455], ⟨areaIndex (3,5,6), false, (205373/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [456, 480, 27, 14, 22, 34], ⟨areaIndex (0,1,7), true, (217277/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [22, 481, 483, 485, 37, 36, 23], ⟨areaIndex (0,3,7), true, (1741/4000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [32, 57, 22, 482, 67, 70, 11], ⟨areaIndex (2,3,7), true, (26523/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [33, 58, 23, 483, 3, 490], ⟨areaIndex (3,6,7), false, (247883/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (3,6,7), false, (247883/1000000)⟩, ⟨areaIndex (2,3,7), true, (26523/250000)⟩, ⟨areaIndex (0,3,7), true, (1741/4000)⟩, ⟨areaIndex (0,1,7), true, (217277/1000000)⟩, ⟨areaIndex (3,5,6), false, (205373/500000)⟩, ⟨areaIndex (2,1,6), true, (62953/500000)⟩, ⟨areaIndex (0,3,6), true, (80327/500000)⟩, ⟨areaIndex (4,5,6), true, (143743/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [34, 59, 24, 484, 68, 70, 12], ⟨areaIndex (3,7,8), true, (55459/500000)⟩⟩, ⟨.polynomial 60, [7, 51, 9], ⟨areaIndex (0,3,5), true, (577911/1000000)⟩⟩, ⟨.polynomial 31, [521, 513, 25], ⟨areaIndex (0,4,8), true, (43353/125000)⟩⟩, ⟨.polynomial 0, [519, 6, 487], ⟨areaIndex (0,5,1), true, (403277/1000000)⟩⟩, ⟨.polynomial 32, [54, 515, 26], ⟨areaIndex (0,5,8), true, (486021/1000000)⟩⟩, ⟨.polynomial 74, [53, 10, 61], ⟨areaIndex (2,4,1), true, (488143/1000000)⟩⟩, ⟨.polynomial 61, [11, 505, 65], ⟨areaIndex (2,1,7), true, (395841/1000000)⟩⟩, ⟨.polynomial 62, [16, 498, 63], ⟨areaIndex (3,4,1), true, (497003/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,4,1), true, (497003/1000000)⟩, ⟨areaIndex (2,1,7), true, (395841/1000000)⟩, ⟨areaIndex (2,4,1), true, (488143/1000000)⟩, ⟨areaIndex (0,5,8), true, (486021/1000000)⟩, ⟨areaIndex (0,5,1), true, (403277/1000000)⟩, ⟨areaIndex (0,4,8), true, (43353/125000)⟩, ⟨areaIndex (0,3,5), true, (577911/1000000)⟩, ⟨areaIndex (3,7,8), true, (55459/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 78, [492, 32, 67], ⟨areaIndex (5,1,6), true, (373001/1000000)⟩⟩, ⟨.polynomial 63, [493, 23, 55], ⟨areaIndex (5,1,8), true, (393071/1000000)⟩⟩, ⟨.polynomial 34, [538, 504, 36, 79, 477], ⟨areaIndex (2,3,1), true, (62363/500000)⟩⟩, ⟨.polynomial 79, [539, 10, 13, 518, 65], ⟨areaIndex (0,3,8), true, (28541/250000)⟩⟩, ⟨.polynomial 35, [38, 80, 0, 506, 479], ⟨areaIndex (3,1,8), true, (140869/1000000)⟩⟩, ⟨.polynomial 5, [2, 81, 520, 507, 471], ⟨areaIndex (2,3,5), true, (113757/1000000)⟩⟩, ⟨.polynomial 37, [511, 1, 509, 508, 442], ⟨areaIndex (3,5,8), true, (113647/1000000)⟩⟩, ⟨.polynomial 39, [57, 505, 11, 521, 477], ⟨areaIndex (0,4,5), true, (61579/250000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,4,5), true, (61579/250000)⟩, ⟨areaIndex (3,5,8), true, (113647/1000000)⟩, ⟨areaIndex (2,3,5), true, (113757/1000000)⟩, ⟨areaIndex (3,1,8), true, (140869/1000000)⟩, ⟨areaIndex (0,3,8), true, (28541/250000)⟩, ⟨areaIndex (2,3,1), true, (62363/500000)⟩, ⟨areaIndex (5,1,8), true, (393071/1000000)⟩, ⟨areaIndex (5,1,6), true, (373001/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 40, [532, 6, 11, 500, 481], ⟨areaIndex (5,7,8), true, (61937/500000)⟩⟩, ⟨.polynomial 65, [43, 507, 13, 9, 477], ⟨areaIndex (0,4,1), true, (17729/50000)⟩⟩, ⟨.polynomial 41, [44, 9, 14, 509, 478], ⟨areaIndex (0,1,6), true, (105559/500000)⟩⟩, ⟨.polynomial 42, [45, 503, 15, 50, 479], ⟨areaIndex (0,1,7), true, (220703/1000000)⟩⟩, ⟨.polynomial 9, [9, 11, 523, 511, 480], ⟨areaIndex (2,1,6), true, (63357/500000)⟩⟩, ⟨.polynomial 75, [34, 537, 520, 19, 22, 71, 493], ⟨areaIndex (3,6,7), true, (12089/100000)⟩⟩, ⟨.polynomial 66, [1, 538, 521, 18, 15, 72, 494], ⟨areaIndex (1,6,7), true, (184017/1000000)⟩⟩, ⟨.polynomial 67, [522, 18, 50, 73, 521, 539, 495], ⟨areaIndex (6,7,8), true, (124369/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (6,7,8), true, (124369/1000000)⟩, ⟨areaIndex (1,6,7), true, (184017/1000000)⟩, ⟨areaIndex (3,6,7), true, (12089/100000)⟩, ⟨areaIndex (2,1,6), true, (63357/500000)⟩, ⟨areaIndex (0,1,7), true, (220703/1000000)⟩, ⟨areaIndex (0,1,6), true, (105559/500000)⟩, ⟨areaIndex (0,4,1), true, (17729/50000)⟩, ⟨areaIndex (5,7,8), true, (61937/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 81, [514, 535, 14, 543, 511, 5, 34], ⟨areaIndex (4,1,8), true, (11883/50000)⟩⟩, ⟨.polynomial 43, [531, 5, 515, 66, 19, 541, 487], ⟨areaIndex (0,4,7), true, (224983/1000000)⟩⟩, ⟨.polynomial 68, [8, 73, 7, 532, 545, 529, 498], ⟨areaIndex (4,1,6), true, (225539/1000000)⟩⟩, ⟨.polynomial 82, [12, 78, 22, 40, 15, 74, 494], ⟨areaIndex (2,6,8), true, (46687/500000)⟩⟩, ⟨.polynomial 45, [54, 527, 519, 69, 9, 29, 39], ⟨areaIndex (0,3,6), true, (164993/1000000)⟩⟩, ⟨.polynomial 76, [33, 40, 523, 528, 520, 49, 20], ⟨areaIndex (2,3,7), false, (419929/1000000)⟩⟩, ⟨.polynomial 46, [524, 75, 26, 537, 56, 82, 497], ⟨areaIndex (2,1,8), true, (230501/1000000)⟩⟩, ⟨.polynomial 14, [528, 0, 521, 538, 525, 59, 459], ⟨areaIndex (2,5,8), true, (183651/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,5,8), true, (183651/1000000)⟩, ⟨areaIndex (2,1,8), true, (230501/1000000)⟩, ⟨areaIndex (2,3,7), false, (419929/1000000)⟩, ⟨areaIndex (0,3,6), true, (164993/1000000)⟩, ⟨areaIndex (2,6,8), true, (46687/500000)⟩, ⟨areaIndex (4,1,6), true, (225539/1000000)⟩, ⟨areaIndex (0,4,7), true, (224983/1000000)⟩, ⟨areaIndex (4,1,8), true, (11883/50000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 69, [531, 58, 81, 21, 73, 523, 49], ⟨areaIndex (0,2,6), true, (15787/100000)⟩⟩, ⟨.polynomial 48, [17, 524, 40, 59, 552, 527, 461], ⟨areaIndex (0,5,6), true, (200147/1000000)⟩⟩, ⟨.polynomial 49, [553, 65, 50, 60, 8, 525, 462], ⟨areaIndex (0,6,7), true, (148539/1000000)⟩⟩, ⟨.polynomial 50, [51, 24, 534, 27, 56, 526, 52], ⟨areaIndex (2,4,6), true, (29349/200000)⟩⟩, ⟨.polynomial 16, [60, 25, 535, 530, 56, 527, 53], ⟨areaIndex (2,5,6), true, (16237/100000)⟩⟩, ⟨.polynomial 52, [524, 68, 22, 523, 532, 521, 464], ⟨areaIndex (1,7,8), true, (180867/1000000)⟩⟩, ⟨.polynomial 53, [566, 14, 545, 3, 26, 537, 38], ⟨areaIndex (0,2,8), true, (7261/50000)⟩⟩, ⟨.polynomial 19, [6, 558, 3], ⟨areaIndex (0,2,4), true, (79523/200000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,2,4), true, (79523/200000)⟩, ⟨areaIndex (0,2,8), true, (7261/50000)⟩, ⟨areaIndex (1,7,8), true, (180867/1000000)⟩, ⟨areaIndex (2,5,6), true, (16237/100000)⟩, ⟨areaIndex (2,4,6), true, (29349/200000)⟩, ⟨areaIndex (0,6,7), true, (148539/1000000)⟩, ⟨areaIndex (0,5,6), true, (200147/1000000)⟩, ⟨areaIndex (0,2,6), true, (15787/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 20, [7, 6, 3], ⟨areaIndex (0,2,5), true, (520387/1000000)⟩⟩, ⟨.polynomial 70, [8, 6, 540], ⟨areaIndex (0,2,7), true, (399409/1000000)⟩⟩, ⟨.polynomial 21, [13, 561, 51], ⟨areaIndex (0,3,4), true, (5537/12500)⟩⟩, ⟨.polynomial 54, [14, 9, 51], ⟨areaIndex (0,3,5), true, (11723/20000)⟩⟩, ⟨.polynomial 22, [560, 24, 528], ⟨areaIndex (0,5,1), true, (406703/1000000)⟩⟩, ⟨.polynomial 23, [11, 556, 67], ⟨areaIndex (0,5,8), true, (489921/1000000)⟩⟩, ⟨.polynomial 71, [10, 25, 19], ⟨areaIndex (2,4,1), true, (249499/500000)⟩⟩, ⟨.polynomial 72, [509, 10, 26], ⟨areaIndex (5,1,6), false, (275123/500000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (5,1,6), false, (275123/500000)⟩, ⟨areaIndex (2,4,1), true, (249499/500000)⟩, ⟨areaIndex (0,5,8), true, (489921/1000000)⟩, ⟨areaIndex (0,5,1), true, (406703/1000000)⟩, ⟨areaIndex (0,3,5), true, (11723/20000)⟩, ⟨areaIndex (0,3,4), true, (5537/12500)⟩, ⟨areaIndex (0,2,7), true, (399409/1000000)⟩, ⟨areaIndex (0,2,5), true, (520387/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 24, [27, 547, 25], ⟨areaIndex (2,1,7), true, (403731/1000000)⟩⟩, ⟨.polynomial 56, [58, 540, 22], ⟨areaIndex (3,4,1), true, (251753/500000)⟩⟩, ⟨.polynomial 57, [541, 28, 27], ⟨areaIndex (3,1,7), true, (397907/1000000)⟩⟩, ⟨.polynomial 77, [535, 75, 28], ⟨areaIndex (5,1,6), true, (380083/1000000)⟩⟩, ⟨.polynomial 58, [536, 35, 14], ⟨areaIndex (5,1,8), true, (397741/1000000)⟩⟩, ⟨.polynomial 73, [50, 526], ⟨areaIndex (2,4,8), true, (22579/200000)⟩⟩, ⟨.polynomial 25, [9], ⟨areaIndex (0,3,1), true, (406703/1000000)⟩⟩, ⟨.polynomial 26, [5], ⟨areaIndex (4,5,1), false, (248247/500000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (4,5,1), false, (248247/500000)⟩, ⟨areaIndex (0,3,1), true, (406703/1000000)⟩, ⟨areaIndex (2,4,8), true, (22579/200000)⟩, ⟨areaIndex (5,1,8), true, (397741/1000000)⟩, ⟨areaIndex (5,1,6), true, (380083/1000000)⟩, ⟨areaIndex (3,1,7), true, (397907/1000000)⟩, ⟨areaIndex (3,4,1), true, (251753/500000)⟩, ⟨areaIndex (2,1,7), true, (403731/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [529, 20, 575, 23, 572, 76, 544], ⟨areaIndex (5,6,7), true, (25827/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [476, 556, 22, 24, 54, 3, 72], ⟨areaIndex (4,6,8), true, (40501/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,8, true⟩, [477, 557, 23, 25, 12, 26, 41], ⟨areaIndex (5,6,8), true, (40197/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [524, 543, 39, 575, 19, 565, 12], ⟨areaIndex (2,4,7), true, (60433/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [525, 544, 40, 576, 19, 563], ⟨areaIndex (2,5,7), true, (2139/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [526, 545, 41, 577, 22, 29, 30], ⟨areaIndex (2,7,8), true, (21261/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [527, 546, 42, 578, 19, 559, 12], ⟨areaIndex (3,4,7), true, (111033/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [528, 547, 43, 579, 19, 557], ⟨areaIndex (3,5,7), true, (180387/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (3,5,7), true, (180387/1000000)⟩, ⟨areaIndex (3,4,7), true, (111033/500000)⟩, ⟨areaIndex (2,7,8), true, (21261/125000)⟩, ⟨areaIndex (2,5,7), true, (2139/12500)⟩, ⟨areaIndex (2,4,7), true, (60433/250000)⟩, ⟨areaIndex (5,6,8), true, (40197/200000)⟩, ⟨areaIndex (4,6,8), true, (40501/250000)⟩, ⟨areaIndex (5,6,7), true, (25827/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [529, 548, 44, 580, 9, 524], ⟨areaIndex (3,1,7), false, (57217/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [530, 549, 45, 581, 53, 50, 52], ⟨areaIndex (3,7,8), true, (23511/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [531, 550, 46, 582, 585, 73, 39], ⟨areaIndex (4,6,7), true, (32161/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [532, 551, 47, 583, 64, 554, 42], ⟨areaIndex (4,7,8), true, (2983/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [533, 552, 48, 584, 22, 15], ⟨areaIndex (5,7,8), true, (125081/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [533, 10, 580, 35, 597, 55, 576], ⟨areaIndex (2,3,6), true, (47601/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [532, 554, 21, 9, 532], ⟨areaIndex (2,1,7), false, (57521/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,5, false⟩, [0, 48, 570, 50, 543, 26, 587], ⟨areaIndex (0,5,6), false, (340197/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,5,6), false, (340197/1000000)⟩, ⟨areaIndex (2,1,7), false, (57521/100000)⟩, ⟨areaIndex (2,3,6), true, (47601/500000)⟩, ⟨areaIndex (5,7,8), true, (125081/1000000)⟩, ⟨areaIndex (4,7,8), true, (2983/20000)⟩, ⟨areaIndex (4,6,7), true, (32161/250000)⟩, ⟨areaIndex (3,7,8), true, (23511/200000)⟩, ⟨areaIndex (3,1,7), false, (57217/100000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [1, 49, 571, 51, 582, 22, 9], ⟨areaIndex (3,4,6), true, (93901/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [2, 50, 572, 52, 59, 567, 9], ⟨areaIndex (3,5,6), true, (27781/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [3, 51, 573, 53, 580, 564, 562], ⟨areaIndex (4,5,6), true, (144721/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [535, 23, 566, 1, 31, 20], ⟨areaIndex (0,3,6), true, (82659/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [536, 24, 567, 2, 65, 579], ⟨areaIndex (2,1,6), true, (63861/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [537, 25, 568, 3, 537], ⟨areaIndex (3,5,6), false, (100853/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [538, 562, 27, 14, 23, 33], ⟨areaIndex (0,1,7), true, (113893/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 563, 565, 567, 36, 35, 24], ⟨areaIndex (0,3,7), true, (447107/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,3,7), true, (447107/1000000)⟩, ⟨areaIndex (0,1,7), true, (113893/500000)⟩, ⟨areaIndex (3,5,6), false, (100853/250000)⟩, ⟨areaIndex (2,1,6), true, (63861/500000)⟩, ⟨areaIndex (0,3,6), true, (82659/500000)⟩, ⟨areaIndex (4,5,6), true, (144721/1000000)⟩, ⟨areaIndex (3,5,6), true, (27781/125000)⟩, ⟨areaIndex (3,4,6), true, (93901/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [32, 57, 23, 564, 66, 69, 10], ⟨areaIndex (2,3,7), true, (2139/20000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [33, 58, 24, 565, 3, 572], ⟨areaIndex (3,6,7), false, (242029/1000000)⟩⟩, ⟨.polynomial 60, [6, 48, 8], ⟨areaIndex (0,3,5), true, (587713/1000000)⟩⟩, ⟨.polynomial 31, [602, 594, 25], ⟨areaIndex (0,4,8), true, (87001/250000)⟩⟩, ⟨.polynomial 0, [600, 5, 568], ⟨areaIndex (0,5,1), true, (206893/500000)⟩⟩, ⟨.polynomial 32, [51, 596, 26], ⟨areaIndex (0,5,8), true, (123533/250000)⟩⟩, ⟨.polynomial 74, [50, 9, 59], ⟨areaIndex (2,4,1), true, (250003/500000)⟩⟩, ⟨.polynomial 61, [10, 586, 64], ⟨areaIndex (2,1,7), true, (404739/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (2,1,7), true, (404739/1000000)⟩, ⟨areaIndex (2,4,1), true, (250003/500000)⟩, ⟨areaIndex (0,5,8), true, (123533/250000)⟩, ⟨areaIndex (0,5,1), true, (206893/500000)⟩, ⟨areaIndex (0,4,8), true, (87001/250000)⟩, ⟨areaIndex (0,3,5), true, (587713/1000000)⟩, ⟨areaIndex (3,6,7), false, (242029/1000000)⟩, ⟨areaIndex (2,3,7), true, (2139/20000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 62, [15, 579, 61], ⟨areaIndex (3,4,1), true, (506341/1000000)⟩⟩, ⟨.polynomial 83, [15, 580, 37], ⟨areaIndex (3,5,1), true, (695331/1000000)⟩⟩, ⟨.polynomial 78, [574, 33, 67], ⟨areaIndex (5,1,6), true, (15213/40000)⟩⟩, ⟨.polynomial 63, [575, 22, 53], ⟨areaIndex (5,1,8), true, (99737/250000)⟩⟩, ⟨.polynomial 34, [620, 2, 37, 78, 559], ⟨areaIndex (2,3,1), true, (63281/500000)⟩⟩, ⟨.polynomial 79, [621, 27, 13, 600, 63], ⟨areaIndex (0,3,8), true, (125053/1000000)⟩⟩, ⟨.polynomial 35, [39, 79, 0, 4, 561], ⟨areaIndex (3,1,8), true, (151939/1000000)⟩⟩, ⟨.polynomial 5, [2, 80, 602, 5, 553], ⟨areaIndex (2,3,5), true, (28641/250000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,3,5), true, (28641/250000)⟩, ⟨areaIndex (3,1,8), true, (151939/1000000)⟩, ⟨areaIndex (0,3,8), true, (125053/1000000)⟩, ⟨areaIndex (2,3,1), true, (63281/500000)⟩, ⟨areaIndex (5,1,8), true, (99737/250000)⟩, ⟨areaIndex (5,1,6), true, (15213/40000)⟩, ⟨areaIndex (3,5,1), true, (695331/1000000)⟩, ⟨areaIndex (3,4,1), true, (506341/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 37, [593, 1, 591, 6, 524], ⟨areaIndex (3,5,8), true, (23143/200000)⟩⟩, ⟨.polynomial 39, [56, 587, 12, 603, 559], ⟨areaIndex (0,4,5), true, (25219/100000)⟩⟩, ⟨.polynomial 40, [614, 6, 12, 582, 563], ⟨areaIndex (5,7,8), true, (25169/200000)⟩⟩, ⟨.polynomial 65, [44, 589, 14, 10, 559], ⟨areaIndex (0,4,1), true, (184249/500000)⟩⟩, ⟨.polynomial 41, [45, 9, 15, 591, 560], ⟨areaIndex (0,1,6), true, (220379/1000000)⟩⟩, ⟨.polynomial 42, [46, 585, 16, 50, 561], ⟨areaIndex (0,1,7), true, (231001/1000000)⟩⟩, ⟨.polynomial 84, [9, 68, 593, 61, 32, 17, 569], ⟨areaIndex (2,1,6), true, (129059/1000000)⟩⟩, ⟨.polynomial 75, [33, 619, 602, 20, 22, 69, 575], ⟨areaIndex (3,6,7), true, (123067/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,6,7), true, (123067/1000000)⟩, ⟨areaIndex (2,1,6), true, (129059/1000000)⟩, ⟨areaIndex (0,1,7), true, (231001/1000000)⟩, ⟨areaIndex (0,1,6), true, (220379/1000000)⟩, ⟨areaIndex (0,4,1), true, (184249/500000)⟩, ⟨areaIndex (5,7,8), true, (25169/200000)⟩, ⟨areaIndex (0,4,5), true, (25219/100000)⟩, ⟨areaIndex (3,5,8), true, (23143/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 66, [1, 620, 603, 19, 16, 70, 576], ⟨areaIndex (1,6,7), true, (190567/1000000)⟩⟩, ⟨.polynomial 67, [604, 19, 43, 71, 77, 621, 577], ⟨areaIndex (6,7,8), true, (64261/500000)⟩⟩, ⟨.polynomial 81, [596, 617, 14, 625, 593, 5, 34], ⟨areaIndex (4,1,8), true, (30697/125000)⟩⟩, ⟨.polynomial 43, [613, 5, 597, 65, 20, 623, 569], ⟨areaIndex (0,4,7), true, (58097/250000)⟩⟩, ⟨.polynomial 68, [8, 71, 7, 614, 627, 611, 580], ⟨areaIndex (4,1,6), true, (23157/100000)⟩⟩, ⟨.polynomial 82, [12, 76, 23, 39, 15, 72, 576], ⟨areaIndex (2,6,8), true, (97679/1000000)⟩⟩, ⟨.polynomial 45, [55, 609, 601, 68, 9, 29, 39], ⟨areaIndex (0,3,6), true, (171307/1000000)⟩⟩, ⟨.polynomial 76, [33, 40, 21, 610, 602, 50, 20], ⟨areaIndex (2,3,7), false, (24891/62500)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (2,3,7), false, (24891/62500)⟩, ⟨areaIndex (0,3,6), true, (171307/1000000)⟩, ⟨areaIndex (2,6,8), true, (97679/1000000)⟩, ⟨areaIndex (4,1,6), true, (23157/100000)⟩, ⟨areaIndex (0,4,7), true, (58097/250000)⟩, ⟨areaIndex (4,1,8), true, (30697/125000)⟩, ⟨areaIndex (6,7,8), true, (64261/500000)⟩, ⟨areaIndex (1,6,7), true, (190567/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 46, [22, 73, 27, 619, 57, 80, 579], ⟨areaIndex (2,1,8), true, (9773/40000)⟩⟩, ⟨.polynomial 14, [610, 0, 603, 620, 23, 59, 541], ⟨areaIndex (2,5,8), true, (37343/200000)⟩⟩, ⟨.polynomial 69, [613, 59, 79, 21, 72, 605, 49], ⟨areaIndex (0,2,6), true, (163881/1000000)⟩⟩, ⟨.polynomial 48, [17, 606, 40, 60, 634, 25, 543], ⟨areaIndex (0,5,6), true, (50963/250000)⟩⟩, ⟨.polynomial 49, [635, 65, 49, 61, 8, 607, 544], ⟨areaIndex (0,6,7), true, (30773/200000)⟩⟩, ⟨.polynomial 50, [50, 24, 616, 28, 57, 608, 52], ⟨areaIndex (2,4,6), true, (75023/500000)⟩⟩, ⟨.polynomial 16, [61, 25, 617, 28, 57, 609, 53], ⟨areaIndex (2,5,6), true, (163683/1000000)⟩⟩, ⟨.polynomial 52, [606, 68, 22, 605, 614, 603, 546], ⟨areaIndex (1,7,8), true, (36873/200000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (1,7,8), true, (36873/200000)⟩, ⟨areaIndex (2,5,6), true, (163683/1000000)⟩, ⟨areaIndex (2,4,6), true, (75023/500000)⟩, ⟨areaIndex (0,6,7), true, (30773/200000)⟩, ⟨areaIndex (0,5,6), true, (50963/250000)⟩, ⟨areaIndex (0,2,6), true, (163881/1000000)⟩, ⟨areaIndex (2,5,8), true, (37343/200000)⟩, ⟨areaIndex (2,1,8), true, (9773/40000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 53, [648, 14, 627, 3, 26, 619, 38], ⟨areaIndex (0,2,8), true, (156559/1000000)⟩⟩, ⟨.polynomial 19, [6, 640, 3], ⟨areaIndex (0,2,4), true, (406927/1000000)⟩⟩, ⟨.polynomial 20, [7, 6, 3], ⟨areaIndex (0,2,5), true, (66427/125000)⟩⟩, ⟨.polynomial 70, [8, 6, 622], ⟨areaIndex (0,2,7), true, (205373/500000)⟩⟩, ⟨.polynomial 21, [13, 643, 51], ⟨areaIndex (0,3,4), true, (452109/1000000)⟩⟩, ⟨.polynomial 54, [14, 9, 51], ⟨areaIndex (0,3,5), true, (597407/1000000)⟩⟩, ⟨.polynomial 22, [642, 24, 610], ⟨areaIndex (0,5,1), true, (417001/1000000)⟩⟩, ⟨.polynomial 23, [11, 638, 68], ⟨areaIndex (0,5,8), true, (497837/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,5,8), true, (497837/1000000)⟩, ⟨areaIndex (0,5,1), true, (417001/1000000)⟩, ⟨areaIndex (0,3,5), true, (597407/1000000)⟩, ⟨areaIndex (0,3,4), true, (452109/1000000)⟩, ⟨areaIndex (0,2,7), true, (205373/500000)⟩, ⟨areaIndex (0,2,5), true, (66427/125000)⟩, ⟨areaIndex (0,2,4), true, (406927/1000000)⟩, ⟨areaIndex (0,2,8), true, (156559/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 71, [10, 25, 19], ⟨areaIndex (2,4,1), true, (20427/40000)⟩⟩, ⟨.polynomial 72, [591, 10, 26], ⟨areaIndex (5,1,6), false, (136647/250000)⟩⟩, ⟨.polynomial 24, [27, 629, 25], ⟨areaIndex (2,1,7), true, (206313/500000)⟩⟩, ⟨.polynomial 56, [58, 622, 22], ⟨areaIndex (3,4,1), true, (128093/250000)⟩⟩, ⟨.polynomial 85, [58, 623, 41], ⟨areaIndex (3,5,1), true, (695573/1000000)⟩⟩, ⟨.polynomial 57, [624, 29, 28], ⟨areaIndex (3,1,7), true, (203317/500000)⟩⟩, ⟨.polynomial 77, [618, 77, 29], ⟨areaIndex (5,1,6), true, (619/1600)⟩⟩, ⟨.polynomial 58, [619, 36, 15], ⟨areaIndex (5,1,8), true, (40321/100000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (5,1,8), true, (40321/100000)⟩, ⟨areaIndex (5,1,6), true, (619/1600)⟩, ⟨areaIndex (3,1,7), true, (203317/500000)⟩, ⟨areaIndex (3,5,1), true, (695573/1000000)⟩, ⟨areaIndex (3,4,1), true, (128093/250000)⟩, ⟨areaIndex (2,1,7), true, (206313/500000)⟩, ⟨areaIndex (5,1,6), false, (136647/250000)⟩, ⟨areaIndex (2,4,1), true, (20427/40000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 73, [52, 609], ⟨areaIndex (2,4,8), true, (113279/1000000)⟩⟩, ⟨.polynomial 25, [10], ⟨areaIndex (0,3,1), true, (417001/1000000)⟩⟩, ⟨.polynomial 26, [6], ⟨areaIndex (4,5,1), false, (121907/250000)⟩⟩, ⟨.polynomial 27, [6], ⟨areaIndex (3,4,5), false, (304427/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [613, 22, 659, 25, 656, 79, 628], ⟨areaIndex (5,6,7), true, (103529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [560, 640, 24, 26, 16, 651, 78], ⟨areaIndex (3,4,6), true, (191/1000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [561, 641, 25, 27, 58, 5, 74], ⟨areaIndex (4,6,8), true, (81529/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,8, true⟩, [562, 642, 26, 28, 15, 29, 44], ⟨areaIndex (5,6,8), true, (25603/125000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (5,6,8), true, (25603/125000)⟩, ⟨areaIndex (4,6,8), true, (81529/500000)⟩, ⟨areaIndex (3,4,6), true, (191/1000)⟩, ⟨areaIndex (5,6,7), true, (103529/1000000)⟩, ⟨areaIndex (3,4,5), false, (304427/1000000)⟩, ⟨areaIndex (4,5,1), false, (121907/250000)⟩, ⟨areaIndex (0,3,1), true, (417001/1000000)⟩, ⟨areaIndex (2,4,8), true, (113279/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [609, 628, 42, 660, 22, 650, 15], ⟨areaIndex (2,4,7), true, (24469/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [610, 629, 43, 661, 22, 648], ⟨areaIndex (2,5,7), true, (86337/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [611, 630, 44, 662, 25, 32, 33], ⟨areaIndex (2,7,8), true, (179481/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [612, 631, 45, 663, 22, 644, 15], ⟨areaIndex (3,4,7), true, (44921/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [613, 632, 46, 664, 22, 15], ⟨areaIndex (3,5,7), true, (36439/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [614, 633, 47, 665, 11, 609], ⟨areaIndex (3,1,7), false, (285359/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [615, 634, 48, 666, 56, 53, 55], ⟨areaIndex (3,7,8), true, (24427/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [616, 635, 49, 667, 670, 76, 42], ⟨areaIndex (4,6,7), true, (32657/250000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (4,6,7), true, (32657/250000)⟩, ⟨areaIndex (3,7,8), true, (24427/200000)⟩, ⟨areaIndex (3,1,7), false, (285359/500000)⟩, ⟨areaIndex (3,5,7), true, (36439/200000)⟩, ⟨areaIndex (3,4,7), true, (44921/200000)⟩, ⟨areaIndex (2,7,8), true, (179481/1000000)⟩, ⟨areaIndex (2,5,7), true, (86337/500000)⟩, ⟨areaIndex (2,4,7), true, (24469/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [617, 636, 50, 668, 68, 639, 45], ⟨areaIndex (4,7,8), true, (4701/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [618, 637, 51, 669, 25, 17], ⟨areaIndex (5,7,8), true, (126967/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [618, 10, 665, 38, 682, 58, 661], ⟨areaIndex (2,3,6), true, (11911/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [617, 639, 24, 9, 617], ⟨areaIndex (2,1,7), false, (71707/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,5, false⟩, [0, 51, 655, 53, 628, 29, 672], ⟨areaIndex (0,5,6), false, (334379/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [1, 52, 656, 54, 61, 24, 8], ⟨areaIndex (3,5,6), true, (223971/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [2, 53, 657, 55, 664, 648, 646], ⟨areaIndex (4,5,6), true, (145633/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [619, 24, 650, 1, 66, 662], ⟨areaIndex (2,1,6), true, (129499/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (2,1,6), true, (129499/1000000)⟩, ⟨areaIndex (4,5,6), true, (145633/1000000)⟩, ⟨areaIndex (3,5,6), true, (223971/1000000)⟩, ⟨areaIndex (0,5,6), false, (334379/1000000)⟩, ⟨areaIndex (2,1,7), false, (71707/125000)⟩, ⟨areaIndex (2,3,6), true, (11911/125000)⟩, ⟨areaIndex (5,7,8), true, (126967/1000000)⟩, ⟨areaIndex (4,7,8), true, (4701/31250)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [620, 25, 651, 2, 620], ⟨areaIndex (3,5,6), false, (19831/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [621, 645, 27, 12, 23, 34], ⟨areaIndex (0,1,7), true, (47541/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 646, 648, 650, 37, 36, 24], ⟨areaIndex (0,3,7), true, (458103/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [33, 58, 22, 647, 67, 70, 8], ⟨areaIndex (2,3,7), true, (26983/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,6, false⟩, [34, 59, 23, 648, 3, 655], ⟨areaIndex (3,6,7), false, (118199/500000)⟩⟩, ⟨.polynomial 60, [54, 49, 7], ⟨areaIndex (0,3,5), true, (59913/100000)⟩⟩, ⟨.polynomial 31, [685, 677, 23], ⟨areaIndex (0,4,8), true, (174529/500000)⟩⟩, ⟨.polynomial 0, [683, 5, 651], ⟨areaIndex (0,5,1), true, (84741/200000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (0,5,1), true, (84741/200000)⟩, ⟨areaIndex (0,4,8), true, (174529/500000)⟩, ⟨areaIndex (0,3,5), true, (59913/100000)⟩, ⟨areaIndex (3,6,7), false, (118199/500000)⟩, ⟨areaIndex (2,3,7), true, (26983/250000)⟩, ⟨areaIndex (0,3,7), true, (458103/1000000)⟩, ⟨areaIndex (0,1,7), true, (47541/200000)⟩, ⟨areaIndex (3,5,6), false, (19831/50000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 32, [52, 679, 24], ⟨areaIndex (0,5,8), true, (125419/250000)⟩⟩, ⟨.polynomial 74, [51, 9, 60], ⟨areaIndex (2,4,1), true, (102223/200000)⟩⟩, ⟨.polynomial 61, [10, 669, 65], ⟨areaIndex (2,1,7), true, (206533/500000)⟩⟩, ⟨.polynomial 62, [29, 662, 62], ⟨areaIndex (3,4,1), true, (51557/100000)⟩⟩, ⟨.polynomial 83, [14, 663, 37], ⟨areaIndex (3,5,1), true, (351923/500000)⟩⟩, ⟨.polynomial 78, [657, 32, 68], ⟨areaIndex (5,1,6), true, (48387/125000)⟩⟩, ⟨.polynomial 63, [658, 20, 54], ⟨areaIndex (5,1,8), true, (101083/250000)⟩⟩, ⟨.polynomial 86, [703, 61, 52, 682, 644], ⟨areaIndex (2,3,5), true, (1813/15625)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,3,5), true, (1813/15625)⟩, ⟨areaIndex (5,1,8), true, (101083/250000)⟩, ⟨areaIndex (5,1,6), true, (48387/125000)⟩, ⟨areaIndex (3,5,1), true, (351923/500000)⟩, ⟨areaIndex (3,4,1), true, (51557/100000)⟩, ⟨areaIndex (2,1,7), true, (206533/500000)⟩, ⟨areaIndex (2,4,1), true, (102223/200000)⟩, ⟨areaIndex (0,5,8), true, (125419/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 34, [704, 3, 38, 0, 643], ⟨areaIndex (2,3,1), true, (32471/250000)⟩⟩, ⟨.polynomial 79, [705, 26, 14, 684, 65], ⟨areaIndex (0,3,8), true, (16937/125000)⟩⟩, ⟨.polynomial 35, [40, 81, 0, 5, 645], ⟨areaIndex (3,1,8), true, (163859/1000000)⟩⟩, ⟨.polynomial 5, [2, 82, 686, 6, 637], ⟨areaIndex (2,3,5), true, (14581/125000)⟩⟩, ⟨.polynomial 37, [677, 1, 675, 7, 608], ⟨areaIndex (3,5,8), true, (14857/125000)⟩⟩, ⟨.polynomial 39, [58, 671, 13, 687, 643], ⟨areaIndex (0,4,5), true, (51551/200000)⟩⟩, ⟨.polynomial 40, [698, 7, 13, 666, 647], ⟨areaIndex (5,7,8), true, (63833/500000)⟩⟩, ⟨.polynomial 65, [45, 673, 15, 11, 643], ⟨areaIndex (0,4,1), true, (23873/62500)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,4,1), true, (23873/62500)⟩, ⟨areaIndex (5,7,8), true, (63833/500000)⟩, ⟨areaIndex (0,4,5), true, (51551/200000)⟩, ⟨areaIndex (3,5,8), true, (14857/125000)⟩, ⟨areaIndex (2,3,5), true, (14581/125000)⟩, ⟨areaIndex (3,1,8), true, (163859/1000000)⟩, ⟨areaIndex (0,3,8), true, (16937/125000)⟩, ⟨areaIndex (2,3,1), true, (32471/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 41, [46, 10, 16, 675, 644], ⟨areaIndex (0,1,6), true, (229121/1000000)⟩⟩, ⟨.polynomial 42, [47, 669, 17, 51, 645], ⟨areaIndex (0,1,7), true, (15051/62500)⟩⟩, ⟨.polynomial 84, [9, 70, 677, 63, 31, 18, 653], ⟨areaIndex (2,1,6), true, (8291/62500)⟩⟩, ⟨.polynomial 75, [32, 703, 686, 21, 23, 71, 659], ⟨areaIndex (3,6,7), true, (62741/500000)⟩⟩, ⟨.polynomial 66, [1, 704, 687, 20, 17, 72, 660], ⟨areaIndex (1,6,7), true, (197023/1000000)⟩⟩, ⟨.polynomial 67, [688, 20, 42, 73, 79, 705, 661], ⟨areaIndex (6,7,8), true, (8363/62500)⟩⟩, ⟨.polynomial 81, [680, 701, 15, 709, 677, 5, 33], ⟨areaIndex (4,1,8), true, (126889/500000)⟩⟩, ⟨.polynomial 43, [697, 5, 681, 67, 21, 707, 653], ⟨areaIndex (0,4,7), true, (119633/500000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,4,7), true, (119633/500000)⟩, ⟨areaIndex (4,1,8), true, (126889/500000)⟩, ⟨areaIndex (6,7,8), true, (8363/62500)⟩, ⟨areaIndex (1,6,7), true, (197023/1000000)⟩, ⟨areaIndex (3,6,7), true, (62741/500000)⟩, ⟨areaIndex (2,1,6), true, (8291/62500)⟩, ⟨areaIndex (0,1,7), true, (15051/62500)⟩, ⟨areaIndex (0,1,6), true, (229121/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 68, [8, 73, 7, 698, 711, 695, 664], ⟨areaIndex (4,1,6), true, (118751/500000)⟩⟩, ⟨.polynomial 45, [55, 692, 684, 69, 8, 29, 37], ⟨areaIndex (0,3,6), true, (177301/1000000)⟩⟩, ⟨.polynomial 46, [21, 73, 26, 701, 56, 80, 661], ⟨areaIndex (2,1,8), true, (259509/1000000)⟩⟩, ⟨.polynomial 14, [692, 0, 685, 702, 22, 58, 623], ⟨areaIndex (2,5,8), true, (11939/62500)⟩⟩, ⟨.polynomial 69, [695, 58, 79, 19, 72, 687, 46], ⟨areaIndex (0,2,6), true, (1699/10000)⟩⟩, ⟨.polynomial 48, [15, 688, 38, 59, 716, 24, 625], ⟨areaIndex (0,5,6), true, (208263/1000000)⟩⟩, ⟨.polynomial 49, [717, 64, 46, 60, 6, 689, 626], ⟨areaIndex (0,6,7), true, (158863/1000000)⟩⟩, ⟨.polynomial 50, [47, 22, 698, 27, 54, 690, 49], ⟨areaIndex (2,4,6), true, (76807/500000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (2,4,6), true, (76807/500000)⟩, ⟨areaIndex (0,6,7), true, (158863/1000000)⟩, ⟨areaIndex (0,5,6), true, (208263/1000000)⟩, ⟨areaIndex (0,2,6), true, (1699/10000)⟩, ⟨areaIndex (2,5,8), true, (11939/62500)⟩, ⟨areaIndex (2,1,8), true, (259509/1000000)⟩, ⟨areaIndex (0,3,6), true, (177301/1000000)⟩, ⟨areaIndex (4,1,6), true, (118751/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 16, [59, 23, 699, 27, 54, 691, 50], ⟨areaIndex (2,5,6), true, (20799/125000)⟩⟩, ⟨.polynomial 52, [688, 67, 20, 687, 696, 685, 61], ⟨areaIndex (1,7,8), true, (188943/1000000)⟩⟩, ⟨.polynomial 53, [730, 12, 709, 3, 24, 701, 37], ⟨areaIndex (0,2,8), true, (84221/500000)⟩⟩, ⟨.polynomial 87, [81, 62, 709, 4, 21, 702, 675], ⟨areaIndex (4,6,7), true, (132789/1000000)⟩⟩, ⟨.polynomial 19, [7, 723, 4], ⟨areaIndex (0,2,4), true, (208257/500000)⟩⟩, ⟨.polynomial 20, [8, 7, 4], ⟨areaIndex (0,2,5), true, (108911/200000)⟩⟩, ⟨.polynomial 70, [9, 7, 705], ⟨areaIndex (0,2,7), true, (421763/1000000)⟩⟩, ⟨.polynomial 21, [13, 726, 65], ⟨areaIndex (0,3,4), true, (461301/1000000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (0,3,4), true, (461301/1000000)⟩, ⟨areaIndex (0,2,7), true, (421763/1000000)⟩, ⟨areaIndex (0,2,5), true, (108911/200000)⟩, ⟨areaIndex (0,2,4), true, (208257/500000)⟩, ⟨areaIndex (4,6,7), true, (132789/1000000)⟩, ⟨areaIndex (0,2,8), true, (84221/500000)⟩, ⟨areaIndex (1,7,8), true, (188943/1000000)⟩, ⟨areaIndex (2,5,6), true, (20799/125000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 54, [14, 10, 50], ⟨areaIndex (0,3,5), true, (121907/200000)⟩⟩, ⟨.polynomial 22, [725, 23, 693], ⟨areaIndex (0,5,1), true, (6669/15625)⟩⟩, ⟨.polynomial 23, [12, 721, 66], ⟨areaIndex (0,5,8), true, (506087/1000000)⟩⟩, ⟨.polynomial 71, [11, 24, 18], ⟨areaIndex (2,4,1), true, (130943/250000)⟩⟩, ⟨.polynomial 72, [674, 11, 25], ⟨areaIndex (5,1,6), false, (270141/500000)⟩⟩, ⟨.polynomial 24, [26, 712, 24], ⟨areaIndex (2,1,7), true, (422679/1000000)⟩⟩, ⟨.polynomial 56, [72, 705, 21], ⟨areaIndex (3,4,1), true, (260751/500000)⟩⟩, ⟨.polynomial 85, [57, 706, 41], ⟨areaIndex (3,5,1), true, (704067/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (3,5,1), true, (704067/1000000)⟩, ⟨areaIndex (3,4,1), true, (260751/500000)⟩, ⟨areaIndex (2,1,7), true, (422679/1000000)⟩, ⟨areaIndex (5,1,6), false, (270141/500000)⟩, ⟨areaIndex (2,4,1), true, (130943/250000)⟩, ⟨areaIndex (0,5,8), true, (506087/1000000)⟩, ⟨areaIndex (0,5,1), true, (6669/15625)⟩, ⟨areaIndex (0,3,5), true, (121907/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 57, [707, 28, 27], ⟨areaIndex (3,1,7), true, (83101/200000)⟩⟩, ⟨.polynomial 77, [701, 76, 28], ⟨areaIndex (5,1,6), true, (24597/62500)⟩⟩, ⟨.polynomial 58, [702, 35, 16], ⟨areaIndex (5,1,8), true, (409609/1000000)⟩⟩, ⟨.polynomial 73, [52, 692], ⟨areaIndex (2,4,8), true, (56811/500000)⟩⟩, ⟨.polynomial 25, [10], ⟨areaIndex (0,3,1), true, (6669/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [694, 21, 740, 24, 737, 75, 709], ⟨areaIndex (5,6,7), true, (51869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 0,3, true⟩, [641, 721, 23, 25, 750, 640], ⟨areaIndex (0,3,6), false, (184511/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [642, 722, 24, 26, 15, 733, 75], ⟨areaIndex (3,4,6), true, (194707/1000000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (3,4,6), true, (194707/1000000)⟩, ⟨areaIndex (0,3,6), false, (184511/500000)⟩, ⟨areaIndex (5,6,7), true, (51869/500000)⟩, ⟨areaIndex (0,3,1), true, (6669/15625)⟩, ⟨areaIndex (2,4,8), true, (56811/500000)⟩, ⟨areaIndex (5,1,8), true, (409609/1000000)⟩, ⟨areaIndex (5,1,6), true, (24597/62500)⟩, ⟨areaIndex (3,1,7), true, (83101/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [643, 723, 25, 27, 57, 4, 71], ⟨areaIndex (4,6,8), true, (82097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,8, true⟩, [644, 724, 26, 28, 14, 29, 42], ⟨areaIndex (5,6,8), true, (13061/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [691, 710, 40, 742, 21, 732, 14], ⟨areaIndex (2,4,7), true, (123943/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [692, 711, 41, 743, 21, 730], ⟨areaIndex (2,5,7), true, (87263/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [693, 712, 42, 744, 20, 725, 13], ⟨areaIndex (3,4,7), true, (227187/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [694, 713, 43, 745, 20, 13], ⟨areaIndex (3,5,7), true, (185101/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [695, 714, 44, 746, 9, 690], ⟨areaIndex (3,1,7), false, (113867/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [696, 715, 45, 747, 64, 718, 40], ⟨areaIndex (4,7,8), true, (18967/125000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (4,7,8), true, (18967/125000)⟩, ⟨areaIndex (3,1,7), false, (113867/200000)⟩, ⟨areaIndex (3,5,7), true, (185101/1000000)⟩, ⟨areaIndex (3,4,7), true, (227187/1000000)⟩, ⟨areaIndex (2,5,7), true, (87263/500000)⟩, ⟨areaIndex (2,4,7), true, (123943/500000)⟩, ⟨areaIndex (5,6,8), true, (13061/62500)⟩, ⟨areaIndex (4,6,8), true, (82097/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [697, 716, 46, 748, 21, 13], ⟨areaIndex (5,7,8), true, (129031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [697, 7, 744, 35, 761, 53, 740], ⟨areaIndex (2,3,6), true, (95509/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [696, 718, 20, 6, 696], ⟨areaIndex (2,1,7), false, (142951/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,5, false⟩, [0, 46, 734, 48, 707, 25, 751], ⟨areaIndex (0,5,6), false, (65341/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [1, 47, 735, 49, 707, 691], ⟨areaIndex (0,1,6), false, (95729/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [2, 48, 736, 50, 57, 21, 7], ⟨areaIndex (3,5,6), true, (57017/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [3, 49, 737, 51, 744, 728, 726], ⟨areaIndex (4,5,6), true, (18321/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [699, 723, 22, 9, 18, 29], ⟨areaIndex (0,1,7), true, (12381/50000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (0,1,7), true, (12381/50000)⟩, ⟨areaIndex (4,5,6), true, (18321/125000)⟩, ⟨areaIndex (3,5,6), true, (57017/250000)⟩, ⟨areaIndex (0,1,6), false, (95729/250000)⟩, ⟨areaIndex (0,5,6), false, (65341/200000)⟩, ⟨areaIndex (2,1,7), false, (142951/250000)⟩, ⟨areaIndex (2,3,6), true, (95509/1000000)⟩, ⟨areaIndex (5,7,8), true, (129031/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [27, 51, 18, 724, 60, 63, 6], ⟨areaIndex (2,3,7), true, (109817/1000000)⟩⟩, ⟨.polynomial 60, [47, 43, 3], ⟨areaIndex (0,3,5), true, (9588/15625)⟩⟩, ⟨.polynomial 31, [761, 753, 17], ⟨areaIndex (0,4,8), true, (175097/500000)⟩⟩, ⟨.polynomial 0, [759, 3, 727], ⟨areaIndex (0,5,1), true, (21681/50000)⟩⟩, ⟨.polynomial 32, [46, 755, 18], ⟨areaIndex (0,5,8), true, (510239/1000000)⟩⟩, ⟨.polynomial 62, [21, 736, 52], ⟨areaIndex (3,4,1), true, (525209/1000000)⟩⟩, ⟨.polynomial 83, [8, 737, 28], ⟨areaIndex (3,5,1), true, (35731/50000)⟩⟩, ⟨.polynomial 78, [731, 25, 58], ⟨areaIndex (5,1,6), true, (393761/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (5,1,6), true, (393761/1000000)⟩, ⟨areaIndex (3,5,1), true, (35731/50000)⟩, ⟨areaIndex (3,4,1), true, (525209/1000000)⟩, ⟨areaIndex (0,5,8), true, (510239/1000000)⟩, ⟨areaIndex (0,5,1), true, (21681/50000)⟩, ⟨areaIndex (0,4,8), true, (175097/500000)⟩, ⟨areaIndex (0,3,5), true, (9588/15625)⟩, ⟨areaIndex (2,3,7), true, (109817/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 63, [732, 15, 46], ⟨areaIndex (5,1,8), true, (205487/500000)⟩⟩, ⟨.polynomial 88, [27, 727, 723], ⟨areaIndex (5,6,9), true, (144869/500000)⟩⟩, ⟨.polynomial 89, [778, 741, 29, 16, 27], ⟨areaIndex (2,3,1), true, (8369/62500)⟩⟩, ⟨.polynomial 5, [0, 70, 758, 4, 709], ⟨areaIndex (2,3,5), true, (119383/1000000)⟩⟩, ⟨.polynomial 39, [46, 742, 8, 758, 714], ⟨areaIndex (0,4,5), true, (264021/1000000)⟩⟩, ⟨.polynomial 40, [769, 4, 8, 737, 718], ⟨areaIndex (5,7,8), true, (129809/1000000)⟩⟩, ⟨.polynomial 41, [33, 6, 10, 745, 714], ⟨areaIndex (0,1,6), true, (118877/500000)⟩⟩, ⟨.polynomial 42, [34, 739, 11, 38, 715], ⟨areaIndex (0,1,7), true, (125423/500000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (0,1,7), true, (125423/500000)⟩, ⟨areaIndex (0,1,6), true, (118877/500000)⟩, ⟨areaIndex (5,7,8), true, (129809/1000000)⟩, ⟨areaIndex (0,4,5), true, (264021/1000000)⟩, ⟨areaIndex (2,3,5), true, (119383/1000000)⟩, ⟨areaIndex (2,3,1), true, (8369/62500)⟩, ⟨areaIndex (5,6,9), true, (144869/500000)⟩, ⟨areaIndex (5,1,8), true, (205487/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 90, [35, 732, 769, 39, 711], ⟨areaIndex (3,1,9), true, (41317/250000)⟩⟩, ⟨.polynomial 91, [11, 733, 0, 743, 26], ⟨areaIndex (4,1,9), true, (28197/250000)⟩⟩, ⟨.polynomial 84, [7, 60, 749, 52, 24, 14, 725], ⟨areaIndex (2,1,6), true, (68423/500000)⟩⟩, ⟨.polynomial 75, [25, 775, 758, 17, 18, 61, 731], ⟨areaIndex (3,6,7), true, (5149/40000)⟩⟩, ⟨.polynomial 66, [1, 776, 759, 16, 46, 62, 732], ⟨areaIndex (1,6,7), true, (102233/500000)⟩⟩, ⟨.polynomial 81, [751, 772, 12, 780, 748, 6, 25], ⟨areaIndex (4,1,8), true, (264087/1000000)⟩⟩, ⟨.polynomial 43, [768, 6, 752, 55, 50, 778, 724], ⟨areaIndex (0,4,7), true, (246251/1000000)⟩⟩, ⟨.polynomial 45, [42, 762, 754, 56, 8, 22, 28], ⟨areaIndex (0,3,6), true, (183677/1000000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (0,3,6), true, (183677/1000000)⟩, ⟨areaIndex (0,4,7), true, (246251/1000000)⟩, ⟨areaIndex (4,1,8), true, (264087/1000000)⟩, ⟨areaIndex (1,6,7), true, (102233/500000)⟩, ⟨areaIndex (3,6,7), true, (5149/40000)⟩, ⟨areaIndex (2,1,6), true, (68423/500000)⟩, ⟨areaIndex (4,1,9), true, (28197/250000)⟩, ⟨areaIndex (3,1,9), true, (41317/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 46, [17, 61, 20, 771, 43, 68, 731], ⟨areaIndex (2,1,8), true, (276363/1000000)⟩⟩, ⟨.polynomial 14, [762, 0, 755, 772, 18, 45, 693], ⟨areaIndex (2,5,8), true, (24493/125000)⟩⟩, ⟨.polynomial 69, [765, 45, 67, 15, 59, 757, 35], ⟨areaIndex (0,2,6), true, (175977/1000000)⟩⟩, ⟨.polynomial 48, [14, 758, 28, 46, 786, 20, 695], ⟨areaIndex (0,5,6), true, (212997/1000000)⟩⟩, ⟨.polynomial 49, [787, 51, 64, 47, 5, 759, 696], ⟨areaIndex (0,6,7), true, (81983/500000)⟩⟩, ⟨.polynomial 50, [65, 18, 768, 23, 42, 760, 38], ⟨areaIndex (2,4,6), true, (31503/200000)⟩⟩, ⟨.polynomial 16, [48, 19, 769, 23, 42, 761, 39], ⟨areaIndex (2,5,6), true, (169639/1000000)⟩⟩, ⟨.polynomial 92, [27, 745, 16, 749, 3, 747, 58], ⟨areaIndex (0,7,9), true, (38057/250000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (0,7,9), true, (38057/250000)⟩, ⟨areaIndex (2,5,6), true, (169639/1000000)⟩, ⟨areaIndex (2,4,6), true, (31503/200000)⟩, ⟨areaIndex (0,6,7), true, (81983/500000)⟩, ⟨areaIndex (0,5,6), true, (212997/1000000)⟩, ⟨areaIndex (0,2,6), true, (175977/1000000)⟩, ⟨areaIndex (2,5,8), true, (24493/125000)⟩, ⟨areaIndex (2,1,8), true, (276363/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 93, [66, 28, 734], ⟨areaIndex (0,2,1), true, (27769/200000)⟩⟩, ⟨.polynomial 20, [6, 5, 2], ⟨areaIndex (0,2,5), true, (558613/1000000)⟩⟩, ⟨.polynomial 70, [7, 5, 773], ⟨areaIndex (0,2,7), true, (432943/1000000)⟩⟩, ⟨.polynomial 21, [11, 794, 51], ⟨areaIndex (0,3,4), true, (58923/125000)⟩⟩, ⟨.polynomial 54, [12, 8, 38], ⟨areaIndex (0,3,5), true, (312371/500000)⟩⟩, ⟨.polynomial 94, [54, 40, 768], ⟨areaIndex (0,3,1), false, (329469/500000)⟩⟩, ⟨.polynomial 22, [794, 22, 762], ⟨areaIndex (0,5,1), true, (218423/500000)⟩⟩, ⟨.polynomial 23, [11, 790, 53], ⟨areaIndex (0,5,8), true, (514973/1000000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (0,5,8), true, (514973/1000000)⟩, ⟨areaIndex (0,5,1), true, (218423/500000)⟩, ⟨areaIndex (0,3,1), false, (329469/500000)⟩, ⟨areaIndex (0,3,5), true, (312371/500000)⟩, ⟨areaIndex (0,3,4), true, (58923/125000)⟩, ⟨areaIndex (0,2,7), true, (432943/1000000)⟩, ⟨areaIndex (0,2,5), true, (558613/1000000)⟩, ⟨areaIndex (0,2,1), true, (27769/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 95, [796, 8, 758], ⟨areaIndex (0,5,9), true, (84557/250000)⟩⟩, ⟨.polynomial 72, [10, 22, 33], ⟨areaIndex (2,5,1), true, (350123/500000)⟩⟩, ⟨.polynomial 24, [23, 781, 21], ⟨areaIndex (2,1,7), true, (54289/125000)⟩⟩, ⟨.polynomial 85, [45, 774, 35], ⟨areaIndex (3,5,1), true, (714829/1000000)⟩⟩, ⟨.polynomial 57, [775, 24, 23], ⟨areaIndex (3,1,7), true, (426191/1000000)⟩⟩, ⟨.polynomial 77, [769, 63, 24], ⟨areaIndex (5,1,6), true, (100301/250000)⟩⟩, ⟨.polynomial 73, [43, 759], ⟨areaIndex (2,4,8), true, (14249/125000)⟩⟩, ⟨.polynomial 96, [32, 758], ⟨areaIndex (2,1,6), true, (68513/500000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (2,1,6), true, (68513/500000)⟩, ⟨areaIndex (2,4,8), true, (14249/125000)⟩, ⟨areaIndex (5,1,6), true, (100301/250000)⟩, ⟨areaIndex (3,1,7), true, (426191/1000000)⟩, ⟨areaIndex (3,5,1), true, (714829/1000000)⟩, ⟨areaIndex (2,1,7), true, (54289/125000)⟩, ⟨areaIndex (2,5,1), true, (350123/500000)⟩, ⟨areaIndex (0,5,9), true, (84557/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 25, [9], ⟨areaIndex (0,3,1), true, (218423/500000)⟩⟩, ⟨.polynomial 25, [11], ⟨areaIndex (0,5,1), false, (329469/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [763, 20, 809, 23, 806, 62, 778], ⟨areaIndex (5,6,7), true, (25997/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [710, 790, 22, 24, 15, 801, 62], ⟨areaIndex (3,4,6), true, (49661/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [711, 791, 23, 25, 49, 5, 60], ⟨areaIndex (4,6,8), true, (165389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,8, true⟩, [712, 792, 24, 26, 13, 27, 39], ⟨areaIndex (5,6,8), true, (53411/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [4, 778, 38, 810, 20, 12], ⟨areaIndex (2,5,7), true, (17767/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [5, 779, 39, 811, 18, 11], ⟨areaIndex (3,5,7), true, (189061/1000000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (3,5,7), true, (189061/1000000)⟩, ⟨areaIndex (2,5,7), true, (17767/100000)⟩, ⟨areaIndex (5,6,8), true, (53411/250000)⟩, ⟨areaIndex (4,6,8), true, (165389/1000000)⟩, ⟨areaIndex (3,4,6), true, (49661/250000)⟩, ⟨areaIndex (5,6,7), true, (25997/250000)⟩, ⟨areaIndex (0,5,1), false, (329469/500000)⟩, ⟨areaIndex (0,3,1), true, (218423/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [6, 780, 40, 812, 53, 783, 34], ⟨areaIndex (4,7,8), true, (30689/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [761, 3, 808, 29, 825, 45, 804], ⟨areaIndex (2,3,6), true, (95799/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [760, 782, 15, 3, 760], ⟨areaIndex (2,1,7), false, (28433/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [0, 38, 798, 11, 47, 15, 3], ⟨areaIndex (3,5,6), true, (233553/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [760, 14, 791, 0, 11, 21], ⟨areaIndex (0,1,6), true, (30789/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [761, 15, 792, 1, 761], ⟨areaIndex (3,5,6), false, (382291/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [762, 786, 17, 6, 13, 23], ⟨areaIndex (0,1,7), true, (51753/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [763, 787, 18, 7, 763], ⟨areaIndex (3,5,7), false, (44663/125000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (3,5,7), false, (44663/125000)⟩, ⟨areaIndex (0,1,7), true, (51753/200000)⟩, ⟨areaIndex (3,5,6), false, (382291/1000000)⟩, ⟨areaIndex (0,1,6), true, (30789/125000)⟩, ⟨areaIndex (3,5,6), true, (233553/1000000)⟩, ⟨areaIndex (2,1,7), false, (28433/50000)⟩, ⟨areaIndex (2,3,6), true, (95799/1000000)⟩, ⟨areaIndex (4,7,8), true, (30689/200000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-558613/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-27769/200000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-218423/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-175097/500000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-84557/250000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-218423/500000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-350123/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-28197/250000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-95799/1000000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-165389/1000000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-144869/500000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-30789/125000),[])]
def factor17 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-49661/250000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-100301/250000),[])]
def factor19 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-432943/1000000),[])]
def factor20 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-30689/200000),[])]
def factor21 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-51753/200000),[])]
def factor22 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-25997/250000),[])]
def factor24 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-169639/1000000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-17767/100000),[])]
def factor26 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-183677/1000000),[])]
def factor30 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-54289/125000),[])]
def factor31 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2]),(-1,[4])]
def factor33 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation34
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (160706329/100000000)
end CoordinateRelation34
def factor34 : Polynomial := [((-124975929/100000000),[2]), ((124975929/100000000),[1]), ((160706329/100000000),[2, 9]), ((-160706329/100000000),[1, 9])]
namespace CoordinateRelation35
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (323761/250000)
end CoordinateRelation35
def factor35 : Polynomial := [((220/251),[2, 11]), ((-26264011/62750000),[5, 10]), ((26264011/62750000),[2, 5]), ((-323761/250000),[4, 11]), ((323761/250000),[10]), ((-323761/250000),[2])]
def factor36 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-58923/125000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-175977/1000000),[])]
def factor40 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor43 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-212997/1000000),[])]
def factor44 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((382291/1000000),[])]
namespace CoordinateRelation45
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation45
def factor45 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
def factor46 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state94, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,5), true, (558613/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((558613/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (27769/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((27769/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (218423/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((218423/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (175097/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((175097/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (84557/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((84557/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,1), true, (218423/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((218423/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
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
  · have he := hb (⟨areaIndex (2,5,1), true, (350123/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((350123/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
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
  · have he := hb (⟨areaIndex (3,4,1), false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (28197/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((28197/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (95799/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((95799/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (165389/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((165389/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (144869/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((144869/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (30789/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((30789/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), true, (49661/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((49661/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,6), true, (100301/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((100301/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (432943/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((432943/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (30689/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((30689/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (51753/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((51753/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (25997/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((25997/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (169639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((169639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (17767/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((17767/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (183677/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((183677/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (54289/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((54289/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (6579/10000) (3049/10000) (160706329/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (6579/10000) (432943/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (432943/1000000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (44663/125000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((44663/125000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (2641/5000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,8,4), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (8,4,5), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,1), true, (279/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,1), false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,4), true, (58923/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((58923/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,6), true, (175977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((175977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (1,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,6), true, (212997/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((212997/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,6), false, (382291/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((382291/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation45.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation45.rel.index facts true).getD [] = (CoordinateRelation45.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation45.rel.terms) hs (by decide +kernel) hr
    unfold factor45
    norm_num [CoordinateRelation45.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((245967/1000000),(14031/40000)), ((83593/200000),(483783/1000000)), ((779291/1000000),(829483/1000000)), ((19973/31250),(720627/1000000)), ((779291/1000000),(829483/1000000)), ((722819/1000000),(206547/250000)), ((194217/500000),(231067/500000)), ((93081/250000),(428697/1000000)), ((253257/500000),(277311/500000)), ((812157/1000000),(855403/1000000)), ((231433/250000),1), ((51689/250000),(401961/1000000)), ((69451/500000),(387611/1000000)), ((892691/1000000),1)]

def box0 : Box := [((31/251),(378093/1000000)), ((23049/125000),(31657/55000)), ((580149/1000000),(220/251)), ((473699/1000000),(220/251)), ((438189/1000000),(220/251)), ((621907/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(526301/1000000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(127513/1000000)⟩, ⟨0,4,true,(438189/1000000)⟩, ⟨1,1,true,(23049/125000)⟩, ⟨2,0,false,(378093/1000000)⟩, ⟨2,2,true,(580149/1000000)⟩, ⟨2,5,true,(621907/1000000)⟩, ⟨3,3,true,(473699/1000000)⟩, ⟨3,11,false,(526301/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(378093/1000000)), ((23049/125000),(31657/55000)), ((580149/1000000),(218671/250000)), ((473699/1000000),(220/251)), ((179453/250000),(220/251)), ((621907/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((750619/1000000),1), ((134373/1000000),(526301/1000000)), ((31/251),(490607/1000000)), ((632899/1000000),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(509393/1000000)⟩, ⟨4,12,false,(490607/1000000)⟩, ⟨4,13,true,(632899/1000000)⟩, ⟨5,4,true,(580149/1000000)⟩, ⟨6,11,true,(134373/1000000)⟩, ⟨7,4,true,(179453/250000)⟩, ⟨8,2,false,(218671/250000)⟩, ⟨8,10,true,(750619/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(378093/1000000)), ((23049/125000),(31657/55000)), ((580149/1000000),(218671/250000)), ((473699/1000000),(189989/250000)), ((179453/250000),(220/251)), ((621907/1000000),(220/251)), ((40889/125000),(404311/500000)), ((6939/50000),(38451/62500)), ((31/251),(220/251)), ((31/251),(220/251)), ((750619/1000000),1), ((134373/1000000),(526301/1000000)), ((31/251),(490607/1000000)), ((97661/125000),1)]
def cutGroup2 : List Cut := [⟨9,3,false,(396357/500000)⟩, ⟨10,3,false,(189989/250000)⟩, ⟨11,13,true,(661983/1000000)⟩, ⟨12,13,true,(97661/125000)⟩, ⟨13,7,true,(6939/50000)⟩, ⟨14,6,false,(404311/500000)⟩, ⟨15,7,false,(38451/62500)⟩, ⟨16,6,true,(40889/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(378093/1000000)), ((40749/200000),(31657/55000)), ((580149/1000000),(218671/250000)), ((473699/1000000),(189989/250000)), ((179453/250000),(220/251)), ((621907/1000000),(220/251)), ((40889/125000),(164789/250000)), ((6939/50000),(519471/1000000)), ((6873/20000),(724581/1000000)), ((554517/1000000),(220/251)), ((750619/1000000),1), ((134373/1000000),(526301/1000000)), ((31/251),(490607/1000000)), ((97661/125000),1)]
def cutGroup3 : List Cut := [⟨17,6,false,(89343/125000)⟩, ⟨18,7,false,(519471/1000000)⟩, ⟨19,1,true,(40749/200000)⟩, ⟨19,9,true,(554517/1000000)⟩, ⟨20,8,false,(421911/500000)⟩, ⟨21,8,true,(6873/20000)⟩, ⟨22,6,false,(164789/250000)⟩, ⟨23,8,false,(724581/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(378093/1000000)), ((40749/200000),(31657/55000)), ((580149/1000000),(218671/250000)), ((473699/1000000),(189989/250000)), ((179453/250000),(220/251)), ((621907/1000000),(220/251)), ((40889/125000),(281129/500000)), ((254107/1000000),(499799/1000000)), ((115683/250000),(161721/250000)), ((616843/1000000),(220/251)), ((750619/1000000),1), ((134373/1000000),(526301/1000000)), ((31/251),(490607/1000000)), ((97661/125000),1)]
def cutGroup4 : List Cut := [⟨24,6,false,(281129/500000)⟩, ⟨25,8,false,(33083/50000)⟩, ⟨26,9,true,(616843/1000000)⟩, ⟨27,7,false,(499799/1000000)⟩, ⟨28,7,true,(11003/50000)⟩, ⟨29,7,true,(254107/1000000)⟩, ⟨30,8,true,(115683/250000)⟩, ⟨31,8,false,(161721/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((138611/1000000),(378093/1000000)), ((73291/200000),(255249/500000)), ((179453/250000),(218671/250000)), ((473699/1000000),(189989/250000)), ((179453/250000),(218671/250000)), ((621907/1000000),(220/251)), ((40889/125000),(281129/500000)), ((254107/1000000),(499799/1000000)), ((115683/250000),(161721/250000)), ((388833/500000),(220/251)), ((756827/1000000),1), ((134373/1000000),(526301/1000000)), ((31/251),(490607/1000000)), ((97661/125000),1)]
def cutGroup5 : List Cut := [⟨31,9,true,(346171/500000)⟩, ⟨32,2,true,(179453/250000)⟩, ⟨32,4,false,(218671/250000)⟩, ⟨33,1,false,(255249/500000)⟩, ⟨34,9,true,(388833/500000)⟩, ⟨35,10,true,(756827/1000000)⟩, ⟨36,0,true,(138611/1000000)⟩, ⟨0,1,true,(73291/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((138611/1000000),(188531/500000)), ((73291/200000),(255249/500000)), ((179453/250000),(218671/250000)), ((484749/1000000),(189989/250000)), ((726983/1000000),(218671/250000)), ((638043/1000000),(220/251)), ((40889/125000),(281129/500000)), ((254107/1000000),(499799/1000000)), ((115683/250000),(161721/250000)), ((388833/500000),(220/251)), ((756827/1000000),1), ((45747/250000),(204881/500000)), ((31509/250000),(48203/100000)), ((97661/125000),1)]
def cutGroup6 : List Cut := [⟨37,3,true,(484749/1000000)⟩, ⟨2,0,false,(188531/500000)⟩, ⟨2,5,true,(638043/1000000)⟩, ⟨3,11,false,(204881/500000)⟩, ⟨4,12,false,(48203/100000)⟩, ⟨38,12,true,(31509/250000)⟩, ⟨6,11,true,(45747/250000)⟩, ⟨7,4,true,(726983/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((138611/1000000),(188531/500000)), ((73291/200000),(255249/500000)), ((179453/250000),(838813/1000000)), ((102511/200000),(150431/200000)), ((726983/1000000),(218671/250000)), ((638043/1000000),(875777/1000000)), ((40889/125000),(281129/500000)), ((278743/1000000),(499799/1000000)), ((115683/250000),(161721/250000)), ((388833/500000),(220/251)), ((454067/500000),1), ((45747/250000),(204881/500000)), ((31509/250000),(48203/100000)), ((398261/500000),1)]
def cutGroup7 : List Cut := [⟨8,2,false,(838813/1000000)⟩, ⟨8,3,true,(102511/200000)⟩, ⟨8,10,true,(454067/500000)⟩, ⟨9,3,false,(753613/1000000)⟩, ⟨10,3,false,(150431/200000)⟩, ⟨12,5,false,(875777/1000000)⟩, ⟨12,13,true,(398261/500000)⟩, ⟨39,7,true,(278743/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((138611/1000000),(188531/500000)), ((75697/200000),(255249/500000)), ((179453/250000),(838813/1000000)), ((102511/200000),(150431/200000)), ((726983/1000000),(218671/250000)), ((638043/1000000),(875777/1000000)), ((334133/1000000),(281129/500000)), ((278743/1000000),(99389/200000)), ((115683/250000),(161721/250000)), ((388833/500000),(215331/250000)), ((454067/500000),1), ((45747/250000),(204881/500000)), ((31509/250000),(91279/200000)), ((202253/250000),1)]
def cutGroup8 : List Cut := [⟨15,12,false,(118243/250000)⟩, ⟨16,6,true,(334133/1000000)⟩, ⟨18,7,false,(99389/200000)⟩, ⟨19,1,true,(75697/200000)⟩, ⟨40,9,false,(875777/1000000)⟩, ⟨40,12,false,(91279/200000)⟩, ⟨41,13,true,(202253/250000)⟩, ⟨42,9,false,(215331/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((138611/1000000),(188531/500000)), ((75697/200000),(255249/500000)), ((179453/250000),(838813/1000000)), ((102511/200000),(150431/200000)), ((727061/1000000),(218671/250000)), ((638043/1000000),(875777/1000000)), ((338077/1000000),(240607/500000)), ((278743/1000000),(464563/1000000)), ((251023/500000),(625903/1000000)), ((388833/500000),(215331/250000)), ((454067/500000),1), ((45747/250000),(204881/500000)), ((31509/250000),(91279/200000)), ((202253/250000),1)]
def cutGroup9 : List Cut := [⟨22,6,false,(240607/500000)⟩, ⟨25,8,false,(646511/1000000)⟩, ⟨43,7,false,(248209/500000)⟩, ⟨27,7,false,(464563/1000000)⟩, ⟨44,6,true,(338077/1000000)⟩, ⟨30,8,true,(251023/500000)⟩, ⟨31,4,true,(727061/1000000)⟩, ⟨31,8,false,(625903/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((202029/1000000),(14031/40000)), ((389009/1000000),(252711/500000)), ((727061/1000000),(838813/1000000)), ((598537/1000000),(150431/200000)), ((727061/1000000),(838813/1000000)), ((638043/1000000),(174313/200000)), ((338077/1000000),(240607/500000)), ((278743/1000000),(464563/1000000)), ((251023/500000),(625903/1000000)), ((388833/500000),(215331/250000)), ((454067/500000),1), ((45747/250000),(204881/500000)), ((31509/250000),(91279/200000)), ((202253/250000),1)]
def cutGroup10 : List Cut := [⟨32,2,true,(727061/1000000)⟩, ⟨32,4,false,(838813/1000000)⟩, ⟨33,1,false,(252711/500000)⟩, ⟨33,3,true,(598537/1000000)⟩, ⟨45,5,false,(174313/200000)⟩, ⟨36,0,true,(202029/1000000)⟩, ⟨0,1,true,(389009/1000000)⟩, ⟨2,0,false,(14031/40000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((202029/1000000),(14031/40000)), ((389009/1000000),(252711/500000)), ((727061/1000000),(829483/1000000)), ((598537/1000000),(150431/200000)), ((145791/200000),(838813/1000000)), ((722819/1000000),(174313/200000)), ((338077/1000000),(240607/500000)), ((278743/1000000),(464563/1000000)), ((251023/500000),(625903/1000000)), ((388833/500000),(215331/250000)), ((231433/250000),1), ((51689/250000),(401961/1000000)), ((69451/500000),(414953/1000000)), ((202253/250000),1)]
def cutGroup11 : List Cut := [⟨2,5,true,(722819/1000000)⟩, ⟨3,11,false,(401961/1000000)⟩, ⟨4,12,false,(414953/1000000)⟩, ⟨38,12,true,(69451/500000)⟩, ⟨6,11,true,(51689/250000)⟩, ⟨7,4,true,(145791/200000)⟩, ⟨8,2,false,(829483/1000000)⟩, ⟨8,10,true,(231433/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((202029/1000000),(14031/40000)), ((389009/1000000),(252711/500000)), ((727061/1000000),(829483/1000000)), ((598537/1000000),(720627/1000000)), ((145791/200000),(838813/1000000)), ((722819/1000000),(433563/500000)), ((194217/500000),(240607/500000)), ((93081/250000),(464563/1000000)), ((251023/500000),(625903/1000000)), ((388833/500000),(215331/250000)), ((231433/250000),1), ((51689/250000),(401961/1000000)), ((69451/500000),(387611/1000000)), ((879589/1000000),1)]
def cutGroup12 : List Cut := [⟨9,3,false,(720627/1000000)⟩, ⟨12,5,false,(433563/500000)⟩, ⟨12,13,true,(879589/1000000)⟩, ⟨39,7,true,(178927/500000)⟩, ⟨15,12,false,(387611/1000000)⟩, ⟨16,6,true,(370339/1000000)⟩, ⟨46,6,true,(194217/500000)⟩, ⟨46,7,true,(93081/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((245967/1000000),(14031/40000)), ((83593/200000),(252711/500000)), ((727061/1000000),(829483/1000000)), ((149661/250000),(720627/1000000)), ((729253/1000000),(838813/1000000)), ((722819/1000000),(433563/500000)), ((194217/500000),(231067/500000)), ((93081/250000),(464563/1000000)), ((251023/500000),(586367/1000000)), ((388833/500000),(855403/1000000)), ((231433/250000),1), ((51689/250000),(401961/1000000)), ((69451/500000),(387611/1000000)), ((110447/125000),1)]
def cutGroup13 : List Cut := [⟨19,1,true,(83593/200000)⟩, ⟨41,13,true,(110447/125000)⟩, ⟨42,9,false,(855403/1000000)⟩, ⟨22,6,false,(231067/500000)⟩, ⟨23,4,true,(729253/1000000)⟩, ⟨23,8,false,(586367/1000000)⟩, ⟨27,0,true,(245967/1000000)⟩, ⟨27,3,true,(149661/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((245967/1000000),(14031/40000)), ((83593/200000),(483783/1000000)), ((779291/1000000),(829483/1000000)), ((149661/250000),(720627/1000000)), ((779291/1000000),(829483/1000000)), ((722819/1000000),(433563/500000)), ((194217/500000),(231067/500000)), ((93081/250000),(428697/1000000)), ((253257/500000),(277311/500000)), ((812157/1000000),(855403/1000000)), ((231433/250000),1), ((51689/250000),(401961/1000000)), ((69451/500000),(387611/1000000)), ((110447/125000),1)]
def cutGroup14 : List Cut := [⟨27,7,false,(428697/1000000)⟩, ⟨30,8,true,(253257/500000)⟩, ⟨31,4,true,(779291/1000000)⟩, ⟨31,8,false,(277311/500000)⟩, ⟨31,9,true,(812157/1000000)⟩, ⟨32,2,true,(779291/1000000)⟩, ⟨32,4,false,(829483/1000000)⟩, ⟨33,1,false,(483783/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨33,3,true,(19973/31250)⟩, ⟨45,5,false,(206547/250000)⟩, ⟨45,13,true,(892691/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state94, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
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

theorem coordinate_false (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state94, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hp := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((9162407797/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hn := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) terminalBox 4 7 9 false
      [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12])] ((20453674777/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hm := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change (93/1000:ℝ) ≤ |sarea (W 4) (W 7) (W 9)| at hm
  norm_num [vertices,sixConfig,nConfig] at hm hp hn
  rw [le_abs] at hm
  rcases hm with h | h <;> linarith only [h,hp,hn]

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : False := by
  have hs := signs_hold p hc hEHP hEHQ hAFP hAEP hAPR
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
  exact coordinate_false p hs hstate94

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_FS.Rpmmmm
