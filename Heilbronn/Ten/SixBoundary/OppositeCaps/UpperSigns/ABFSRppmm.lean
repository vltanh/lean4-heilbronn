module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/FS route rppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_FS.Rppmm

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

def facts : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (5,0,7) false, Bracket.fact (4,0,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,2) false, Bracket.fact (6,4,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb1 := (Bracket.fact (6,0,3) true) :: tb0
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
  have hf2 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,4)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb3 := (Bracket.fact (6,9,4) false) :: tb2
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
  have hf4 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb5 := (Bracket.fact (6,2,1) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,7,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 7) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,5)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (3,7,5) false
    exact h
  let tb6 := (Bracket.fact (3,7,5) false) :: tb5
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
  have hf9 : SFact.Holds W (Bracket.fact (6,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (5,6,2)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,4,2) false
    exact h
  let tb10 := (Bracket.fact (6,4,2) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,7,2)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,4,2) false
    exact h
  let tb11 := (Bracket.fact (7,4,2) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb12 := (Bracket.fact (6,8,2) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb13 := (Bracket.fact (7,8,2) false) :: tb12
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
  have hf14 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht14 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 4) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb15 := (Bracket.fact (4,0,7) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 0) (W 2) := ⟨Bracket.read_sound (b := (5,0,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (2,5,6)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb16 := (Bracket.fact (5,0,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,8⟩) ht16
      (by decide : Plucker.infer ⟨0,2,4,7,8⟩ tb16 = some (Bracket.fact (0,7,8) false))
  let tb17 := (Bracket.fact (0,7,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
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
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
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
def rel : Relation := Relation.six 0 5 2 4 1 7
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
def rel : Relation := Relation.six 2 7 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.six 2 7 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 2 7 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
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
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    signed_clause hs C25.terms (by simpa [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 29, 15], ⟨areaIndex (2,5,7), false, (46733/100000)⟩⟩, ⟨.polynomial 0, [4, 31, 16], ⟨areaIndex (2,1,7), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [4, 27, 19], ⟨areaIndex (3,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 2, [53, 35, 51, 40, 15], ⟨areaIndex (2,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [0, 28, 38, 30, 4], ⟨areaIndex (2,3,4), true, (21567/200000)⟩⟩, ⟨.polynomial 4, [1, 27, 39, 28, 5], ⟨areaIndex (2,3,5), true, (21567/200000)⟩⟩, ⟨.polynomial 5, [2, 24, 38, 27, 8], ⟨areaIndex (2,1,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 6, [38, 24, 36, 27, 11], ⟨areaIndex (5,1,7), true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,1,7), true, (2259/20000)⟩, ⟨areaIndex (2,1,6), true, (107401/1000000)⟩, ⟨areaIndex (2,3,5), true, (21567/200000)⟩, ⟨areaIndex (2,3,4), true, (21567/200000)⟩, ⟨areaIndex (2,3,1), true, (106073/1000000)⟩, ⟨areaIndex (3,1,7), false, (138099/200000)⟩, ⟨areaIndex (2,1,7), false, (65333/100000)⟩, ⟨areaIndex (2,5,7), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [54, 0, 48, 37, 7], ⟨areaIndex (0,1,7), true, (122953/1000000)⟩⟩, ⟨.polynomial 8, [41, 49, 26, 58, 38, 51, 14], ⟨areaIndex (2,4,7), true, (205027/1000000)⟩⟩, ⟨.polynomial 9, [43, 49, 30, 57, 41, 51, 14], ⟨areaIndex (0,5,6), true, (25947/250000)⟩⟩, ⟨.polynomial 10, [44, 2, 31, 57, 43, 51, 14], ⟨areaIndex (0,4,7), true, (8843/62500)⟩⟩, ⟨.polynomial 11, [38, 40, 30, 47, 33, 2, 10], ⟨areaIndex (3,4,6), true, (167689/1000000)⟩⟩, ⟨.polynomial 12, [29, 9, 41, 39, 3, 34, 10], ⟨areaIndex (2,4,6), true, (33843/250000)⟩⟩, ⟨.polynomial 13, [63, 31, 54, 46, 60, 34, 20], ⟨areaIndex (2,5,7), true, (33187/200000)⟩⟩, ⟨.polynomial 14, [60, 32, 55, 41, 58, 35, 21], ⟨areaIndex (3,5,7), true, (36779/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,7), true, (36779/200000)⟩, ⟨areaIndex (2,5,7), true, (33187/200000)⟩, ⟨areaIndex (2,4,6), true, (33843/250000)⟩, ⟨areaIndex (3,4,6), true, (167689/1000000)⟩, ⟨areaIndex (0,4,7), true, (8843/62500)⟩, ⟨areaIndex (0,5,6), true, (25947/250000)⟩, ⟨areaIndex (2,4,7), true, (205027/1000000)⟩, ⟨areaIndex (0,1,7), true, (122953/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [10, 29, 39, 44, 12, 30, 19], ⟨areaIndex (3,6,7), true, (50299/500000)⟩⟩, ⟨.polynomial 16, [50, 30, 37, 45, 49, 31, 20], ⟨areaIndex (4,6,7), true, (3387/31250)⟩⟩, ⟨.polynomial 17, [65, 59, 4], ⟨areaIndex (0,2,4), true, (80343/250000)⟩⟩, ⟨.polynomial 18, [63, 60, 6], ⟨areaIndex (0,3,4), true, (353689/1000000)⟩⟩, ⟨.polynomial 19, [8, 11, 37], ⟨areaIndex (0,4,1), true, (357441/1000000)⟩⟩, ⟨.polynomial 20, [61, 12, 13], ⟨areaIndex (0,5,1), true, (328903/1000000)⟩⟩, ⟨.polynomial 21, [15, 50, 35], ⟨areaIndex (2,1,7), true, (293401/1000000)⟩⟩, ⟨.polynomial 22, [44, 6, 36], ⟨areaIndex (3,1,7), true, (143299/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,1,7), true, (143299/500000)⟩, ⟨areaIndex (2,1,7), true, (293401/1000000)⟩, ⟨areaIndex (0,5,1), true, (328903/1000000)⟩, ⟨areaIndex (0,4,1), true, (357441/1000000)⟩, ⟨areaIndex (0,3,4), true, (353689/1000000)⟩, ⟨areaIndex (0,2,4), true, (80343/250000)⟩, ⟨areaIndex (4,6,7), true, (3387/31250)⟩, ⟨areaIndex (3,6,7), true, (50299/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [41, 6, 37], ⟨areaIndex (4,1,6), true, (18399/62500)⟩⟩, ⟨.polynomial 24, [17, 39, 38], ⟨areaIndex (5,1,6), true, (5979/20000)⟩⟩, ⟨.polynomial 25, [21], ⟨areaIndex (2,3,1), true, (21567/200000)⟩⟩, ⟨.polynomial 26, [5], ⟨areaIndex (0,3,1), true, (328903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [37, 56, 66, 75, 70, 61, 47], ⟨areaIndex (4,5,6), true, (27893/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [37, 16, 70, 73, 69, 13, 48], ⟨areaIndex (5,6,7), true, (103071/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [35, 22, 21, 70, 41, 40], ⟨areaIndex (0,2,7), false, (267879/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [36, 23, 22, 71, 12, 64, 63], ⟨areaIndex (2,4,7), true, (65831/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,4,7), true, (65831/250000)⟩, ⟨areaIndex (0,2,7), false, (267879/500000)⟩, ⟨areaIndex (5,6,7), true, (103071/1000000)⟩, ⟨areaIndex (4,5,6), true, (27893/250000)⟩, ⟨areaIndex (0,3,1), true, (328903/1000000)⟩, ⟨areaIndex (2,3,1), true, (21567/200000)⟩, ⟨areaIndex (5,1,6), true, (5979/20000)⟩, ⟨areaIndex (4,1,6), true, (18399/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [37, 24, 23, 72, 12, 59, 58], ⟨areaIndex (3,4,7), true, (30411/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 25, 24, 73, 74, 4, 8], ⟨areaIndex (4,6,7), true, (124837/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [38, 51, 11, 2, 38], ⟨areaIndex (2,1,7), false, (520171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [39, 52, 12, 3, 8, 37], ⟨areaIndex (3,1,7), false, (508729/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [40, 53, 13, 4, 67, 56], ⟨areaIndex (5,1,7), true, (114979/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [2, 50, 65, 30, 69, 5], ⟨areaIndex (2,4,6), true, (178447/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [3, 51, 66, 31, 69, 23], ⟨areaIndex (2,5,6), true, (158339/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [4, 52, 67, 32, 34, 65, 6], ⟨areaIndex (3,4,6), true, (240601/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,4,6), true, (240601/1000000)⟩, ⟨areaIndex (2,5,6), true, (158339/1000000)⟩, ⟨areaIndex (2,4,6), true, (178447/1000000)⟩, ⟨areaIndex (5,1,7), true, (114979/1000000)⟩, ⟨areaIndex (3,1,7), false, (508729/1000000)⟩, ⟨areaIndex (2,1,7), false, (520171/1000000)⟩, ⟨areaIndex (4,6,7), true, (124837/1000000)⟩, ⟨areaIndex (3,4,7), true, (30411/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [5, 53, 68, 33, 34, 63, 24], ⟨areaIndex (3,5,6), true, (114169/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [43, 58, 17, 8, 13, 20], ⟨areaIndex (0,1,7), true, (75887/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [43, 16, 63, 1, 87, 14], ⟨areaIndex (0,3,6), true, (32679/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [44, 17, 64, 2, 16, 74], ⟨areaIndex (2,1,6), true, (6901/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [45, 18, 65, 3, 46, 64], ⟨areaIndex (4,1,6), false, (135513/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [46, 19, 66, 4, 46], ⟨areaIndex (5,1,6), false, (555157/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [10, 59, 29, 67, 96, 94, 92], ⟨areaIndex (0,2,6), true, (63501/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [2, 60, 13, 64, 42, 20, 83], ⟨areaIndex (2,3,7), true, (98961/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,3,7), true, (98961/1000000)⟩, ⟨areaIndex (0,2,6), true, (63501/500000)⟩, ⟨areaIndex (5,1,6), false, (555157/1000000)⟩, ⟨areaIndex (4,1,6), false, (135513/250000)⟩, ⟨areaIndex (2,1,6), true, (6901/62500)⟩, ⟨areaIndex (0,3,6), true, (32679/250000)⟩, ⟨areaIndex (0,1,7), true, (75887/500000)⟩, ⟨areaIndex (3,5,6), true, (114169/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [2, 61, 18, 11, 81, 80, 10], ⟨areaIndex (2,4,7), true, (26337/100000)⟩⟩, ⟨.polynomial 27, [2, 38, 10], ⟨areaIndex (0,2,5), true, (389129/1000000)⟩⟩, ⟨.polynomial 28, [3, 88, 78], ⟨areaIndex (0,2,7), true, (156501/500000)⟩⟩, ⟨.polynomial 29, [8, 92, 11], ⟨areaIndex (0,3,4), true, (464317/1000000)⟩⟩, ⟨.polynomial 30, [40, 10, 69], ⟨areaIndex (0,4,1), true, (193131/500000)⟩⟩, ⟨.polynomial 31, [57, 4, 70], ⟨areaIndex (2,1,7), false, (4161/8000)⟩⟩, ⟨.polynomial 32, [10, 82, 67], ⟨areaIndex (2,1,7), true, (9263/31250)⟩⟩, ⟨.polynomial 33, [72, 21, 68], ⟨areaIndex (4,1,6), true, (310837/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,1,6), true, (310837/1000000)⟩, ⟨areaIndex (2,1,7), true, (9263/31250)⟩, ⟨areaIndex (2,1,7), false, (4161/8000)⟩, ⟨areaIndex (0,4,1), true, (193131/500000)⟩, ⟨areaIndex (0,3,4), true, (464317/1000000)⟩, ⟨areaIndex (0,2,7), true, (156501/500000)⟩, ⟨areaIndex (0,2,5), true, (389129/1000000)⟩, ⟨areaIndex (2,4,7), true, (26337/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [19, 26, 69], ⟨areaIndex (5,1,6), true, (6221/20000)⟩⟩, ⟨.polynomial 35, [107, 83, 29, 52, 65], ⟨areaIndex (2,3,1), true, (119153/1000000)⟩⟩, ⟨.polynomial 3, [0, 82, 92, 84, 58], ⟨areaIndex (2,3,4), true, (54799/500000)⟩⟩, ⟨.polynomial 4, [1, 81, 93, 82, 59], ⟨areaIndex (2,3,5), true, (54799/500000)⟩⟩, ⟨.polynomial 36, [32, 4, 7, 81, 62], ⟨areaIndex (0,1,6), true, (1261/8000)⟩⟩, ⟨.polynomial 37, [33, 78, 8, 37, 63], ⟨areaIndex (0,1,7), true, (80599/500000)⟩⟩, ⟨.polynomial 38, [4, 5, 93, 83, 63], ⟨areaIndex (2,1,6), true, (115921/1000000)⟩⟩, ⟨.polynomial 6, [94, 80, 8, 83, 67], ⟨areaIndex (5,1,7), true, (28851/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (5,1,7), true, (28851/250000)⟩, ⟨areaIndex (2,1,6), true, (115921/1000000)⟩, ⟨areaIndex (0,1,7), true, (80599/500000)⟩, ⟨areaIndex (0,1,6), true, (1261/8000)⟩, ⟨areaIndex (2,3,5), true, (54799/500000)⟩, ⟨areaIndex (2,3,4), true, (54799/500000)⟩, ⟨areaIndex (2,3,1), true, (119153/1000000)⟩, ⟨areaIndex (5,1,6), true, (6221/20000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [1, 52, 92, 11, 9, 105, 76], ⟨areaIndex (1,6,7), true, (115783/1000000)⟩⟩, ⟨.polynomial 40, [37, 93, 86, 14, 4, 17, 11], ⟨areaIndex (0,3,6), true, (36191/250000)⟩⟩, ⟨.polynomial 41, [94, 38, 104, 8, 15, 87, 30], ⟨areaIndex (0,2,6), true, (139127/1000000)⟩⟩, ⟨.polynomial 42, [109, 88, 38, 39, 108, 90, 69], ⟨areaIndex (0,5,6), true, (132551/1000000)⟩⟩, ⟨.polynomial 43, [110, 44, 87, 40, 108, 94, 69], ⟨areaIndex (0,4,7), true, (161071/1000000)⟩⟩, ⟨.polynomial 44, [110, 45, 35, 41, 0, 90, 71], ⟨areaIndex (0,6,7), true, (11793/125000)⟩⟩, ⟨.polynomial 12, [36, 12, 98, 96, 21, 91, 34], ⟨areaIndex (2,4,6), true, (102127/500000)⟩⟩, ⟨.polynomial 45, [41, 13, 99, 94, 56, 92, 35], ⟨areaIndex (2,5,6), true, (5667/31250)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,5,6), true, (5667/31250)⟩, ⟨areaIndex (2,4,6), true, (102127/500000)⟩, ⟨areaIndex (0,6,7), true, (11793/125000)⟩, ⟨areaIndex (0,4,7), true, (161071/1000000)⟩, ⟨areaIndex (0,5,6), true, (132551/1000000)⟩, ⟨areaIndex (0,2,6), true, (139127/1000000)⟩, ⟨areaIndex (0,3,6), true, (36191/250000)⟩, ⟨areaIndex (1,6,7), true, (115783/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [22, 89, 112, 104, 21, 92, 78], ⟨areaIndex (2,5,7), true, (185113/1000000)⟩⟩, ⟨.polynomial 46, [21, 9, 99, 113, 45, 92, 79], ⟨areaIndex (3,5,7), true, (98749/500000)⟩⟩, ⟨.polynomial 15, [14, 9, 97, 102, 16, 44, 77], ⟨areaIndex (3,6,7), true, (106647/1000000)⟩⟩, ⟨.polynomial 17, [8, 116, 4], ⟨areaIndex (0,2,4), true, (436381/1000000)⟩⟩, ⟨.polynomial 47, [9, 8, 4], ⟨areaIndex (0,2,5), true, (226511/500000)⟩⟩, ⟨.polynomial 48, [10, 7, 105], ⟨areaIndex (0,2,7), true, (326471/1000000)⟩⟩, ⟨.polynomial 18, [12, 119, 38], ⟨areaIndex (0,3,4), true, (95673/200000)⟩⟩, ⟨.polynomial 19, [10, 17, 96], ⟨areaIndex (0,4,1), true, (415269/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,1), true, (415269/1000000)⟩, ⟨areaIndex (0,3,4), true, (95673/200000)⟩, ⟨areaIndex (0,2,7), true, (326471/1000000)⟩, ⟨areaIndex (0,2,5), true, (226511/500000)⟩, ⟨areaIndex (0,2,4), true, (436381/1000000)⟩, ⟨areaIndex (3,6,7), true, (106647/1000000)⟩, ⟨areaIndex (3,5,7), true, (98749/500000)⟩, ⟨areaIndex (2,5,7), true, (185113/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [120, 18, 16], ⟨areaIndex (0,5,1), true, (184801/500000)⟩⟩, ⟨.polynomial 21, [18, 109, 16], ⟨areaIndex (2,1,7), true, (10147/31250)⟩⟩, ⟨.polynomial 22, [103, 7, 17], ⟨areaIndex (3,1,7), true, (31543/100000)⟩⟩, ⟨.polynomial 23, [100, 49, 18], ⟨areaIndex (4,1,6), true, (16681/50000)⟩⟩, ⟨.polynomial 24, [20, 54, 19], ⟨areaIndex (5,1,6), true, (167129/500000)⟩⟩, ⟨.polynomial 26, [4], ⟨areaIndex (0,3,1), true, (184801/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [98, 15, 127, 19, 126, 13, 105], ⟨areaIndex (5,6,7), true, (21083/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [56, 115, 17, 20, 129, 120, 106], ⟨areaIndex (4,5,6), true, (116663/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,5,6), true, (116663/1000000)⟩, ⟨areaIndex (5,6,7), true, (21083/200000)⟩, ⟨areaIndex (0,3,1), true, (184801/500000)⟩, ⟨areaIndex (5,1,6), true, (167129/500000)⟩, ⟨areaIndex (4,1,6), true, (16681/50000)⟩, ⟨areaIndex (3,1,7), true, (31543/100000)⟩, ⟨areaIndex (2,1,7), true, (10147/31250)⟩, ⟨areaIndex (0,5,1), true, (184801/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [93, 24, 26, 128, 99, 98], ⟨areaIndex (0,2,7), false, (66649/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [94, 25, 27, 129, 13, 122, 121], ⟨areaIndex (2,4,7), true, (4438/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [95, 26, 28, 130, 11, 117, 116], ⟨areaIndex (3,4,7), true, (33243/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [96, 27, 29, 131, 132, 3, 7], ⟨areaIndex (4,6,7), true, (26537/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [96, 109, 10, 2, 96], ⟨areaIndex (2,1,7), false, (499463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [97, 110, 11, 3, 35, 95], ⟨areaIndex (3,1,7), false, (24341/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [98, 111, 12, 4, 125, 114], ⟨areaIndex (5,1,7), true, (11939/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [2, 30, 123, 32, 36, 121, 4], ⟨areaIndex (3,4,6), true, (2547/10000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,6), true, (2547/10000)⟩, ⟨areaIndex (5,1,7), true, (11939/100000)⟩, ⟨areaIndex (3,1,7), false, (24341/50000)⟩, ⟨areaIndex (2,1,7), false, (499463/1000000)⟩, ⟨areaIndex (4,6,7), true, (26537/200000)⟩, ⟨areaIndex (3,4,7), true, (33243/125000)⟩, ⟨areaIndex (2,4,7), true, (4438/15625)⟩, ⟨areaIndex (0,2,7), false, (66649/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [3, 31, 124, 33, 36, 119, 22], ⟨areaIndex (3,5,6), true, (119407/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [99, 13, 118, 1, 18, 11], ⟨areaIndex (0,3,6), true, (158159/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [100, 14, 119, 2, 100], ⟨areaIndex (4,1,6), false, (105759/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [101, 116, 16, 8, 13, 19], ⟨areaIndex (0,1,7), true, (94331/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [101, 15, 121, 3, 42, 131], ⟨areaIndex (2,1,6), true, (29769/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [2, 36, 9, 118, 42, 43, 137], ⟨areaIndex (2,3,7), true, (25799/250000)⟩⟩, ⟨.polynomial 29, [4, 143, 6], ⟨areaIndex (0,3,4), true, (505859/1000000)⟩⟩, ⟨.polynomial 30, [34, 3, 120], ⟨areaIndex (0,4,1), true, (442733/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,4,1), true, (442733/1000000)⟩, ⟨areaIndex (0,3,4), true, (505859/1000000)⟩, ⟨areaIndex (2,3,7), true, (25799/250000)⟩, ⟨areaIndex (2,1,6), true, (29769/250000)⟩, ⟨areaIndex (0,1,7), true, (94331/500000)⟩, ⟨areaIndex (4,1,6), false, (105759/200000)⟩, ⟨areaIndex (0,3,6), true, (158159/1000000)⟩, ⟨areaIndex (3,5,6), true, (119407/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 49, [144, 4, 9], ⟨areaIndex (0,5,1), true, (100263/250000)⟩⟩, ⟨.polynomial 31, [15, 23, 122], ⟨areaIndex (2,4,1), true, (87717/125000)⟩⟩, ⟨.polynomial 32, [5, 134, 41], ⟨areaIndex (2,1,7), true, (327859/1000000)⟩⟩, ⟨.polynomial 33, [124, 15, 42], ⟨areaIndex (4,1,6), true, (85367/250000)⟩⟩, ⟨.polynomial 35, [158, 134, 22, 49, 116], ⟨areaIndex (2,3,1), true, (62579/500000)⟩⟩, ⟨.polynomial 3, [0, 133, 143, 135, 109], ⟨areaIndex (2,3,4), true, (13801/125000)⟩⟩, ⟨.polynomial 4, [1, 132, 144, 133, 110], ⟨areaIndex (2,3,5), true, (13801/125000)⟩⟩, ⟨.polynomial 36, [25, 3, 7, 132, 113], ⟨areaIndex (0,1,6), true, (95483/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,1,6), true, (95483/500000)⟩, ⟨areaIndex (2,3,5), true, (13801/125000)⟩, ⟨areaIndex (2,3,4), true, (13801/125000)⟩, ⟨areaIndex (2,3,1), true, (62579/500000)⟩, ⟨areaIndex (4,1,6), true, (85367/250000)⟩, ⟨areaIndex (2,1,7), true, (327859/1000000)⟩, ⟨areaIndex (2,4,1), true, (87717/125000)⟩, ⟨areaIndex (0,5,1), true, (100263/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [26, 129, 8, 29, 114], ⟨areaIndex (0,1,7), true, (39709/200000)⟩⟩, ⟨.polynomial 5, [4, 5, 7, 134, 115], ⟨areaIndex (2,1,6), true, (7701/62500)⟩⟩, ⟨.polynomial 6, [145, 131, 7, 134, 118], ⟨areaIndex (5,1,7), true, (59917/500000)⟩⟩, ⟨.polynomial 50, [1, 155, 143, 10, 8, 47, 126], ⟨areaIndex (1,6,7), true, (33411/250000)⟩⟩, ⟨.polynomial 40, [30, 144, 137, 38, 4, 14, 23], ⟨areaIndex (0,3,6), true, (33813/200000)⟩⟩, ⟨.polynomial 41, [145, 31, 47, 8, 39, 138, 23], ⟨areaIndex (0,2,6), true, (157229/1000000)⟩⟩, ⟨.polynomial 42, [160, 139, 30, 32, 159, 141, 120], ⟨areaIndex (0,5,6), true, (139879/1000000)⟩⟩, ⟨.polynomial 43, [161, 36, 138, 33, 159, 145, 120], ⟨areaIndex (0,4,7), true, (85337/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,4,7), true, (85337/500000)⟩, ⟨areaIndex (0,5,6), true, (139879/1000000)⟩, ⟨areaIndex (0,2,6), true, (157229/1000000)⟩, ⟨areaIndex (0,3,6), true, (33813/200000)⟩, ⟨areaIndex (1,6,7), true, (33411/250000)⟩, ⟨areaIndex (5,1,7), true, (59917/500000)⟩, ⟨areaIndex (2,1,6), true, (7701/62500)⟩, ⟨areaIndex (0,1,7), true, (39709/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [161, 37, 28, 34, 0, 141, 122], ⟨areaIndex (0,6,7), true, (13441/125000)⟩⟩, ⟨.polynomial 12, [29, 12, 149, 147, 31, 142, 27], ⟨areaIndex (2,4,6), true, (220951/1000000)⟩⟩, ⟨.polynomial 45, [35, 13, 150, 145, 49, 143, 28], ⟨areaIndex (2,5,6), true, (195043/1000000)⟩⟩, ⟨.polynomial 13, [46, 140, 163, 17, 45, 143, 129], ⟨areaIndex (2,5,7), true, (196169/1000000)⟩⟩, ⟨.polynomial 46, [21, 9, 150, 164, 38, 143, 130], ⟨areaIndex (3,5,7), true, (52967/250000)⟩⟩, ⟨.polynomial 15, [14, 9, 148, 153, 16, 38, 128], ⟨areaIndex (3,6,7), true, (27549/250000)⟩⟩, ⟨.polynomial 17, [8, 167, 4], ⟨areaIndex (0,2,4), true, (23559/50000)⟩⟩, ⟨.polynomial 47, [9, 8, 4], ⟨areaIndex (0,2,5), true, (492151/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,2,5), true, (492151/1000000)⟩, ⟨areaIndex (0,2,4), true, (23559/50000)⟩, ⟨areaIndex (3,6,7), true, (27549/250000)⟩, ⟨areaIndex (3,5,7), true, (52967/250000)⟩, ⟨areaIndex (2,5,7), true, (196169/1000000)⟩, ⟨areaIndex (2,5,6), true, (195043/1000000)⟩, ⟨areaIndex (2,4,6), true, (220951/1000000)⟩, ⟨areaIndex (0,6,7), true, (13441/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 48, [10, 7, 156], ⟨areaIndex (0,2,7), true, (357757/1000000)⟩⟩, ⟨.polynomial 18, [12, 170, 33], ⟨areaIndex (0,3,4), true, (103353/200000)⟩⟩, ⟨.polynomial 19, [10, 17, 147], ⟨areaIndex (0,4,1), true, (462219/1000000)⟩⟩, ⟨.polynomial 20, [171, 18, 16], ⟨areaIndex (0,5,1), true, (411379/1000000)⟩⟩, ⟨.polynomial 51, [42, 25, 149], ⟨areaIndex (2,4,1), true, (704891/1000000)⟩⟩, ⟨.polynomial 21, [19, 161, 17], ⟨areaIndex (2,1,7), true, (17493/50000)⟩⟩, ⟨.polynomial 22, [155, 8, 18], ⟨areaIndex (3,1,7), true, (8421/25000)⟩⟩, ⟨.polynomial 23, [152, 43, 19], ⟨areaIndex (4,1,6), true, (359329/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,1,6), true, (359329/1000000)⟩, ⟨areaIndex (3,1,7), true, (8421/25000)⟩, ⟨areaIndex (2,1,7), true, (17493/50000)⟩, ⟨areaIndex (2,4,1), true, (704891/1000000)⟩, ⟨areaIndex (0,5,1), true, (411379/1000000)⟩, ⟨areaIndex (0,4,1), true, (462219/1000000)⟩, ⟨areaIndex (0,3,4), true, (103353/200000)⟩, ⟨areaIndex (0,2,7), true, (357757/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 24, [21, 49, 20], ⟨areaIndex (5,1,6), true, (358893/1000000)⟩⟩, ⟨.polynomial 26, [5], ⟨areaIndex (0,3,1), true, (411379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [150, 16, 179, 20, 178, 14, 157], ⟨areaIndex (5,6,7), true, (21381/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [50, 167, 18, 21, 181, 172, 158], ⟨areaIndex (4,5,6), true, (2369/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [145, 25, 27, 180, 151, 150], ⟨areaIndex (0,2,7), false, (528561/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [146, 26, 28, 181, 14, 174, 8], ⟨areaIndex (2,4,7), true, (36717/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [147, 27, 29, 182, 12, 169, 168], ⟨areaIndex (3,4,7), true, (137649/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [148, 28, 30, 183, 184, 3, 7], ⟨areaIndex (4,6,7), true, (17273/125000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,6,7), true, (17273/125000)⟩, ⟨areaIndex (3,4,7), true, (137649/500000)⟩, ⟨areaIndex (2,4,7), true, (36717/125000)⟩, ⟨areaIndex (0,2,7), false, (528561/1000000)⟩, ⟨areaIndex (4,5,6), true, (2369/20000)⟩, ⟨areaIndex (5,6,7), true, (21381/200000)⟩, ⟨areaIndex (0,3,1), true, (411379/1000000)⟩, ⟨areaIndex (5,1,6), true, (358893/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [148, 161, 10, 2, 194, 152, 151], ⟨areaIndex (0,3,7), false, (42519/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [149, 162, 11, 3, 178, 148], ⟨areaIndex (2,5,7), false, (70223/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [150, 163, 12, 4, 150], ⟨areaIndex (2,1,7), false, (489759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [151, 164, 13, 5, 38, 149], ⟨areaIndex (3,1,7), false, (476479/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [152, 165, 14, 6, 179, 168], ⟨areaIndex (5,1,7), true, (24587/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [2, 33, 177, 35, 39, 175, 6], ⟨areaIndex (3,4,6), true, (262709/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [3, 34, 178, 36, 39, 173, 25], ⟨areaIndex (3,5,6), true, (246751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [153, 15, 172, 1, 21, 13], ⟨areaIndex (0,3,6), true, (44533/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,3,6), true, (44533/250000)⟩, ⟨areaIndex (3,5,6), true, (246751/1000000)⟩, ⟨areaIndex (3,4,6), true, (262709/1000000)⟩, ⟨areaIndex (5,1,7), true, (24587/200000)⟩, ⟨areaIndex (3,1,7), false, (476479/1000000)⟩, ⟨areaIndex (2,1,7), false, (489759/1000000)⟩, ⟨areaIndex (2,5,7), false, (70223/200000)⟩, ⟨areaIndex (0,3,7), false, (42519/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [154, 16, 173, 2, 43, 19], ⟨areaIndex (2,1,6), true, (63051/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [155, 17, 174, 3, 155], ⟨areaIndex (4,1,6), false, (260393/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [156, 171, 19, 11, 16, 23], ⟨areaIndex (0,1,7), true, (221281/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [1, 39, 11, 172, 45, 46, 191], ⟨areaIndex (2,3,7), true, (105999/1000000)⟩⟩, ⟨.polynomial 29, [4, 197, 6], ⟨areaIndex (0,3,4), true, (533841/1000000)⟩⟩, ⟨.polynomial 30, [37, 2, 174], ⟨areaIndex (0,4,1), true, (96991/200000)⟩⟩, ⟨.polynomial 49, [198, 3, 9], ⟨areaIndex (0,5,1), true, (13663/31250)⟩⟩, ⟨.polynomial 31, [17, 25, 176], ⟨areaIndex (2,4,1), true, (184149/250000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,4,1), true, (184149/250000)⟩, ⟨areaIndex (0,5,1), true, (13663/31250)⟩, ⟨areaIndex (0,4,1), true, (96991/200000)⟩, ⟨areaIndex (0,3,4), true, (533841/1000000)⟩, ⟨areaIndex (2,3,7), true, (105999/1000000)⟩, ⟨areaIndex (0,1,7), true, (221281/1000000)⟩, ⟨areaIndex (4,1,6), false, (260393/500000)⟩, ⟨areaIndex (2,1,6), true, (63051/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [7, 188, 44], ⟨areaIndex (2,1,7), true, (176373/500000)⟩⟩, ⟨.polynomial 52, [11, 182, 25], ⟨areaIndex (3,4,1), true, (357519/500000)⟩⟩, ⟨.polynomial 53, [11, 183, 25], ⟨areaIndex (3,5,1), true, (174661/250000)⟩⟩, ⟨.polynomial 33, [180, 19, 47], ⟨areaIndex (4,1,6), true, (91207/250000)⟩⟩, ⟨.polynomial 34, [15, 25, 48], ⟨areaIndex (5,1,6), true, (90871/250000)⟩⟩, ⟨.polynomial 35, [215, 3, 27, 55, 173], ⟨areaIndex (2,3,1), true, (66671/500000)⟩⟩, ⟨.polynomial 3, [0, 190, 200, 4, 166], ⟨areaIndex (2,3,4), true, (57173/500000)⟩⟩, ⟨.polynomial 4, [1, 189, 201, 4, 167], ⟨areaIndex (2,3,5), true, (112137/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,3,5), true, (112137/1000000)⟩, ⟨areaIndex (2,3,4), true, (57173/500000)⟩, ⟨areaIndex (2,3,1), true, (66671/500000)⟩, ⟨areaIndex (5,1,6), true, (90871/250000)⟩, ⟨areaIndex (4,1,6), true, (91207/250000)⟩, ⟨areaIndex (3,5,1), true, (174661/250000)⟩, ⟨areaIndex (3,4,1), true, (357519/500000)⟩, ⟨areaIndex (2,1,7), true, (176373/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 54, [40, 187, 208, 201, 22], ⟨areaIndex (0,4,5), true, (172913/1000000)⟩⟩, ⟨.polynomial 36, [31, 5, 11, 190, 171], ⟨areaIndex (0,1,6), true, (111343/500000)⟩⟩, ⟨.polynomial 37, [32, 187, 12, 35, 172], ⟨areaIndex (0,1,7), true, (230019/1000000)⟩⟩, ⟨.polynomial 5, [5, 7, 11, 192, 173], ⟨areaIndex (2,1,6), true, (133657/1000000)⟩⟩, ⟨.polynomial 6, [203, 189, 11, 192, 176], ⟨areaIndex (5,1,7), true, (123341/1000000)⟩⟩, ⟨.polynomial 50, [1, 213, 201, 14, 12, 54, 184], ⟨areaIndex (1,6,7), true, (148453/1000000)⟩⟩, ⟨.polynomial 40, [36, 202, 195, 45, 4, 18, 27], ⟨areaIndex (0,3,6), true, (97123/500000)⟩⟩, ⟨.polynomial 11, [13, 203, 11, 19, 196, 33, 28], ⟨areaIndex (3,4,6), true, (54103/200000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,4,6), true, (54103/200000)⟩, ⟨areaIndex (0,3,6), true, (97123/500000)⟩, ⟨areaIndex (1,6,7), true, (148453/1000000)⟩, ⟨areaIndex (5,1,7), true, (123341/1000000)⟩, ⟨areaIndex (2,1,6), true, (133657/1000000)⟩, ⟨areaIndex (0,1,7), true, (230019/1000000)⟩, ⟨areaIndex (0,1,6), true, (111343/500000)⟩, ⟨areaIndex (0,4,5), true, (172913/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 55, [13, 204, 11, 20, 197, 52, 29], ⟨areaIndex (3,5,6), true, (31073/125000)⟩⟩, ⟨.polynomial 41, [205, 39, 56, 11, 48, 198, 29], ⟨areaIndex (0,2,6), true, (45053/250000)⟩⟩, ⟨.polynomial 43, [9, 43, 197, 40, 218, 16, 179], ⟨areaIndex (0,4,7), true, (185969/1000000)⟩⟩, ⟨.polynomial 44, [220, 44, 35, 41, 0, 200, 181], ⟨areaIndex (0,6,7), true, (15041/125000)⟩⟩, ⟨.polynomial 12, [36, 14, 208, 18, 38, 201, 32], ⟨areaIndex (2,4,6), true, (58891/250000)⟩⟩, ⟨.polynomial 45, [42, 15, 209, 18, 57, 202, 33], ⟨areaIndex (2,5,6), true, (25571/125000)⟩⟩, ⟨.polynomial 13, [54, 199, 222, 22, 53, 202, 188], ⟨areaIndex (2,5,7), true, (210439/1000000)⟩⟩, ⟨.polynomial 46, [26, 10, 21, 223, 45, 202, 189], ⟨areaIndex (3,5,7), true, (45313/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,5,7), true, (45313/200000)⟩, ⟨areaIndex (2,5,7), true, (210439/1000000)⟩, ⟨areaIndex (2,5,6), true, (25571/125000)⟩, ⟨areaIndex (2,4,6), true, (58891/250000)⟩, ⟨areaIndex (0,6,7), true, (15041/125000)⟩, ⟨areaIndex (0,4,7), true, (185969/1000000)⟩, ⟨areaIndex (0,2,6), true, (45053/250000)⟩, ⟨areaIndex (3,5,6), true, (31073/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [6, 225, 3], ⟨areaIndex (0,2,4), true, (63597/125000)⟩⟩, ⟨.polynomial 48, [7, 5, 213], ⟨areaIndex (0,2,7), true, (19677/50000)⟩⟩, ⟨.polynomial 18, [11, 227, 10], ⟨areaIndex (0,3,4), true, (557761/1000000)⟩⟩, ⟨.polynomial 20, [227, 16, 14], ⟨areaIndex (0,5,1), true, (11159/25000)⟩⟩, ⟨.polynomial 20, [193, 228, 15], ⟨areaIndex (0,1,7), false, (443649/1000000)⟩⟩, ⟨.polynomial 51, [47, 28, 206], ⟨areaIndex (2,4,1), true, (369741/500000)⟩⟩, ⟨.polynomial 56, [8, 18, 25], ⟨areaIndex (2,5,1), true, (701709/1000000)⟩⟩, ⟨.polynomial 21, [19, 219, 17], ⟨areaIndex (2,1,7), true, (37511/100000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,1,7), true, (37511/100000)⟩, ⟨areaIndex (2,5,1), true, (701709/1000000)⟩, ⟨areaIndex (2,4,1), true, (369741/500000)⟩, ⟨areaIndex (0,1,7), false, (443649/1000000)⟩, ⟨areaIndex (0,5,1), true, (11159/25000)⟩, ⟨areaIndex (0,3,4), true, (557761/1000000)⟩, ⟨areaIndex (0,2,7), true, (19677/50000)⟩, ⟨areaIndex (0,2,4), true, (63597/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 57, [16, 213, 28], ⟨areaIndex (3,4,1), true, (728343/1000000)⟩⟩, ⟨.polynomial 58, [16, 214, 28], ⟨areaIndex (3,5,1), true, (176267/250000)⟩⟩, ⟨.polynomial 23, [211, 50, 20], ⟨areaIndex (4,1,6), true, (379637/1000000)⟩⟩, ⟨.polynomial 24, [22, 56, 21], ⟨areaIndex (5,1,6), true, (378699/1000000)⟩⟩, ⟨.polynomial 26, [8], ⟨areaIndex (0,3,1), true, (11159/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [209, 16, 238, 19, 237, 14, 216], ⟨areaIndex (5,6,7), true, (27207/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 0,3, true⟩, [57, 226, 18, 20, 248, 53], ⟨areaIndex (0,3,6), false, (384561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [58, 227, 19, 21, 30, 232, 218], ⟨areaIndex (4,5,6), true, (24493/200000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,5,6), true, (24493/200000)⟩, ⟨areaIndex (0,3,6), false, (384561/1000000)⟩, ⟨areaIndex (5,6,7), true, (27207/250000)⟩, ⟨areaIndex (0,3,1), true, (11159/25000)⟩, ⟨areaIndex (5,1,6), true, (378699/1000000)⟩, ⟨areaIndex (4,1,6), true, (379637/1000000)⟩, ⟨areaIndex (3,5,1), true, (176267/250000)⟩, ⟨areaIndex (3,4,1), true, (728343/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [205, 27, 29, 240, 15, 233, 10], ⟨areaIndex (2,4,7), true, (153643/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [206, 28, 30, 241, 14, 228, 8], ⟨areaIndex (3,4,7), true, (289889/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [207, 29, 31, 242, 243, 2, 7], ⟨areaIndex (4,6,7), true, (143659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, true⟩, [207, 220, 11, 2, 18, 209], ⟨areaIndex (0,4,7), false, (37107/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [208, 221, 12, 3, 208], ⟨areaIndex (2,4,7), false, (81677/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [209, 222, 13, 4, 238, 208], ⟨areaIndex (2,5,7), false, (322307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [210, 223, 14, 5, 210], ⟨areaIndex (2,1,7), false, (476209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [211, 224, 15, 6, 41, 209], ⟨areaIndex (3,1,7), false, (23103/50000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,1,7), false, (23103/50000)⟩, ⟨areaIndex (2,1,7), false, (476209/1000000)⟩, ⟨areaIndex (2,5,7), false, (322307/1000000)⟩, ⟨areaIndex (2,4,7), false, (81677/200000)⟩, ⟨areaIndex (0,4,7), false, (37107/125000)⟩, ⟨areaIndex (4,6,7), true, (143659/1000000)⟩, ⟨areaIndex (3,4,7), true, (289889/1000000)⟩, ⟨areaIndex (2,4,7), true, (153643/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [212, 225, 16, 7, 17, 228], ⟨areaIndex (5,1,7), true, (12731/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [2, 35, 237, 37, 219, 20], ⟨areaIndex (0,1,6), false, (70763/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [3, 36, 238, 38, 43, 17, 8], ⟨areaIndex (3,4,6), true, (70881/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [4, 37, 239, 39, 43, 17, 27], ⟨areaIndex (3,5,6), true, (16253/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [214, 17, 233, 1, 46, 22], ⟨areaIndex (2,1,6), true, (17027/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [215, 18, 234, 2, 215], ⟨areaIndex (4,1,6), false, (499971/1000000)⟩⟩, ⟨.polynomial 31, [13, 22, 231], ⟨areaIndex (2,4,1), true, (193849/250000)⟩⟩, ⟨.polynomial 32, [2, 243, 41], ⟨areaIndex (2,1,7), true, (377669/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,1,7), true, (377669/1000000)⟩, ⟨areaIndex (2,4,1), true, (193849/250000)⟩, ⟨areaIndex (4,1,6), false, (499971/1000000)⟩, ⟨areaIndex (2,1,6), true, (17027/125000)⟩, ⟨areaIndex (3,5,6), true, (16253/62500)⟩, ⟨areaIndex (3,4,6), true, (70881/250000)⟩, ⟨areaIndex (0,1,6), false, (70763/200000)⟩, ⟨areaIndex (5,1,7), true, (12731/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 52, [5, 237, 21], ⟨areaIndex (3,4,1), true, (756161/1000000)⟩⟩, ⟨.polynomial 53, [5, 238, 21], ⟨areaIndex (3,5,1), true, (731747/1000000)⟩⟩, ⟨.polynomial 33, [235, 15, 44], ⟨areaIndex (4,1,6), true, (48139/125000)⟩⟩, ⟨.polynomial 34, [10, 21, 45], ⟨areaIndex (5,1,6), true, (384591/1000000)⟩⟩, ⟨.polynomial 35, [270, 3, 23, 53, 228], ⟨areaIndex (2,3,1), true, (72297/500000)⟩⟩, ⟨.polynomial 5, [0, 2, 6, 242, 223], ⟨areaIndex (2,1,6), true, (36451/250000)⟩⟩, ⟨.polynomial 59, [36, 241, 262, 21, 16], ⟨areaIndex (0,4,7), true, (202219/1000000)⟩⟩, ⟨.polynomial 59, [37, 242, 263, 22, 19], ⟨areaIndex (2,5,7), true, (219557/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,5,7), true, (219557/1000000)⟩, ⟨areaIndex (0,4,7), true, (202219/1000000)⟩, ⟨areaIndex (2,1,6), true, (36451/250000)⟩, ⟨areaIndex (2,3,1), true, (72297/500000)⟩, ⟨areaIndex (5,1,6), true, (384591/1000000)⟩, ⟨areaIndex (4,1,6), true, (48139/125000)⟩, ⟨areaIndex (3,5,1), true, (731747/1000000)⟩, ⟨areaIndex (3,4,1), true, (756161/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 60, [38, 241, 1, 8, 19], ⟨areaIndex (0,1,7), true, (69157/250000)⟩⟩, ⟨.polynomial 61, [1, 242, 9, 244, 20], ⟨areaIndex (5,1,7), true, (34001/250000)⟩⟩, ⟨.polynomial 62, [10, 28, 254, 0, 20], ⟨areaIndex (1,6,7), true, (41691/250000)⟩⟩, ⟨.polynomial 41, [255, 30, 47, 6, 41, 248, 19], ⟨areaIndex (0,2,6), true, (206703/1000000)⟩⟩, ⟨.polynomial 12, [25, 7, 256, 11, 27, 249, 20], ⟨areaIndex (2,4,6), true, (129499/500000)⟩⟩, ⟨.polynomial 45, [31, 8, 257, 11, 5, 250, 21], ⟨areaIndex (2,5,6), true, (225527/1000000)⟩⟩, ⟨.polynomial 63, [0, 247, 32, 15, 258, 250, 16], ⟨areaIndex (2,5,7), true, (233703/1000000)⟩⟩, ⟨.polynomial 17, [3, 272, 2], ⟨areaIndex (0,2,4), true, (558701/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,2,4), true, (558701/1000000)⟩, ⟨areaIndex (2,5,7), true, (233703/1000000)⟩, ⟨areaIndex (2,5,6), true, (225527/1000000)⟩, ⟨areaIndex (2,4,6), true, (129499/500000)⟩, ⟨areaIndex (0,2,6), true, (206703/1000000)⟩, ⟨areaIndex (1,6,7), true, (41691/250000)⟩, ⟨areaIndex (5,1,7), true, (34001/250000)⟩, ⟨areaIndex (0,1,7), true, (69157/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 64, [33, 22, 253], ⟨areaIndex (0,3,1), false, (10084/15625)⟩⟩, ⟨.polynomial 65, [4, 11, 14], ⟨areaIndex (2,4,1), true, (394957/500000)⟩⟩, ⟨.polynomial 56, [4, 12, 14], ⟨areaIndex (2,5,1), true, (377961/500000)⟩⟩, ⟨.polynomial 21, [13, 263, 8], ⟨areaIndex (2,1,7), true, (6337/15625)⟩⟩, ⟨.polynomial 26, [3], ⟨areaIndex (0,5,1), false, (10084/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [249, 8, 278, 9, 277, 6, 256], ⟨areaIndex (5,6,7), true, (27991/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [1, 12, 13, 278, 6, 271, 4], ⟨areaIndex (2,4,7), true, (13409/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [243, 256, 3, 0, 272, 242], ⟨areaIndex (2,5,7), false, (287557/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,5,7), false, (287557/1000000)⟩, ⟨areaIndex (2,4,7), true, (13409/40000)⟩, ⟨areaIndex (5,6,7), true, (27991/250000)⟩, ⟨areaIndex (0,5,1), false, (10084/15625)⟩, ⟨areaIndex (2,1,7), true, (6337/15625)⟩, ⟨areaIndex (2,5,1), true, (377961/500000)⟩, ⟨areaIndex (2,4,1), true, (394957/500000)⟩, ⟨areaIndex (0,3,1), false, (10084/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [244, 257, 4, 1, 244], ⟨areaIndex (2,1,7), false, (44827/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [245, 258, 5, 2, 6, 261], ⟨areaIndex (5,1,7), true, (68677/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,7, true⟩, [1, 15, 270, 20, 2, 0], ⟨areaIndex (5,6,7), false, (105873/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,6,7), false, (105873/1000000)⟩, ⟨areaIndex (5,1,7), true, (68677/500000)⟩, ⟨areaIndex (2,1,7), false, (44827/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : False := by
  have hs := signs_hold p hc hEHP hEHQ hAFP hAEP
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
  exact false_of_endpoints (index := areaIndex (5,6,7))
    (l := 5) (u := 0) (low := (27991/250000)) (high := (105873/1000000))
    hstate30 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_FS.Rppmm
