module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the HA/CR route rmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmpm

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open MixedSigns.CR_HA (base)

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (9,2,7) true, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,0) true, Bracket.fact (7,5,8) false, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (4,7,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) false hAQR, base_holds p hc⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (2,6,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hP 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,4)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (2,6,4) false
    exact h
  let tb1 := (Bracket.fact (2,6,4) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,8)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (2,7,8) false
    exact h
  let tb2 := (Bracket.fact (2,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb3 := (Bracket.fact (7,2,1) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb4 := (Bracket.fact (4,6,1) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb5 := (Bracket.fact (6,8,0) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb6 := (Bracket.fact (6,8,2) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,7,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 7) (W 8) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 7).le) (p.vertex_edge_nonneg 7 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,8,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (8,4,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (4,7,1) false
    exact h
  let tb7 := (Bracket.fact (4,7,1) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb8 := (Bracket.fact (6,5,3) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,5,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,8)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,5,8) false
    exact h
  let tb9 := (Bracket.fact (6,5,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,5,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 7) (W 5) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hQ 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,8)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (1,7,8)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,5,8) false
    exact h
  let tb10 := (Bracket.fact (7,5,8) false) :: tb9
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
  have hf14 : SFact.Holds W (Bracket.fact (7,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hQ 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,7,8)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,8) false
    exact h
  let tb15 := (Bracket.fact (7,9,8) false) :: tb14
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
  have hf16 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (5,0,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (9,2,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,7,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,9⟩) ht19
      (by decide : Plucker.infer ⟨0,2,4,7,9⟩ tb19 = some (Bracket.fact (0,7,9) true))
  let tb20 := (Bracket.fact (0,7,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (1,8,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,1,9), false, (5983173/13805000)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (105001787101/607420000000)⟩, ⟨areaIndex (5,1,6), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (279/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,8), true, (279/1000)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (0,8,9), true, (347/500)⟩, ⟨areaIndex (0,7,8), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (279/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (347/500)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,1,6,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,2,3,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 5 6 0 1 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,1,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.supportPent (8,3,2,0,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.supportPent (8,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,0,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨1,3,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 6 8 0 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := earSupportTerms (9,8,3,6,1) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (5,8,3,6,1) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,6,7,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨8,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 0 5 1 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 1 7 0 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨6,0,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 0 6 5 1 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 6 7 0 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 6 7 0 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C54

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    ear_support_clause hs 9 8 3 6 1 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,6,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,6,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    ear_support_clause hs 5 8 3 6 1 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,6,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,6,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 36, 30], ⟨areaIndex (5,6,8), false, (100899/200000)⟩⟩, ⟨.polynomial 1, [6, 34, 13], ⟨areaIndex (0,6,8), false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [41, 34, 40, 39, 11], ⟨areaIndex (0,2,8), true, (110897/1000000)⟩⟩, ⟨.polynomial 3, [38, 34, 37, 35, 6], ⟨areaIndex (0,5,1), true, (147273/1000000)⟩⟩, ⟨.polynomial 4, [40, 32, 38, 34, 10], ⟨areaIndex (0,6,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [37, 0, 36, 35, 8], ⟨areaIndex (0,1,6), true, (55673/500000)⟩⟩, ⟨.polynomial 6, [41, 24, 40, 25, 14], ⟨areaIndex (5,8,9), true, (106073/1000000)⟩⟩, ⟨.polynomial 7, [1, 30, 39, 32, 16], ⟨areaIndex (1,6,8), true, (72431/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,6,8), true, (72431/500000)⟩, ⟨areaIndex (5,8,9), true, (106073/1000000)⟩, ⟨areaIndex (0,1,6), true, (55673/500000)⟩, ⟨areaIndex (0,6,9), true, (103239/1000000)⟩, ⟨areaIndex (0,5,1), true, (147273/1000000)⟩, ⟨areaIndex (0,2,8), true, (110897/1000000)⟩, ⟨areaIndex (0,6,8), false, (566989/1000000)⟩, ⟨areaIndex (5,6,8), false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [40, 23, 39, 24, 15], ⟨areaIndex (1,8,9), true, (122151/1000000)⟩⟩, ⟨.polynomial 9, [6, 32, 41, 36, 11], ⟨areaIndex (0,3,8), true, (711/6250)⟩⟩, ⟨.polynomial 10, [42, 21, 39, 2, 8], ⟨areaIndex (1,7,8), true, (137593/1000000)⟩⟩, ⟨.polynomial 11, [41, 2, 39, 3, 16], ⟨areaIndex (6,8,9), true, (178773/1000000)⟩⟩, ⟨.polynomial 12, [41, 0, 40, 23, 10], ⟨areaIndex (7,8,9), true, (35789/250000)⟩⟩, ⟨.polynomial 13, [44, 6, 41, 28, 13], ⟨areaIndex (0,5,9), true, (21567/200000)⟩⟩, ⟨.polynomial 14, [40, 44, 31, 4, 39, 49, 19], ⟨areaIndex (3,5,6), true, (257021/1000000)⟩⟩, ⟨.polynomial 15, [51, 38, 45, 41, 50, 40, 24], ⟨areaIndex (5,6,8), true, (158261/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (5,6,8), true, (158261/500000)⟩, ⟨areaIndex (3,5,6), true, (257021/1000000)⟩, ⟨areaIndex (0,5,9), true, (21567/200000)⟩, ⟨areaIndex (7,8,9), true, (35789/250000)⟩, ⟨areaIndex (6,8,9), true, (178773/1000000)⟩, ⟨areaIndex (1,7,8), true, (137593/1000000)⟩, ⟨areaIndex (0,3,8), true, (711/6250)⟩, ⟨areaIndex (1,8,9), true, (122151/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [52, 39, 46, 42, 51, 41, 15], ⟨areaIndex (0,3,1), true, (1294/3125)⟩⟩, ⟨.polynomial 16, [28, 0, 46, 42, 47, 41, 18], ⟨areaIndex (0,6,7), true, (105949/1000000)⟩⟩, ⟨.polynomial 17, [50, 32, 9, 54, 49, 2, 21], ⟨areaIndex (5,1,6), true, (120181/1000000)⟩⟩, ⟨.polynomial 18, [55, 25, 3], ⟨areaIndex (0,6,8), false, (466973/1000000)⟩⟩, ⟨.polynomial 19, [14, 25, 50], ⟨areaIndex (1,6,8), false, (362643/1000000)⟩⟩, ⟨.polynomial 20, [26, 50, 10], ⟨areaIndex (0,1,7), false, (130599/250000)⟩⟩, ⟨.polynomial 21, [54, 26, 25], ⟨areaIndex (1,8,9), false, (615901/1000000)⟩⟩, ⟨.polynomial 22, [5, 52, 34], ⟨areaIndex (0,6,8), true, (291949/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,6,8), true, (291949/1000000)⟩, ⟨areaIndex (1,8,9), false, (615901/1000000)⟩, ⟨areaIndex (0,1,7), false, (130599/250000)⟩, ⟨areaIndex (1,6,8), false, (362643/1000000)⟩, ⟨areaIndex (0,6,8), false, (466973/1000000)⟩, ⟨areaIndex (5,1,6), true, (120181/1000000)⟩, ⟨areaIndex (0,6,7), true, (105949/1000000)⟩, ⟨areaIndex (0,3,1), true, (1294/3125)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [45, 4], ⟨areaIndex (0,3,8), true, (151643/1000000)⟩⟩, ⟨.polynomial 24, [9, 4], ⟨areaIndex (5,1,8), true, (102159/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [32, 10, 2, 62, 22, 58], ⟨areaIndex (0,1,6), true, (122691/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,8, false⟩, [33, 11, 3, 63, 33], ⟨areaIndex (5,6,8), false, (245773/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [34, 12, 4, 64, 59, 43, 19], ⟨areaIndex (1,6,9), true, (96093/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [35, 13, 5, 65, 32, 22], ⟨areaIndex (6,8,9), false, (228107/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [8, 43, 12, 3, 62, 19], ⟨areaIndex (1,6,8), true, (31173/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [9, 44, 13, 4, 59, 22, 18], ⟨areaIndex (6,8,9), true, (28611/125000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (6,8,9), true, (28611/125000)⟩, ⟨areaIndex (1,6,8), true, (31173/200000)⟩, ⟨areaIndex (6,8,9), false, (228107/500000)⟩, ⟨areaIndex (1,6,9), true, (96093/1000000)⟩, ⟨areaIndex (5,6,8), false, (245773/500000)⟩, ⟨areaIndex (0,1,6), true, (122691/1000000)⟩, ⟨areaIndex (5,1,8), true, (102159/500000)⟩, ⟨areaIndex (0,3,8), true, (151643/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [37, 1, 8, 5, 18, 47, 25], ⟨areaIndex (5,6,9), true, (491/5000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,8, false⟩, [38, 2, 9, 6, 38], ⟨areaIndex (1,6,8), false, (338349/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [14, 45, 63, 16, 66, 3], ⟨areaIndex (1,7,8), true, (84627/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 8,9, false⟩, [15, 46, 64, 17, 63, 3], ⟨areaIndex (7,8,9), true, (183797/1000000)⟩⟩, ⟨.polynomial 0, [72, 12, 20], ⟨areaIndex (0,5,8), true, (701471/1000000)⟩⟩, ⟨.polynomial 25, [42, 66, 2], ⟨areaIndex (0,1,7), false, (98147/200000)⟩⟩, ⟨.polynomial 26, [62, 58, 3], ⟨areaIndex (3,1,8), true, (177627/500000)⟩⟩, ⟨.polynomial 6, [2, 57, 25, 58, 47], ⟨areaIndex (5,8,9), true, (2727/25000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,8,9), true, (2727/25000)⟩, ⟨areaIndex (3,1,8), true, (177627/500000)⟩, ⟨areaIndex (0,1,7), false, (98147/200000)⟩, ⟨areaIndex (0,5,8), true, (701471/1000000)⟩, ⟨areaIndex (7,8,9), true, (183797/1000000)⟩, ⟨areaIndex (1,7,8), true, (84627/500000)⟩, ⟨areaIndex (1,6,8), false, (338349/1000000)⟩, ⟨areaIndex (5,6,9), true, (491/5000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 8, [72, 55, 71, 14, 47], ⟨areaIndex (1,8,9), true, (126583/1000000)⟩⟩, ⟨.polynomial 27, [14, 6, 73, 54, 3], ⟨areaIndex (1,6,8), true, (173837/1000000)⟩⟩, ⟨.polynomial 28, [67, 1, 3, 13, 8], ⟨areaIndex (3,1,9), true, (135687/1000000)⟩⟩, ⟨.polynomial 29, [79, 64, 19, 28, 15], ⟨areaIndex (0,3,6), true, (205441/1000000)⟩⟩, ⟨.polynomial 30, [17, 55, 20, 57, 10], ⟨areaIndex (0,6,7), true, (113969/1000000)⟩⟩, ⟨.polynomial 10, [77, 56, 74, 3, 25], ⟨areaIndex (1,7,8), true, (86417/500000)⟩⟩, ⟨.polynomial 13, [77, 6, 74, 61, 23], ⟨areaIndex (0,5,9), true, (121263/1000000)⟩⟩, ⟨.polynomial 14, [73, 23, 28, 22, 72, 10, 52], ⟨areaIndex (3,5,6), true, (55079/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,6), true, (55079/200000)⟩, ⟨areaIndex (0,5,9), true, (121263/1000000)⟩, ⟨areaIndex (1,7,8), true, (86417/500000)⟩, ⟨areaIndex (0,6,7), true, (113969/1000000)⟩, ⟨areaIndex (0,3,6), true, (205441/1000000)⟩, ⟨areaIndex (3,1,9), true, (135687/1000000)⟩, ⟨areaIndex (1,6,8), true, (173837/1000000)⟩, ⟨areaIndex (1,8,9), true, (126583/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 15, [84, 9, 24, 74, 11, 73, 57], ⟨areaIndex (5,6,8), true, (336647/1000000)⟩⟩, ⟨.polynomial 17, [81, 16, 8, 85, 80, 0, 52], ⟨areaIndex (5,1,6), true, (15863/125000)⟩⟩, ⟨.polynomial 31, [65, 26, 81, 1, 3, 8, 20], ⟨areaIndex (0,5,1), true, (87173/500000)⟩⟩, ⟨.polynomial 18, [87, 57, 2], ⟨areaIndex (0,6,8), false, (6982/15625)⟩⟩, ⟨.polynomial 20, [57, 81, 6], ⟨areaIndex (0,1,7), false, (97431/200000)⟩⟩, ⟨.polynomial 22, [8, 82, 64], ⟨areaIndex (0,6,8), true, (299969/1000000)⟩⟩, ⟨.polynomial 23, [75, 2], ⟨areaIndex (0,3,8), true, (39283/250000)⟩⟩, ⟨.polynomial 24, [6, 21], ⟨areaIndex (5,1,8), true, (225303/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,1,8), true, (225303/1000000)⟩, ⟨areaIndex (0,3,8), true, (39283/250000)⟩, ⟨areaIndex (0,6,8), true, (299969/1000000)⟩, ⟨areaIndex (0,1,7), false, (97431/200000)⟩, ⟨areaIndex (0,6,8), false, (6982/15625)⟩, ⟨areaIndex (0,5,1), true, (87173/500000)⟩, ⟨areaIndex (5,1,6), true, (15863/125000)⟩, ⟨areaIndex (5,6,8), true, (336647/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 8, 92, 12, 87, 13, 71], ⟨areaIndex (1,6,9), true, (97529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [63, 8, 3, 93, 6, 89], ⟨areaIndex (0,1,6), true, (16663/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,8, false⟩, [64, 9, 4, 94, 64], ⟨areaIndex (5,6,8), false, (241763/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [65, 10, 5, 95, 62, 19], ⟨areaIndex (6,8,9), false, (223097/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [7, 73, 15, 2, 92, 14], ⟨areaIndex (1,6,8), true, (179781/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [8, 74, 16, 3, 89, 20, 25], ⟨areaIndex (6,8,9), true, (250561/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,1, false⟩, [67, 1, 8, 4, 67], ⟨areaIndex (0,1,6), false, (273239/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [68, 2, 9, 5, 68], ⟨areaIndex (0,6,8), false, (13747/31250)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,6,8), false, (13747/31250)⟩, ⟨areaIndex (0,1,6), false, (273239/1000000)⟩, ⟨areaIndex (6,8,9), true, (250561/1000000)⟩, ⟨areaIndex (1,6,8), true, (179781/1000000)⟩, ⟨areaIndex (6,8,9), false, (223097/500000)⟩, ⟨areaIndex (5,6,8), false, (241763/500000)⟩, ⟨areaIndex (0,1,6), true, (16663/125000)⟩, ⟨areaIndex (1,6,9), true, (97529/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [69, 3, 10, 6, 17, 79, 24], ⟨areaIndex (5,6,9), true, (51297/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,8, false⟩, [70, 4, 11, 7, 70], ⟨areaIndex (1,6,8), false, (79929/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,9, false⟩, [71, 5, 12, 8, 70, 43], ⟨areaIndex (1,6,9), false, (81743/250000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 78, 96, 22, 99, 6], ⟨areaIndex (1,7,8), true, (7389/40000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 8,9, false⟩, [4, 79, 97, 23, 96, 6], ⟨areaIndex (7,8,9), true, (199689/1000000)⟩⟩, ⟨.polynomial 32, [9, 2], ⟨areaIndex (1,8,9), false, (59761/100000)⟩⟩, ⟨.polynomial 0, [106, 16, 21], ⟨areaIndex (0,5,8), true, (45601/62500)⟩⟩, ⟨.polynomial 25, [76, 100, 3], ⟨areaIndex (0,1,7), false, (7426/15625)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,1,7), false, (7426/15625)⟩, ⟨areaIndex (0,5,8), true, (45601/62500)⟩, ⟨areaIndex (1,8,9), false, (59761/100000)⟩, ⟨areaIndex (7,8,9), true, (199689/1000000)⟩, ⟨areaIndex (1,7,8), true, (7389/40000)⟩, ⟨areaIndex (1,6,9), false, (81743/250000)⟩, ⟨areaIndex (1,6,8), false, (79929/250000)⟩, ⟨areaIndex (5,6,9), true, (51297/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 26, [96, 92, 4], ⟨areaIndex (3,1,8), true, (14829/40000)⟩⟩, ⟨.polynomial 33, [79, 10, 109, 105, 19], ⟨areaIndex (0,5,1), false, (583229/1000000)⟩⟩, ⟨.polynomial 6, [3, 92, 27, 93, 82], ⟨areaIndex (5,8,9), true, (114683/1000000)⟩⟩, ⟨.polynomial 8, [107, 90, 106, 19, 1], ⟨areaIndex (1,8,9), true, (146589/1000000)⟩⟩, ⟨.polynomial 27, [18, 8, 108, 89, 4], ⟨areaIndex (1,6,8), true, (93807/500000)⟩⟩, ⟨.polynomial 28, [102, 1, 4, 20, 11], ⟨areaIndex (3,1,9), true, (155729/1000000)⟩⟩, ⟨.polynomial 29, [114, 99, 24, 30, 19], ⟨areaIndex (0,3,6), true, (224511/1000000)⟩⟩, ⟨.polynomial 34, [16, 20, 115, 2, 25], ⟨areaIndex (5,1,6), false, (191137/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (5,1,6), false, (191137/500000)⟩, ⟨areaIndex (0,3,6), true, (224511/1000000)⟩, ⟨areaIndex (3,1,9), true, (155729/1000000)⟩, ⟨areaIndex (1,6,8), true, (93807/500000)⟩, ⟨areaIndex (1,8,9), true, (146589/1000000)⟩, ⟨areaIndex (5,8,9), true, (114683/1000000)⟩, ⟨areaIndex (0,5,1), false, (583229/1000000)⟩, ⟨areaIndex (3,1,8), true, (14829/40000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 30, [22, 91, 26, 93, 14], ⟨areaIndex (0,6,7), true, (126031/1000000)⟩⟩, ⟨.polynomial 10, [113, 92, 110, 4, 17], ⟨areaIndex (1,7,8), true, (186381/1000000)⟩⟩, ⟨.polynomial 13, [113, 7, 110, 97, 12], ⟨areaIndex (0,5,9), true, (125847/1000000)⟩⟩, ⟨.polynomial 14, [109, 29, 33, 28, 108, 12, 88], ⟨areaIndex (3,5,6), true, (285671/1000000)⟩⟩, ⟨.polynomial 15, [120, 11, 30, 110, 13, 109, 93], ⟨areaIndex (5,6,8), true, (6959/20000)⟩⟩, ⟨.polynomial 17, [117, 20, 9, 121, 116, 0, 88], ⟨areaIndex (5,1,6), true, (26741/200000)⟩⟩, ⟨.polynomial 31, [101, 32, 117, 1, 3, 9, 26], ⟨areaIndex (0,5,1), true, (187961/1000000)⟩⟩, ⟨.polynomial 35, [123, 24, 7], ⟨areaIndex (0,5,1), false, (562513/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,5,1), false, (562513/1000000)⟩, ⟨areaIndex (0,5,1), true, (187961/1000000)⟩, ⟨areaIndex (5,1,6), true, (26741/200000)⟩, ⟨areaIndex (5,6,8), true, (6959/20000)⟩, ⟨areaIndex (3,5,6), true, (285671/1000000)⟩, ⟨areaIndex (0,5,9), true, (125847/1000000)⟩, ⟨areaIndex (1,7,8), true, (186381/1000000)⟩, ⟨areaIndex (0,6,7), true, (126031/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 36, [30, 7, 101], ⟨areaIndex (0,1,7), true, (70467/200000)⟩⟩, ⟨.polynomial 19, [31, 94, 12], ⟨areaIndex (0,6,8), false, (432071/1000000)⟩⟩, ⟨.polynomial 20, [95, 119, 8], ⟨areaIndex (0,1,7), false, (59201/125000)⟩⟩, ⟨.polynomial 22, [10, 120, 102], ⟨areaIndex (0,6,8), true, (312031/1000000)⟩⟩, ⟨.polynomial 37, [12, 33, 15], ⟨areaIndex (5,1,8), false, (339093/500000)⟩⟩, ⟨.polynomial 23, [114, 3], ⟨areaIndex (0,3,8), true, (80581/500000)⟩⟩, ⟨.polynomial 24, [9, 28], ⟨areaIndex (5,1,8), true, (47841/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [105, 11, 131, 16, 126, 17, 110], ⟨areaIndex (1,6,9), true, (19931/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,6,9), true, (19931/200000)⟩, ⟨areaIndex (5,1,8), true, (47841/200000)⟩, ⟨areaIndex (0,3,8), true, (80581/500000)⟩, ⟨areaIndex (5,1,8), false, (339093/500000)⟩, ⟨areaIndex (0,6,8), true, (312031/1000000)⟩, ⟨areaIndex (0,1,7), false, (59201/125000)⟩, ⟨areaIndex (0,6,8), false, (432071/1000000)⟩, ⟨areaIndex (0,1,7), true, (70467/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [102, 11, 4, 132, 9, 128], ⟨areaIndex (0,1,6), true, (2811/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [103, 12, 5, 133, 14, 125], ⟨areaIndex (0,6,9), true, (118437/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,8, false⟩, [104, 13, 6, 134, 104], ⟨areaIndex (5,6,8), false, (58933/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [105, 14, 7, 135, 102, 24], ⟨areaIndex (6,8,9), false, (107659/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [9, 113, 19, 3, 132, 18], ⟨areaIndex (1,6,8), true, (47897/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [10, 114, 20, 4, 129, 25, 32], ⟨areaIndex (6,8,9), true, (269839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,1, false⟩, [107, 1, 10, 5, 107], ⟨areaIndex (0,1,6), false, (24937/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [108, 2, 11, 6, 108], ⟨areaIndex (0,6,8), false, (420851/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,6,8), false, (420851/1000000)⟩, ⟨areaIndex (0,1,6), false, (24937/100000)⟩, ⟨areaIndex (6,8,9), true, (269839/1000000)⟩, ⟨areaIndex (1,6,8), true, (47897/250000)⟩, ⟨areaIndex (6,8,9), false, (107659/250000)⟩, ⟨areaIndex (5,6,8), false, (58933/125000)⟩, ⟨areaIndex (0,6,9), true, (118437/1000000)⟩, ⟨areaIndex (0,1,6), true, (2811/20000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [109, 3, 12, 7, 16, 11], ⟨areaIndex (5,1,6), false, (367721/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [110, 4, 13, 8, 22, 120, 30], ⟨areaIndex (5,6,9), true, (26351/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,8, false⟩, [111, 5, 14, 9, 111], ⟨areaIndex (1,6,8), false, (37551/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 0,5, false⟩, [112, 25, 136, 18, 20, 113], ⟨areaIndex (0,5,7), false, (264037/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 3,8, false⟩, [4, 119, 137, 27, 14, 129], ⟨areaIndex (3,7,8), true, (97267/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [5, 120, 138, 28, 141, 8], ⟨areaIndex (1,7,8), true, (195697/1000000)⟩⟩, ⟨.polynomial 38, [11, 5], ⟨areaIndex (5,1,8), false, (32967/50000)⟩⟩, ⟨.polynomial 0, [147, 19, 26], ⟨areaIndex (0,5,8), true, (752981/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,5,8), true, (752981/1000000)⟩, ⟨areaIndex (5,1,8), false, (32967/50000)⟩, ⟨areaIndex (1,7,8), true, (195697/1000000)⟩, ⟨areaIndex (3,7,8), true, (97267/1000000)⟩, ⟨areaIndex (0,5,7), false, (264037/500000)⟩, ⟨areaIndex (1,6,8), false, (37551/125000)⟩, ⟨areaIndex (5,6,9), true, (26351/250000)⟩, ⟨areaIndex (5,1,6), false, (367721/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [117, 141, 2], ⟨areaIndex (0,1,7), false, (116073/250000)⟩⟩, ⟨.polynomial 39, [21, 15, 11], ⟨areaIndex (0,8,9), true, (700307/1000000)⟩⟩, ⟨.polynomial 26, [138, 5, 4], ⟨areaIndex (3,1,8), true, (96491/250000)⟩⟩, ⟨.polynomial 40, [137, 6, 126], ⟨areaIndex (3,6,8), true, (283267/1000000)⟩⟩, ⟨.polynomial 33, [122, 13, 152, 148, 24], ⟨areaIndex (0,5,1), false, (98727/200000)⟩⟩, ⟨.polynomial 6, [5, 135, 34, 136, 125], ⟨areaIndex (5,8,9), true, (2369/20000)⟩⟩, ⟨.polynomial 41, [31, 0, 6, 133, 7], ⟨areaIndex (0,5,9), true, (5599/40000)⟩⟩, ⟨.polynomial 8, [151, 134, 150, 24, 2], ⟨areaIndex (1,8,9), true, (87907/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,8,9), true, (87907/500000)⟩, ⟨areaIndex (0,5,9), true, (5599/40000)⟩, ⟨areaIndex (5,8,9), true, (2369/20000)⟩, ⟨areaIndex (0,5,1), false, (98727/200000)⟩, ⟨areaIndex (3,6,8), true, (283267/1000000)⟩, ⟨areaIndex (3,1,8), true, (96491/250000)⟩, ⟨areaIndex (0,8,9), true, (700307/1000000)⟩, ⟨areaIndex (0,1,7), false, (116073/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 27, [23, 10, 152, 133, 7], ⟨areaIndex (1,6,8), true, (49563/250000)⟩⟩, ⟨.polynomial 28, [146, 1, 6, 25, 14], ⟨areaIndex (3,1,9), true, (2851/15625)⟩⟩, ⟨.polynomial 42, [135, 2, 26, 12, 15], ⟨areaIndex (1,7,9), true, (119347/1000000)⟩⟩, ⟨.polynomial 29, [159, 7, 31, 39, 24], ⟨areaIndex (0,3,6), true, (244943/1000000)⟩⟩, ⟨.polynomial 43, [160, 22, 32, 18, 25], ⟨areaIndex (0,6,9), true, (122987/1000000)⟩⟩, ⟨.polynomial 30, [28, 136, 33, 138, 18], ⟨areaIndex (0,6,7), true, (140109/1000000)⟩⟩, ⟨.polynomial 44, [32, 137, 155, 10, 22], ⟨areaIndex (3,7,8), true, (9821/100000)⟩⟩, ⟨.polynomial 10, [159, 138, 156, 6, 23], ⟨areaIndex (1,7,8), true, (19717/100000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,7,8), true, (19717/100000)⟩, ⟨areaIndex (3,7,8), true, (9821/100000)⟩, ⟨areaIndex (0,6,7), true, (140109/1000000)⟩, ⟨areaIndex (0,6,9), true, (122987/1000000)⟩, ⟨areaIndex (0,3,6), true, (244943/1000000)⟩, ⟨areaIndex (1,7,9), true, (119347/1000000)⟩, ⟨areaIndex (3,1,9), true, (2851/15625)⟩, ⟨areaIndex (1,6,8), true, (49563/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 12, [157, 26, 14, 139, 24], ⟨areaIndex (7,8,9), true, (214383/1000000)⟩⟩, ⟨.polynomial 45, [142, 17, 140, 42, 1, 165, 21], ⟨areaIndex (1,6,8), true, (100217/500000)⟩⟩, ⟨.polynomial 14, [156, 38, 44, 36, 155, 18, 135], ⟨areaIndex (3,5,6), true, (29749/100000)⟩⟩, ⟨.polynomial 15, [167, 16, 39, 157, 19, 156, 140], ⟨areaIndex (5,6,8), true, (361147/1000000)⟩⟩, ⟨.polynomial 46, [40, 9, 18, 145, 7, 4, 19], ⟨areaIndex (6,8,9), true, (272711/1000000)⟩⟩, ⟨.polynomial 31, [148, 41, 164, 1, 14, 3, 33], ⟨areaIndex (0,5,1), true, (6579/31250)⟩⟩, ⟨.polynomial 19, [37, 139, 4], ⟨areaIndex (0,6,8), false, (82401/200000)⟩⟩, ⟨.polynomial 20, [140, 164, 7], ⟨areaIndex (0,1,7), false, (462819/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,1,7), false, (462819/1000000)⟩, ⟨areaIndex (0,6,8), false, (82401/200000)⟩, ⟨areaIndex (0,5,1), true, (6579/31250)⟩, ⟨areaIndex (6,8,9), true, (272711/1000000)⟩, ⟨areaIndex (5,6,8), true, (361147/1000000)⟩, ⟨areaIndex (3,5,6), true, (29749/100000)⟩, ⟨areaIndex (1,6,8), true, (100217/500000)⟩, ⟨areaIndex (7,8,9), true, (214383/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [10, 165, 147], ⟨areaIndex (0,6,8), true, (326109/1000000)⟩⟩, ⟨.polynomial 47, [0, 12, 4], ⟨areaIndex (0,8,9), true, (721807/1000000)⟩⟩, ⟨.polynomial 48, [160, 11, 149], ⟨areaIndex (3,6,8), true, (28421/100000)⟩⟩, ⟨.polynomial 23, [0, 4], ⟨areaIndex (0,3,8), true, (84873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [150, 9, 176, 16, 171, 18, 155], ⟨areaIndex (1,6,9), true, (25623/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [147, 9, 4, 177, 7, 173], ⟨areaIndex (0,1,6), true, (30393/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [148, 10, 5, 178, 23, 4], ⟨areaIndex (0,6,9), true, (64333/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,8, false⟩, [149, 11, 6, 179, 149], ⟨areaIndex (5,6,8), false, (228693/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,6,8), false, (228693/500000)⟩, ⟨areaIndex (0,6,9), true, (64333/500000)⟩, ⟨areaIndex (0,1,6), true, (30393/200000)⟩, ⟨areaIndex (1,6,9), true, (25623/250000)⟩, ⟨areaIndex (0,3,8), true, (84873/500000)⟩, ⟨areaIndex (3,6,8), true, (28421/100000)⟩, ⟨areaIndex (0,8,9), true, (721807/1000000)⟩, ⟨areaIndex (0,6,8), true, (326109/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [150, 12, 7, 180, 147, 26], ⟨areaIndex (6,8,9), false, (82663/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [9, 158, 19, 3, 177, 17], ⟨areaIndex (1,6,8), true, (102097/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [10, 159, 20, 4, 8, 26, 17], ⟨areaIndex (6,8,9), true, (298191/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,5, false⟩, [152, 1, 10, 5, 13, 153], ⟨areaIndex (0,5,6), false, (84017/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,1, false⟩, [153, 2, 11, 6, 153], ⟨areaIndex (0,1,6), false, (111343/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [154, 3, 12, 7, 154], ⟨areaIndex (0,6,8), false, (39683/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [155, 4, 13, 8, 181, 153], ⟨areaIndex (0,6,9), false, (109467/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [156, 5, 14, 9, 32, 166, 33], ⟨areaIndex (5,6,9), true, (55437/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (5,6,9), true, (55437/500000)⟩, ⟨areaIndex (0,6,9), false, (109467/500000)⟩, ⟨areaIndex (0,6,8), false, (39683/100000)⟩, ⟨areaIndex (0,1,6), false, (111343/500000)⟩, ⟨areaIndex (0,5,6), false, (84017/500000)⟩, ⟨areaIndex (6,8,9), true, (298191/1000000)⟩, ⟨areaIndex (1,6,8), true, (102097/500000)⟩, ⟨areaIndex (6,8,9), false, (82663/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 1,8, false⟩, [157, 6, 15, 10, 157], ⟨areaIndex (1,6,8), false, (54983/200000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,5, false⟩, [3, 164, 182, 27, 5, 159], ⟨areaIndex (0,5,7), false, (505049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,1, false⟩, [4, 165, 183, 28, 5, 159], ⟨areaIndex (0,1,7), false, (5653/12500)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 3,8, false⟩, [5, 166, 184, 29, 15, 16], ⟨areaIndex (3,7,8), true, (106387/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [6, 167, 185, 30, 188, 10], ⟨areaIndex (1,7,8), true, (105249/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 6,9, false⟩, [7, 168, 186, 31, 14, 12], ⟨areaIndex (6,7,9), false, (37887/200000)⟩⟩, ⟨.polynomial 0, [194, 21, 26], ⟨areaIndex (0,5,8), true, (24383/31250)⟩⟩, ⟨.polynomial 49, [17, 33, 172], ⟨areaIndex (0,1,7), true, (192537/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,1,7), true, (192537/500000)⟩, ⟨areaIndex (0,5,8), true, (24383/31250)⟩, ⟨areaIndex (6,7,9), false, (37887/200000)⟩, ⟨areaIndex (1,7,8), true, (105249/500000)⟩, ⟨areaIndex (3,7,8), true, (106387/1000000)⟩, ⟨areaIndex (0,1,7), false, (5653/12500)⟩, ⟨areaIndex (0,5,7), false, (505049/1000000)⟩, ⟨areaIndex (1,6,8), false, (54983/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [5, 34, 173], ⟨areaIndex (0,1,6), false, (219131/1000000)⟩⟩, ⟨.polynomial 49, [6, 19, 174], ⟨areaIndex (0,6,7), false, (8291/40000)⟩⟩, ⟨.polynomial 25, [167, 191, 5], ⟨areaIndex (0,1,7), false, (449491/1000000)⟩⟩, ⟨.polynomial 39, [26, 20, 16], ⟨areaIndex (0,8,9), true, (376483/500000)⟩⟩, ⟨.polynomial 26, [188, 8, 7], ⟨areaIndex (3,1,8), true, (81977/200000)⟩⟩, ⟨.polynomial 33, [171, 4, 201, 197, 28], ⟨areaIndex (0,5,1), false, (391051/1000000)⟩⟩, ⟨.polynomial 4, [172, 15, 202, 2, 29], ⟨areaIndex (0,5,9), false, (74741/200000)⟩⟩, ⟨.polynomial 6, [8, 185, 48, 186, 175], ⟨areaIndex (5,8,9), true, (124031/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (5,8,9), true, (124031/1000000)⟩, ⟨areaIndex (0,5,9), false, (74741/200000)⟩, ⟨areaIndex (0,5,1), false, (391051/1000000)⟩, ⟨areaIndex (3,1,8), true, (81977/200000)⟩, ⟨areaIndex (0,8,9), true, (376483/500000)⟩, ⟨areaIndex (0,1,7), false, (449491/1000000)⟩, ⟨areaIndex (0,6,7), false, (8291/40000)⟩, ⟨areaIndex (0,1,6), false, (219131/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 41, [34, 0, 9, 183, 1], ⟨areaIndex (5,1,8), true, (264047/1000000)⟩⟩, ⟨.polynomial 8, [201, 184, 200, 0, 3], ⟨areaIndex (1,8,9), true, (227843/1000000)⟩⟩, ⟨.polynomial 27, [28, 13, 202, 183, 7], ⟨areaIndex (1,6,8), true, (107377/500000)⟩⟩, ⟨.polynomial 43, [207, 24, 34, 19, 27], ⟨areaIndex (0,6,9), true, (69841/500000)⟩⟩, ⟨.polynomial 30, [30, 183, 35, 185, 19], ⟨areaIndex (0,6,7), true, (6469/40000)⟩⟩, ⟨.polynomial 50, [0, 32, 1, 186, 15], ⟨areaIndex (0,1,6), true, (78037/500000)⟩⟩, ⟨.polynomial 51, [14, 185, 203, 187, 12], ⟨areaIndex (1,7,8), true, (214501/1000000)⟩⟩, ⟨.polynomial 11, [180, 30, 11, 4, 38], ⟨areaIndex (1,8,9), false, (229247/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (1,8,9), false, (229247/500000)⟩, ⟨areaIndex (1,7,8), true, (214501/1000000)⟩, ⟨areaIndex (0,1,6), true, (78037/500000)⟩, ⟨areaIndex (0,6,7), true, (6469/40000)⟩, ⟨areaIndex (0,6,9), true, (69841/500000)⟩, ⟨areaIndex (1,6,8), true, (107377/500000)⟩, ⟨areaIndex (1,8,9), true, (227843/1000000)⟩, ⟨areaIndex (5,1,8), true, (264047/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 13, [207, 8, 12, 191, 0], ⟨areaIndex (0,5,9), true, (5559/31250)⟩⟩, ⟨.polynomial 45, [190, 18, 188, 43, 2, 213, 23], ⟨areaIndex (1,6,8), true, (221941/1000000)⟩⟩, ⟨.polynomial 52, [8, 214, 10, 4, 193, 41, 27], ⟨areaIndex (5,1,8), true, (32373/100000)⟩⟩, ⟨.polynomial 15, [215, 14, 42, 205, 20, 204, 188], ⟨areaIndex (5,6,8), true, (188707/500000)⟩⟩, ⟨.polynomial 53, [46, 191, 1, 7, 21, 193, 185], ⟨areaIndex (5,6,7), true, (191899/1000000)⟩⟩, ⟨.polynomial 54, [196, 8, 212, 0, 4, 194, 23], ⟨areaIndex (0,5,1), true, (260937/1000000)⟩⟩, ⟨.polynomial 36, [8, 9, 195], ⟨areaIndex (0,1,7), true, (410799/1000000)⟩⟩, ⟨.polynomial 19, [9, 188, 5], ⟨areaIndex (0,6,8), false, (187487/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,6,8), false, (187487/500000)⟩, ⟨areaIndex (0,1,7), true, (410799/1000000)⟩, ⟨areaIndex (0,5,1), true, (260937/1000000)⟩, ⟨areaIndex (5,6,7), true, (191899/1000000)⟩, ⟨areaIndex (5,6,8), true, (188707/500000)⟩, ⟨areaIndex (5,1,8), true, (32373/100000)⟩, ⟨areaIndex (1,6,8), true, (221941/1000000)⟩, ⟨areaIndex (0,5,9), true, (5559/31250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [189, 213, 9], ⟨areaIndex (0,1,7), false, (27843/62500)⟩⟩, ⟨.polynomial 20, [2, 214, 10], ⟨areaIndex (0,1,8), true, (7183/10000)⟩⟩, ⟨.polynomial 22, [13, 2, 197], ⟨areaIndex (0,7,8), false, (120249/1000000)⟩⟩, ⟨.polynomial 22, [14, 216, 198], ⟨areaIndex (0,6,8), true, (13909/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [194, 8, 0, 224, 6, 2], ⟨areaIndex (0,1,6), true, (89867/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, true⟩, [4, 202, 16, 0, 194, 2], ⟨areaIndex (0,6,8), false, (170257/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,6,8), false, (170257/500000)⟩, ⟨areaIndex (0,1,6), true, (89867/500000)⟩, ⟨areaIndex (0,6,8), true, (13909/40000)⟩, ⟨areaIndex (0,7,8), false, (120249/1000000)⟩, ⟨areaIndex (0,1,8), true, (7183/10000)⟩, ⟨areaIndex (0,1,7), false, (27843/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8))) : False := by
  have hs := signs_hold p hc hAFP hAEP hAQR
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
  exact false_of_endpoints (index := areaIndex (0,6,8))
    (l := 2) (u := 0) (low := (13909/40000)) (high := (170257/500000))
    hstate23 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmpm
