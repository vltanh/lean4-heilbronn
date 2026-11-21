module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EFHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the EF/HA route BoundsR. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.BoundsR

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

open UpperSigns.EF_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (0,6,9) true, Bracket.fact (5,2,7) false, Bracket.fact (9,2,6) true, Bracket.fact (8,9,7) true, Bracket.fact (3,5,7) true, Bracket.fact (5,0,6) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (2,6,4) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact base_holds p hc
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
  have hf1 : SFact.Holds W (Bracket.fact (2,7,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,4)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (2,7,4) false
    exact h
  let tb2 := (Bracket.fact (2,7,4) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (6,0,3) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (7,0,3) true) :: tb3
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
  have hf6 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb7 := (Bracket.fact (6,8,0) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb8 := (Bracket.fact (6,8,2) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb9 := (Bracket.fact (7,8,0) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb10 := (Bracket.fact (7,8,2) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 7) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,1,7)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (4,1,7) true
    change 0 < sarea (W 4) (W 1) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (4,1,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,7)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb12 := (Bracket.fact (5,0,7) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,0,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,6)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,0,6)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (5,0,6) true
    change 0 < sarea (W 5) (W 0) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (5,0,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    exact p.entry_cap_outside (k := 2) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb14 := (Bracket.fact (3,5,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (8,9,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    exact p.exit_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (9,2,6) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,6,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,5,6,9⟩) ht17
      (by decide : Plucker.infer ⟨0,2,5,6,9⟩ tb17 = some (Bracket.fact (0,6,9) true))
  let tb18 := (Bracket.fact (0,6,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (4,7,9) false) :=
    Plucker.infer_sound (p := ⟨4,0,1,7,9⟩) ht18
      (by decide : Plucker.infer ⟨4,0,1,7,9⟩ tb18 = some (Bracket.fact (4,7,9) false))
  let tb19 := (Bracket.fact (4,7,9) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,7,8) true) :=
    Plucker.infer_sound (p := ⟨5,0,4,7,8⟩) ht19
      (by decide : Plucker.infer ⟨5,0,4,7,8⟩ tb19 = some (Bracket.fact (5,7,8) true))
  let tb20 := (Bracket.fact (5,7,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (279/1000)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C2

def clauses : List Clause := [C0.clause, C1.clause, C2.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by simpa [C0.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12], ⟨areaIndex (0,3,1), true, (279/1000)⟩⟩, ⟨.polynomial 1, [15, 7, 6, 0, 12, 9, 1], ⟨areaIndex (0,4,7), true, (32689/200000)⟩⟩, ⟨.polynomial 2, [0, 11, 6], ⟨areaIndex (0,4,1), true, (69889/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,1), true, (69889/200000)⟩, ⟨areaIndex (0,4,7), true, (32689/200000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-69889/200000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-279/1000),[])]
def factor6 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-32689/200000),[])]
def factor8 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
namespace CoordinateRelation10
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation10
def factor10 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation11
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation11
def factor11 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state0, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (69889/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((69889/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (32689/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((32689/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation10.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation10.rel.index facts true).getD [] = (CoordinateRelation10.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation10.rel.terms) hs (by decide +kernel) hr
    unfold factor10
    norm_num [CoordinateRelation10.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation11.terms (by simpa [CoordinateRelation11.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (4,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((9459/20000),(220/251)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((16333/25000),1)]

def box0 : Box := [((31/251),(10541/20000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((9459/20000),(220/251)), ((370523/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((16333/25000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(558181/1000000)⟩, ⟨0,5,true,(441819/1000000)⟩, ⟨1,0,false,(10541/20000)⟩, ⟨1,5,true,(9459/20000)⟩, ⟨2,10,true,(611627/1000000)⟩, ⟨3,13,true,(107603/200000)⟩, ⟨4,13,true,(16333/25000)⟩, ⟨5,6,true,(370523/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((9459/20000),(220/251)), ((370523/1000000),(220/251)), ((41/125),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((16333/25000),1)]
def cutGroup1 : List Cut := [⟨6,7,true,(41/125)⟩, ⟨7,9,true,(64823/200000)⟩, ⟨8,9,false,(156699/200000)⟩, ⟨9,8,false,(110777/200000)⟩, ⟨9,9,true,(88279/250000)⟩, ⟨10,0,false,(470329/1000000)⟩, ⟨10,4,true,(529671/1000000)⟩, ⟨11,2,true,(529671/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨2,10,true,(702049/1000000)⟩, ⟨12,7,true,(346463/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state0, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  exact coordinate_bounds p hs hstate0


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (4,7,9) false, Bracket.fact (0,6,9) true, Bracket.fact (5,2,7) false, Bracket.fact (9,2,6) true, Bracket.fact (8,9,7) true, Bracket.fact (5,0,6) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,0) false, Bracket.fact (2,6,8) false, Bracket.fact (7,2,1) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact base_holds p hc
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-16490675728817/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((11206661/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((213323209/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-271751076941/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((29974480819119/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((12107/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-404041542139/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hP 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,4)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (2,6,4) false
    exact h
  let tb8 := (Bracket.fact (2,6,4) false) :: tb7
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
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 7) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) ((hQ 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,7,8)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (7,2,8)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb11 := (Bracket.fact (6,8,0) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb12 := (Bracket.fact (7,8,0) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 7) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,1,7)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (4,1,7) true
    change 0 < sarea (W 4) (W 1) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (4,1,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,7)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb14 := (Bracket.fact (5,0,7) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,0,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 0 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,6)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,0,6)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (5,0,6) true
    change 0 < sarea (W 5) (W 0) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (5,0,6) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (8,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    exact p.exit_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (9,2,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,6,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,5,6,9⟩) ht18
      (by decide : Plucker.infer ⟨0,2,5,6,9⟩ tb18 = some (Bracket.fact (0,6,9) true))
  let tb19 := (Bracket.fact (0,6,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (4,7,9) false) :=
    Plucker.infer_sound (p := ⟨4,0,1,7,9⟩) ht19
      (by decide : Plucker.infer ⟨4,0,1,7,9⟩ tb19 = some (Bracket.fact (4,7,9) false))
  let tb20 := (Bracket.fact (4,7,9) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,1,7), false, (32841971/62750000)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (279/1000)⟩, ⟨areaIndex (4,5,6), true, (93/1000)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (2160669/5020000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (529671/1000000)⟩, ⟨areaIndex (0,3,4), true, (3905302593403/13805000000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,7) true (32841971/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((32841971/62750000))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (2160669/5020000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-2160669/5020000))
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
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.supportPent (4,5,9,1,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C2

namespace C3
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C3

namespace C4
def rel : Relation := Relation.six 4 6 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C7

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C2.terms (by simpa [C2.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C3.terms (by
      have h := p.upper_area.1
      norm_num [C3.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 9, 16, 14, 4], ⟨areaIndex (3,5,7), true, (230817/1000000)⟩⟩, ⟨.polynomial 1, [10, 1], ⟨areaIndex (4,5,1), true, (6813/50000)⟩⟩, ⟨.polynomial 2, [20], ⟨areaIndex (0,3,1), true, (279/1000)⟩⟩, ⟨.polynomial 3, [1], ⟨areaIndex (3,4,1), false, (43187/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [6, 10, 19, 20, 24, 18, 17], ⟨areaIndex (3,4,7), true, (189211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [1, 13, 16, 0, 19, 6], ⟨areaIndex (3,5,7), false, (13489/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [7, 12, 17, 5, 25, 3], ⟨areaIndex (0,3,7), true, (16209/125000)⟩⟩, ⟨.polynomial 4, [26, 14, 23, 19, 0, 17, 1], ⟨areaIndex (0,4,6), true, (5187/50000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,6), true, (5187/50000)⟩, ⟨areaIndex (0,3,7), true, (16209/125000)⟩, ⟨areaIndex (3,5,7), false, (13489/20000)⟩, ⟨areaIndex (3,4,7), true, (189211/1000000)⟩, ⟨areaIndex (3,4,1), false, (43187/50000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (6813/50000)⟩, ⟨areaIndex (3,5,7), true, (230817/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 5, [0, 25, 18], ⟨areaIndex (0,4,5), true, (14487/50000)⟩⟩, ⟨.polynomial 6, [0, 20, 18, 6, 25, 22, 10], ⟨areaIndex (0,4,7), true, (8261/50000)⟩⟩, ⟨.polynomial 7, [13, 0, 25], ⟨areaIndex (4,1,7), false, (494769/1000000)⟩⟩, ⟨.polynomial 1, [20, 0], ⟨areaIndex (4,5,1), true, (144063/1000000)⟩⟩, ⟨.polynomial 3, [0], ⟨areaIndex (3,4,1), false, (855937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [0, 21, 24, 8, 27, 14], ⟨areaIndex (3,5,7), false, (21019/31250)⟩⟩, ⟨.polynomial 4, [33, 21, 30, 26, 7, 24, 0], ⟨areaIndex (0,4,6), true, (13003/125000)⟩⟩, ⟨.polynomial 5, [0, 32, 25], ⟨areaIndex (0,4,5), true, (36253/125000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,5), true, (36253/125000)⟩, ⟨areaIndex (0,4,6), true, (13003/125000)⟩, ⟨areaIndex (3,5,7), false, (21019/31250)⟩, ⟨areaIndex (3,4,1), false, (855937/1000000)⟩, ⟨areaIndex (4,5,1), true, (144063/1000000)⟩, ⟨areaIndex (4,1,7), false, (494769/1000000)⟩, ⟨areaIndex (0,4,7), true, (8261/50000)⟩, ⟨areaIndex (0,4,5), true, (14487/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 6, [0, 27, 25, 13, 32, 29, 17], ⟨areaIndex (0,4,7), true, (165251/1000000)⟩⟩, ⟨.polynomial 7, [0, 32, 25], ⟨areaIndex (0,4,1), true, (351251/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,1), true, (351251/1000000)⟩, ⟨areaIndex (0,4,7), true, (165251/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-351251/1000000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state2, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,1), true, (351251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((351251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((118689/250000),(220/251)), ((370523/1000000),(220/251)), ((346463/1000000),(220/251)), ((31/251),(110777/200000)), ((88279/250000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((81859/125000),1)]

def cutGroup0 : List Cut := [⟨0,5,true,(118689/250000)⟩, ⟨1,13,true,(81859/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state2, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  exact coordinate_bounds p hbox hs hstate2


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc
  exact Stage1.phaseOne_box p hc hbox

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.BoundsR
