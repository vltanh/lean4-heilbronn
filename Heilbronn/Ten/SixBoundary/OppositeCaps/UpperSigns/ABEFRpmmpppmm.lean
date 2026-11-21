module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmpp

/-! The scalar contradiction of the AB/EF route Rpmmpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpppmm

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

open UpperSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (9,3,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (4,6,9) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2346595875951/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-81450936733/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb3 := (Bracket.fact (2,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb4 := (Bracket.fact (6,0,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (6,0,3) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (7,0,4) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) ((hP 6).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,9)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (6,7,9)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb7 := (Bracket.fact (7,0,9) false) :: tb6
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
  have hf8 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb9 := (Bracket.fact (6,2,1) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,2,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,5) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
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
  have hf13 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,8,5) true) :: tb13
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
  have hf16 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb17 := (Bracket.fact (0,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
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
  have hf18 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht19
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb19 = some (Bracket.fact (2,7,9) true))
  let tb20 := (Bracket.fact (2,7,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,8,9), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (171962279149/302500000000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (279/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (171962279149/302500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((171962279149/302500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 4 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 8 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 5 7 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 6 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 2 5 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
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
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.2
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 36, 34], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [85, 72, 82, 79, 21], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [86, 72, 84, 79, 20], ⟨areaIndex (0,2,8), true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [84, 73, 0, 74, 23], ⟨areaIndex (0,1,8), true, (107453/1000000)⟩⟩, ⟨.polynomial 4, [87, 58, 85, 64, 15], ⟨areaIndex (0,2,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [67, 57, 65, 63, 13], ⟨areaIndex (2,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [90, 49, 84, 69, 20], ⟨areaIndex (0,3,8), true, (243/2500)⟩⟩, ⟨.polynomial 7, [85, 48, 5, 52, 11], ⟨areaIndex (0,3,6), true, (107401/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,6), true, (107401/1000000)⟩, ⟨areaIndex (0,3,8), true, (243/2500)⟩, ⟨areaIndex (2,4,6), true, (120173/1000000)⟩, ⟨areaIndex (0,2,9), true, (103239/1000000)⟩, ⟨areaIndex (0,1,8), true, (107453/1000000)⟩, ⟨areaIndex (0,2,8), true, (103239/1000000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 49, 57, 53, 12], ⟨areaIndex (3,4,6), true, (74101/500000)⟩⟩, ⟨.polynomial 9, [70, 38, 69, 43, 10], ⟨areaIndex (2,4,7), true, (180709/1000000)⟩⟩, ⟨.polynomial 10, [59, 39, 57, 44, 11], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 11, [93, 55, 89, 68, 25], ⟨areaIndex (0,5,7), true, (120173/1000000)⟩⟩, ⟨.polynomial 12, [90, 40, 83, 54, 16], ⟨areaIndex (0,5,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [72, 57, 70, 59, 27], ⟨areaIndex (5,1,7), true, (120173/1000000)⟩⟩, ⟨.polynomial 14, [95, 47, 81, 75, 21], ⟨areaIndex (0,4,1), true, (115077/1000000)⟩⟩, ⟨.polynomial 15, [13, 43, 82, 61, 18], ⟨areaIndex (0,5,1), true, (21567/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,1), true, (21567/200000)⟩, ⟨areaIndex (0,4,1), true, (115077/1000000)⟩, ⟨areaIndex (5,1,7), true, (120173/1000000)⟩, ⟨areaIndex (0,5,9), true, (103239/1000000)⟩, ⟨areaIndex (0,5,7), true, (120173/1000000)⟩, ⟨areaIndex (3,4,7), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (180709/1000000)⟩, ⟨areaIndex (3,4,6), true, (74101/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [9, 51, 86, 64, 33], ⟨areaIndex (3,5,8), true, (97719/1000000)⟩⟩, ⟨.polynomial 17, [12, 50, 84, 77, 33], ⟨areaIndex (2,1,9), true, (55607/500000)⟩⟩, ⟨.polynomial 18, [51, 98, 0, 93, 78, 87, 29], ⟨areaIndex (0,6,9), true, (719/6250)⟩⟩, ⟨.polynomial 19, [93, 75, 48, 101, 91, 76, 31], ⟨areaIndex (0,7,9), true, (112813/1000000)⟩⟩, ⟨.polynomial 20, [54, 76, 49, 79, 53, 77, 32], ⟨areaIndex (1,7,9), true, (112813/1000000)⟩⟩, ⟨.polynomial 21, [6, 66, 90, 71, 96, 67, 39], ⟨areaIndex (4,1,6), true, (123371/1000000)⟩⟩, ⟨.polynomial 22, [98, 63, 59, 20, 97, 68, 27], ⟨areaIndex (0,5,6), true, (34251/250000)⟩⟩, ⟨.polynomial 23, [87, 57, 67, 84, 80, 72, 25], ⟨areaIndex (2,3,7), true, (18223/100000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,3,7), true, (18223/100000)⟩, ⟨areaIndex (0,5,6), true, (34251/250000)⟩, ⟨areaIndex (4,1,6), true, (123371/1000000)⟩, ⟨areaIndex (1,7,9), true, (112813/1000000)⟩, ⟨areaIndex (0,7,9), true, (112813/1000000)⟩, ⟨areaIndex (0,6,9), true, (719/6250)⟩, ⟨areaIndex (2,1,9), true, (55607/500000)⟩, ⟨areaIndex (3,5,8), true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [69, 58, 51, 73, 68, 2, 26], ⟨areaIndex (3,6,7), true, (33397/250000)⟩⟩, ⟨.polynomial 25, [71, 100, 9, 16, 23, 62, 43], ⟨areaIndex (4,1,6), true, (62817/500000)⟩⟩, ⟨.polynomial 26, [10, 56, 22, 62, 96, 60, 26], ⟨areaIndex (0,4,7), true, (100751/1000000)⟩⟩, ⟨.polynomial 27, [72, 100, 4, 75, 19, 62, 45], ⟨areaIndex (4,6,8), true, (114741/1000000)⟩⟩, ⟨.polynomial 28, [77, 55, 2, 72, 69, 64, 27], ⟨areaIndex (3,4,6), true, (153507/1000000)⟩⟩, ⟨.polynomial 29, [75, 95, 13, 4, 27, 56, 47], ⟨areaIndex (1,6,7), true, (50663/500000)⟩⟩, ⟨.polynomial 30, [22, 96, 5], ⟨areaIndex (0,3,7), true, (333989/1000000)⟩⟩, ⟨.polynomial 31, [106, 96, 3], ⟨areaIndex (0,4,8), true, (300741/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,8), true, (300741/1000000)⟩, ⟨areaIndex (0,3,7), true, (333989/1000000)⟩, ⟨areaIndex (1,6,7), true, (50663/500000)⟩, ⟨areaIndex (3,4,6), true, (153507/1000000)⟩, ⟨areaIndex (4,6,8), true, (114741/1000000)⟩, ⟨areaIndex (0,4,7), true, (100751/1000000)⟩, ⟨areaIndex (4,1,6), true, (62817/500000)⟩, ⟨areaIndex (3,6,7), true, (33397/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [5, 12, 61], ⟨areaIndex (0,4,9), true, (76641/250000)⟩⟩, ⟨.polynomial 33, [9, 90, 77], ⟨areaIndex (2,3,5), true, (36823/100000)⟩⟩, ⟨.polynomial 34, [24, 91, 70], ⟨areaIndex (2,4,5), true, (366709/1000000)⟩⟩, ⟨.polynomial 35, [25, 45, 64], ⟨areaIndex (2,7,9), false, (301393/500000)⟩⟩, ⟨.polynomial 36, [91, 89, 6], ⟨areaIndex (2,1,7), true, (143663/500000)⟩⟩, ⟨.polynomial 37, [26, 75, 66], ⟨areaIndex (3,4,9), true, (59931/200000)⟩⟩, ⟨.polynomial 38, [82, 13, 65], ⟨areaIndex (3,5,6), true, (79897/250000)⟩⟩, ⟨.polynomial 39, [75, 73, 25], ⟨areaIndex (4,5,1), true, (306173/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,5,1), true, (306173/1000000)⟩, ⟨areaIndex (3,5,6), true, (79897/250000)⟩, ⟨areaIndex (3,4,9), true, (59931/200000)⟩, ⟨areaIndex (2,1,7), true, (143663/500000)⟩, ⟨areaIndex (2,7,9), false, (301393/500000)⟩, ⟨areaIndex (2,4,5), true, (366709/1000000)⟩, ⟨areaIndex (2,3,5), true, (36823/100000)⟩, ⟨areaIndex (0,4,9), true, (76641/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [74, 69, 19], ⟨areaIndex (4,1,9), true, (298813/1000000)⟩⟩, ⟨.polynomial 41, [7, 53], ⟨areaIndex (2,3,4), true, (119863/1000000)⟩⟩, ⟨.polynomial 42, [0], ⟨areaIndex (2,3,1), true, (119863/1000000)⟩⟩, ⟨.polynomial 43, [27], ⟨areaIndex (0,3,1), true, (21567/200000)⟩⟩, ⟨.polynomial 44, [4], ⟨areaIndex (3,4,1), false, (693827/1000000)⟩⟩, ⟨.polynomial 45, [91], ⟨areaIndex (3,4,5), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [67, 40, 121, 126, 114, 9, 80], ⟨areaIndex (1,6,7), true, (119191/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [66, 18, 122, 39, 31, 93, 7], ⟨areaIndex (5,1,6), true, (198163/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,1,6), true, (198163/1000000)⟩, ⟨areaIndex (1,6,7), true, (119191/1000000)⟩, ⟨areaIndex (3,4,5), false, (153/500)⟩, ⟨areaIndex (3,4,1), false, (693827/1000000)⟩, ⟨areaIndex (0,3,1), true, (21567/200000)⟩, ⟨areaIndex (2,3,1), true, (119863/1000000)⟩, ⟨areaIndex (2,3,4), true, (119863/1000000)⟩, ⟨areaIndex (4,1,9), true, (298813/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [67, 19, 123, 40, 115, 88, 7], ⟨areaIndex (1,6,9), true, (27989/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 10, 26, 41, 17, 97, 84], ⟨areaIndex (4,6,8), true, (84373/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [68, 94, 38, 19, 18, 98, 85], ⟨areaIndex (4,7,8), true, (57521/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,1, false⟩, [67, 80, 31, 24, 7, 6, 54], ⟨areaIndex (3,1,7), false, (302271/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [66, 96, 109, 28, 74, 72], ⟨areaIndex (0,2,7), false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [67, 97, 110, 29, 137, 71], ⟨areaIndex (0,3,7), false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [68, 98, 111, 30, 51, 47, 69], ⟨areaIndex (0,7,8), false, (635231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [69, 99, 112, 31, 68, 64], ⟨areaIndex (2,1,7), false, (178379/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,1,7), false, (178379/250000)⟩, ⟨areaIndex (0,7,8), false, (635231/1000000)⟩, ⟨areaIndex (0,3,7), false, (1297/2000)⟩, ⟨areaIndex (0,2,7), false, (573089/1000000)⟩, ⟨areaIndex (3,1,7), false, (302271/500000)⟩, ⟨areaIndex (4,7,8), true, (57521/500000)⟩, ⟨areaIndex (4,6,8), true, (84373/500000)⟩, ⟨areaIndex (1,6,9), true, (27989/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [66, 87, 108, 50, 137, 41, 123], ⟨areaIndex (0,1,6), true, (47671/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [1, 10, 110, 112, 15, 106, 46], ⟨areaIndex (3,4,6), true, (155197/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [22, 81, 110, 111, 48, 118], ⟨areaIndex (2,4,6), true, (134953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [14, 33, 100, 1, 109, 63], ⟨areaIndex (3,5,6), false, (116749/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [15, 34, 101, 2, 14, 62], ⟨areaIndex (4,5,6), false, (224809/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [65, 13, 102, 22, 16, 21], ⟨areaIndex (4,1,6), false, (334739/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 89, 37, 106, 140, 39], ⟨areaIndex (0,5,7), true, (16549/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [3, 90, 38, 107, 109, 15], ⟨areaIndex (5,1,7), true, (28427/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (5,1,7), true, (28427/200000)⟩, ⟨areaIndex (0,5,7), true, (16549/125000)⟩, ⟨areaIndex (4,1,6), false, (334739/1000000)⟩, ⟨areaIndex (4,5,6), false, (224809/500000)⟩, ⟨areaIndex (3,5,6), false, (116749/200000)⟩, ⟨areaIndex (2,4,6), true, (134953/1000000)⟩, ⟨areaIndex (3,4,6), true, (155197/1000000)⟩, ⟨areaIndex (0,1,6), true, (47671/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [12, 17, 39, 105, 148, 145, 143], ⟨areaIndex (0,2,6), true, (121613/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [13, 18, 40, 106, 107, 93, 90], ⟨areaIndex (5,6,9), true, (129671/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [68, 2, 100, 102, 141, 43, 9], ⟨areaIndex (0,6,7), true, (12561/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 94, 99, 103, 52, 51, 10], ⟨areaIndex (0,1,7), true, (12751/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [7, 95, 100, 104, 35, 55, 49], ⟨areaIndex (0,7,9), true, (18467/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [8, 96, 101, 105, 28, 97, 20], ⟨areaIndex (1,7,9), true, (145281/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [71, 0, 99, 104, 80, 52], ⟨areaIndex (2,7,9), false, (115057/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [72, 1, 100, 105, 120, 33], ⟨areaIndex (3,4,7), true, (1828/15625)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,7), true, (1828/15625)⟩, ⟨areaIndex (2,7,9), false, (115057/200000)⟩, ⟨areaIndex (1,7,9), true, (145281/1000000)⟩, ⟨areaIndex (0,7,9), true, (18467/125000)⟩, ⟨areaIndex (0,1,7), true, (12751/125000)⟩, ⟨areaIndex (0,6,7), true, (12561/125000)⟩, ⟨areaIndex (5,6,9), true, (129671/1000000)⟩, ⟨areaIndex (0,2,6), true, (121613/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [7, 147, 13], ⟨areaIndex (0,2,4), true, (174783/500000)⟩⟩, ⟨.polynomial 47, [8, 50, 131], ⟨areaIndex (0,2,5), true, (351617/1000000)⟩⟩, ⟨.polynomial 48, [9, 7, 127], ⟨areaIndex (0,2,7), true, (315101/1000000)⟩⟩, ⟨.polynomial 49, [48, 12, 111], ⟨areaIndex (0,4,5), true, (326143/1000000)⟩⟩, ⟨.polynomial 50, [151, 141, 26], ⟨areaIndex (0,4,8), true, (177373/500000)⟩⟩, ⟨.polynomial 51, [50, 8, 106], ⟨areaIndex (0,4,9), true, (341487/1000000)⟩⟩, ⟨.polynomial 52, [11, 143, 102], ⟨areaIndex (0,7,8), true, (35811/125000)⟩⟩, ⟨.polynomial 53, [137, 134, 31], ⟨areaIndex (2,5,1), true, (384163/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,5,1), true, (384163/1000000)⟩, ⟨areaIndex (0,7,8), true, (35811/125000)⟩, ⟨areaIndex (0,4,9), true, (341487/1000000)⟩, ⟨areaIndex (0,4,8), true, (177373/500000)⟩, ⟨areaIndex (0,4,5), true, (326143/1000000)⟩, ⟨areaIndex (0,2,7), true, (315101/1000000)⟩, ⟨areaIndex (0,2,5), true, (351617/1000000)⟩, ⟨areaIndex (0,2,4), true, (174783/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [138, 132, 14], ⟨areaIndex (2,5,9), true, (315671/1000000)⟩⟩, ⟨.polynomial 55, [9, 119, 110], ⟨areaIndex (3,4,9), true, (18937/62500)⟩⟩, ⟨.polynomial 56, [123, 121, 33], ⟨areaIndex (3,1,9), true, (65189/200000)⟩⟩, ⟨.polynomial 0, [119, 117, 19], ⟨areaIndex (4,5,1), true, (65627/200000)⟩⟩, ⟨.polynomial 57, [118, 113, 14], ⟨areaIndex (4,1,9), true, (331281/1000000)⟩⟩, ⟨.polynomial 1, [169, 69, 166, 163, 105], ⟨areaIndex (0,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [170, 156, 12, 79, 104], ⟨areaIndex (0,2,8), true, (112629/1000000)⟩⟩, ⟨.polynomial 3, [168, 157, 0, 71, 107], ⟨areaIndex (0,1,8), true, (111141/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,1,8), true, (111141/1000000)⟩, ⟨areaIndex (0,2,8), true, (112629/1000000)⟩, ⟨areaIndex (0,3,1), true, (108073/1000000)⟩, ⟨areaIndex (4,1,9), true, (331281/1000000)⟩, ⟨areaIndex (4,5,1), true, (65627/200000)⟩, ⟨areaIndex (3,1,9), true, (65189/200000)⟩, ⟨areaIndex (3,4,9), true, (18937/62500)⟩, ⟨areaIndex (2,5,9), true, (315671/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [15, 70, 169, 148, 99], ⟨areaIndex (0,2,9), true, (117991/1000000)⟩⟩, ⟨.polynomial 58, [79, 141, 149, 142, 18], ⟨areaIndex (2,4,6), true, (35351/250000)⟩⟩, ⟨.polynomial 6, [174, 73, 168, 153, 104], ⟨areaIndex (0,3,8), true, (97783/1000000)⟩⟩, ⟨.polynomial 7, [169, 132, 5, 52, 95], ⟨areaIndex (0,3,6), true, (56521/500000)⟩⟩, ⟨.polynomial 59, [49, 75, 155, 138, 106], ⟨areaIndex (3,1,8), true, (101269/1000000)⟩⟩, ⟨.polynomial 60, [143, 0, 141, 139, 48], ⟨areaIndex (3,5,8), true, (111049/1000000)⟩⟩, ⟨.polynomial 61, [52, 129, 59, 142, 48], ⟨areaIndex (2,4,8), true, (147879/1000000)⟩⟩, ⟨.polynomial 12, [173, 123, 79, 137, 99], ⟨areaIndex (0,5,9), true, (107961/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,9), true, (107961/1000000)⟩, ⟨areaIndex (2,4,8), true, (147879/1000000)⟩, ⟨areaIndex (3,5,8), true, (111049/1000000)⟩, ⟨areaIndex (3,1,8), true, (101269/1000000)⟩, ⟨areaIndex (0,3,6), true, (56521/500000)⟩, ⟨areaIndex (0,3,8), true, (97783/1000000)⟩, ⟨areaIndex (2,4,6), true, (35351/250000)⟩, ⟨areaIndex (0,2,9), true, (117991/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 14, [177, 11, 163, 157, 103], ⟨areaIndex (0,4,1), true, (12363/100000)⟩⟩, ⟨.polynomial 15, [11, 125, 164, 143, 100], ⟨areaIndex (0,5,1), true, (21621/200000)⟩⟩, ⟨.polynomial 17, [9, 13, 165, 158, 114], ⟨areaIndex (2,1,9), true, (123467/1000000)⟩⟩, ⟨.polynomial 62, [157, 21, 151, 23, 18, 174, 120], ⟨areaIndex (5,6,9), true, (132531/1000000)⟩⟩, ⟨.polynomial 63, [153, 22, 151, 175, 152, 73, 121], ⟨areaIndex (6,7,9), true, (9721/100000)⟩⟩, ⟨.polynomial 64, [16, 9, 18, 176, 19, 44, 56], ⟨areaIndex (0,6,9), true, (139299/1000000)⟩⟩, ⟨.polynomial 65, [8, 183, 172, 59, 11, 22, 120], ⟨areaIndex (2,1,8), true, (149547/1000000)⟩⟩, ⟨.polynomial 66, [28, 9, 24, 69, 16, 147, 121], ⟨areaIndex (2,7,8), true, (172231/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,7,8), true, (172231/1000000)⟩, ⟨areaIndex (2,1,8), true, (149547/1000000)⟩, ⟨areaIndex (0,6,9), true, (139299/1000000)⟩, ⟨areaIndex (6,7,9), true, (9721/100000)⟩, ⟨areaIndex (5,6,9), true, (132531/1000000)⟩, ⟨areaIndex (2,1,9), true, (123467/1000000)⟩, ⟨areaIndex (0,5,1), true, (21621/200000)⟩, ⟨areaIndex (0,4,1), true, (12363/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [7, 65, 47, 154, 179, 150, 122], ⟨areaIndex (4,1,6), true, (132149/1000000)⟩⟩, ⟨.polynomial 22, [29, 146, 142, 19, 180, 151, 60], ⟨areaIndex (0,5,6), true, (180197/1000000)⟩⟩, ⟨.polynomial 23, [72, 140, 150, 167, 163, 155, 108], ⟨areaIndex (2,3,7), true, (24581/125000)⟩⟩, ⟨.polynomial 24, [68, 141, 134, 156, 151, 2, 109], ⟨areaIndex (3,6,7), true, (28313/200000)⟩⟩, ⟨.polynomial 67, [189, 139, 9, 183, 175, 18, 46], ⟨areaIndex (0,2,9), true, (75551/500000)⟩⟩, ⟨.polynomial 26, [11, 58, 21, 145, 179, 143, 109], ⟨areaIndex (0,4,7), true, (104029/1000000)⟩⟩, ⟨.polynomial 68, [156, 59, 17, 146, 16, 144, 110], ⟨areaIndex (3,4,7), true, (118647/1000000)⟩⟩, ⟨.polynomial 69, [195, 63, 77, 54, 37, 152, 129], ⟨areaIndex (2,1,6), true, (24597/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,1,6), true, (24597/250000)⟩, ⟨areaIndex (3,4,7), true, (118647/1000000)⟩, ⟨areaIndex (0,4,7), true, (104029/1000000)⟩, ⟨areaIndex (0,2,9), true, (75551/500000)⟩, ⟨areaIndex (3,6,7), true, (28313/200000)⟩, ⟨areaIndex (2,3,7), true, (24581/125000)⟩, ⟨areaIndex (0,5,6), true, (180197/1000000)⟩, ⟨areaIndex (4,1,6), true, (132149/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [147, 4, 18, 144, 160, 139, 66], ⟨areaIndex (6,7,8), true, (105039/1000000)⟩⟩, ⟨.polynomial 71, [48, 188, 23], ⟨areaIndex (0,2,4), true, (356017/1000000)⟩⟩, ⟨.polynomial 30, [22, 47, 6], ⟨areaIndex (0,3,7), true, (71019/200000)⟩⟩, ⟨.polynomial 32, [5, 46, 144], ⟨areaIndex (0,4,9), true, (68953/200000)⟩⟩, ⟨.polynomial 33, [9, 173, 160], ⟨areaIndex (2,3,5), true, (47831/125000)⟩⟩, ⟨.polynomial 72, [175, 169, 17], ⟨areaIndex (2,5,9), true, (318531/1000000)⟩⟩, ⟨.polynomial 73, [175, 14, 144], ⟨areaIndex (2,5,8), true, (358231/1000000)⟩⟩, ⟨.polynomial 36, [7, 172, 72], ⟨areaIndex (2,1,7), true, (310579/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,1,7), true, (310579/1000000)⟩, ⟨areaIndex (2,5,8), true, (358231/1000000)⟩, ⟨areaIndex (2,5,9), true, (318531/1000000)⟩, ⟨areaIndex (2,3,5), true, (47831/125000)⟩, ⟨areaIndex (0,4,9), true, (68953/200000)⟩, ⟨areaIndex (0,3,7), true, (71019/200000)⟩, ⟨areaIndex (0,2,4), true, (356017/1000000)⟩, ⟨areaIndex (6,7,8), true, (105039/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [173, 172, 19], ⟨areaIndex (2,7,9), true, (28321/100000)⟩⟩, ⟨.polynomial 37, [10, 159, 150], ⟨areaIndex (3,4,9), true, (304647/1000000)⟩⟩, ⟨.polynomial 38, [166, 14, 149], ⟨areaIndex (3,5,6), true, (65513/200000)⟩⟩, ⟨.polynomial 75, [155, 152, 22], ⟨areaIndex (4,6,9), true, (28321/100000)⟩⟩, ⟨.polynomial 76, [151, 150, 11], ⟨areaIndex (5,6,8), true, (291039/1000000)⟩⟩, ⟨.polynomial 77, [50, 70], ⟨areaIndex (0,2,8), true, (119439/1000000)⟩⟩, ⟨.polynomial 41, [9, 138], ⟨areaIndex (2,3,4), true, (31139/250000)⟩⟩, ⟨.polynomial 78, [4, 66], ⟨areaIndex (3,4,6), true, (183597/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,4,6), true, (183597/1000000)⟩, ⟨areaIndex (2,3,4), true, (31139/250000)⟩, ⟨areaIndex (0,2,8), true, (119439/1000000)⟩, ⟨areaIndex (5,6,8), true, (291039/1000000)⟩, ⟨areaIndex (4,6,9), true, (28321/100000)⟩, ⟨areaIndex (3,5,6), true, (65513/200000)⟩, ⟨areaIndex (3,4,9), true, (304647/1000000)⟩, ⟨areaIndex (2,7,9), true, (28321/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [1], ⟨areaIndex (2,3,1), true, (31139/250000)⟩⟩, ⟨.polynomial 44, [45], ⟨areaIndex (3,4,1), false, (134373/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [151, 40, 205, 65, 62, 10, 164], ⟨areaIndex (1,6,7), true, (124171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [151, 189, 25, 66, 40, 194, 37], ⟨areaIndex (3,6,8), true, (3873/40000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [79, 185, 65, 67, 36, 14, 157], ⟨areaIndex (5,6,9), true, (134973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [152, 5, 208, 41, 200, 50, 48], ⟨areaIndex (1,6,9), true, (75451/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [152, 11, 28, 42, 43, 149], ⟨areaIndex (0,6,8), false, (348629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [153, 12, 29, 43, 58, 183, 170], ⟨areaIndex (4,6,8), true, (9541/50000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,6,8), true, (9541/50000)⟩, ⟨areaIndex (0,6,8), false, (348629/1000000)⟩, ⟨areaIndex (1,6,9), true, (75451/500000)⟩, ⟨areaIndex (5,6,9), true, (134973/1000000)⟩, ⟨areaIndex (3,6,8), true, (3873/40000)⟩, ⟨areaIndex (1,6,7), true, (124171/1000000)⟩, ⟨areaIndex (3,4,1), false, (134373/200000)⟩, ⟨areaIndex (2,3,1), true, (31139/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [154, 180, 73, 21, 59, 184, 171], ⟨areaIndex (4,7,8), true, (30193/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [83, 29, 70, 45, 39, 183, 73], ⟨areaIndex (5,1,6), true, (204823/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [153, 13, 203, 32, 222, 21, 201], ⟨areaIndex (2,3,6), true, (30933/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [149, 15, 191, 49, 220, 42, 206], ⟨areaIndex (0,1,6), true, (96249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 35, 181, 12, 224, 26, 221], ⟨areaIndex (0,2,6), true, (64703/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 36, 182, 13, 191, 145], ⟨areaIndex (3,5,6), false, (141419/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 37, 183, 14, 96, 144], ⟨areaIndex (4,5,6), false, (221443/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [147, 5, 184, 20, 13, 59], ⟨areaIndex (4,1,6), false, (31467/100000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,1,6), false, (31467/100000)⟩, ⟨areaIndex (4,5,6), false, (221443/500000)⟩, ⟨areaIndex (3,5,6), false, (141419/250000)⟩, ⟨areaIndex (0,2,6), true, (64703/500000)⟩, ⟨areaIndex (0,1,6), true, (96249/1000000)⟩, ⟨areaIndex (2,3,6), true, (30933/250000)⟩, ⟨areaIndex (5,1,6), true, (204823/1000000)⟩, ⟨areaIndex (4,7,8), true, (30193/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 171, 36, 188, 222, 38], ⟨areaIndex (0,5,7), true, (71861/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [3, 172, 37, 189, 54, 160, 10], ⟨areaIndex (0,7,8), false, (125907/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [4, 173, 38, 190, 192, 8], ⟨areaIndex (5,1,7), true, (147771/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [149, 0, 181, 183, 222, 41, 7], ⟨areaIndex (0,6,7), true, (107613/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [150, 1, 182, 184, 53, 29, 45], ⟨areaIndex (2,7,8), true, (22767/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 176, 181, 185, 52, 51, 9], ⟨areaIndex (0,1,7), true, (13061/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [7, 177, 182, 186, 34, 54, 48], ⟨areaIndex (0,7,9), true, (164267/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [8, 178, 183, 187, 66, 179, 17], ⟨areaIndex (1,7,9), true, (77597/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,7,9), true, (77597/500000)⟩, ⟨areaIndex (0,7,9), true, (164267/1000000)⟩, ⟨areaIndex (0,1,7), true, (13061/125000)⟩, ⟨areaIndex (2,7,8), true, (22767/125000)⟩, ⟨areaIndex (0,6,7), true, (107613/1000000)⟩, ⟨areaIndex (5,1,7), true, (147771/1000000)⟩, ⟨areaIndex (0,7,8), false, (125907/200000)⟩, ⟨areaIndex (0,5,7), true, (71861/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [153, 0, 181, 186, 162, 53], ⟨areaIndex (2,7,9), false, (114661/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [154, 1, 182, 187, 23, 156], ⟨areaIndex (3,1,7), false, (71703/125000)⟩⟩, ⟨.polynomial 47, [13, 48, 212], ⟨areaIndex (0,2,5), true, (402603/1000000)⟩⟩, ⟨.polynomial 48, [14, 7, 208], ⟨areaIndex (0,2,7), true, (330019/1000000)⟩⟩, ⟨.polynomial 79, [174, 11, 200], ⟨areaIndex (0,3,7), false, (639773/1000000)⟩⟩, ⟨.polynomial 49, [47, 12, 193], ⟨areaIndex (0,4,5), true, (340751/1000000)⟩⟩, ⟨.polynomial 50, [233, 223, 22], ⟨areaIndex (0,4,8), true, (18841/50000)⟩⟩, ⟨.polynomial 51, [49, 8, 188], ⟨areaIndex (0,4,9), true, (22581/62500)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,4,9), true, (22581/62500)⟩, ⟨areaIndex (0,4,8), true, (18841/50000)⟩, ⟨areaIndex (0,4,5), true, (340751/1000000)⟩, ⟨areaIndex (0,3,7), false, (639773/1000000)⟩, ⟨areaIndex (0,2,7), true, (330019/1000000)⟩, ⟨areaIndex (0,2,5), true, (402603/1000000)⟩, ⟨areaIndex (3,1,7), false, (71703/125000)⟩, ⟨areaIndex (2,7,9), false, (114661/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 52, [12, 225, 47], ⟨areaIndex (0,7,8), true, (76413/250000)⟩⟩, ⟨.polynomial 80, [22, 213, 200], ⟨areaIndex (2,3,9), true, (77433/250000)⟩⟩, ⟨.polynomial 81, [219, 13, 188], ⟨areaIndex (2,5,8), true, (46017/125000)⟩⟩, ⟨.polynomial 54, [221, 215, 30], ⟨areaIndex (2,5,9), true, (320973/1000000)⟩⟩, ⟨.polynomial 56, [205, 203, 30], ⟨areaIndex (3,1,9), true, (168451/500000)⟩⟩, ⟨.polynomial 0, [201, 199, 18], ⟨areaIndex (4,5,1), true, (333771/1000000)⟩⟩, ⟨.polynomial 57, [200, 195, 14], ⟨areaIndex (4,1,9), true, (170597/500000)⟩⟩, ⟨.polynomial 1, [251, 69, 248, 245, 187], ⟨areaIndex (0,3,1), true, (108109/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,1), true, (108109/1000000)⟩, ⟨areaIndex (4,1,9), true, (170597/500000)⟩, ⟨areaIndex (4,5,1), true, (333771/1000000)⟩, ⟨areaIndex (3,1,9), true, (168451/500000)⟩, ⟨areaIndex (2,5,9), true, (320973/1000000)⟩, ⟨areaIndex (2,5,8), true, (46017/125000)⟩, ⟨areaIndex (2,3,9), true, (77433/250000)⟩, ⟨areaIndex (0,7,8), true, (76413/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 3, [249, 238, 42, 70, 188], ⟨areaIndex (0,1,8), true, (28063/250000)⟩⟩, ⟨.polynomial 82, [232, 229, 7, 74, 175], ⟨areaIndex (2,3,4), true, (125893/1000000)⟩⟩, ⟨.polynomial 58, [160, 222, 230, 223, 17], ⟨areaIndex (2,4,6), true, (35473/250000)⟩⟩, ⟨.polynomial 6, [255, 77, 249, 234, 185], ⟨areaIndex (0,3,8), true, (99429/1000000)⟩⟩, ⟨.polynomial 83, [190, 42, 4, 222, 218], ⟨areaIndex (0,3,4), false, (8293/10000)⟩⟩, ⟨.polynomial 7, [251, 214, 5, 50, 177], ⟨areaIndex (0,3,6), true, (114039/1000000)⟩⟩, ⟨.polynomial 59, [45, 80, 237, 220, 188], ⟨areaIndex (3,1,8), true, (104083/1000000)⟩⟩, ⟨.polynomial 60, [225, 0, 223, 221, 45], ⟨areaIndex (3,5,8), true, (115197/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,5,8), true, (115197/1000000)⟩, ⟨areaIndex (3,1,8), true, (104083/1000000)⟩, ⟨areaIndex (0,3,6), true, (114039/1000000)⟩, ⟨areaIndex (0,3,4), false, (8293/10000)⟩, ⟨areaIndex (0,3,8), true, (99429/1000000)⟩, ⟨areaIndex (2,4,6), true, (35473/250000)⟩, ⟨areaIndex (2,3,4), true, (125893/1000000)⟩, ⟨areaIndex (0,1,8), true, (28063/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 61, [6, 211, 141, 224, 130], ⟨areaIndex (2,4,8), true, (9357/62500)⟩⟩, ⟨.polynomial 12, [255, 205, 79, 219, 181], ⟨areaIndex (0,5,9), true, (108047/1000000)⟩⟩, ⟨.polynomial 14, [259, 11, 245, 239, 185], ⟨areaIndex (0,4,1), true, (125251/1000000)⟩⟩, ⟨.polynomial 15, [11, 207, 246, 225, 182], ⟨areaIndex (0,5,1), true, (10811/100000)⟩⟩, ⟨.polynomial 17, [71, 13, 247, 240, 196], ⟨areaIndex (2,1,9), true, (138321/1000000)⟩⟩, ⟨.polynomial 62, [239, 21, 233, 23, 17, 256, 202], ⟨areaIndex (5,6,9), true, (27577/200000)⟩⟩, ⟨.polynomial 63, [235, 22, 61, 257, 234, 72, 203], ⟨areaIndex (6,7,9), true, (100889/1000000)⟩⟩, ⟨.polynomial 64, [16, 9, 18, 258, 61, 43, 53], ⟨areaIndex (0,6,9), true, (148189/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,6,9), true, (148189/1000000)⟩, ⟨areaIndex (6,7,9), true, (100889/1000000)⟩, ⟨areaIndex (5,6,9), true, (27577/200000)⟩, ⟨areaIndex (2,1,9), true, (138321/1000000)⟩, ⟨areaIndex (0,5,1), true, (10811/100000)⟩, ⟨areaIndex (0,4,1), true, (125251/1000000)⟩, ⟨areaIndex (0,5,9), true, (108047/1000000)⟩, ⟨areaIndex (2,4,8), true, (9357/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 84, [36, 21, 23, 242, 249, 241, 204], ⟨areaIndex (6,7,8), true, (55573/500000)⟩⟩, ⟨.polynomial 66, [29, 9, 24, 68, 59, 229, 203], ⟨areaIndex (2,7,8), true, (47371/250000)⟩⟩, ⟨.polynomial 21, [7, 63, 46, 236, 261, 232, 204], ⟨areaIndex (4,1,6), true, (134007/1000000)⟩⟩, ⟨.polynomial 22, [29, 228, 224, 19, 262, 233, 57], ⟨areaIndex (0,5,6), true, (47031/250000)⟩⟩, ⟨.polynomial 85, [30, 56, 223, 14, 29, 65, 203], ⟨areaIndex (3,4,6), true, (23821/125000)⟩⟩, ⟨.polynomial 23, [72, 223, 233, 250, 246, 238, 191], ⟨areaIndex (2,3,7), true, (198977/1000000)⟩⟩, ⟨.polynomial 24, [67, 224, 217, 239, 234, 3, 192], ⟨areaIndex (3,6,7), true, (71577/500000)⟩⟩, ⟨.polynomial 67, [272, 67, 10, 266, 258, 20, 47], ⟨areaIndex (0,2,9), true, (83259/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,2,9), true, (83259/500000)⟩, ⟨areaIndex (3,6,7), true, (71577/500000)⟩, ⟨areaIndex (2,3,7), true, (198977/1000000)⟩, ⟨areaIndex (3,4,6), true, (23821/125000)⟩, ⟨areaIndex (0,5,6), true, (47031/250000)⟩, ⟨areaIndex (4,1,6), true, (134007/1000000)⟩, ⟨areaIndex (2,7,8), true, (47371/250000)⟩, ⟨areaIndex (6,7,8), true, (55573/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 26, [12, 55, 23, 228, 262, 226, 192], ⟨areaIndex (0,4,7), true, (10489/100000)⟩⟩, ⟨.polynomial 68, [239, 56, 18, 229, 17, 227, 193], ⟨areaIndex (3,4,7), true, (124157/1000000)⟩⟩, ⟨.polynomial 69, [278, 56, 77, 54, 39, 235, 212], ⟨areaIndex (2,1,6), true, (106469/1000000)⟩⟩, ⟨.polynomial 30, [21, 47, 4], ⟨areaIndex (0,3,7), true, (182403/500000)⟩⟩, ⟨.polynomial 32, [3, 45, 225], ⟨areaIndex (0,4,9), true, (362157/1000000)⟩⟩, ⟨.polynomial 33, [7, 254, 241], ⟨areaIndex (2,3,5), true, (384977/1000000)⟩⟩, ⟨.polynomial 72, [256, 250, 16], ⟨areaIndex (2,5,9), true, (64777/200000)⟩⟩, ⟨.polynomial 73, [256, 13, 225], ⟨areaIndex (2,5,8), true, (93871/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,5,8), true, (93871/250000)⟩, ⟨areaIndex (2,5,9), true, (64777/200000)⟩, ⟨areaIndex (2,3,5), true, (384977/1000000)⟩, ⟨areaIndex (0,4,9), true, (362157/1000000)⟩, ⟨areaIndex (0,3,7), true, (182403/500000)⟩, ⟨areaIndex (2,1,6), true, (106469/1000000)⟩, ⟨areaIndex (3,4,7), true, (124157/1000000)⟩, ⟨areaIndex (0,4,7), true, (10489/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 36, [5, 253, 69], ⟨areaIndex (2,1,7), true, (8091/25000)⟩⟩, ⟨.polynomial 74, [254, 253, 18], ⟨areaIndex (2,7,9), true, (286889/1000000)⟩⟩, ⟨.polynomial 37, [8, 240, 231], ⟨areaIndex (3,4,9), true, (310157/1000000)⟩⟩, ⟨.polynomial 38, [247, 12, 230], ⟨areaIndex (3,5,6), true, (164577/500000)⟩⟩, ⟨.polynomial 75, [236, 233, 21], ⟨areaIndex (4,6,9), true, (286889/1000000)⟩⟩, ⟨.polynomial 76, [232, 231, 20], ⟨areaIndex (5,6,8), true, (148573/500000)⟩⟩, ⟨.polynomial 77, [50, 60], ⟨areaIndex (0,2,8), true, (126931/1000000)⟩⟩, ⟨.polynomial 86, [244, 65], ⟨areaIndex (3,4,5), true, (31181/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,4,5), true, (31181/250000)⟩, ⟨areaIndex (0,2,8), true, (126931/1000000)⟩, ⟨areaIndex (5,6,8), true, (148573/500000)⟩, ⟨areaIndex (4,6,9), true, (286889/1000000)⟩, ⟨areaIndex (3,5,6), true, (164577/500000)⟩, ⟨areaIndex (3,4,9), true, (310157/1000000)⟩, ⟨areaIndex (2,7,9), true, (286889/1000000)⟩, ⟨areaIndex (2,1,7), true, (8091/25000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 42, [38], ⟨areaIndex (2,3,1), true, (125893/1000000)⟩⟩, ⟨.polynomial 43, [29], ⟨areaIndex (0,3,1), true, (10811/100000)⟩⟩, ⟨.polynomial 44, [44], ⟨areaIndex (3,4,1), false, (666229/1000000)⟩⟩, ⟨.polynomial 45, [3], ⟨areaIndex (3,5,1), false, (218819/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [233, 41, 287, 71, 62, 11, 246], ⟨areaIndex (1,6,7), true, (7903/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [233, 271, 25, 72, 41, 276, 37], ⟨areaIndex (3,6,8), true, (98029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [161, 267, 66, 73, 36, 15, 239], ⟨areaIndex (5,6,9), true, (34699/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [42, 26, 290, 41, 282, 50, 48], ⟨areaIndex (1,6,9), true, (154481/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,6,9), true, (154481/1000000)⟩, ⟨areaIndex (5,6,9), true, (34699/250000)⟩, ⟨areaIndex (3,6,8), true, (98029/1000000)⟩, ⟨areaIndex (1,6,7), true, (7903/62500)⟩, ⟨areaIndex (3,5,1), false, (218819/250000)⟩, ⟨areaIndex (3,4,1), false, (666229/1000000)⟩, ⟨areaIndex (0,3,1), true, (10811/100000)⟩, ⟨areaIndex (2,3,1), true, (125893/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [234, 12, 28, 42, 57, 264, 251], ⟨areaIndex (4,6,8), true, (6237/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [235, 261, 72, 21, 45, 232], ⟨areaIndex (0,7,8), false, (623469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [236, 262, 73, 22, 59, 266, 253], ⟨areaIndex (4,7,8), true, (61557/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [62, 28, 71, 45, 39, 265, 72], ⟨areaIndex (5,1,6), true, (213729/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [235, 14, 285, 32, 304, 22, 283], ⟨areaIndex (2,3,6), true, (6199/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [231, 16, 273, 50, 302, 42, 288], ⟨areaIndex (0,1,6), true, (96421/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 35, 263, 33, 14, 10], ⟨areaIndex (3,5,6), false, (55963/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 36, 264, 34, 177, 225], ⟨areaIndex (4,5,6), false, (110253/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,5,6), false, (110253/250000)⟩, ⟨areaIndex (3,5,6), false, (55963/100000)⟩, ⟨areaIndex (0,1,6), true, (96421/1000000)⟩, ⟨areaIndex (2,3,6), true, (6199/50000)⟩, ⟨areaIndex (5,1,6), true, (213729/1000000)⟩, ⟨areaIndex (4,7,8), true, (61557/500000)⟩, ⟨areaIndex (0,7,8), false, (623469/1000000)⟩, ⟨areaIndex (4,6,8), true, (6237/31250)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 4, 265, 20, 302, 14], ⟨areaIndex (0,3,6), true, (57197/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [13, 5, 266, 21, 14, 59], ⟨areaIndex (4,1,6), false, (309437/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 253, 35, 270, 304, 38], ⟨areaIndex (0,5,7), true, (4581/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [4, 254, 36, 271, 273, 7], ⟨areaIndex (5,1,7), true, (150847/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [74, 15, 37, 269, 312, 309, 72], ⟨areaIndex (0,2,6), true, (131427/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [231, 1, 263, 265, 304, 41, 7], ⟨areaIndex (0,6,7), true, (54461/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 257, 262, 266, 51, 50, 8], ⟨areaIndex (0,1,7), true, (20993/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [7, 258, 263, 267, 34, 53, 47], ⟨areaIndex (0,7,9), true, (85049/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,7,9), true, (85049/500000)⟩, ⟨areaIndex (0,1,7), true, (20993/200000)⟩, ⟨areaIndex (0,6,7), true, (54461/500000)⟩, ⟨areaIndex (0,2,6), true, (131427/1000000)⟩, ⟨areaIndex (5,1,7), true, (150847/1000000)⟩, ⟨areaIndex (0,5,7), true, (4581/31250)⟩, ⟨areaIndex (4,1,6), false, (309437/1000000)⟩, ⟨areaIndex (0,3,6), true, (57197/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [8, 259, 264, 268, 65, 260, 16], ⟨areaIndex (1,7,9), true, (158303/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [234, 0, 262, 267, 243, 52], ⟨areaIndex (2,7,9), false, (114181/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [235, 1, 263, 268, 23, 237], ⟨areaIndex (3,1,7), false, (71497/125000)⟩⟩, ⟨.polynomial 47, [6, 47, 293], ⟨areaIndex (0,2,5), true, (412551/1000000)⟩⟩, ⟨.polynomial 48, [7, 6, 289], ⟨areaIndex (0,2,7), true, (333349/1000000)⟩⟩, ⟨.polynomial 79, [255, 10, 281], ⟨areaIndex (0,3,7), false, (636903/1000000)⟩⟩, ⟨.polynomial 49, [45, 11, 274], ⟨areaIndex (0,4,5), true, (172241/500000)⟩⟩, ⟨.polynomial 50, [314, 304, 22], ⟨areaIndex (0,4,8), true, (24099/62500)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,4,8), true, (24099/62500)⟩, ⟨areaIndex (0,4,5), true, (172241/500000)⟩, ⟨areaIndex (0,3,7), false, (636903/1000000)⟩, ⟨areaIndex (0,2,7), true, (333349/1000000)⟩, ⟨areaIndex (0,2,5), true, (412551/1000000)⟩, ⟨areaIndex (3,1,7), false, (71497/125000)⟩, ⟨areaIndex (2,7,9), false, (114181/200000)⟩, ⟨areaIndex (1,7,9), true, (158303/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [47, 8, 269], ⟨areaIndex (0,4,9), true, (91997/250000)⟩⟩, ⟨.polynomial 52, [11, 306, 56], ⟨areaIndex (0,7,8), true, (78267/250000)⟩⟩, ⟨.polynomial 80, [21, 294, 281], ⟨areaIndex (2,3,9), true, (15499/50000)⟩⟩, ⟨.polynomial 54, [301, 295, 28], ⟨areaIndex (2,5,9), true, (81199/250000)⟩⟩, ⟨.polynomial 56, [285, 283, 28], ⟨areaIndex (3,1,9), true, (340481/1000000)⟩⟩, ⟨.polynomial 0, [281, 279, 17], ⟨areaIndex (4,5,1), true, (336847/1000000)⟩⟩, ⟨.polynomial 57, [280, 275, 13], ⟨areaIndex (4,1,9), true, (344303/1000000)⟩⟩, ⟨.polynomial 3, [328, 317, 40, 67, 267], ⟨areaIndex (0,1,8), true, (56713/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,1,8), true, (56713/500000)⟩, ⟨areaIndex (4,1,9), true, (344303/1000000)⟩, ⟨areaIndex (4,5,1), true, (336847/1000000)⟩, ⟨areaIndex (3,1,9), true, (340481/1000000)⟩, ⟨areaIndex (2,5,9), true, (81199/250000)⟩, ⟨areaIndex (2,3,9), true, (15499/50000)⟩, ⟨areaIndex (0,7,8), true, (78267/250000)⟩, ⟨areaIndex (0,4,9), true, (91997/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 82, [311, 308, 5, 71, 254], ⟨areaIndex (2,3,4), true, (126583/1000000)⟩⟩, ⟨.polynomial 58, [239, 301, 309, 302, 15], ⟨areaIndex (2,4,6), true, (142489/1000000)⟩⟩, ⟨.polynomial 6, [334, 74, 328, 313, 264], ⟨areaIndex (0,3,8), true, (49971/500000)⟩⟩, ⟨.polynomial 83, [269, 40, 41, 43, 297], ⟨areaIndex (0,3,4), false, (102749/125000)⟩⟩, ⟨.polynomial 59, [43, 76, 315, 298, 266], ⟨areaIndex (3,1,8), true, (52487/500000)⟩⟩, ⟨.polynomial 60, [45, 0, 301, 299, 42], ⟨areaIndex (3,5,8), true, (7283/62500)⟩⟩, ⟨.polynomial 61, [5, 289, 219, 302, 208], ⟨areaIndex (2,4,8), true, (74961/500000)⟩⟩, ⟨.polynomial 12, [333, 283, 75, 297, 43], ⟨areaIndex (0,5,9), true, (108199/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,5,9), true, (108199/1000000)⟩, ⟨areaIndex (2,4,8), true, (74961/500000)⟩, ⟨areaIndex (3,5,8), true, (7283/62500)⟩, ⟨areaIndex (3,1,8), true, (52487/500000)⟩, ⟨areaIndex (0,3,4), false, (102749/125000)⟩, ⟨areaIndex (0,3,8), true, (49971/500000)⟩, ⟨areaIndex (2,4,6), true, (142489/1000000)⟩, ⟨areaIndex (2,3,4), true, (126583/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 87, [29, 2, 326, 300, 274], ⟨areaIndex (5,7,8), true, (149/1600)⟩⟩, ⟨.polynomial 14, [338, 10, 324, 318, 264], ⟨areaIndex (0,4,1), true, (393/3125)⟩⟩, ⟨.polynomial 17, [66, 11, 325, 318, 274], ⟨areaIndex (2,1,9), true, (36301/250000)⟩⟩, ⟨.polynomial 62, [317, 18, 311, 20, 15, 334, 280], ⟨areaIndex (5,6,9), true, (27961/200000)⟩⟩, ⟨.polynomial 63, [313, 19, 58, 335, 312, 67, 281], ⟨areaIndex (6,7,9), true, (102403/1000000)⟩⟩, ⟨.polynomial 64, [14, 36, 16, 336, 58, 39, 50], ⟨areaIndex (0,6,9), true, (75767/500000)⟩⟩, ⟨.polynomial 84, [32, 62, 20, 320, 327, 319, 282], ⟨areaIndex (6,7,8), true, (28501/250000)⟩⟩, ⟨.polynomial 66, [26, 9, 21, 65, 56, 307, 281], ⟨areaIndex (2,7,8), true, (48823/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,7,8), true, (48823/250000)⟩, ⟨areaIndex (6,7,8), true, (28501/250000)⟩, ⟨areaIndex (0,6,9), true, (75767/500000)⟩, ⟨areaIndex (6,7,9), true, (102403/1000000)⟩, ⟨areaIndex (5,6,9), true, (27961/200000)⟩, ⟨areaIndex (2,1,9), true, (36301/250000)⟩, ⟨areaIndex (0,4,1), true, (393/3125)⟩, ⟨areaIndex (5,7,8), true, (149/1600)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 21, [6, 60, 42, 56, 339, 310, 282], ⟨areaIndex (4,1,6), true, (16823/125000)⟩⟩, ⟨.polynomial 22, [26, 306, 302, 55, 340, 311, 54], ⟨areaIndex (0,5,6), true, (190237/1000000)⟩⟩, ⟨.polynomial 85, [27, 52, 301, 41, 26, 62, 281], ⟨areaIndex (3,4,6), true, (39093/200000)⟩⟩, ⟨.polynomial 23, [69, 301, 311, 328, 324, 316, 269], ⟨areaIndex (2,3,7), true, (99677/500000)⟩⟩, ⟨.polynomial 24, [64, 302, 295, 317, 312, 3, 270], ⟨areaIndex (3,6,7), true, (8969/62500)⟩⟩, ⟨.polynomial 67, [350, 64, 10, 344, 336, 19, 43], ⟨areaIndex (0,2,9), true, (10793/62500)⟩⟩, ⟨.polynomial 26, [90, 51, 22, 306, 340, 304, 270], ⟨areaIndex (0,4,7), true, (52661/500000)⟩⟩, ⟨.polynomial 68, [317, 52, 18, 307, 17, 305, 271], ⟨areaIndex (3,4,7), true, (126339/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,4,7), true, (126339/1000000)⟩, ⟨areaIndex (0,4,7), true, (52661/500000)⟩, ⟨areaIndex (0,2,9), true, (10793/62500)⟩, ⟨areaIndex (3,6,7), true, (8969/62500)⟩, ⟨areaIndex (2,3,7), true, (99677/500000)⟩, ⟨areaIndex (3,4,6), true, (39093/200000)⟩, ⟨areaIndex (0,5,6), true, (190237/1000000)⟩, ⟨areaIndex (4,1,6), true, (16823/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 69, [356, 52, 74, 50, 36, 313, 290], ⟨areaIndex (2,1,6), true, (108801/1000000)⟩⟩, ⟨.polynomial 30, [48, 43, 4], ⟨areaIndex (0,3,7), true, (18341/50000)⟩⟩, ⟨.polynomial 32, [3, 42, 303], ⟨areaIndex (0,4,9), true, (18421/50000)⟩⟩, ⟨.polynomial 33, [7, 332, 319], ⟨areaIndex (2,3,5), true, (192677/500000)⟩⟩, ⟨.polynomial 72, [334, 328, 16], ⟨areaIndex (2,5,9), true, (65161/200000)⟩⟩, ⟨.polynomial 73, [334, 13, 20], ⟨areaIndex (2,5,8), true, (381417/1000000)⟩⟩, ⟨.polynomial 36, [5, 331, 65], ⟨areaIndex (2,1,7), true, (328249/1000000)⟩⟩, ⟨.polynomial 74, [332, 331, 18], ⟨areaIndex (2,7,9), true, (288403/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,7,9), true, (288403/1000000)⟩, ⟨areaIndex (2,1,7), true, (328249/1000000)⟩, ⟨areaIndex (2,5,8), true, (381417/1000000)⟩, ⟨areaIndex (2,5,9), true, (65161/200000)⟩, ⟨areaIndex (2,3,5), true, (192677/500000)⟩, ⟨areaIndex (0,4,9), true, (18421/50000)⟩, ⟨areaIndex (0,3,7), true, (18341/50000)⟩, ⟨areaIndex (2,1,6), true, (108801/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 37, [8, 318, 309], ⟨areaIndex (3,4,9), true, (312339/1000000)⟩⟩, ⟨.polynomial 38, [325, 12, 308], ⟨areaIndex (3,5,6), true, (10297/31250)⟩⟩, ⟨.polynomial 75, [314, 311, 21], ⟨areaIndex (4,6,9), true, (288403/1000000)⟩⟩, ⟨.polynomial 76, [310, 26, 20], ⟨areaIndex (5,6,8), true, (300129/1000000)⟩⟩, ⟨.polynomial 77, [47, 66], ⟨areaIndex (0,2,8), true, (32547/250000)⟩⟩, ⟨.polynomial 86, [322, 62], ⟨areaIndex (3,4,5), true, (126373/1000000)⟩⟩, ⟨.polynomial 42, [37], ⟨areaIndex (2,3,1), true, (126583/1000000)⟩⟩, ⟨.polynomial 44, [41], ⟨areaIndex (3,4,1), false, (663153/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,4,1), false, (663153/1000000)⟩, ⟨areaIndex (2,3,1), true, (126583/1000000)⟩, ⟨areaIndex (3,4,5), true, (126373/1000000)⟩, ⟨areaIndex (0,2,8), true, (32547/250000)⟩, ⟨areaIndex (5,6,8), true, (300129/1000000)⟩, ⟨areaIndex (4,6,9), true, (288403/1000000)⟩, ⟨areaIndex (3,5,6), true, (10297/31250)⟩, ⟨areaIndex (3,4,9), true, (312339/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 45, [2], ⟨areaIndex (3,5,1), false, (873627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [310, 39, 364, 60, 58, 10, 323], ⟨areaIndex (1,6,7), true, (63589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [310, 348, 24, 61, 39, 353, 36], ⟨areaIndex (3,6,8), true, (98417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [39, 24, 366, 66, 358, 46, 44], ⟨areaIndex (1,6,9), true, (38993/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [310, 10, 26, 67, 52, 340, 327], ⟨areaIndex (4,6,8), true, (12687/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [311, 337, 66, 19, 42, 308], ⟨areaIndex (0,7,8), false, (620187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [312, 338, 67, 20, 54, 342, 329], ⟨areaIndex (4,7,8), true, (31011/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [57, 26, 65, 70, 115, 341, 67], ⟨areaIndex (5,1,6), true, (215983/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,1,6), true, (215983/1000000)⟩, ⟨areaIndex (4,7,8), true, (31011/250000)⟩, ⟨areaIndex (0,7,8), false, (620187/1000000)⟩, ⟨areaIndex (4,6,8), true, (12687/62500)⟩, ⟨areaIndex (1,6,9), true, (38993/250000)⟩, ⟨areaIndex (3,6,8), true, (98417/1000000)⟩, ⟨areaIndex (1,6,7), true, (63589/500000)⟩, ⟨areaIndex (3,5,1), false, (873627/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [311, 12, 361, 30, 380, 20, 359], ⟨areaIndex (2,3,6), true, (6201/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [307, 14, 349, 47, 378, 39, 364], ⟨areaIndex (0,1,6), true, (3859/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 33, 339, 31, 12, 9], ⟨areaIndex (3,5,6), false, (55609/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 34, 340, 32, 253, 301], ⟨areaIndex (4,5,6), false, (440153/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 4, 341, 18, 378, 90], ⟨areaIndex (0,3,6), true, (114653/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [12, 5, 342, 19, 13, 55], ⟨areaIndex (4,1,6), false, (306581/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 329, 33, 346, 380, 36], ⟨areaIndex (0,5,7), true, (147879/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [4, 330, 34, 347, 349, 7], ⟨areaIndex (5,1,7), true, (19023/125000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (5,1,7), true, (19023/125000)⟩, ⟨areaIndex (0,5,7), true, (147879/1000000)⟩, ⟨areaIndex (4,1,6), false, (306581/1000000)⟩, ⟨areaIndex (0,3,6), true, (114653/1000000)⟩, ⟨areaIndex (4,5,6), false, (440153/1000000)⟩, ⟨areaIndex (3,5,6), false, (55609/100000)⟩, ⟨areaIndex (0,1,6), true, (3859/40000)⟩, ⟨areaIndex (2,3,6), true, (6201/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [69, 14, 35, 345, 388, 385, 67], ⟨areaIndex (0,2,6), true, (132079/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [307, 1, 339, 341, 380, 39, 7], ⟨areaIndex (0,6,7), true, (13659/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 333, 338, 342, 48, 126, 8], ⟨areaIndex (0,1,7), true, (657/6250)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [7, 334, 339, 343, 32, 51, 45], ⟨areaIndex (0,7,9), true, (172337/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [8, 335, 340, 344, 61, 336, 16], ⟨areaIndex (1,7,9), true, (159403/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [310, 0, 338, 343, 319, 50], ⟨areaIndex (2,7,9), false, (569793/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [311, 1, 339, 344, 22, 313], ⟨areaIndex (3,1,7), false, (285539/500000)⟩⟩, ⟨.polynomial 47, [6, 45, 369], ⟨areaIndex (0,2,5), true, (103829/250000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,2,5), true, (103829/250000)⟩, ⟨areaIndex (3,1,7), false, (285539/500000)⟩, ⟨areaIndex (2,7,9), false, (569793/1000000)⟩, ⟨areaIndex (1,7,9), true, (159403/1000000)⟩, ⟨areaIndex (0,7,9), true, (172337/1000000)⟩, ⟨areaIndex (0,1,7), true, (657/6250)⟩, ⟨areaIndex (0,6,7), true, (13659/125000)⟩, ⟨areaIndex (0,2,6), true, (132079/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 48, [7, 6, 365], ⟨areaIndex (0,2,7), true, (334351/1000000)⟩⟩, ⟨.polynomial 79, [331, 10, 357], ⟨areaIndex (0,3,7), false, (19863/31250)⟩⟩, ⟨.polynomial 49, [43, 11, 350], ⟨areaIndex (0,4,5), true, (346201/1000000)⟩⟩, ⟨.polynomial 50, [390, 380, 22], ⟨areaIndex (0,4,8), true, (6078/15625)⟩⟩, ⟨.polynomial 51, [45, 8, 345], ⟨areaIndex (0,4,9), true, (370659/1000000)⟩⟩, ⟨.polynomial 52, [11, 382, 54], ⟨areaIndex (0,7,8), true, (79069/250000)⟩⟩, ⟨.polynomial 80, [21, 370, 357], ⟨areaIndex (2,3,9), true, (15501/50000)⟩⟩, ⟨.polynomial 56, [360, 358, 27], ⟨areaIndex (3,1,9), true, (85493/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,1,9), true, (85493/250000)⟩, ⟨areaIndex (2,3,9), true, (15501/50000)⟩, ⟨areaIndex (0,7,8), true, (79069/250000)⟩, ⟨areaIndex (0,4,9), true, (370659/1000000)⟩, ⟨areaIndex (0,4,8), true, (6078/15625)⟩, ⟨areaIndex (0,4,5), true, (346201/1000000)⟩, ⟨areaIndex (0,3,7), false, (19863/31250)⟩, ⟨areaIndex (0,2,7), true, (334351/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 0, [356, 354, 16], ⟨areaIndex (4,5,1), true, (42273/125000)⟩⟩, ⟨.polynomial 57, [355, 350, 12], ⟨areaIndex (4,1,9), true, (345403/1000000)⟩⟩, ⟨.polynomial 3, [403, 392, 37, 142, 342], ⟨areaIndex (0,1,8), true, (113937/1000000)⟩⟩, ⟨.polynomial 82, [386, 383, 4, 68, 329], ⟨areaIndex (2,3,4), true, (15833/125000)⟩⟩, ⟨.polynomial 58, [314, 376, 384, 377, 14], ⟨areaIndex (2,4,6), true, (142767/1000000)⟩⟩, ⟨.polynomial 6, [409, 71, 403, 388, 339], ⟨areaIndex (0,3,8), true, (50053/500000)⟩⟩, ⟨.polynomial 83, [344, 38, 116, 40, 372], ⟨areaIndex (0,3,4), false, (16357/20000)⟩⟩, ⟨.polynomial 59, [40, 73, 390, 373, 341], ⟨areaIndex (3,1,8), true, (105303/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,1,8), true, (105303/1000000)⟩, ⟨areaIndex (0,3,4), false, (16357/20000)⟩, ⟨areaIndex (0,3,8), true, (50053/500000)⟩, ⟨areaIndex (2,4,6), true, (142767/1000000)⟩, ⟨areaIndex (2,3,4), true, (15833/125000)⟩, ⟨areaIndex (0,1,8), true, (113937/1000000)⟩, ⟨areaIndex (4,1,9), true, (345403/1000000)⟩, ⟨areaIndex (4,5,1), true, (42273/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 60, [42, 0, 376, 374, 40], ⟨areaIndex (3,5,8), true, (7337/62500)⟩⟩, ⟨.polynomial 61, [5, 364, 294, 377, 283], ⟨areaIndex (2,4,8), true, (74973/500000)⟩⟩, ⟨.polynomial 12, [408, 358, 150, 372, 41], ⟨areaIndex (0,5,9), true, (27101/250000)⟩⟩, ⟨.polynomial 87, [28, 2, 401, 375, 349], ⟨areaIndex (5,7,8), true, (46721/500000)⟩⟩, ⟨.polynomial 14, [413, 10, 399, 393, 339], ⟨areaIndex (0,4,1), true, (6297/50000)⟩⟩, ⟨.polynomial 17, [63, 11, 400, 393, 349], ⟨areaIndex (2,1,9), true, (73981/500000)⟩⟩, ⟨.polynomial 62, [392, 17, 386, 19, 57, 409, 355], ⟨areaIndex (5,6,9), true, (140533/1000000)⟩⟩, ⟨.polynomial 63, [388, 18, 55, 410, 387, 64, 356], ⟨areaIndex (6,7,9), true, (4121/40000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (6,7,9), true, (4121/40000)⟩, ⟨areaIndex (5,6,9), true, (140533/1000000)⟩, ⟨areaIndex (2,1,9), true, (73981/500000)⟩, ⟨areaIndex (0,4,1), true, (6297/50000)⟩, ⟨areaIndex (5,7,8), true, (46721/500000)⟩, ⟨areaIndex (0,5,9), true, (27101/250000)⟩, ⟨areaIndex (2,4,8), true, (74973/500000)⟩, ⟨areaIndex (3,5,8), true, (7337/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 64, [14, 35, 16, 411, 55, 38, 48], ⟨areaIndex (0,6,9), true, (153113/1000000)⟩⟩, ⟨.polynomial 84, [31, 59, 19, 395, 402, 394, 357], ⟨areaIndex (6,7,8), true, (57783/500000)⟩⟩, ⟨.polynomial 66, [25, 9, 20, 62, 53, 382, 356], ⟨areaIndex (2,7,8), true, (98823/500000)⟩⟩, ⟨.polynomial 21, [6, 57, 41, 53, 414, 385, 357], ⟨areaIndex (4,1,6), true, (134891/1000000)⟩⟩, ⟨.polynomial 22, [25, 381, 377, 130, 415, 386, 52], ⟨areaIndex (0,5,6), true, (598/3125)⟩⟩, ⟨.polynomial 85, [26, 50, 376, 40, 25, 59, 356], ⟨areaIndex (3,4,6), true, (197273/1000000)⟩⟩, ⟨.polynomial 23, [66, 376, 386, 403, 399, 391, 344], ⟨areaIndex (2,3,7), true, (39883/200000)⟩⟩, ⟨.polynomial 24, [61, 377, 370, 392, 387, 3, 345], ⟨areaIndex (3,6,7), true, (14361/100000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,6,7), true, (14361/100000)⟩, ⟨areaIndex (2,3,7), true, (39883/200000)⟩, ⟨areaIndex (3,4,6), true, (197273/1000000)⟩, ⟨areaIndex (0,5,6), true, (598/3125)⟩, ⟨areaIndex (4,1,6), true, (134891/1000000)⟩, ⟨areaIndex (2,7,8), true, (98823/500000)⟩, ⟨areaIndex (6,7,8), true, (57783/500000)⟩, ⟨areaIndex (0,6,9), true, (153113/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 67, [425, 61, 10, 419, 411, 19, 42], ⟨areaIndex (0,2,9), true, (175677/1000000)⟩⟩, ⟨.polynomial 26, [165, 50, 22, 381, 415, 379, 345], ⟨areaIndex (0,4,7), true, (105499/1000000)⟩⟩, ⟨.polynomial 68, [392, 51, 18, 382, 17, 380, 346], ⟨areaIndex (3,4,7), true, (127241/1000000)⟩⟩, ⟨.polynomial 69, [431, 51, 71, 49, 35, 388, 365], ⟨areaIndex (2,1,6), true, (109399/1000000)⟩⟩, ⟨.polynomial 30, [47, 42, 4], ⟨areaIndex (0,3,7), true, (73507/200000)⟩⟩, ⟨.polynomial 32, [3, 41, 378], ⟨areaIndex (0,4,9), true, (92709/250000)⟩⟩, ⟨.polynomial 33, [7, 407, 394], ⟨areaIndex (2,3,5), true, (77083/200000)⟩⟩, ⟨.polynomial 72, [409, 403, 16], ⟨areaIndex (2,5,9), true, (326533/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,5,9), true, (326533/1000000)⟩, ⟨areaIndex (2,3,5), true, (77083/200000)⟩, ⟨areaIndex (0,4,9), true, (92709/250000)⟩, ⟨areaIndex (0,3,7), true, (73507/200000)⟩, ⟨areaIndex (2,1,6), true, (109399/1000000)⟩, ⟨areaIndex (3,4,7), true, (127241/1000000)⟩, ⟨areaIndex (0,4,7), true, (105499/1000000)⟩, ⟨areaIndex (0,2,9), true, (175677/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 73, [409, 13, 20], ⟨areaIndex (2,5,8), true, (48011/125000)⟩⟩, ⟨.polynomial 36, [5, 406, 63], ⟨areaIndex (2,1,7), true, (329577/1000000)⟩⟩, ⟨.polynomial 74, [407, 406, 18], ⟨areaIndex (2,7,9), true, (11561/40000)⟩⟩, ⟨.polynomial 88, [13, 396, 15], ⟨areaIndex (3,4,1), true, (106291/250000)⟩⟩, ⟨.polynomial 37, [9, 394, 385], ⟨areaIndex (3,4,9), true, (313241/1000000)⟩⟩, ⟨.polynomial 38, [401, 13, 384], ⟨areaIndex (3,5,6), true, (32961/100000)⟩⟩, ⟨.polynomial 75, [390, 387, 22], ⟨areaIndex (4,6,9), true, (11561/40000)⟩⟩, ⟨.polynomial 76, [386, 27, 21], ⟨areaIndex (5,6,8), true, (37751/125000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (5,6,8), true, (37751/125000)⟩, ⟨areaIndex (4,6,9), true, (11561/40000)⟩, ⟨areaIndex (3,5,6), true, (32961/100000)⟩, ⟨areaIndex (3,4,9), true, (313241/1000000)⟩, ⟨areaIndex (3,4,1), true, (106291/250000)⟩, ⟨areaIndex (2,7,9), true, (11561/40000)⟩, ⟨areaIndex (2,1,7), true, (329577/1000000)⟩, ⟨areaIndex (2,5,8), true, (48011/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 77, [47, 66], ⟨areaIndex (0,2,8), true, (32913/250000)⟩⟩, ⟨.polynomial 86, [398, 62], ⟨areaIndex (3,4,5), true, (127339/1000000)⟩⟩, ⟨.polynomial 42, [38], ⟨areaIndex (2,3,1), true, (15833/125000)⟩⟩, ⟨.polynomial 44, [42], ⟨areaIndex (3,4,1), false, (82727/125000)⟩⟩, ⟨.polynomial 44, [8], ⟨areaIndex (4,5,1), false, (143709/250000)⟩⟩, ⟨.polynomial 45, [3], ⟨areaIndex (3,5,1), false, (872661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [387, 41, 441, 61, 59, 12, 400], ⟨areaIndex (1,6,7), true, (63697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [387, 425, 26, 62, 41, 430, 38], ⟨areaIndex (3,6,8), true, (49313/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,6,8), true, (49313/500000)⟩, ⟨areaIndex (1,6,7), true, (63697/500000)⟩, ⟨areaIndex (3,5,1), false, (872661/1000000)⟩, ⟨areaIndex (4,5,1), false, (143709/250000)⟩, ⟨areaIndex (3,4,1), false, (82727/125000)⟩, ⟨areaIndex (2,3,1), true, (15833/125000)⟩, ⟨areaIndex (3,4,5), true, (127339/1000000)⟩, ⟨areaIndex (0,2,8), true, (32913/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [41, 26, 443, 67, 435, 48, 46], ⟨areaIndex (1,6,9), true, (31339/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [387, 11, 28, 68, 53, 417, 404], ⟨areaIndex (4,6,8), true, (204309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [388, 414, 67, 21, 44, 385], ⟨areaIndex (0,7,8), false, (309363/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [389, 415, 68, 22, 55, 419, 406], ⟨areaIndex (4,7,8), true, (62203/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [58, 28, 66, 71, 192, 418, 68], ⟨areaIndex (5,1,6), true, (216783/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [388, 13, 438, 32, 457, 22, 436], ⟨areaIndex (2,3,6), true, (62013/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [384, 15, 426, 49, 455, 41, 441], ⟨areaIndex (0,1,6), true, (19299/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 35, 416, 33, 13, 9], ⟨areaIndex (3,5,6), false, (277137/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,5,6), false, (277137/500000)⟩, ⟨areaIndex (0,1,6), true, (19299/200000)⟩, ⟨areaIndex (2,3,6), true, (62013/500000)⟩, ⟨areaIndex (5,1,6), true, (216783/1000000)⟩, ⟨areaIndex (4,7,8), true, (62203/500000)⟩, ⟨areaIndex (0,7,8), false, (309363/500000)⟩, ⟨areaIndex (4,6,8), true, (204309/1000000)⟩, ⟨areaIndex (1,6,9), true, (31339/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 36, 417, 34, 330, 11], ⟨areaIndex (4,5,6), false, (87853/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 4, 418, 19, 455, 167], ⟨areaIndex (0,3,6), true, (114793/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [12, 5, 419, 20, 14, 57], ⟨areaIndex (4,1,6), false, (305273/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 406, 35, 423, 457, 38], ⟨areaIndex (0,5,7), true, (148551/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [4, 407, 36, 424, 426, 7], ⟨areaIndex (5,1,7), true, (152817/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [70, 14, 37, 422, 465, 462, 68], ⟨areaIndex (0,2,6), true, (132303/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [17, 1, 416, 418, 457, 41, 7], ⟨areaIndex (0,6,7), true, (54739/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 410, 415, 419, 50, 203, 8], ⟨areaIndex (0,1,7), true, (26297/250000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,1,7), true, (26297/250000)⟩, ⟨areaIndex (0,6,7), true, (54739/500000)⟩, ⟨areaIndex (0,2,6), true, (132303/1000000)⟩, ⟨areaIndex (5,1,7), true, (152817/1000000)⟩, ⟨areaIndex (0,5,7), true, (148551/1000000)⟩, ⟨areaIndex (4,1,6), false, (305273/1000000)⟩, ⟨areaIndex (0,3,6), true, (114793/1000000)⟩, ⟨areaIndex (4,5,6), false, (87853/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [7, 411, 416, 420, 34, 53, 47], ⟨areaIndex (0,7,9), true, (173431/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [8, 412, 417, 421, 63, 413, 16], ⟨areaIndex (1,7,9), true, (159923/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [387, 0, 415, 420, 396, 52], ⟨areaIndex (2,7,9), false, (569347/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [388, 1, 416, 421, 23, 390], ⟨areaIndex (3,1,7), false, (570683/1000000)⟩⟩, ⟨.polynomial 47, [6, 47, 446], ⟨areaIndex (0,2,5), true, (416663/1000000)⟩⟩, ⟨.polynomial 48, [7, 6, 442], ⟨areaIndex (0,2,7), true, (334781/1000000)⟩⟩, ⟨.polynomial 79, [408, 10, 434], ⟨areaIndex (0,3,7), false, (9921/15625)⟩⟩, ⟨.polynomial 49, [45, 11, 427], ⟨areaIndex (0,4,5), true, (6941/20000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,4,5), true, (6941/20000)⟩, ⟨areaIndex (0,3,7), false, (9921/15625)⟩, ⟨areaIndex (0,2,7), true, (334781/1000000)⟩, ⟨areaIndex (0,2,5), true, (416663/1000000)⟩, ⟨areaIndex (3,1,7), false, (570683/1000000)⟩, ⟨areaIndex (2,7,9), false, (569347/1000000)⟩, ⟨areaIndex (1,7,9), true, (159923/1000000)⟩, ⟨areaIndex (0,7,9), true, (173431/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 50, [467, 457, 22], ⟨areaIndex (0,4,8), true, (390309/1000000)⟩⟩, ⟨.polynomial 51, [47, 8, 422], ⟨areaIndex (0,4,9), true, (37193/100000)⟩⟩, ⟨.polynomial 52, [11, 459, 56], ⟨areaIndex (0,7,8), true, (79511/250000)⟩⟩, ⟨.polynomial 80, [21, 447, 434], ⟨areaIndex (2,3,9), true, (155013/500000)⟩⟩, ⟨.polynomial 56, [437, 435, 27], ⟨areaIndex (3,1,9), true, (68539/200000)⟩⟩, ⟨.polynomial 0, [433, 431, 16], ⟨areaIndex (4,5,1), true, (338817/1000000)⟩⟩, ⟨.polynomial 57, [432, 427, 12], ⟨areaIndex (4,1,9), true, (345923/1000000)⟩⟩, ⟨.polynomial 3, [480, 469, 38, 219, 419], ⟨areaIndex (0,1,8), true, (57083/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,1,8), true, (57083/500000)⟩, ⟨areaIndex (4,1,9), true, (345923/1000000)⟩, ⟨areaIndex (4,5,1), true, (338817/1000000)⟩, ⟨areaIndex (3,1,9), true, (68539/200000)⟩, ⟨areaIndex (2,3,9), true, (155013/500000)⟩, ⟨areaIndex (0,7,8), true, (79511/250000)⟩, ⟨areaIndex (0,4,9), true, (37193/100000)⟩, ⟨areaIndex (0,4,8), true, (390309/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 82, [463, 460, 4, 70, 406], ⟨areaIndex (2,3,4), true, (63337/500000)⟩⟩, ⟨.polynomial 58, [391, 453, 461, 454, 14], ⟨areaIndex (2,4,6), true, (142879/1000000)⟩⟩, ⟨.polynomial 6, [486, 73, 480, 465, 416], ⟨areaIndex (0,3,8), true, (100213/1000000)⟩⟩, ⟨.polynomial 83, [421, 39, 193, 41, 449], ⟨areaIndex (0,3,4), false, (816011/1000000)⟩⟩, ⟨.polynomial 59, [41, 75, 467, 450, 418], ⟨areaIndex (3,1,8), true, (105461/1000000)⟩⟩, ⟨.polynomial 60, [43, 0, 453, 451, 41], ⟨areaIndex (3,5,8), true, (58907/500000)⟩⟩, ⟨.polynomial 61, [5, 441, 371, 454, 360], ⟨areaIndex (2,4,8), true, (149949/1000000)⟩⟩, ⟨.polynomial 12, [485, 435, 227, 449, 41], ⟨areaIndex (0,5,9), true, (27131/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,5,9), true, (27131/250000)⟩, ⟨areaIndex (2,4,8), true, (149949/1000000)⟩, ⟨areaIndex (3,5,8), true, (58907/500000)⟩, ⟨areaIndex (3,1,8), true, (105461/1000000)⟩, ⟨areaIndex (0,3,4), false, (816011/1000000)⟩, ⟨areaIndex (0,3,8), true, (100213/1000000)⟩, ⟨areaIndex (2,4,6), true, (142879/1000000)⟩, ⟨areaIndex (2,3,4), true, (63337/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 87, [28, 2, 478, 452, 426], ⟨areaIndex (5,7,8), true, (23401/250000)⟩⟩, ⟨.polynomial 14, [490, 10, 476, 470, 416], ⟨areaIndex (0,4,1), true, (5041/40000)⟩⟩, ⟨.polynomial 17, [65, 11, 477, 470, 426], ⟨areaIndex (2,1,9), true, (1493/10000)⟩⟩, ⟨.polynomial 62, [469, 17, 463, 19, 59, 486, 432], ⟨areaIndex (5,6,9), true, (35229/250000)⟩⟩, ⟨.polynomial 63, [465, 18, 57, 487, 464, 66, 433], ⟨areaIndex (6,7,9), true, (12913/125000)⟩⟩, ⟨.polynomial 64, [14, 35, 16, 488, 56, 38, 49], ⟨areaIndex (0,6,9), true, (38457/250000)⟩⟩, ⟨.polynomial 84, [31, 61, 19, 472, 479, 471, 434], ⟨areaIndex (6,7,8), true, (58171/500000)⟩⟩, ⟨.polynomial 21, [5, 57, 40, 53, 490, 461, 433], ⟨areaIndex (4,1,6), true, (135047/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (4,1,6), true, (135047/1000000)⟩, ⟨areaIndex (6,7,8), true, (58171/500000)⟩, ⟨areaIndex (0,6,9), true, (38457/250000)⟩, ⟨areaIndex (6,7,9), true, (12913/125000)⟩, ⟨areaIndex (5,6,9), true, (35229/250000)⟩, ⟨areaIndex (2,1,9), true, (1493/10000)⟩, ⟨areaIndex (0,4,1), true, (5041/40000)⟩, ⟨areaIndex (5,7,8), true, (23401/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 22, [24, 457, 453, 206, 491, 462, 52], ⟨areaIndex (0,5,6), true, (95933/500000)⟩⟩, ⟨.polynomial 85, [25, 49, 452, 39, 24, 59, 432], ⟨areaIndex (3,4,6), true, (24751/125000)⟩⟩, ⟨.polynomial 23, [67, 452, 462, 479, 475, 62, 53], ⟨areaIndex (2,3,7), true, (49951/250000)⟩⟩, ⟨.polynomial 24, [61, 453, 446, 63, 463, 3, 54], ⟨areaIndex (3,6,7), true, (143959/1000000)⟩⟩, ⟨.polynomial 67, [501, 61, 9, 495, 487, 18, 41], ⟨areaIndex (0,2,9), true, (177061/1000000)⟩⟩, ⟨.polynomial 26, [241, 49, 21, 457, 491, 455, 421], ⟨areaIndex (0,4,7), true, (105571/1000000)⟩⟩, ⟨.polynomial 68, [468, 50, 17, 458, 16, 456, 422], ⟨areaIndex (3,4,7), true, (31901/250000)⟩⟩, ⟨.polynomial 69, [507, 50, 72, 48, 34, 464, 441], ⟨areaIndex (2,1,6), true, (54821/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,1,6), true, (54821/500000)⟩, ⟨areaIndex (3,4,7), true, (31901/250000)⟩, ⟨areaIndex (0,4,7), true, (105571/1000000)⟩, ⟨areaIndex (0,2,9), true, (177061/1000000)⟩, ⟨areaIndex (3,6,7), true, (143959/1000000)⟩, ⟨areaIndex (2,3,7), true, (49951/250000)⟩, ⟨areaIndex (3,4,6), true, (24751/125000)⟩, ⟨areaIndex (0,5,6), true, (95933/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 30, [46, 41, 4], ⟨areaIndex (0,3,7), true, (36823/100000)⟩⟩, ⟨.polynomial 32, [3, 40, 454], ⟨areaIndex (0,4,9), true, (186001/500000)⟩⟩, ⟨.polynomial 33, [7, 483, 470], ⟨areaIndex (2,3,5), true, (96451/250000)⟩⟩, ⟨.polynomial 72, [485, 479, 15], ⟨areaIndex (2,5,9), true, (81729/250000)⟩⟩, ⟨.polynomial 36, [4, 481, 61], ⟨areaIndex (2,1,7), true, (82509/250000)⟩⟩, ⟨.polynomial 74, [482, 481, 16], ⟨areaIndex (2,7,9), true, (36163/125000)⟩⟩, ⟨.polynomial 88, [12, 471, 14], ⟨areaIndex (3,4,1), true, (85211/200000)⟩⟩, ⟨.polynomial 37, [8, 469, 460], ⟨areaIndex (3,4,9), true, (78401/250000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (3,4,9), true, (78401/250000)⟩, ⟨areaIndex (3,4,1), true, (85211/200000)⟩, ⟨areaIndex (2,7,9), true, (36163/125000)⟩, ⟨areaIndex (2,1,7), true, (82509/250000)⟩, ⟨areaIndex (2,5,9), true, (81729/250000)⟩, ⟨areaIndex (2,3,5), true, (96451/250000)⟩, ⟨areaIndex (0,4,9), true, (186001/500000)⟩, ⟨areaIndex (0,3,7), true, (36823/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 38, [476, 12, 459], ⟨areaIndex (3,5,6), true, (329959/1000000)⟩⟩, ⟨.polynomial 75, [465, 462, 20], ⟨areaIndex (4,6,9), true, (36163/125000)⟩⟩, ⟨.polynomial 76, [461, 25, 19], ⟨areaIndex (5,6,8), true, (151473/500000)⟩⟩, ⟨.polynomial 77, [45, 64], ⟨areaIndex (0,2,8), true, (1323/10000)⟩⟩, ⟨.polynomial 86, [473, 60], ⟨areaIndex (3,4,5), true, (63917/500000)⟩⟩, ⟨.polynomial 42, [36], ⟨areaIndex (2,3,1), true, (63337/500000)⟩⟩, ⟨.polynomial 44, [40], ⟨areaIndex (3,4,1), false, (661183/1000000)⟩⟩, ⟨.polynomial 44, [8], ⟨areaIndex (4,5,1), false, (114789/200000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (4,5,1), false, (114789/200000)⟩, ⟨areaIndex (3,4,1), false, (661183/1000000)⟩, ⟨areaIndex (2,3,1), true, (63337/500000)⟩, ⟨areaIndex (3,4,5), true, (63917/500000)⟩, ⟨areaIndex (0,2,8), true, (1323/10000)⟩, ⟨areaIndex (5,6,8), true, (151473/500000)⟩, ⟨areaIndex (4,6,9), true, (36163/125000)⟩, ⟨areaIndex (3,5,6), true, (329959/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 45, [3], ⟨areaIndex (3,5,1), false, (436083/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [462, 39, 516, 59, 57, 12, 475], ⟨areaIndex (1,6,7), true, (7967/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [462, 500, 25, 60, 39, 505, 36], ⟨areaIndex (3,6,8), true, (9873/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [39, 25, 518, 65, 510, 46, 44], ⟨areaIndex (1,6,9), true, (157037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [462, 11, 27, 66, 51, 492, 479], ⟨areaIndex (4,6,8), true, (102461/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [463, 489, 65, 20, 42, 460], ⟨areaIndex (0,7,8), false, (617959/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [464, 490, 66, 21, 53, 494, 481], ⟨areaIndex (4,7,8), true, (24909/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [56, 27, 64, 69, 267, 493, 66], ⟨areaIndex (5,1,6), true, (54303/250000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (5,1,6), true, (54303/250000)⟩, ⟨areaIndex (4,7,8), true, (24909/200000)⟩, ⟨areaIndex (0,7,8), false, (617959/1000000)⟩, ⟨areaIndex (4,6,8), true, (102461/500000)⟩, ⟨areaIndex (1,6,9), true, (157037/1000000)⟩, ⟨areaIndex (3,6,8), true, (9873/100000)⟩, ⟨areaIndex (1,6,7), true, (7967/62500)⟩, ⟨areaIndex (3,5,1), false, (436083/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [463, 13, 513, 31, 532, 21, 511], ⟨areaIndex (2,3,6), true, (124067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [459, 15, 501, 47, 530, 39, 516], ⟨areaIndex (0,1,6), true, (12063/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 34, 491, 32, 13, 9], ⟨areaIndex (3,5,6), false, (553369/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 35, 492, 33, 405, 11], ⟨areaIndex (4,5,6), false, (54811/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 4, 493, 19, 530, 242], ⟨areaIndex (0,3,6), true, (57451/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [12, 5, 494, 20, 14, 55], ⟨areaIndex (4,1,6), false, (304413/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 481, 34, 498, 532, 37], ⟨areaIndex (0,5,7), true, (148879/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [4, 482, 35, 499, 501, 7], ⟨areaIndex (5,1,7), true, (153139/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (5,1,7), true, (153139/1000000)⟩, ⟨areaIndex (0,5,7), true, (148879/1000000)⟩, ⟨areaIndex (4,1,6), false, (304413/1000000)⟩, ⟨areaIndex (0,3,6), true, (57451/500000)⟩, ⟨areaIndex (4,5,6), false, (54811/125000)⟩, ⟨areaIndex (3,5,6), false, (553369/1000000)⟩, ⟨areaIndex (0,1,6), true, (12063/125000)⟩, ⟨areaIndex (2,3,6), true, (124067/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [68, 14, 36, 497, 540, 537, 66], ⟨areaIndex (0,2,6), true, (132401/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [17, 1, 491, 493, 532, 40, 7], ⟨areaIndex (0,6,7), true, (109587/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 485, 490, 494, 48, 278, 8], ⟨areaIndex (0,1,7), true, (52613/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [7, 486, 491, 495, 33, 51, 45], ⟨areaIndex (0,7,9), true, (87007/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [8, 487, 492, 496, 61, 488, 16], ⟨areaIndex (1,7,9), true, (5007/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [462, 0, 490, 495, 471, 50], ⟨areaIndex (2,7,9), false, (569131/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [463, 1, 491, 496, 23, 465], ⟨areaIndex (3,1,7), false, (142623/250000)⟩⟩, ⟨.polynomial 47, [6, 46, 521], ⟨areaIndex (0,2,5), true, (417267/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,2,5), true, (417267/1000000)⟩, ⟨areaIndex (3,1,7), false, (142623/250000)⟩, ⟨areaIndex (2,7,9), false, (569131/1000000)⟩, ⟨areaIndex (1,7,9), true, (5007/31250)⟩, ⟨areaIndex (0,7,9), true, (87007/500000)⟩, ⟨areaIndex (0,1,7), true, (52613/500000)⟩, ⟨areaIndex (0,6,7), true, (109587/1000000)⟩, ⟨areaIndex (0,2,6), true, (132401/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 48, [7, 6, 517], ⟨areaIndex (0,2,7), true, (83747/250000)⟩⟩, ⟨.polynomial 79, [483, 10, 509], ⟨areaIndex (0,3,7), false, (79327/125000)⟩⟩, ⟨.polynomial 49, [44, 11, 502], ⟨areaIndex (0,4,5), true, (6949/20000)⟩⟩, ⟨.polynomial 50, [542, 532, 22], ⟨areaIndex (0,4,8), true, (195461/500000)⟩⟩, ⟨.polynomial 51, [46, 8, 497], ⟨areaIndex (0,4,9), true, (74517/200000)⟩⟩, ⟨.polynomial 80, [20, 521, 508], ⟨areaIndex (2,3,9), true, (310067/1000000)⟩⟩, ⟨.polynomial 56, [511, 509, 26], ⟨areaIndex (3,1,9), true, (343037/1000000)⟩⟩, ⟨.polynomial 0, [507, 505, 15], ⟨areaIndex (4,5,1), true, (339139/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (4,5,1), true, (339139/1000000)⟩, ⟨areaIndex (3,1,9), true, (343037/1000000)⟩, ⟨areaIndex (2,3,9), true, (310067/1000000)⟩, ⟨areaIndex (0,4,9), true, (74517/200000)⟩, ⟨areaIndex (0,4,8), true, (195461/500000)⟩, ⟨areaIndex (0,4,5), true, (6949/20000)⟩, ⟨areaIndex (0,3,7), false, (79327/125000)⟩, ⟨areaIndex (0,2,7), true, (83747/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 57, [506, 501, 11], ⟨areaIndex (4,1,9), true, (21639/62500)⟩⟩, ⟨.polynomial 3, [554, 543, 37, 293, 493], ⟨areaIndex (0,1,8), true, (28567/250000)⟩⟩, ⟨.polynomial 82, [537, 534, 4, 67, 480], ⟨areaIndex (2,3,4), true, (63341/500000)⟩⟩, ⟨.polynomial 58, [465, 527, 535, 528, 13], ⟨areaIndex (2,4,6), true, (142933/1000000)⟩⟩, ⟨.polynomial 6, [560, 70, 554, 539, 490], ⟨areaIndex (0,3,8), true, (20053/200000)⟩⟩, ⟨.polynomial 83, [495, 38, 267, 40, 523], ⟨areaIndex (0,3,4), false, (407567/500000)⟩⟩, ⟨.polynomial 59, [40, 72, 541, 524, 492], ⟨areaIndex (3,1,8), true, (52767/500000)⟩⟩, ⟨.polynomial 60, [42, 0, 527, 525, 40], ⟨areaIndex (3,5,8), true, (5901/50000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (3,5,8), true, (5901/50000)⟩, ⟨areaIndex (3,1,8), true, (52767/500000)⟩, ⟨areaIndex (0,3,4), false, (407567/500000)⟩, ⟨areaIndex (0,3,8), true, (20053/200000)⟩, ⟨areaIndex (2,4,6), true, (142933/1000000)⟩, ⟨areaIndex (2,3,4), true, (63341/500000)⟩, ⟨areaIndex (0,1,8), true, (28567/250000)⟩, ⟨areaIndex (4,1,9), true, (21639/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 12, [558, 508, 300, 522, 39], ⟨areaIndex (0,5,9), true, (21717/200000)⟩⟩, ⟨.polynomial 14, [562, 8, 548, 542, 488], ⟨areaIndex (0,4,1), true, (63037/500000)⟩⟩, ⟨.polynomial 17, [61, 9, 549, 542, 498], ⟨areaIndex (2,1,9), true, (74967/500000)⟩⟩, ⟨.polynomial 62, [541, 14, 535, 16, 55, 558, 504], ⟨areaIndex (5,6,9), true, (14111/100000)⟩⟩, ⟨.polynomial 63, [537, 15, 54, 559, 536, 62, 505], ⟨areaIndex (6,7,9), true, (1293/12500)⟩⟩, ⟨.polynomial 64, [12, 32, 14, 560, 53, 35, 46], ⟨areaIndex (0,6,9), true, (15419/100000)⟩⟩, ⟨.polynomial 21, [4, 53, 36, 49, 561, 532, 504], ⟨areaIndex (4,1,6), true, (33793/250000)⟩⟩, ⟨.polynomial 22, [20, 528, 524, 277, 562, 533, 48], ⟨areaIndex (0,5,6), true, (96053/500000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,5,6), true, (96053/500000)⟩, ⟨areaIndex (4,1,6), true, (33793/250000)⟩, ⟨areaIndex (0,6,9), true, (15419/100000)⟩, ⟨areaIndex (6,7,9), true, (1293/12500)⟩, ⟨areaIndex (5,6,9), true, (14111/100000)⟩, ⟨areaIndex (2,1,9), true, (74967/500000)⟩, ⟨areaIndex (0,4,1), true, (63037/500000)⟩, ⟨areaIndex (0,5,9), true, (21717/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 85, [21, 45, 523, 35, 20, 55, 503], ⟨areaIndex (3,4,6), true, (49623/250000)⟩⟩, ⟨.polynomial 23, [62, 523, 533, 550, 546, 58, 49], ⟨areaIndex (2,3,7), true, (200321/1000000)⟩⟩, ⟨.polynomial 24, [57, 524, 517, 59, 534, 3, 50], ⟨areaIndex (3,6,7), true, (36101/250000)⟩⟩, ⟨.polynomial 67, [572, 57, 8, 566, 558, 15, 37], ⟨areaIndex (0,2,9), true, (2779/15625)⟩⟩, ⟨.polynomial 26, [312, 45, 18, 528, 562, 526, 492], ⟨areaIndex (0,4,7), true, (66/625)⟩⟩, ⟨.polynomial 68, [539, 46, 14, 529, 13, 527, 493], ⟨areaIndex (3,4,7), true, (511/4000)⟩⟩, ⟨.polynomial 69, [578, 46, 67, 44, 30, 535, 512], ⟨areaIndex (2,1,6), true, (109799/1000000)⟩⟩, ⟨.polynomial 30, [42, 37, 4], ⟨areaIndex (0,3,7), true, (368893/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,3,7), true, (368893/1000000)⟩, ⟨areaIndex (2,1,6), true, (109799/1000000)⟩, ⟨areaIndex (3,4,7), true, (511/4000)⟩, ⟨areaIndex (0,4,7), true, (66/625)⟩, ⟨areaIndex (0,2,9), true, (2779/15625)⟩, ⟨areaIndex (3,6,7), true, (36101/250000)⟩, ⟨areaIndex (2,3,7), true, (200321/1000000)⟩, ⟨areaIndex (3,4,6), true, (49623/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 32, [3, 36, 525], ⟨areaIndex (0,4,9), true, (186307/500000)⟩⟩, ⟨.polynomial 33, [7, 554, 541], ⟨areaIndex (2,3,5), true, (386321/1000000)⟩⟩, ⟨.polynomial 72, [556, 550, 14], ⟨areaIndex (2,5,9), true, (32711/100000)⟩⟩, ⟨.polynomial 36, [4, 552, 57], ⟨areaIndex (2,1,7), true, (330271/1000000)⟩⟩, ⟨.polynomial 74, [553, 552, 15], ⟨areaIndex (2,7,9), true, (1809/6250)⟩⟩, ⟨.polynomial 88, [12, 542, 14], ⟨areaIndex (3,4,1), true, (53333/125000)⟩⟩, ⟨.polynomial 37, [8, 540, 531], ⟨areaIndex (3,4,9), true, (251/800)⟩⟩, ⟨.polynomial 38, [547, 12, 530], ⟨areaIndex (3,5,6), true, (82601/250000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (3,5,6), true, (82601/250000)⟩, ⟨areaIndex (3,4,9), true, (251/800)⟩, ⟨areaIndex (3,4,1), true, (53333/125000)⟩, ⟨areaIndex (2,7,9), true, (1809/6250)⟩, ⟨areaIndex (2,1,7), true, (330271/1000000)⟩, ⟨areaIndex (2,5,9), true, (32711/100000)⟩, ⟨areaIndex (2,3,5), true, (386321/1000000)⟩, ⟨areaIndex (0,4,9), true, (186307/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 75, [536, 533, 19], ⟨areaIndex (4,6,9), true, (1809/6250)⟩⟩, ⟨.polynomial 77, [40, 59], ⟨areaIndex (0,2,8), true, (132633/1000000)⟩⟩, ⟨.polynomial 86, [543, 55], ⟨areaIndex (3,4,5), true, (128081/1000000)⟩⟩, ⟨.polynomial 42, [32], ⟨areaIndex (2,3,1), true, (63341/500000)⟩⟩, ⟨.polynomial 44, [36], ⟨areaIndex (3,4,1), false, (660861/1000000)⟩⟩, ⟨.polynomial 44, [7], ⟨areaIndex (4,5,1), false, (71667/125000)⟩⟩, ⟨.polynomial 45, [3], ⟨areaIndex (3,5,1), false, (871919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [532, 35, 586, 54, 52, 11, 545], ⟨areaIndex (1,6,7), true, (15939/125000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (1,6,7), true, (15939/125000)⟩, ⟨areaIndex (3,5,1), false, (871919/1000000)⟩, ⟨areaIndex (4,5,1), false, (71667/125000)⟩, ⟨areaIndex (3,4,1), false, (660861/1000000)⟩, ⟨areaIndex (2,3,1), true, (63341/500000)⟩, ⟨areaIndex (3,4,5), true, (128081/1000000)⟩, ⟨areaIndex (0,2,8), true, (132633/1000000)⟩, ⟨areaIndex (4,6,9), true, (1809/6250)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [532, 570, 24, 55, 35, 575, 32], ⟨areaIndex (3,6,8), true, (4939/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [35, 24, 588, 60, 580, 42, 40], ⟨areaIndex (1,6,9), true, (157221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [532, 10, 26, 61, 46, 562, 549], ⟨areaIndex (4,6,8), true, (25663/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [533, 559, 60, 19, 38, 530], ⟨areaIndex (0,7,8), false, (123517/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [534, 560, 61, 20, 48, 564, 551], ⟨areaIndex (4,7,8), true, (12461/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [51, 26, 59, 64, 337, 563, 61], ⟨areaIndex (5,1,6), true, (43487/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [528, 13, 570, 42, 599, 36, 585], ⟨areaIndex (0,1,6), true, (96509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 32, 560, 30, 12, 8], ⟨areaIndex (3,5,6), false, (138213/250000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (3,5,6), false, (138213/250000)⟩, ⟨areaIndex (0,1,6), true, (96509/1000000)⟩, ⟨areaIndex (5,1,6), true, (43487/200000)⟩, ⟨areaIndex (4,7,8), true, (12461/100000)⟩, ⟨areaIndex (0,7,8), false, (123517/200000)⟩, ⟨areaIndex (4,6,8), true, (25663/125000)⟩, ⟨areaIndex (1,6,9), true, (157221/1000000)⟩, ⟨areaIndex (3,6,8), true, (4939/50000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 33, 561, 31, 474, 10], ⟨areaIndex (4,5,6), false, (437973/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 3, 562, 17, 599, 311], ⟨areaIndex (0,3,6), true, (11499/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 549, 31, 566, 600, 34], ⟨areaIndex (0,5,7), true, (149059/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [3, 550, 32, 567, 569, 5], ⟨areaIndex (5,1,7), true, (3833/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [61, 12, 33, 565, 608, 605, 59], ⟨areaIndex (0,2,6), true, (4139/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [15, 1, 559, 561, 600, 37, 6], ⟨areaIndex (0,6,7), true, (21929/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [5, 553, 558, 562, 29, 45, 40], ⟨areaIndex (0,7,9), true, (174333/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [6, 554, 559, 563, 54, 555, 13], ⟨areaIndex (1,7,9), true, (80203/500000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (1,7,9), true, (80203/500000)⟩, ⟨areaIndex (0,7,9), true, (174333/1000000)⟩, ⟨areaIndex (0,6,7), true, (21929/200000)⟩, ⟨areaIndex (0,2,6), true, (4139/31250)⟩, ⟨areaIndex (5,1,7), true, (3833/25000)⟩, ⟨areaIndex (0,5,7), true, (149059/1000000)⟩, ⟨areaIndex (0,3,6), true, (11499/100000)⟩, ⟨areaIndex (4,5,6), false, (437973/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [529, 0, 557, 562, 538, 45], ⟨areaIndex (2,7,9), false, (569029/1000000)⟩⟩, ⟨.polynomial 48, [4, 3, 582], ⟨areaIndex (0,2,7), true, (335093/1000000)⟩⟩, ⟨.polynomial 79, [548, 7, 574], ⟨areaIndex (0,3,7), false, (158609/250000)⟩⟩, ⟨.polynomial 49, [38, 8, 567], ⟨areaIndex (0,4,5), true, (347659/1000000)⟩⟩, ⟨.polynomial 50, [607, 597, 17], ⟨areaIndex (0,4,8), true, (48913/125000)⟩⟩, ⟨.polynomial 51, [40, 6, 562], ⟨areaIndex (0,4,9), true, (372933/1000000)⟩⟩, ⟨.polynomial 56, [575, 573, 20], ⟨areaIndex (3,1,9), true, (343221/1000000)⟩⟩, ⟨.polynomial 0, [571, 569, 11], ⟨areaIndex (4,5,1), true, (8483/25000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (4,5,1), true, (8483/25000)⟩, ⟨areaIndex (3,1,9), true, (343221/1000000)⟩, ⟨areaIndex (0,4,9), true, (372933/1000000)⟩, ⟨areaIndex (0,4,8), true, (48913/125000)⟩, ⟨areaIndex (0,4,5), true, (347659/1000000)⟩, ⟨areaIndex (0,3,7), false, (158609/250000)⟩, ⟨areaIndex (0,2,7), true, (335093/1000000)⟩, ⟨areaIndex (2,7,9), false, (569029/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 57, [570, 565, 8], ⟨areaIndex (4,1,9), true, (173203/500000)⟩⟩, ⟨.polynomial 3, [618, 607, 31, 357, 557], ⟨areaIndex (0,1,8), true, (1429/12500)⟩⟩, ⟨.polynomial 58, [528, 590, 598, 591, 9], ⟨areaIndex (2,4,6), true, (142959/1000000)⟩⟩, ⟨.polynomial 6, [623, 59, 617, 602, 553], ⟨areaIndex (0,3,8), true, (10029/100000)⟩⟩, ⟨.polynomial 83, [558, 31, 330, 33, 586], ⟨areaIndex (0,3,4), false, (814689/1000000)⟩⟩, ⟨.polynomial 59, [33, 61, 604, 587, 555], ⟨areaIndex (3,1,8), true, (10557/100000)⟩⟩, ⟨.polynomial 60, [35, 0, 590, 588, 33], ⟨areaIndex (3,5,8), true, (118123/1000000)⟩⟩, ⟨.polynomial 12, [621, 571, 363, 585, 32], ⟨areaIndex (0,5,9), true, (13577/125000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,5,9), true, (13577/125000)⟩, ⟨areaIndex (3,5,8), true, (118123/1000000)⟩, ⟨areaIndex (3,1,8), true, (10557/100000)⟩, ⟨areaIndex (0,3,4), false, (814689/1000000)⟩, ⟨areaIndex (0,3,8), true, (10029/100000)⟩, ⟨areaIndex (2,4,6), true, (142959/1000000)⟩, ⟨areaIndex (0,1,8), true, (1429/12500)⟩, ⟨areaIndex (4,1,9), true, (173203/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 14, [625, 7, 611, 605, 551], ⟨areaIndex (0,4,1), true, (15763/125000)⟩⟩, ⟨.polynomial 17, [53, 8, 612, 605, 561], ⟨areaIndex (2,1,9), true, (150301/1000000)⟩⟩, ⟨.polynomial 62, [604, 12, 598, 14, 47, 621, 567], ⟨areaIndex (5,6,9), true, (35303/250000)⟩⟩, ⟨.polynomial 63, [600, 13, 46, 622, 599, 54, 568], ⟨areaIndex (6,7,9), true, (103509/1000000)⟩⟩, ⟨.polynomial 64, [11, 26, 13, 623, 45, 29, 39], ⟨areaIndex (0,6,9), true, (154393/1000000)⟩⟩, ⟨.polynomial 21, [4, 45, 30, 42, 624, 595, 567], ⟨areaIndex (4,1,6), true, (5411/40000)⟩⟩, ⟨.polynomial 22, [18, 591, 587, 340, 625, 596, 41], ⟨areaIndex (0,5,6), true, (192229/1000000)⟩⟩, ⟨.polynomial 85, [19, 38, 586, 29, 18, 47, 566], ⟨areaIndex (3,4,6), true, (24861/125000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (3,4,6), true, (24861/125000)⟩, ⟨areaIndex (0,5,6), true, (192229/1000000)⟩, ⟨areaIndex (4,1,6), true, (5411/40000)⟩, ⟨areaIndex (0,6,9), true, (154393/1000000)⟩, ⟨areaIndex (6,7,9), true, (103509/1000000)⟩, ⟨areaIndex (5,6,9), true, (35303/250000)⟩, ⟨areaIndex (2,1,9), true, (150301/1000000)⟩, ⟨areaIndex (0,4,1), true, (15763/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 23, [54, 586, 596, 613, 609, 50, 42], ⟨areaIndex (2,3,7), true, (200717/1000000)⟩⟩, ⟨.polynomial 24, [49, 587, 580, 51, 597, 3, 43], ⟨areaIndex (3,6,7), true, (28949/200000)⟩⟩, ⟨.polynomial 26, [374, 37, 16, 590, 624, 588, 554], ⟨areaIndex (0,4,7), true, (52807/500000)⟩⟩, ⟨.polynomial 68, [601, 38, 13, 591, 12, 589, 555], ⟨areaIndex (3,4,7), true, (127819/1000000)⟩⟩, ⟨.polynomial 30, [34, 30, 2], ⟨areaIndex (0,3,7), true, (18469/50000)⟩⟩, ⟨.polynomial 32, [2, 30, 586], ⟨areaIndex (0,4,9), true, (372947/1000000)⟩⟩, ⟨.polynomial 33, [5, 615, 602], ⟨areaIndex (2,3,5), true, (386717/1000000)⟩⟩, ⟨.polynomial 72, [617, 611, 12], ⟨areaIndex (2,5,9), true, (81803/250000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (2,5,9), true, (81803/250000)⟩, ⟨areaIndex (2,3,5), true, (386717/1000000)⟩, ⟨areaIndex (0,4,9), true, (372947/1000000)⟩, ⟨areaIndex (0,3,7), true, (18469/50000)⟩, ⟨areaIndex (3,4,7), true, (127819/1000000)⟩, ⟨areaIndex (0,4,7), true, (52807/500000)⟩, ⟨areaIndex (3,6,7), true, (28949/200000)⟩, ⟨areaIndex (2,3,7), true, (200717/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 74, [613, 612, 12], ⟨areaIndex (2,7,9), true, (289509/1000000)⟩⟩, ⟨.polynomial 88, [9, 602, 11], ⟨areaIndex (3,4,1), true, (427163/1000000)⟩⟩, ⟨.polynomial 37, [6, 600, 591], ⟨areaIndex (3,4,9), true, (313819/1000000)⟩⟩, ⟨.polynomial 38, [607, 9, 590], ⟨areaIndex (3,5,6), true, (66149/200000)⟩⟩, ⟨.polynomial 75, [596, 593, 16], ⟨areaIndex (4,6,9), true, (289509/1000000)⟩⟩, ⟨.polynomial 77, [35, 49], ⟨areaIndex (0,2,8), true, (132797/1000000)⟩⟩, ⟨.polynomial 86, [603, 46], ⟨areaIndex (3,4,5), true, (64111/500000)⟩⟩, ⟨.polynomial 44, [31], ⟨areaIndex (3,4,1), false, (16517/25000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,4,1), false, (16517/25000)⟩, ⟨areaIndex (3,4,5), true, (64111/500000)⟩, ⟨areaIndex (0,2,8), true, (132797/1000000)⟩, ⟨areaIndex (4,6,9), true, (289509/1000000)⟩, ⟨areaIndex (3,5,6), true, (66149/200000)⟩, ⟨areaIndex (3,4,9), true, (313819/1000000)⟩, ⟨areaIndex (3,4,1), true, (427163/1000000)⟩, ⟨areaIndex (2,7,9), true, (289509/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 44, [6], ⟨areaIndex (4,5,1), false, (572837/1000000)⟩⟩, ⟨.polynomial 45, [2], ⟨areaIndex (3,5,1), false, (435889/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [590, 628, 19, 45, 30, 633, 27], ⟨areaIndex (3,6,8), true, (19761/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [30, 19, 646, 49, 638, 36, 34], ⟨areaIndex (1,6,9), true, (15733/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [590, 8, 21, 50, 39, 620, 607], ⟨areaIndex (4,6,8), true, (41113/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [591, 617, 50, 16, 40, 621, 608], ⟨areaIndex (4,7,8), true, (124651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [43, 20, 48, 52, 394, 620, 50], ⟨areaIndex (5,1,6), true, (217559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [585, 10, 627, 36, 656, 30, 642], ⟨areaIndex (0,1,6), true, (1508/15625)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (0,1,6), true, (1508/15625)⟩, ⟨areaIndex (5,1,6), true, (217559/1000000)⟩, ⟨areaIndex (4,7,8), true, (124651/1000000)⟩, ⟨areaIndex (4,6,8), true, (41113/200000)⟩, ⟨areaIndex (1,6,9), true, (15733/100000)⟩, ⟨areaIndex (3,6,8), true, (19761/200000)⟩, ⟨areaIndex (3,5,1), false, (435889/500000)⟩, ⟨areaIndex (4,5,1), false, (572837/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [8, 26, 617, 24, 9, 6], ⟨areaIndex (3,5,6), false, (552517/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 27, 618, 25, 531, 8], ⟨areaIndex (4,5,6), false, (437567/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [8, 3, 619, 14, 656, 368], ⟨areaIndex (0,3,6), true, (2301/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 606, 25, 623, 657, 28], ⟨areaIndex (0,5,7), true, (14917/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [3, 607, 26, 624, 626, 5], ⟨areaIndex (5,1,7), true, (76717/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [12, 0, 615, 617, 656, 30, 5], ⟨areaIndex (0,6,7), true, (109679/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [4, 609, 614, 618, 24, 38, 33], ⟨areaIndex (0,7,9), true, (87263/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [5, 610, 615, 619, 46, 611, 11], ⟨areaIndex (1,7,9), true, (160531/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (1,7,9), true, (160531/1000000)⟩, ⟨areaIndex (0,7,9), true, (87263/500000)⟩, ⟨areaIndex (0,6,7), true, (109679/1000000)⟩, ⟨areaIndex (5,1,7), true, (76717/500000)⟩, ⟨areaIndex (0,5,7), true, (14917/100000)⟩, ⟨areaIndex (0,3,6), true, (2301/20000)⟩, ⟨areaIndex (4,5,6), false, (437567/1000000)⟩, ⟨areaIndex (3,5,6), false, (552517/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [585, 0, 613, 618, 594, 38], ⟨areaIndex (2,7,9), false, (568969/1000000)⟩⟩, ⟨.polynomial 79, [603, 5, 629], ⟨areaIndex (0,3,7), false, (25373/40000)⟩⟩, ⟨.polynomial 49, [31, 6, 622], ⟨areaIndex (0,4,5), true, (43473/125000)⟩⟩, ⟨.polynomial 50, [662, 652, 14], ⟨areaIndex (0,4,8), true, (78313/200000)⟩⟩, ⟨.polynomial 51, [33, 5, 617], ⟨areaIndex (0,4,9), true, (18657/50000)⟩⟩, ⟨.polynomial 56, [630, 628, 17], ⟨areaIndex (3,1,9), true, (34333/100000)⟩⟩, ⟨.polynomial 0, [626, 624, 9], ⟨areaIndex (4,5,1), true, (169717/500000)⟩⟩, ⟨.polynomial 57, [625, 620, 7], ⟨areaIndex (4,1,9), true, (346531/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (4,1,9), true, (346531/1000000)⟩, ⟨areaIndex (4,5,1), true, (169717/500000)⟩, ⟨areaIndex (3,1,9), true, (34333/100000)⟩, ⟨areaIndex (0,4,9), true, (18657/50000)⟩, ⟨areaIndex (0,4,8), true, (78313/200000)⟩, ⟨areaIndex (0,4,5), true, (43473/125000)⟩, ⟨areaIndex (0,3,7), false, (25373/40000)⟩, ⟨areaIndex (2,7,9), false, (568969/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 3, [673, 662, 26, 412, 612], ⟨areaIndex (0,1,8), true, (22869/200000)⟩⟩, ⟨.polynomial 58, [583, 645, 653, 646, 8], ⟨areaIndex (2,4,6), true, (71487/500000)⟩⟩, ⟨.polynomial 83, [612, 26, 384, 27, 640], ⟨areaIndex (0,3,4), false, (814439/1000000)⟩⟩, ⟨.polynomial 12, [673, 623, 415, 637, 25], ⟨areaIndex (0,5,9), true, (108633/1000000)⟩⟩, ⟨.polynomial 14, [677, 4, 663, 657, 603], ⟨areaIndex (0,4,1), true, (31531/250000)⟩⟩, ⟨.polynomial 62, [655, 8, 649, 10, 37, 672, 618], ⟨areaIndex (5,6,9), true, (14127/100000)⟩⟩, ⟨.polynomial 63, [651, 9, 37, 673, 650, 43, 619], ⟨areaIndex (6,7,9), true, (25887/250000)⟩⟩, ⟨.polynomial 64, [7, 20, 9, 674, 36, 23, 31], ⟨areaIndex (0,6,9), true, (30903/200000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (0,6,9), true, (30903/200000)⟩, ⟨areaIndex (6,7,9), true, (25887/250000)⟩, ⟨areaIndex (5,6,9), true, (14127/100000)⟩, ⟨areaIndex (0,4,1), true, (31531/250000)⟩, ⟨areaIndex (0,5,9), true, (108633/1000000)⟩, ⟨areaIndex (0,3,4), false, (814439/1000000)⟩, ⟨areaIndex (2,4,6), true, (71487/500000)⟩, ⟨areaIndex (0,1,8), true, (22869/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 21, [3, 36, 24, 33, 675, 646, 618], ⟨areaIndex (4,1,6), true, (33837/250000)⟩⟩, ⟨.polynomial 22, [14, 642, 638, 391, 676, 647, 33], ⟨areaIndex (0,5,6), true, (192299/1000000)⟩⟩, ⟨.polynomial 85, [15, 31, 637, 23, 14, 38, 617], ⟨areaIndex (3,4,6), true, (199169/1000000)⟩⟩, ⟨.polynomial 23, [44, 637, 647, 664, 660, 41, 34], ⟨areaIndex (2,3,7), true, (201037/1000000)⟩⟩, ⟨.polynomial 24, [40, 638, 631, 42, 648, 3, 35], ⟨areaIndex (3,6,7), true, (145019/1000000)⟩⟩, ⟨.polynomial 26, [425, 31, 12, 641, 675, 639, 605], ⟨areaIndex (0,4,7), true, (52811/500000)⟩⟩, ⟨.polynomial 32, [0, 23, 635], ⟨areaIndex (0,4,9), true, (93287/250000)⟩⟩, ⟨.polynomial 33, [3, 664, 651], ⟨areaIndex (2,3,5), true, (387037/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (2,3,5), true, (387037/1000000)⟩, ⟨areaIndex (0,4,9), true, (93287/250000)⟩, ⟨areaIndex (0,4,7), true, (52811/500000)⟩, ⟨areaIndex (3,6,7), true, (145019/1000000)⟩, ⟨areaIndex (2,3,7), true, (201037/1000000)⟩, ⟨areaIndex (3,4,6), true, (199169/1000000)⟩, ⟨areaIndex (0,5,6), true, (192299/1000000)⟩, ⟨areaIndex (4,1,6), true, (33837/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 72, [666, 660, 10], ⟨areaIndex (2,5,9), true, (32727/100000)⟩⟩, ⟨.polynomial 88, [6, 650, 8], ⟨areaIndex (3,4,1), true, (427517/1000000)⟩⟩, ⟨.polynomial 38, [654, 5, 637], ⟨areaIndex (3,5,6), true, (331019/1000000)⟩⟩, ⟨.polynomial 75, [643, 640, 12], ⟨areaIndex (4,6,9), true, (72387/250000)⟩⟩, ⟨.polynomial 86, [649, 35], ⟨areaIndex (3,4,5), true, (128313/1000000)⟩⟩, ⟨.polynomial 44, [22], ⟨areaIndex (3,4,1), false, (330283/500000)⟩⟩, ⟨.polynomial 44, [4], ⟨areaIndex (4,5,1), false, (572483/1000000)⟩⟩, ⟨.polynomial 45, [2], ⟨areaIndex (3,5,1), false, (871687/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (3,5,1), false, (871687/1000000)⟩, ⟨areaIndex (4,5,1), false, (572483/1000000)⟩, ⟨areaIndex (3,4,1), false, (330283/500000)⟩, ⟨areaIndex (3,4,5), true, (128313/1000000)⟩, ⟨areaIndex (4,6,9), true, (72387/250000)⟩, ⟨areaIndex (3,5,6), true, (331019/1000000)⟩, ⟨areaIndex (3,4,1), true, (427517/1000000)⟩, ⟨areaIndex (2,5,9), true, (32727/100000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [21, 13, 691, 37, 683, 26, 24], ⟨areaIndex (1,6,9), true, (157399/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [635, 6, 15, 38, 29, 665, 652], ⟨areaIndex (4,6,8), true, (51439/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [32, 13, 36, 39, 438, 664, 37], ⟨areaIndex (5,1,6), true, (108817/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [629, 7, 671, 25, 700, 22, 686], ⟨areaIndex (0,1,6), true, (48257/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [6, 19, 661, 17, 7, 4], ⟨areaIndex (3,5,6), false, (552293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [7, 20, 662, 18, 575, 6], ⟨areaIndex (4,5,6), false, (437283/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [1, 649, 17, 666, 700, 20], ⟨areaIndex (0,5,7), true, (74621/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [2, 650, 18, 667, 669, 4], ⟨areaIndex (5,1,7), true, (153509/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (5,1,7), true, (153509/1000000)⟩, ⟨areaIndex (0,5,7), true, (74621/500000)⟩, ⟨areaIndex (4,5,6), false, (437283/1000000)⟩, ⟨areaIndex (3,5,6), false, (552293/1000000)⟩, ⟨areaIndex (0,1,6), true, (48257/500000)⟩, ⟨areaIndex (5,1,6), true, (108817/500000)⟩, ⟨areaIndex (4,6,8), true, (51439/250000)⟩, ⟨areaIndex (1,6,9), true, (157399/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [2, 651, 656, 660, 17, 28, 24], ⟨areaIndex (0,7,9), true, (174647/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [3, 652, 657, 661, 33, 653, 8], ⟨areaIndex (1,7,9), true, (20077/125000)⟩⟩, ⟨.polynomial 49, [20, 3, 662], ⟨areaIndex (0,4,5), true, (43483/125000)⟩⟩, ⟨.polynomial 50, [702, 692, 9], ⟨areaIndex (0,4,8), true, (97939/250000)⟩⟩, ⟨.polynomial 51, [22, 3, 657], ⟨areaIndex (0,4,9), true, (373269/1000000)⟩⟩, ⟨.polynomial 0, [665, 663, 5], ⟨areaIndex (4,5,1), true, (339509/1000000)⟩⟩, ⟨.polynomial 57, [664, 659, 4], ⟨areaIndex (4,1,9), true, (43327/125000)⟩⟩, ⟨.polynomial 14, [712, 0, 698, 692, 638], ⟨areaIndex (0,4,1), true, (63069/500000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (0,4,1), true, (63069/500000)⟩, ⟨areaIndex (4,1,9), true, (43327/125000)⟩, ⟨areaIndex (4,5,1), true, (339509/1000000)⟩, ⟨areaIndex (0,4,9), true, (373269/1000000)⟩, ⟨areaIndex (0,4,8), true, (97939/250000)⟩, ⟨areaIndex (0,4,5), true, (43483/125000)⟩, ⟨areaIndex (1,7,9), true, (20077/125000)⟩, ⟨areaIndex (0,7,9), true, (174647/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 62, [690, 3, 684, 5, 23, 707, 653], ⟨areaIndex (5,6,9), true, (70653/500000)⟩⟩, ⟨.polynomial 21, [1, 22, 13, 20, 708, 679, 651], ⟨areaIndex (4,1,6), true, (135403/1000000)⟩⟩, ⟨.polynomial 23, [26, 668, 678, 695, 691, 24, 19], ⟨areaIndex (2,3,7), true, (201271/1000000)⟩⟩, ⟨.polynomial 24, [24, 669, 662, 25, 679, 1, 20], ⟨areaIndex (3,6,7), true, (7261/50000)⟩⟩, ⟨.polynomial 33, [1, 693, 680], ⟨areaIndex (2,3,5), true, (387271/1000000)⟩⟩, ⟨.polynomial 72, [695, 689, 4], ⟨areaIndex (2,5,9), true, (163653/500000)⟩⟩, ⟨.polynomial 38, [682, 2, 665], ⟨areaIndex (3,5,6), true, (16561/50000)⟩⟩, ⟨.polynomial 44, [9], ⟨areaIndex (3,4,1), false, (660491/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (3,4,1), false, (660491/1000000)⟩, ⟨areaIndex (3,5,6), true, (16561/50000)⟩, ⟨areaIndex (2,5,9), true, (163653/500000)⟩, ⟨areaIndex (2,3,5), true, (387271/1000000)⟩, ⟨areaIndex (3,6,7), true, (7261/50000)⟩, ⟨areaIndex (2,3,7), true, (201271/1000000)⟩, ⟨areaIndex (4,1,6), true, (135403/1000000)⟩, ⟨areaIndex (5,6,9), true, (70653/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-97939/250000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-387271/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-163653/500000),[])]
def factor6 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-43327/125000),[])]
def factor8 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-16561/50000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation22
def factor22 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((660491/1000000),[])]
def factor29 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2]),(-1,[4])]
def factor32 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,5), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (97939/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((97939/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,8), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (387271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((387271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,9), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (163653/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((163653/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (43327/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((43327/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,6), true, (16561/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((16561/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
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
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (660491/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((660491/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((64027/500000),(3549/6250)), ((17401/125000),(476223/1000000)), ((262069/500000),(107599/125000)), ((496999/1000000),(159223/200000)), ((522837/1000000),(107599/125000)), ((496999/1000000),(159223/200000)), ((229867/1000000),(4257/8000)), ((220939/1000000),(37231/62500)), ((456341/1000000),(770447/1000000)), ((293383/500000),(424513/500000)), ((361431/500000),1), ((64027/500000),(51957/125000)), ((17401/125000),(59647/125000)), ((838549/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(61153/125000)), ((63847/125000),(220/251)), ((476959/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(10786/15625)), ((43301/200000),(690307/1000000)), ((383893/1000000),(220/251)), ((258709/500000),(220/251)), ((10962/15625),1), ((31/251),(484739/1000000)), ((31/251),(253063/500000)), ((731143/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(446507/1000000)⟩, ⟨1,3,true,(476959/1000000)⟩, ⟨1,11,false,(484739/1000000)⟩, ⟨2,10,true,(10962/15625)⟩, ⟨3,1,false,(61153/125000)⟩, ⟨3,2,true,(63847/125000)⟩, ⟨4,12,false,(253063/500000)⟩, ⟨4,13,true,(731143/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(61153/125000)), ((63847/125000),(220/251)), ((476959/1000000),(220/251)), ((246937/500000),(220/251)), ((23343/55000),(417093/500000)), ((43301/200000),(21811/40000)), ((43301/200000),(690307/1000000)), ((383893/1000000),(156699/200000)), ((134397/250000),(220/251)), ((10962/15625),1), ((31/251),(484739/1000000)), ((31/251),(253063/500000)), ((777523/1000000),1)]
def cutGroup1 : List Cut := [⟨5,4,true,(436687/1000000)⟩, ⟨6,4,true,(246937/500000)⟩, ⟨7,5,false,(417093/500000)⟩, ⟨7,13,true,(777523/1000000)⟩, ⟨8,9,true,(134397/250000)⟩, ⟨9,6,false,(16589/25000)⟩, ⟨10,8,false,(156699/200000)⟩, ⟨11,6,false,(21811/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((6543/50000),(61153/125000)), ((63847/125000),(43457/50000)), ((476959/1000000),(417093/500000)), ((246937/500000),(43457/50000)), ((476959/1000000),(417093/500000)), ((43301/200000),(21811/40000)), ((43301/200000),(323331/500000)), ((415611/1000000),(156699/200000)), ((134397/250000),(220/251)), ((10962/15625),1), ((31/251),(484739/1000000)), ((6543/50000),(253063/500000)), ((777523/1000000),1)]
def cutGroup2 : List Cut := [⟨12,7,false,(323331/500000)⟩, ⟨13,8,true,(415611/1000000)⟩, ⟨14,3,false,(417093/500000)⟩, ⟨14,5,true,(476959/1000000)⟩, ⟨15,2,false,(43457/50000)⟩, ⟨16,4,false,(43457/50000)⟩, ⟨17,12,true,(6543/50000)⟩, ⟨18,1,true,(6543/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((7873/62500),(571991/1000000)), ((26263/200000),(61153/125000)), ((63847/125000),(43457/50000)), ((49113/100000),(417093/500000)), ((246937/500000),(43457/50000)), ((476959/1000000),(417093/500000)), ((43301/200000),(21811/40000)), ((43301/200000),(306511/500000)), ((1059/2500),(156699/200000)), ((134397/250000),(220/251)), ((10962/15625),1), ((31/251),(44243/100000)), ((6543/50000),(253063/500000)), ((777523/1000000),1)]
def cutGroup3 : List Cut := [⟨19,8,true,(419561/1000000)⟩, ⟨20,0,false,(571991/1000000)⟩, ⟨21,8,true,(1059/2500)⟩, ⟨22,7,false,(306511/500000)⟩, ⟨23,0,true,(7873/62500)⟩, ⟨24,1,true,(26263/200000)⟩, ⟨1,3,true,(49113/100000)⟩, ⟨1,11,false,(44243/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((7873/62500),(571991/1000000)), ((26263/200000),(481869/1000000)), ((259293/500000),(868671/1000000)), ((49113/100000),(417093/500000)), ((513019/1000000),(43457/50000)), ((476959/1000000),(417093/500000)), ((43301/200000),(21811/40000)), ((43301/200000),(306511/500000)), ((1059/2500),(156699/200000)), ((134397/250000),(220/251)), ((710741/1000000),1), ((63023/500000),(44243/100000)), ((26263/200000),(97399/200000)), ((777523/1000000),1)]
def cutGroup4 : List Cut := [⟨2,10,true,(710741/1000000)⟩, ⟨25,12,true,(26263/200000)⟩, ⟨26,11,true,(63023/500000)⟩, ⟨3,1,false,(481869/1000000)⟩, ⟨3,2,true,(259293/500000)⟩, ⟨4,12,false,(97399/200000)⟩, ⟨27,2,false,(868671/1000000)⟩, ⟨6,4,true,(513019/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((7873/62500),(571991/1000000)), ((26263/200000),(481869/1000000)), ((259293/500000),(868671/1000000)), ((49113/100000),(207717/250000)), ((513019/1000000),(43457/50000)), ((476959/1000000),(201853/250000)), ((44863/200000),(537739/1000000)), ((27373/125000),(306511/500000)), ((1059/2500),(776083/1000000)), ((575961/1000000),(220/251)), ((710741/1000000),1), ((63023/500000),(44243/100000)), ((26263/200000),(97399/200000)), ((165087/200000),1)]
def cutGroup5 : List Cut := [⟨28,3,false,(207717/250000)⟩, ⟨7,5,false,(201853/250000)⟩, ⟨7,13,true,(165087/200000)⟩, ⟨8,9,true,(575961/1000000)⟩, ⟨29,7,true,(27373/125000)⟩, ⟨30,6,true,(44863/200000)⟩, ⟨10,8,false,(776083/1000000)⟩, ⟨11,6,false,(537739/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((63063/500000),(571991/1000000)), ((26263/200000),(481869/1000000)), ((259293/500000),(431747/500000)), ((49113/100000),(201853/250000)), ((513019/1000000),(431747/500000)), ((49113/100000),(201853/250000)), ((44863/200000),(537739/1000000)), ((27373/125000),(306511/500000)), ((444161/1000000),(776083/1000000)), ((575961/1000000),(220/251)), ((710741/1000000),1), ((63063/500000),(44243/100000)), ((26263/200000),(97399/200000)), ((165087/200000),1)]
def cutGroup6 : List Cut := [⟨13,8,true,(444161/1000000)⟩, ⟨14,3,false,(201853/250000)⟩, ⟨14,5,true,(49113/100000)⟩, ⟨31,4,false,(868671/1000000)⟩, ⟨32,0,true,(63063/500000)⟩, ⟨33,11,true,(63063/500000)⟩, ⟨15,2,false,(431747/500000)⟩, ⟨16,4,false,(431747/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((5117/40000),(569193/1000000)), ((136867/1000000),(481869/1000000)), ((259293/500000),(431747/500000)), ((496999/1000000),(201853/250000)), ((513019/1000000),(431747/500000)), ((49113/100000),(201853/250000)), ((44863/200000),(537739/1000000)), ((27373/125000),(600897/1000000)), ((44921/100000),(776083/1000000)), ((575961/1000000),(220/251)), ((710741/1000000),1), ((63063/500000),(44243/100000)), ((68253/500000),(97399/200000)), ((165087/200000),1)]
def cutGroup7 : List Cut := [⟨17,12,true,(68253/500000)⟩, ⟨18,1,true,(68253/500000)⟩, ⟨20,0,false,(569193/1000000)⟩, ⟨21,8,true,(44921/100000)⟩, ⟨22,7,false,(600897/1000000)⟩, ⟨23,0,true,(5117/40000)⟩, ⟨24,1,true,(136867/1000000)⟩, ⟨1,3,true,(496999/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((5117/40000),(569193/1000000)), ((136867/1000000),(476223/1000000)), ((262069/500000),(10789/12500)), ((496999/1000000),(201853/250000)), ((513019/1000000),(431747/500000)), ((49113/100000),(201853/250000)), ((44863/200000),(537739/1000000)), ((27373/125000),(600897/1000000)), ((44921/100000),(776083/1000000)), ((575961/1000000),(220/251)), ((361431/500000),1), ((31997/250000),(51957/125000)), ((136867/1000000),(59647/125000)), ((165087/200000),1)]
def cutGroup8 : List Cut := [⟨1,11,false,(51957/125000)⟩, ⟨2,10,true,(361431/500000)⟩, ⟨25,12,true,(136867/1000000)⟩, ⟨26,11,true,(31997/250000)⟩, ⟨3,1,false,(476223/1000000)⟩, ⟨3,2,true,(262069/500000)⟩, ⟨4,12,false,(59647/125000)⟩, ⟨27,2,false,(10789/12500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((5117/40000),(569193/1000000)), ((136867/1000000),(476223/1000000)), ((262069/500000),(10789/12500)), ((496999/1000000),(201853/250000)), ((522837/1000000),(431747/500000)), ((49113/100000),(159223/200000)), ((229867/1000000),(537739/1000000)), ((220939/1000000),(600897/1000000)), ((44921/100000),(770447/1000000)), ((293383/500000),(218003/250000)), ((361431/500000),1), ((31997/250000),(51957/125000)), ((136867/1000000),(59647/125000)), ((838549/1000000),1)]
def cutGroup9 : List Cut := [⟨6,4,true,(522837/1000000)⟩, ⟨7,5,false,(159223/200000)⟩, ⟨7,13,true,(838549/1000000)⟩, ⟨34,9,false,(218003/250000)⟩, ⟨8,9,true,(293383/500000)⟩, ⟨29,7,true,(220939/1000000)⟩, ⟨30,6,true,(229867/1000000)⟩, ⟨10,8,false,(770447/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((64027/500000),(569193/1000000)), ((136867/1000000),(476223/1000000)), ((262069/500000),(10789/12500)), ((496999/1000000),(159223/200000)), ((522837/1000000),(10789/12500)), ((496999/1000000),(159223/200000)), ((229867/1000000),(4257/8000)), ((220939/1000000),(600897/1000000)), ((456341/1000000),(770447/1000000)), ((293383/500000),(424513/500000)), ((361431/500000),1), ((64027/500000),(51957/125000)), ((136867/1000000),(59647/125000)), ((838549/1000000),1)]
def cutGroup10 : List Cut := [⟨35,9,false,(424513/500000)⟩, ⟨11,6,false,(4257/8000)⟩, ⟨13,8,true,(456341/1000000)⟩, ⟨14,3,false,(159223/200000)⟩, ⟨14,5,true,(496999/1000000)⟩, ⟨31,4,false,(10789/12500)⟩, ⟨32,0,true,(64027/500000)⟩, ⟨33,11,true,(64027/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨15,2,false,(107599/125000)⟩, ⟨16,4,false,(107599/125000)⟩, ⟨17,12,true,(17401/125000)⟩, ⟨18,1,true,(17401/125000)⟩, ⟨20,0,false,(3549/6250)⟩, ⟨22,7,false,(37231/62500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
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
  exact coordinate_bounds p hbox hs hstate79


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-67262127307/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((59828184827/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-20782171239/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((19802536277/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((90911473543/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-47859461039/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((17183188723/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2242340853/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((21012059151/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((547625031/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-37422559113/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-71066673/976562500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((35729959481/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,0,3) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,0,4) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,8,5) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb18 := (Bracket.fact (0,4,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 9 1 true
            [(1,[5, 12]), (-1,[2, 5]), (1,[2, 13])] ((5235431497/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 3) (W 9) (W 1) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (20514647611/25000000000)⟩, ⟨areaIndex (4,1,9), false, (503001/1000000)⟩, ⟨areaIndex (4,5,1), false, (503001/1000000)⟩, ⟨areaIndex (3,1,9), false, (5235431497/7812500000)⟩, ⟨areaIndex (3,5,1), false, (107599/125000)⟩, ⟨areaIndex (3,4,1), false, (159223/200000)⟩, ⟨areaIndex (2,1,9), false, (95396339519/200000000000)⟩, ⟨areaIndex (2,4,9), false, (107599/125000)⟩, ⟨areaIndex (2,4,1), false, (159223/200000)⟩, ⟨areaIndex (2,4,5), false, (670128770629/1000000000000)⟩, ⟨areaIndex (2,3,5), false, (45099/62500)⟩, ⟨areaIndex (0,5,8), false, (435973/500000)⟩, ⟨areaIndex (0,4,9), false, (20514647611/25000000000)⟩, ⟨areaIndex (0,4,8), false, (668061/1000000)⟩, ⟨areaIndex (0,3,5), false, (107599/125000)⟩, ⟨areaIndex (0,3,4), false, (3821686469/5000000000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (27061992213/40000000000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,9), true, (38423687197/125000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (496999/1000000)⟩, ⟨areaIndex (3,4,5), true, (17401/125000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (14591591149/125000000000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (329871229371/1000000000000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,1), true, (496999/1000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (20514647611/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((20514647611/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (503001/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((503001/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (503001/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((503001/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (5235431497/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((5235431497/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (107599/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((107599/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (159223/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((159223/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (95396339519/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((95396339519/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (107599/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((107599/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (159223/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((159223/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (670128770629/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((670128770629/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (45099/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((45099/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (435973/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((435973/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (20514647611/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((20514647611/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (668061/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((668061/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (107599/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((107599/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (3821686469/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((3821686469/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (27061992213/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((27061992213/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (38423687197/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-38423687197/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (496999/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-496999/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (17401/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-17401/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (14591591149/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-14591591149/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (329871229371/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-329871229371/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (496999/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-496999/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 2 6 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 4 8 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 5 7 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 1 9 0 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 4 1 2 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 5 6 4 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.supportPent (9,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.1
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.2
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (9,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 26, 24], ⟨areaIndex (5,1,7), false, (317001/1000000)⟩⟩, ⟨.polynomial 1, [2, 25, 22], ⟨areaIndex (1,7,9), false, (317001/1000000)⟩⟩, ⟨.polynomial 2, [68, 59, 66, 64, 18], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [68, 45, 67, 51, 11], ⟨areaIndex (0,2,9), true, (6099/50000)⟩⟩, ⟨.polynomial 4, [70, 36, 66, 54, 14], ⟨areaIndex (0,3,8), true, (101431/1000000)⟩⟩, ⟨.polynomial 5, [67, 36, 2, 39, 9], ⟨areaIndex (0,3,6), true, (1367/12500)⟩⟩, ⟨.polynomial 6, [55, 27, 54, 30, 7], ⟨areaIndex (2,4,7), true, (55051/250000)⟩⟩, ⟨.polynomial 7, [45, 28, 43, 31, 8], ⟨areaIndex (3,4,7), true, (148723/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,7), true, (148723/1000000)⟩, ⟨areaIndex (2,4,7), true, (55051/250000)⟩, ⟨areaIndex (0,3,6), true, (1367/12500)⟩, ⟨areaIndex (0,3,8), true, (101431/1000000)⟩, ⟨areaIndex (0,2,9), true, (6099/50000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (1,7,9), false, (317001/1000000)⟩, ⟨areaIndex (5,1,7), false, (317001/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [55, 41, 53, 43, 7], ⟨areaIndex (2,3,5), true, (300377/1000000)⟩⟩, ⟨.polynomial 8, [56, 42, 54, 44, 19], ⟨areaIndex (5,1,7), true, (131959/1000000)⟩⟩, ⟨.polynomial 9, [74, 33, 63, 59, 16], ⟨areaIndex (0,4,1), true, (151301/1000000)⟩⟩, ⟨.polynomial 10, [8, 31, 64, 46, 14], ⟨areaIndex (0,5,1), true, (13879/125000)⟩⟩, ⟨.polynomial 11, [7, 37, 68, 49, 25], ⟨areaIndex (3,5,8), true, (110731/1000000)⟩⟩, ⟨.polynomial 12, [9, 36, 66, 61, 25], ⟨areaIndex (2,1,9), true, (60063/500000)⟩⟩, ⟨.polynomial 13, [60, 72, 54, 75, 58, 74, 31], ⟨areaIndex (5,6,9), true, (23011/200000)⟩⟩, ⟨.polynomial 14, [39, 59, 36, 62, 38, 60, 24], ⟨areaIndex (1,7,9), true, (61609/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,7,9), true, (61609/500000)⟩, ⟨areaIndex (5,6,9), true, (23011/200000)⟩, ⟨areaIndex (2,1,9), true, (60063/500000)⟩, ⟨areaIndex (3,5,8), true, (110731/1000000)⟩, ⟨areaIndex (0,5,1), true, (13879/125000)⟩, ⟨areaIndex (0,4,1), true, (151301/1000000)⟩, ⟨areaIndex (5,1,7), true, (131959/1000000)⟩, ⟨areaIndex (2,3,5), true, (300377/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [40, 56, 37, 59, 39, 57, 14], ⟨areaIndex (2,4,6), true, (136419/1000000)⟩⟩, ⟨.polynomial 16, [6, 51, 72, 56, 77, 52, 31], ⟨areaIndex (4,1,6), true, (139059/1000000)⟩⟩, ⟨.polynomial 17, [7, 51, 42, 80, 72, 57, 22], ⟨areaIndex (0,4,7), true, (53183/500000)⟩⟩, ⟨.polynomial 18, [80, 50, 46, 16, 79, 54, 24], ⟨areaIndex (0,5,6), true, (37709/250000)⟩⟩, ⟨.polynomial 19, [11, 44, 53, 69, 65, 58, 22], ⟨areaIndex (2,3,7), true, (239317/1000000)⟩⟩, ⟨.polynomial 20, [55, 45, 40, 59, 54, 3, 23], ⟨areaIndex (3,6,7), true, (33837/200000)⟩⟩, ⟨.polynomial 21, [41, 45, 40, 4, 7, 46, 24], ⟨areaIndex (6,7,9), true, (98567/1000000)⟩⟩, ⟨.polynomial 22, [57, 82, 3, 60, 17, 48, 37], ⟨areaIndex (4,6,8), true, (118541/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,6,8), true, (118541/1000000)⟩, ⟨areaIndex (6,7,9), true, (98567/1000000)⟩, ⟨areaIndex (3,6,7), true, (33837/200000)⟩, ⟨areaIndex (2,3,7), true, (239317/1000000)⟩, ⟨areaIndex (0,5,6), true, (37709/250000)⟩, ⟨areaIndex (0,4,7), true, (53183/500000)⟩, ⟨areaIndex (4,1,6), true, (139059/1000000)⟩, ⟨areaIndex (2,4,6), true, (136419/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [62, 43, 6, 57, 55, 50, 23], ⟨areaIndex (3,4,6), true, (213887/1000000)⟩⟩, ⟨.polynomial 24, [0, 78, 85, 55, 19, 48, 40], ⟨areaIndex (1,6,9), true, (9989/100000)⟩⟩, ⟨.polynomial 25, [61, 78, 14, 4, 23, 45, 40], ⟨areaIndex (1,6,7), true, (54131/500000)⟩⟩, ⟨.polynomial 26, [90, 87, 10], ⟨areaIndex (0,2,4), true, (322419/1000000)⟩⟩, ⟨.polynomial 27, [88, 79, 4], ⟨areaIndex (0,4,8), true, (304541/1000000)⟩⟩, ⟨.polynomial 28, [8, 74, 62], ⟨areaIndex (2,3,5), true, (425317/1000000)⟩⟩, ⟨.polynomial 29, [76, 70, 15], ⟨areaIndex (2,5,9), true, (60211/200000)⟩⟩, ⟨.polynomial 30, [72, 71, 8], ⟨areaIndex (2,7,9), true, (284567/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,7,9), true, (284567/1000000)⟩, ⟨areaIndex (2,5,9), true, (60211/200000)⟩, ⟨areaIndex (2,3,5), true, (425317/1000000)⟩, ⟨areaIndex (0,4,8), true, (304541/1000000)⟩, ⟨areaIndex (0,2,4), true, (322419/1000000)⟩, ⟨areaIndex (1,6,7), true, (54131/500000)⟩, ⟨areaIndex (1,6,9), true, (9989/100000)⟩, ⟨areaIndex (3,4,6), true, (213887/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [24, 60, 53], ⟨areaIndex (3,4,9), true, (334723/1000000)⟩⟩, ⟨.polynomial 32, [66, 11, 52], ⟨areaIndex (3,5,6), true, (71037/200000)⟩⟩, ⟨.polynomial 33, [65, 12, 7], ⟨areaIndex (3,1,7), true, (370447/1000000)⟩⟩, ⟨.polynomial 34, [66, 64, 9], ⟨areaIndex (3,1,9), true, (28589/100000)⟩⟩, ⟨.polynomial 35, [62, 60, 26], ⟨areaIndex (4,5,1), true, (317959/1000000)⟩⟩, ⟨.polynomial 36, [61, 58, 21], ⟨areaIndex (4,1,9), true, (154609/500000)⟩⟩, ⟨.polynomial 37, [60, 59, 15], ⟨areaIndex (4,6,9), true, (284567/1000000)⟩⟩, ⟨.polynomial 38, [0, 40], ⟨areaIndex (4,1,6), true, (144647/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,1,6), true, (144647/1000000)⟩, ⟨areaIndex (4,6,9), true, (284567/1000000)⟩, ⟨areaIndex (4,1,9), true, (154609/500000)⟩, ⟨areaIndex (4,5,1), true, (317959/1000000)⟩, ⟨areaIndex (3,1,9), true, (28589/100000)⟩, ⟨areaIndex (3,1,7), true, (370447/1000000)⟩, ⟨areaIndex (3,5,6), true, (71037/200000)⟩, ⟨areaIndex (3,4,9), true, (334723/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [10, 49], ⟨areaIndex (2,3,4), true, (146707/1000000)⟩⟩, ⟨.polynomial 40, [0], ⟨areaIndex (2,3,1), true, (146707/1000000)⟩⟩, ⟨.polynomial 41, [30], ⟨areaIndex (0,3,1), true, (13879/125000)⟩⟩, ⟨.polynomial 42, [6], ⟨areaIndex (3,4,1), false, (682041/1000000)⟩⟩, ⟨.polynomial 43, [79], ⟨areaIndex (3,4,5), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [60, 20, 105, 39, 33, 80, 8], ⟨areaIndex (5,1,6), true, (21157/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [61, 21, 106, 40, 100, 11, 70], ⟨areaIndex (1,6,7), true, (63379/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [62, 22, 107, 41, 100, 11, 9], ⟨areaIndex (1,6,9), true, (29481/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,6,9), true, (29481/200000)⟩, ⟨areaIndex (1,6,7), true, (63379/500000)⟩, ⟨areaIndex (5,1,6), true, (21157/100000)⟩, ⟨areaIndex (3,4,5), false, (153/500)⟩, ⟨areaIndex (3,4,1), false, (682041/1000000)⟩, ⟨areaIndex (0,3,1), true, (13879/125000)⟩, ⟨areaIndex (2,3,1), true, (146707/1000000)⟩, ⟨areaIndex (2,3,4), true, (146707/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 14, 28, 42, 19, 85, 73], ⟨areaIndex (4,6,8), true, (180287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [56, 10, 89, 32, 113, 38, 102], ⟨areaIndex (0,1,6), true, (49649/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, false⟩, [57, 71, 18, 43, 58, 56], ⟨areaIndex (2,1,7), false, (39279/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [0, 4, 92, 94, 20, 71, 69], ⟨areaIndex (5,6,9), true, (134963/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 12, 83, 27, 118, 24, 116], ⟨areaIndex (0,2,6), true, (62141/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [9, 13, 84, 28, 9], ⟨areaIndex (3,4,6), false, (222197/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 14, 85, 29, 93, 58], ⟨areaIndex (3,5,6), false, (541881/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 15, 86, 30, 10, 57], ⟨areaIndex (4,5,6), false, (78527/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,5,6), false, (78527/200000)⟩, ⟨areaIndex (3,5,6), false, (541881/1000000)⟩, ⟨areaIndex (3,4,6), false, (222197/500000)⟩, ⟨areaIndex (0,2,6), true, (62141/500000)⟩, ⟨areaIndex (5,6,9), true, (134963/1000000)⟩, ⟨areaIndex (2,1,7), false, (39279/62500)⟩, ⟨areaIndex (0,1,6), true, (49649/500000)⟩, ⟨areaIndex (4,6,8), true, (180287/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [60, 10, 87, 22, 118, 13], ⟨areaIndex (0,3,6), true, (60397/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 76, 35, 90, 119, 37], ⟨areaIndex (0,5,7), true, (72497/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [3, 77, 36, 91, 93, 12], ⟨areaIndex (5,1,7), true, (155417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 78, 81, 85, 48, 47, 9], ⟨areaIndex (0,1,7), true, (57197/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [4, 79, 82, 86, 22, 80, 12], ⟨areaIndex (1,7,9), true, (1571/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, false⟩, [62, 0, 82, 85, 69, 67], ⟨areaIndex (2,1,7), false, (589917/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [63, 1, 83, 86, 69, 48], ⟨areaIndex (2,7,9), false, (260139/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [64, 2, 84, 87, 101, 30], ⟨areaIndex (3,4,7), true, (153777/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,7), true, (153777/1000000)⟩, ⟨areaIndex (2,7,9), false, (260139/500000)⟩, ⟨areaIndex (2,1,7), false, (589917/1000000)⟩, ⟨areaIndex (1,7,9), true, (1571/10000)⟩, ⟨areaIndex (0,1,7), true, (57197/500000)⟩, ⟨areaIndex (5,1,7), true, (155417/1000000)⟩, ⟨areaIndex (0,5,7), true, (72497/500000)⟩, ⟨areaIndex (0,3,6), true, (60397/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [65, 3, 85, 88, 66, 84], ⟨areaIndex (5,1,7), false, (299807/1000000)⟩⟩, ⟨.polynomial 44, [12, 45, 111], ⟨areaIndex (0,2,5), true, (184059/500000)⟩⟩, ⟨.polynomial 45, [47, 8, 92], ⟨areaIndex (0,4,5), true, (8609/25000)⟩⟩, ⟨.polynomial 46, [127, 118, 18], ⟨areaIndex (0,4,8), true, (366287/1000000)⟩⟩, ⟨.polynomial 47, [114, 108, 16], ⟨areaIndex (2,5,9), true, (320963/1000000)⟩⟩, ⟨.polynomial 48, [5, 97, 90], ⟨areaIndex (3,4,9), true, (339777/1000000)⟩⟩, ⟨.polynomial 49, [101, 99, 22], ⟨areaIndex (3,1,9), true, (66681/200000)⟩⟩, ⟨.polynomial 0, [97, 95, 12], ⟨areaIndex (4,5,1), true, (341417/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,5,1), true, (341417/1000000)⟩, ⟨areaIndex (3,1,9), true, (66681/200000)⟩, ⟨areaIndex (3,4,9), true, (339777/1000000)⟩, ⟨areaIndex (2,5,9), true, (320963/1000000)⟩, ⟨areaIndex (0,4,8), true, (366287/1000000)⟩, ⟨areaIndex (0,4,5), true, (8609/25000)⟩, ⟨areaIndex (0,2,5), true, (184059/500000)⟩, ⟨areaIndex (5,1,7), false, (299807/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 1, [96, 93, 11], ⟨areaIndex (4,1,9), true, (3431/10000)⟩⟩, ⟨.polynomial 50, [66, 113, 121, 114, 10], ⟨areaIndex (2,4,6), true, (81707/500000)⟩⟩, ⟨.polynomial 51, [32, 61, 124, 109, 84], ⟨areaIndex (3,1,8), true, (111957/1000000)⟩⟩, ⟨.polynomial 52, [114, 0, 112, 110, 31], ⟨areaIndex (3,5,8), true, (117481/1000000)⟩⟩, ⟨.polynomial 7, [114, 97, 6, 100, 77], ⟨areaIndex (3,4,7), true, (154711/1000000)⟩⟩, ⟨.polynomial 9, [141, 4, 130, 126, 83], ⟨areaIndex (0,4,1), true, (163799/1000000)⟩⟩, ⟨.polynomial 10, [35, 98, 131, 113, 81], ⟨areaIndex (0,5,1), true, (2793/25000)⟩⟩, ⟨.polynomial 16, [1, 45, 29, 118, 139, 114, 93], ⟨areaIndex (4,1,6), true, (79313/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,1,6), true, (79313/500000)⟩, ⟨areaIndex (0,5,1), true, (2793/25000)⟩, ⟨areaIndex (0,4,1), true, (163799/1000000)⟩, ⟨areaIndex (3,4,7), true, (154711/1000000)⟩, ⟨areaIndex (3,5,8), true, (117481/1000000)⟩, ⟨areaIndex (3,1,8), true, (111957/1000000)⟩, ⟨areaIndex (2,4,6), true, (81707/500000)⟩, ⟨areaIndex (4,1,9), true, (3431/10000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [2, 113, 104, 142, 20, 119, 84], ⟨areaIndex (0,4,7), true, (13897/125000)⟩⟩, ⟨.polynomial 18, [14, 112, 108, 38, 141, 116, 37], ⟨areaIndex (0,5,6), true, (37401/200000)⟩⟩, ⟨.polynomial 19, [52, 106, 115, 131, 127, 120, 84], ⟨areaIndex (2,3,7), true, (262417/1000000)⟩⟩, ⟨.polynomial 53, [129, 10, 123, 11, 14, 3, 91], ⟨areaIndex (5,6,9), true, (28783/200000)⟩⟩, ⟨.polynomial 20, [50, 108, 103, 122, 117, 4, 86], ⟨areaIndex (3,6,7), true, (23361/125000)⟩⟩, ⟨.polynomial 21, [104, 12, 103, 5, 1, 109, 87], ⟨areaIndex (6,7,9), true, (29843/250000)⟩⟩, ⟨.polynomial 22, [52, 18, 4, 123, 29, 111, 100], ⟨areaIndex (4,6,8), true, (92197/500000)⟩⟩, ⟨.polynomial 54, [111, 3, 108, 41, 14, 106, 31], ⟨areaIndex (1,7,9), true, (165467/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,7,9), true, (165467/1000000)⟩, ⟨areaIndex (4,6,8), true, (92197/500000)⟩, ⟨areaIndex (6,7,9), true, (29843/250000)⟩, ⟨areaIndex (3,6,7), true, (23361/125000)⟩, ⟨areaIndex (5,6,9), true, (28783/200000)⟩, ⟨areaIndex (2,3,7), true, (262417/1000000)⟩, ⟨areaIndex (0,5,6), true, (37401/200000)⟩, ⟨areaIndex (0,4,7), true, (13897/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 23, [126, 107, 8, 121, 119, 114, 23], ⟨areaIndex (3,4,6), true, (232223/1000000)⟩⟩, ⟨.polynomial 23, [127, 108, 9, 122, 120, 115, 35], ⟨areaIndex (5,1,7), true, (156667/1000000)⟩⟩, ⟨.polynomial 55, [156, 44, 60, 40, 24, 121, 104], ⟨areaIndex (2,1,6), true, (27923/250000)⟩⟩, ⟨.polynomial 26, [38, 151, 17], ⟨areaIndex (0,2,4), true, (47587/125000)⟩⟩, ⟨.polynomial 27, [152, 143, 5], ⟨areaIndex (0,4,8), true, (185197/500000)⟩⟩, ⟨.polynomial 28, [10, 138, 126], ⟨areaIndex (2,3,5), true, (448417/1000000)⟩⟩, ⟨.polynomial 29, [140, 134, 10], ⟨areaIndex (2,5,9), true, (65983/200000)⟩⟩, ⟨.polynomial 31, [18, 123, 116], ⟨areaIndex (3,4,9), true, (340711/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,9), true, (340711/1000000)⟩, ⟨areaIndex (2,5,9), true, (65983/200000)⟩, ⟨areaIndex (2,3,5), true, (448417/1000000)⟩, ⟨areaIndex (0,4,8), true, (185197/500000)⟩, ⟨areaIndex (0,2,4), true, (47587/125000)⟩, ⟨areaIndex (2,1,6), true, (27923/250000)⟩, ⟨areaIndex (5,1,7), true, (156667/1000000)⟩, ⟨areaIndex (3,4,6), true, (232223/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 32, [129, 11, 115], ⟨areaIndex (3,5,6), true, (46611/125000)⟩⟩, ⟨.polynomial 33, [128, 12, 50], ⟨areaIndex (3,1,7), true, (203323/500000)⟩⟩, ⟨.polynomial 35, [124, 122, 8], ⟨areaIndex (4,5,1), true, (342667/1000000)⟩⟩, ⟨.polynomial 36, [123, 120, 11], ⟨areaIndex (4,1,9), true, (351467/1000000)⟩⟩, ⟨.polynomial 37, [122, 121, 14], ⟨areaIndex (4,6,9), true, (76343/250000)⟩⟩, ⟨.polynomial 39, [7, 110], ⟨areaIndex (2,3,4), true, (6187/40000)⟩⟩, ⟨.polynomial 40, [0], ⟨areaIndex (2,3,1), true, (6187/40000)⟩⟩, ⟨.polynomial 41, [24], ⟨areaIndex (0,3,1), true, (2793/25000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,3,1), true, (2793/25000)⟩, ⟨areaIndex (2,3,1), true, (6187/40000)⟩, ⟨areaIndex (2,3,4), true, (6187/40000)⟩, ⟨areaIndex (4,6,9), true, (76343/250000)⟩, ⟨areaIndex (4,1,9), true, (351467/1000000)⟩, ⟨areaIndex (4,5,1), true, (342667/1000000)⟩, ⟨areaIndex (3,1,7), true, (203323/500000)⟩, ⟨areaIndex (3,5,6), true, (46611/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 42, [5], ⟨areaIndex (3,4,1), false, (657333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [120, 16, 165, 48, 26, 140, 6], ⟨areaIndex (5,1,6), true, (109533/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [121, 17, 166, 49, 46, 8, 130], ⟨areaIndex (1,6,7), true, (68831/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [122, 18, 167, 50, 160, 36, 7], ⟨areaIndex (1,6,9), true, (81549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [122, 11, 26, 51, 122], ⟨areaIndex (0,3,6), false, (300899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [123, 12, 27, 52, 16, 146, 134], ⟨areaIndex (4,6,8), true, (53291/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [117, 9, 150, 36, 174, 32, 163], ⟨areaIndex (0,1,6), true, (100649/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [49, 4, 152, 20, 16, 131, 129], ⟨areaIndex (5,6,9), true, (74143/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (5,6,9), true, (74143/500000)⟩, ⟨areaIndex (0,1,6), true, (100649/1000000)⟩, ⟨areaIndex (4,6,8), true, (53291/250000)⟩, ⟨areaIndex (0,3,6), false, (300899/1000000)⟩, ⟨areaIndex (1,6,9), true, (81549/500000)⟩, ⟨areaIndex (1,6,7), true, (68831/500000)⟩, ⟨areaIndex (5,1,6), true, (109533/500000)⟩, ⟨areaIndex (3,4,1), false, (657333/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 32, 143, 23, 178, 20, 176], ⟨areaIndex (0,2,6), true, (133703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [8, 33, 144, 24, 8], ⟨areaIndex (3,4,6), false, (405707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [9, 34, 145, 25, 153, 118], ⟨areaIndex (3,5,6), false, (511587/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, true⟩, [10, 35, 146, 26, 19, 118], ⟨areaIndex (3,6,9), false, (73081/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 36, 147, 27, 71, 118], ⟨areaIndex (4,5,6), false, (384297/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [121, 11, 148, 20, 179, 13], ⟨areaIndex (0,3,6), true, (987/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [122, 12, 149, 21, 122], ⟨areaIndex (5,1,6), false, (49363/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 138, 34, 152, 133, 10], ⟨areaIndex (0,3,7), false, (60253/100000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,7), false, (60253/100000)⟩, ⟨areaIndex (5,1,6), false, (49363/125000)⟩, ⟨areaIndex (0,3,6), true, (987/8000)⟩, ⟨areaIndex (4,5,6), false, (384297/1000000)⟩, ⟨areaIndex (3,6,9), false, (73081/200000)⟩, ⟨areaIndex (3,5,6), false, (511587/1000000)⟩, ⟨areaIndex (3,4,6), false, (405707/1000000)⟩, ⟨areaIndex (0,2,6), true, (133703/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 139, 35, 153, 182, 38], ⟨areaIndex (0,5,7), true, (32031/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 140, 36, 154, 156, 15], ⟨areaIndex (5,1,7), true, (165983/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [124, 0, 146, 148, 182, 40, 11], ⟨areaIndex (0,6,7), true, (55897/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 142, 145, 149, 45, 44, 12], ⟨areaIndex (0,1,7), true, (11861/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [7, 143, 146, 150, 24, 144, 16], ⟨areaIndex (1,7,9), true, (5391/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [126, 0, 146, 149, 163, 29], ⟨areaIndex (3,4,7), true, (38721/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, false⟩, [127, 1, 147, 150, 12, 157, 10], ⟨areaIndex (3,6,7), false, (6121/20000)⟩⟩, ⟨.polynomial 44, [14, 45, 173], ⟨areaIndex (0,2,5), true, (103427/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,2,5), true, (103427/250000)⟩, ⟨areaIndex (3,6,7), false, (6121/20000)⟩, ⟨areaIndex (3,4,7), true, (38721/250000)⟩, ⟨areaIndex (1,7,9), true, (5391/31250)⟩, ⟨areaIndex (0,1,7), true, (11861/100000)⟩, ⟨areaIndex (0,6,7), true, (55897/500000)⟩, ⟨areaIndex (5,1,7), true, (165983/1000000)⟩, ⟨areaIndex (0,5,7), true, (32031/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 56, [10, 5, 43], ⟨areaIndex (0,3,7), true, (422057/1000000)⟩⟩, ⟨.polynomial 45, [48, 8, 155], ⟨areaIndex (0,4,5), true, (364331/1000000)⟩⟩, ⟨.polynomial 46, [190, 181, 20], ⟨areaIndex (0,4,8), true, (99791/250000)⟩⟩, ⟨.polynomial 47, [177, 171, 19], ⟨areaIndex (2,5,9), true, (167143/500000)⟩⟩, ⟨.polynomial 48, [6, 160, 153], ⟨areaIndex (3,4,9), true, (85221/250000)⟩⟩, ⟨.polynomial 49, [164, 162, 25], ⟨areaIndex (3,1,9), true, (174549/500000)⟩⟩, ⟨.polynomial 0, [160, 158, 12], ⟨areaIndex (4,5,1), true, (351983/1000000)⟩⟩, ⟨.polynomial 1, [159, 156, 10], ⟨areaIndex (4,1,9), true, (22407/62500)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,1,9), true, (22407/62500)⟩, ⟨areaIndex (4,5,1), true, (351983/1000000)⟩, ⟨areaIndex (3,1,9), true, (174549/500000)⟩, ⟨areaIndex (3,4,9), true, (85221/250000)⟩, ⟨areaIndex (2,5,9), true, (167143/500000)⟩, ⟨areaIndex (0,4,8), true, (99791/250000)⟩, ⟨areaIndex (0,4,5), true, (364331/1000000)⟩, ⟨areaIndex (0,3,7), true, (422057/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [33, 60, 186, 171, 146], ⟨areaIndex (3,1,8), true, (114627/1000000)⟩⟩, ⟨.polynomial 52, [176, 0, 174, 172, 32], ⟨areaIndex (3,5,8), true, (122463/1000000)⟩⟩, ⟨.polynomial 7, [176, 159, 5, 162, 139], ⟨areaIndex (3,4,7), true, (38729/250000)⟩⟩, ⟨.polynomial 9, [203, 3, 192, 188, 145], ⟨areaIndex (0,4,1), true, (41701/250000)⟩⟩, ⟨.polynomial 10, [36, 160, 193, 175, 143], ⟨areaIndex (0,5,1), true, (13977/125000)⟩⟩, ⟨.polynomial 57, [59, 172, 30, 44, 22], ⟨areaIndex (0,3,6), true, (139077/1000000)⟩⟩, ⟨.polynomial 58, [13, 161, 19, 175, 15], ⟨areaIndex (0,5,7), true, (81111/500000)⟩⟩, ⟨.polynomial 59, [178, 20, 174, 0, 46, 19, 23], ⟨areaIndex (5,1,6), true, (28401/125000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,1,6), true, (28401/125000)⟩, ⟨areaIndex (0,5,7), true, (81111/500000)⟩, ⟨areaIndex (0,3,6), true, (139077/1000000)⟩, ⟨areaIndex (0,5,1), true, (13977/125000)⟩, ⟨areaIndex (0,4,1), true, (41701/250000)⟩, ⟨areaIndex (3,4,7), true, (38729/250000)⟩, ⟨areaIndex (3,5,8), true, (122463/1000000)⟩, ⟨areaIndex (3,1,8), true, (114627/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 15, [168, 184, 165, 53, 8, 185, 142], ⟨areaIndex (2,4,6), true, (165229/1000000)⟩⟩, ⟨.polynomial 16, [5, 48, 34, 184, 205, 180, 159], ⟨areaIndex (4,1,6), true, (81757/500000)⟩⟩, ⟨.polynomial 18, [16, 177, 173, 42, 206, 181, 41], ⟨areaIndex (0,5,6), true, (6161/31250)⟩⟩, ⟨.polynomial 19, [53, 171, 180, 196, 192, 185, 149], ⟨areaIndex (2,3,7), true, (4167/15625)⟩⟩, ⟨.polynomial 53, [194, 12, 188, 13, 16, 2, 156], ⟨areaIndex (5,6,9), true, (151657/1000000)⟩⟩, ⟨.polynomial 20, [52, 173, 168, 187, 182, 3, 151], ⟨areaIndex (3,6,7), true, (38213/200000)⟩⟩, ⟨.polynomial 21, [169, 14, 168, 4, 1, 174, 152], ⟨areaIndex (6,7,9), true, (124557/1000000)⟩⟩, ⟨.polynomial 54, [175, 2, 172, 7, 15, 170, 34], ⟨areaIndex (1,7,9), true, (35689/200000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,7,9), true, (35689/200000)⟩, ⟨areaIndex (6,7,9), true, (124557/1000000)⟩, ⟨areaIndex (3,6,7), true, (38213/200000)⟩, ⟨areaIndex (5,6,9), true, (151657/1000000)⟩, ⟨areaIndex (2,3,7), true, (4167/15625)⟩, ⟨areaIndex (0,5,6), true, (6161/31250)⟩, ⟨areaIndex (4,1,6), true, (81757/500000)⟩, ⟨areaIndex (2,4,6), true, (165229/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [190, 171, 6, 185, 183, 178, 38], ⟨areaIndex (5,1,7), true, (172727/1000000)⟩⟩, ⟨.polynomial 55, [219, 9, 59, 42, 25, 184, 167], ⟨areaIndex (2,1,6), true, (30419/250000)⟩⟩, ⟨.polynomial 26, [41, 214, 9], ⟨areaIndex (0,2,4), true, (97983/250000)⟩⟩, ⟨.polynomial 28, [7, 200, 188], ⟨areaIndex (2,3,5), true, (28293/62500)⟩⟩, ⟨.polynomial 29, [202, 196, 7], ⟨areaIndex (2,5,9), true, (337657/1000000)⟩⟩, ⟨.polynomial 31, [18, 185, 178], ⟨areaIndex (3,4,9), true, (85229/250000)⟩⟩, ⟨.polynomial 32, [191, 8, 177], ⟨areaIndex (3,5,6), true, (75413/200000)⟩⟩, ⟨.polynomial 33, [190, 9, 52], ⟨areaIndex (3,1,7), true, (421727/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,1,7), true, (421727/1000000)⟩, ⟨areaIndex (3,5,6), true, (75413/200000)⟩, ⟨areaIndex (3,4,9), true, (85229/250000)⟩, ⟨areaIndex (2,5,9), true, (337657/1000000)⟩, ⟨areaIndex (2,3,5), true, (28293/62500)⟩, ⟨areaIndex (0,2,4), true, (97983/250000)⟩, ⟨areaIndex (2,1,6), true, (30419/250000)⟩, ⟨areaIndex (5,1,7), true, (172727/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 35, [186, 184, 7], ⟨areaIndex (4,5,1), true, (358727/1000000)⟩⟩, ⟨.polynomial 36, [185, 182, 9], ⟨areaIndex (4,1,9), true, (72889/200000)⟩⟩, ⟨.polynomial 37, [184, 183, 11], ⟨areaIndex (4,6,9), true, (310557/1000000)⟩⟩, ⟨.polynomial 39, [7, 172], ⟨areaIndex (2,3,4), true, (156149/1000000)⟩⟩, ⟨.polynomial 60, [5, 47], ⟨areaIndex (3,4,6), true, (235417/1000000)⟩⟩, ⟨.polynomial 61, [192, 50], ⟨areaIndex (3,4,5), true, (34869/250000)⟩⟩, ⟨.polynomial 40, [2], ⟨areaIndex (2,3,1), true, (156149/1000000)⟩⟩, ⟨.polynomial 41, [26], ⟨areaIndex (0,3,1), true, (13977/125000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,1), true, (13977/125000)⟩, ⟨areaIndex (2,3,1), true, (156149/1000000)⟩, ⟨areaIndex (3,4,5), true, (34869/250000)⟩, ⟨areaIndex (3,4,6), true, (235417/1000000)⟩, ⟨areaIndex (2,3,4), true, (156149/1000000)⟩, ⟨areaIndex (4,6,9), true, (310557/1000000)⟩, ⟨areaIndex (4,1,9), true, (72889/200000)⟩, ⟨areaIndex (4,5,1), true, (358727/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 42, [7], ⟨areaIndex (3,4,1), false, (641273/1000000)⟩⟩, ⟨.polynomial 43, [3], ⟨areaIndex (3,5,1), false, (215131/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [185, 5, 230, 28, 46, 10, 194], ⟨areaIndex (1,6,7), true, (28177/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [186, 6, 231, 29, 224, 37, 9], ⟨areaIndex (1,6,9), true, (173551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [186, 13, 25, 30, 186], ⟨areaIndex (0,3,6), false, (11463/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [187, 14, 26, 31, 42, 210, 198], ⟨areaIndex (4,6,8), true, (227113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [54, 24, 51, 32, 33, 209, 21], ⟨areaIndex (5,1,6), true, (116947/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [182, 12, 215, 30, 239, 35, 228], ⟨areaIndex (0,1,6), true, (100973/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,1,6), true, (100973/1000000)⟩, ⟨areaIndex (5,1,6), true, (116947/500000)⟩, ⟨areaIndex (4,6,8), true, (227113/1000000)⟩, ⟨areaIndex (0,3,6), false, (11463/40000)⟩, ⟨areaIndex (1,6,9), true, (173551/1000000)⟩, ⟨areaIndex (1,6,7), true, (28177/200000)⟩, ⟨areaIndex (3,5,1), false, (215131/250000)⟩, ⟨areaIndex (3,4,1), false, (641273/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 30, 207, 11, 242, 21, 240], ⟨areaIndex (0,2,6), true, (4261/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [8, 31, 208, 12, 8], ⟨areaIndex (3,4,6), false, (384759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [9, 32, 209, 13, 12, 8], ⟨areaIndex (3,5,6), false, (496081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, true⟩, [10, 33, 210, 14, 21, 182], ⟨areaIndex (3,6,9), false, (88159/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 34, 211, 15, 135, 182], ⟨areaIndex (4,5,6), false, (189911/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [11, 6, 212, 22, 11], ⟨areaIndex (5,1,6), false, (390459/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [3, 201, 32, 215, 196, 9], ⟨areaIndex (0,3,7), false, (147943/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [4, 202, 33, 216, 218, 8], ⟨areaIndex (5,1,7), true, (173951/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (5,1,7), true, (173951/1000000)⟩, ⟨areaIndex (0,3,7), false, (147943/250000)⟩, ⟨areaIndex (5,1,6), false, (390459/1000000)⟩, ⟨areaIndex (4,5,6), false, (189911/500000)⟩, ⟨areaIndex (3,6,9), false, (88159/250000)⟩, ⟨areaIndex (3,5,6), false, (496081/1000000)⟩, ⟨areaIndex (3,4,6), false, (384759/1000000)⟩, ⟨areaIndex (0,2,6), true, (4261/31250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [186, 0, 208, 210, 244, 37, 8], ⟨areaIndex (0,6,7), true, (11373/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [4, 204, 207, 211, 45, 44, 9], ⟨areaIndex (0,1,7), true, (59873/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [5, 205, 208, 212, 141, 8], ⟨areaIndex (3,4,7), false, (135633/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [6, 206, 209, 213, 25, 207, 15], ⟨areaIndex (1,7,9), true, (89593/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [189, 0, 209, 212, 226, 30], ⟨areaIndex (3,4,7), true, (77461/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, false⟩, [190, 1, 210, 213, 11, 220, 9], ⟨areaIndex (3,6,7), false, (290487/1000000)⟩⟩, ⟨.polynomial 44, [13, 43, 236], ⟨areaIndex (0,2,5), true, (53313/125000)⟩⟩, ⟨.polynomial 62, [49, 44, 32], ⟨areaIndex (0,3,5), true, (356647/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,3,5), true, (356647/500000)⟩, ⟨areaIndex (0,2,5), true, (53313/125000)⟩, ⟨areaIndex (3,6,7), false, (290487/1000000)⟩, ⟨areaIndex (3,4,7), true, (77461/500000)⟩, ⟨areaIndex (1,7,9), true, (89593/500000)⟩, ⟨areaIndex (3,4,7), false, (135633/500000)⟩, ⟨areaIndex (0,1,7), true, (59873/500000)⟩, ⟨areaIndex (0,6,7), true, (11373/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 56, [50, 7, 42], ⟨areaIndex (0,3,7), true, (13871/31250)⟩⟩, ⟨.polynomial 46, [253, 244, 19], ⟨areaIndex (0,4,8), true, (413113/1000000)⟩⟩, ⟨.polynomial 48, [5, 222, 215], ⟨areaIndex (3,4,9), true, (170461/500000)⟩⟩, ⟨.polynomial 63, [36, 226, 20], ⟨areaIndex (3,5,1), true, (703959/1000000)⟩⟩, ⟨.polynomial 0, [222, 220, 12], ⟨areaIndex (4,5,1), true, (359951/1000000)⟩⟩, ⟨.polynomial 1, [221, 218, 9], ⟨areaIndex (4,1,9), true, (182593/500000)⟩⟩, ⟨.polynomial 4, [264, 60, 6, 248, 208], ⟨areaIndex (0,3,8), true, (53857/500000)⟩⟩, ⟨.polynomial 51, [32, 61, 249, 3, 209], ⟨areaIndex (3,1,8), true, (117229/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,1,8), true, (117229/1000000)⟩, ⟨areaIndex (0,3,8), true, (53857/500000)⟩, ⟨areaIndex (4,1,9), true, (182593/500000)⟩, ⟨areaIndex (4,5,1), true, (359951/1000000)⟩, ⟨areaIndex (3,5,1), true, (703959/1000000)⟩, ⟨areaIndex (3,4,9), true, (170461/500000)⟩, ⟨areaIndex (0,4,8), true, (413113/1000000)⟩, ⟨areaIndex (0,3,7), true, (13871/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 52, [34, 0, 237, 4, 31], ⟨areaIndex (3,5,8), true, (31897/250000)⟩⟩, ⟨.polynomial 7, [239, 222, 6, 225, 202], ⟨areaIndex (3,4,7), true, (154923/1000000)⟩⟩, ⟨.polynomial 9, [266, 4, 255, 251, 208], ⟨areaIndex (0,4,1), true, (33621/200000)⟩⟩, ⟨.polynomial 10, [35, 223, 256, 7, 206], ⟨areaIndex (0,5,1), true, (113211/1000000)⟩⟩, ⟨.polynomial 57, [57, 235, 28, 45, 22], ⟨areaIndex (0,3,6), true, (144467/1000000)⟩⟩, ⟨.polynomial 58, [12, 224, 20, 238, 15], ⟨areaIndex (0,5,7), true, (178517/1000000)⟩⟩, ⟨.polynomial 64, [40, 30, 9, 1, 10, 266, 37], ⟨areaIndex (0,5,6), true, (102571/500000)⟩⟩, ⟨.polynomial 59, [11, 22, 238, 1, 48, 21, 24], ⟨areaIndex (5,1,6), true, (47929/200000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (5,1,6), true, (47929/200000)⟩, ⟨areaIndex (0,5,6), true, (102571/500000)⟩, ⟨areaIndex (0,5,7), true, (178517/1000000)⟩, ⟨areaIndex (0,3,6), true, (144467/1000000)⟩, ⟨areaIndex (0,5,1), true, (113211/1000000)⟩, ⟨areaIndex (0,4,1), true, (33621/200000)⟩, ⟨areaIndex (3,4,7), true, (154923/1000000)⟩, ⟨areaIndex (3,5,8), true, (31897/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 15, [232, 248, 229, 54, 10, 249, 206], ⟨areaIndex (2,4,6), true, (42529/250000)⟩⟩, ⟨.polynomial 16, [6, 50, 33, 43, 269, 13, 223], ⟨areaIndex (4,1,6), true, (83027/500000)⟩⟩, ⟨.polynomial 17, [7, 243, 234, 18, 24, 44, 40], ⟨areaIndex (0,4,7), true, (14333/125000)⟩⟩, ⟨.polynomial 19, [55, 235, 244, 260, 256, 249, 213], ⟨areaIndex (2,3,7), true, (133739/500000)⟩⟩, ⟨.polynomial 53, [258, 14, 252, 15, 55, 2, 220], ⟨areaIndex (5,6,9), true, (155137/1000000)⟩⟩, ⟨.polynomial 20, [54, 237, 232, 251, 246, 3, 215], ⟨areaIndex (3,6,7), true, (192307/1000000)⟩⟩, ⟨.polynomial 21, [233, 16, 232, 4, 1, 238, 216], ⟨areaIndex (6,7,9), true, (15863/125000)⟩⟩, ⟨.polynomial 54, [239, 2, 236, 7, 17, 234, 34], ⟨areaIndex (1,7,9), true, (186079/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,7,9), true, (186079/1000000)⟩, ⟨areaIndex (6,7,9), true, (15863/125000)⟩, ⟨areaIndex (3,6,7), true, (192307/1000000)⟩, ⟨areaIndex (5,6,9), true, (155137/1000000)⟩, ⟨areaIndex (2,3,7), true, (133739/500000)⟩, ⟨areaIndex (0,4,7), true, (14333/125000)⟩, ⟨areaIndex (4,1,6), true, (83027/500000)⟩, ⟨areaIndex (2,4,6), true, (42529/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 23, [254, 235, 6, 249, 247, 242, 38], ⟨areaIndex (5,1,7), true, (36549/200000)⟩⟩, ⟨.polynomial 55, [283, 9, 61, 41, 26, 248, 231], ⟨areaIndex (2,1,6), true, (7817/62500)⟩⟩, ⟨.polynomial 26, [41, 278, 9], ⟨areaIndex (0,2,4), true, (99867/250000)⟩⟩, ⟨.polynomial 65, [36, 8, 32], ⟨areaIndex (0,3,4), false, (374187/500000)⟩⟩, ⟨.polynomial 66, [15, 13, 61], ⟨areaIndex (0,3,5), true, (363337/500000)⟩⟩, ⟨.polynomial 67, [235, 15, 254], ⟨areaIndex (0,3,7), false, (23571/40000)⟩⟩, ⟨.polynomial 28, [10, 267, 255], ⟨areaIndex (2,3,5), true, (226739/500000)⟩⟩, ⟨.polynomial 29, [269, 263, 10], ⟨areaIndex (2,5,9), true, (341137/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,5,9), true, (341137/1000000)⟩, ⟨areaIndex (2,3,5), true, (226739/500000)⟩, ⟨areaIndex (0,3,7), false, (23571/40000)⟩, ⟨areaIndex (0,3,5), true, (363337/500000)⟩, ⟨areaIndex (0,3,4), false, (374187/500000)⟩, ⟨areaIndex (0,2,4), true, (99867/250000)⟩, ⟨areaIndex (2,1,6), true, (7817/62500)⟩, ⟨areaIndex (5,1,7), true, (36549/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [22, 252, 245], ⟨areaIndex (3,4,9), true, (340923/1000000)⟩⟩, ⟨.polynomial 68, [66, 256, 17], ⟨areaIndex (3,5,1), true, (70971/100000)⟩⟩, ⟨.polynomial 32, [259, 12, 245], ⟨areaIndex (3,5,6), true, (378307/1000000)⟩⟩, ⟨.polynomial 33, [258, 13, 56], ⟨areaIndex (3,1,7), true, (26637/62500)⟩⟩, ⟨.polynomial 35, [254, 252, 11], ⟨areaIndex (4,5,1), true, (73749/200000)⟩⟩, ⟨.polynomial 36, [253, 250, 13], ⟨areaIndex (4,1,9), true, (372079/1000000)⟩⟩, ⟨.polynomial 37, [252, 251, 15], ⟨areaIndex (4,6,9), true, (39113/125000)⟩⟩, ⟨.polynomial 60, [4, 50], ⟨areaIndex (3,4,6), true, (29731/125000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,4,6), true, (29731/125000)⟩, ⟨areaIndex (4,6,9), true, (39113/125000)⟩, ⟨areaIndex (4,1,9), true, (372079/1000000)⟩, ⟨areaIndex (4,5,1), true, (73749/200000)⟩, ⟨areaIndex (3,1,7), true, (26637/62500)⟩, ⟨areaIndex (3,5,6), true, (378307/1000000)⟩, ⟨areaIndex (3,5,1), true, (70971/100000)⟩, ⟨areaIndex (3,4,9), true, (340923/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 61, [259, 53], ⟨areaIndex (3,4,5), true, (28741/200000)⟩⟩, ⟨.polynomial 42, [4], ⟨areaIndex (3,4,1), false, (126251/200000)⟩⟩, ⟨.polynomial 43, [1], ⟨areaIndex (3,5,1), false, (171259/200000)⟩⟩, ⟨.polynomial 43, [9], ⟨areaIndex (3,4,5), false, (29029/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [252, 282, 29, 59, 37, 286, 35], ⟨areaIndex (3,6,8), true, (50909/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [17, 5, 297, 32, 51, 9, 261], ⟨areaIndex (1,6,7), true, (28581/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [252, 11, 31, 33, 252], ⟨areaIndex (0,3,6), false, (277343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [253, 12, 32, 34, 45, 276, 264], ⟨areaIndex (4,6,8), true, (46737/200000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,6,8), true, (46737/200000)⟩, ⟨areaIndex (0,3,6), false, (277343/1000000)⟩, ⟨areaIndex (1,6,7), true, (28581/200000)⟩, ⟨areaIndex (3,6,8), true, (50909/500000)⟩, ⟨areaIndex (3,4,5), false, (29029/100000)⟩, ⟨areaIndex (3,5,1), false, (171259/200000)⟩, ⟨areaIndex (3,4,1), false, (126251/200000)⟩, ⟨areaIndex (3,4,5), true, (28741/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [18, 26, 55, 35, 36, 14, 23], ⟨areaIndex (5,1,6), true, (122691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [248, 10, 281, 32, 305, 38, 294], ⟨areaIndex (0,1,6), true, (50557/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 32, 273, 10, 308, 23, 306], ⟨areaIndex (0,2,6), true, (2763/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [9, 33, 274, 11, 9], ⟨areaIndex (3,4,6), false, (372201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 34, 275, 12, 11, 9], ⟨areaIndex (3,5,6), false, (241859/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, true⟩, [11, 35, 276, 13, 20, 248], ⟨areaIndex (3,6,9), false, (344899/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 36, 277, 14, 10, 248], ⟨areaIndex (4,5,6), false, (186471/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [12, 6, 278, 20, 12], ⟨areaIndex (5,1,6), false, (96247/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,1,6), false, (96247/250000)⟩, ⟨areaIndex (4,5,6), false, (186471/500000)⟩, ⟨areaIndex (3,6,9), false, (344899/1000000)⟩, ⟨areaIndex (3,5,6), false, (241859/500000)⟩, ⟨areaIndex (3,4,6), false, (372201/1000000)⟩, ⟨areaIndex (0,2,6), true, (2763/20000)⟩, ⟨areaIndex (0,1,6), true, (50557/500000)⟩, ⟨areaIndex (5,1,6), true, (122691/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [3, 267, 34, 281, 262, 9], ⟨areaIndex (0,3,7), false, (291561/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 268, 35, 282, 28, 42], ⟨areaIndex (0,5,7), true, (179151/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [5, 269, 36, 283, 24, 9], ⟨areaIndex (5,1,7), true, (91813/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [253, 0, 275, 277, 311, 44, 9], ⟨areaIndex (0,6,7), true, (57617/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [5, 271, 274, 278, 49, 48, 10], ⟨areaIndex (0,1,7), true, (30209/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [6, 272, 275, 279, 17, 9], ⟨areaIndex (3,4,7), false, (3237/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, false⟩, [255, 38, 275, 278, 10, 285, 8], ⟨areaIndex (3,6,7), false, (140571/500000)⟩⟩, ⟨.polynomial 44, [12, 48, 301], ⟨areaIndex (0,2,5), true, (109073/250000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,2,5), true, (109073/250000)⟩, ⟨areaIndex (3,6,7), false, (140571/500000)⟩, ⟨areaIndex (3,4,7), false, (3237/12500)⟩, ⟨areaIndex (0,1,7), true, (30209/250000)⟩, ⟨areaIndex (0,6,7), true, (57617/500000)⟩, ⟨areaIndex (5,1,7), true, (91813/500000)⟩, ⟨areaIndex (0,5,7), true, (179151/1000000)⟩, ⟨areaIndex (0,3,7), false, (291561/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 62, [51, 49, 29], ⟨areaIndex (0,3,5), true, (181979/250000)⟩⟩, ⟨.polynomial 56, [52, 5, 43], ⟨areaIndex (0,3,7), true, (56501/125000)⟩⟩, ⟨.polynomial 45, [47, 8, 284], ⟨areaIndex (0,4,5), true, (77363/200000)⟩⟩, ⟨.polynomial 46, [319, 310, 19], ⟨areaIndex (0,4,8), true, (83937/200000)⟩⟩, ⟨.polynomial 63, [33, 291, 19], ⟨areaIndex (3,5,1), true, (716689/1000000)⟩⟩, ⟨.polynomial 0, [287, 285, 10], ⟨areaIndex (4,5,1), true, (184813/500000)⟩⟩, ⟨.polynomial 2, [328, 58, 326, 5, 278], ⟨areaIndex (0,3,1), true, (113369/1000000)⟩⟩, ⟨.polynomial 4, [329, 62, 6, 313, 273], ⟨areaIndex (0,3,8), true, (5513/50000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,3,8), true, (5513/50000)⟩, ⟨areaIndex (0,3,1), true, (113369/1000000)⟩, ⟨areaIndex (4,5,1), true, (184813/500000)⟩, ⟨areaIndex (3,5,1), true, (716689/1000000)⟩, ⟨areaIndex (0,4,8), true, (83937/200000)⟩, ⟨areaIndex (0,4,5), true, (77363/200000)⟩, ⟨areaIndex (0,3,7), true, (56501/125000)⟩, ⟨areaIndex (0,3,5), true, (181979/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [31, 27, 301, 37, 20], ⟨areaIndex (3,5,8), true, (133837/1000000)⟩⟩, ⟨.polynomial 9, [329, 35, 318, 314, 271], ⟨areaIndex (0,4,1), true, (169449/1000000)⟩⟩, ⟨.polynomial 10, [3, 286, 319, 5, 269], ⟨areaIndex (0,5,1), true, (115193/1000000)⟩⟩, ⟨.polynomial 57, [60, 298, 25, 40, 19], ⟨areaIndex (0,3,6), true, (74457/500000)⟩⟩, ⟨.polynomial 58, [10, 287, 16, 301, 13], ⟨areaIndex (0,5,7), true, (4691/25000)⟩⟩, ⟨.polynomial 64, [36, 27, 7, 1, 8, 329, 35], ⟨areaIndex (0,5,6), true, (1079/5000)⟩⟩, ⟨.polynomial 59, [9, 18, 301, 1, 43, 17, 21], ⟨areaIndex (5,1,6), true, (62487/250000)⟩⟩, ⟨.polynomial 15, [295, 311, 292, 53, 41, 312, 269], ⟨areaIndex (2,4,6), true, (34627/200000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,4,6), true, (34627/200000)⟩, ⟨areaIndex (5,1,6), true, (62487/250000)⟩, ⟨areaIndex (0,5,6), true, (1079/5000)⟩, ⟨areaIndex (0,5,7), true, (4691/25000)⟩, ⟨areaIndex (0,3,6), true, (74457/500000)⟩, ⟨areaIndex (0,5,1), true, (115193/1000000)⟩, ⟨areaIndex (0,4,1), true, (169449/1000000)⟩, ⟨areaIndex (3,5,8), true, (133837/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 16, [6, 45, 30, 39, 332, 11, 286], ⟨areaIndex (4,1,6), true, (84391/500000)⟩⟩, ⟨.polynomial 17, [7, 306, 297, 16, 20, 40, 38], ⟨areaIndex (0,4,7), true, (117739/1000000)⟩⟩, ⟨.polynomial 70, [15, 37, 299, 6, 14, 47, 285], ⟨areaIndex (3,4,6), true, (121569/500000)⟩⟩, ⟨.polynomial 19, [52, 299, 308, 324, 320, 313, 277], ⟨areaIndex (2,3,7), true, (33453/125000)⟩⟩, ⟨.polynomial 53, [322, 46, 316, 14, 52, 3, 284], ⟨areaIndex (5,6,9), true, (158967/1000000)⟩⟩, ⟨.polynomial 20, [50, 301, 296, 315, 310, 4, 279], ⟨areaIndex (3,6,7), true, (193041/1000000)⟩⟩, ⟨.polynomial 21, [297, 48, 296, 5, 1, 302, 280], ⟨areaIndex (6,7,9), true, (129391/1000000)⟩⟩, ⟨.polynomial 54, [303, 2, 300, 8, 49, 298, 32], ⟨areaIndex (1,7,9), true, (38951/200000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (1,7,9), true, (38951/200000)⟩, ⟨areaIndex (6,7,9), true, (129391/1000000)⟩, ⟨areaIndex (3,6,7), true, (193041/1000000)⟩, ⟨areaIndex (5,6,9), true, (158967/1000000)⟩, ⟨areaIndex (2,3,7), true, (33453/125000)⟩, ⟨areaIndex (3,4,6), true, (121569/500000)⟩, ⟨areaIndex (0,4,7), true, (117739/1000000)⟩, ⟨areaIndex (4,1,6), true, (84391/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 23, [318, 299, 7, 313, 311, 306, 36], ⟨areaIndex (5,1,7), true, (23699/125000)⟩⟩, ⟨.polynomial 55, [347, 10, 58, 39, 25, 312, 295], ⟨areaIndex (2,1,6), true, (127409/1000000)⟩⟩, ⟨.polynomial 26, [39, 342, 10], ⟨areaIndex (0,2,4), true, (80857/200000)⟩⟩, ⟨.polynomial 65, [34, 9, 29], ⟨areaIndex (0,3,4), false, (724343/1000000)⟩⟩, ⟨.polynomial 66, [16, 14, 57], ⟨areaIndex (0,3,5), true, (743021/1000000)⟩⟩, ⟨.polynomial 67, [299, 16, 318], ⟨areaIndex (0,3,7), false, (72519/125000)⟩⟩, ⟨.polynomial 28, [10, 331, 319], ⟨areaIndex (2,3,5), true, (56703/125000)⟩⟩, ⟨.polynomial 29, [333, 327, 10], ⟨areaIndex (2,5,9), true, (344967/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,5,9), true, (344967/1000000)⟩, ⟨areaIndex (2,3,5), true, (56703/125000)⟩, ⟨areaIndex (0,3,7), false, (72519/125000)⟩, ⟨areaIndex (0,3,5), true, (743021/1000000)⟩, ⟨areaIndex (0,3,4), false, (724343/1000000)⟩, ⟨areaIndex (0,2,4), true, (80857/200000)⟩, ⟨areaIndex (2,1,6), true, (127409/1000000)⟩, ⟨areaIndex (5,1,7), true, (23699/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 71, [13, 319, 15], ⟨areaIndex (3,4,1), true, (12623/25000)⟩⟩, ⟨.polynomial 68, [62, 320, 18], ⟨areaIndex (3,5,1), true, (144251/200000)⟩⟩, ⟨.polynomial 32, [323, 12, 309], ⟨areaIndex (3,5,6), true, (379041/1000000)⟩⟩, ⟨.polynomial 33, [322, 13, 53], ⟨areaIndex (3,1,7), true, (214473/500000)⟩⟩, ⟨.polynomial 35, [318, 316, 11], ⟨areaIndex (4,5,1), true, (46949/125000)⟩⟩, ⟨.polynomial 36, [317, 314, 13], ⟨areaIndex (4,1,9), true, (76151/200000)⟩⟩, ⟨.polynomial 37, [316, 315, 15], ⟨areaIndex (4,6,9), true, (315391/1000000)⟩⟩, ⟨.polynomial 61, [322, 50], ⟨areaIndex (3,4,5), true, (36769/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,4,5), true, (36769/250000)⟩, ⟨areaIndex (4,6,9), true, (315391/1000000)⟩, ⟨areaIndex (4,1,9), true, (76151/200000)⟩, ⟨areaIndex (4,5,1), true, (46949/125000)⟩, ⟨areaIndex (3,1,7), true, (214473/500000)⟩, ⟨areaIndex (3,5,6), true, (379041/1000000)⟩, ⟨areaIndex (3,5,1), true, (144251/200000)⟩, ⟨areaIndex (3,4,1), true, (12623/25000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [3], ⟨areaIndex (3,4,1), false, (78051/125000)⟩⟩, ⟨.polynomial 42, [8], ⟨areaIndex (4,5,1), false, (12377/25000)⟩⟩, ⟨.polynomial 43, [2], ⟨areaIndex (3,5,1), false, (213231/250000)⟩⟩, ⟨.polynomial 43, [9], ⟨areaIndex (3,4,5), false, (55749/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [316, 346, 30, 57, 36, 350, 35], ⟨areaIndex (3,6,8), true, (51751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [17, 26, 361, 33, 48, 9, 325], ⟨areaIndex (1,6,7), true, (36369/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [316, 11, 32, 34, 316], ⟨areaIndex (0,3,6), false, (265951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [317, 12, 33, 35, 43, 340, 328], ⟨areaIndex (4,6,8), true, (59213/250000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (4,6,8), true, (59213/250000)⟩, ⟨areaIndex (0,3,6), false, (265951/1000000)⟩, ⟨areaIndex (1,6,7), true, (36369/250000)⟩, ⟨areaIndex (3,6,8), true, (51751/500000)⟩, ⟨areaIndex (3,4,5), false, (55749/200000)⟩, ⟨areaIndex (3,5,1), false, (213231/250000)⟩, ⟨areaIndex (4,5,1), false, (12377/25000)⟩, ⟨areaIndex (3,4,1), false, (78051/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [18, 26, 52, 36, 37, 14, 23], ⟨areaIndex (5,1,6), true, (25467/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [312, 10, 345, 33, 369, 39, 358], ⟨areaIndex (0,1,6), true, (101259/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 33, 337, 31, 372, 23, 370], ⟨areaIndex (0,2,6), true, (139363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [10, 34, 338, 32, 10], ⟨areaIndex (3,4,6), false, (181313/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 35, 339, 33, 12, 9], ⟨areaIndex (3,5,6), false, (59179/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, true⟩, [12, 36, 340, 34, 84, 312], ⟨areaIndex (3,6,9), false, (67681/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 37, 341, 35, 10, 12], ⟨areaIndex (4,5,6), false, (181433/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [12, 6, 342, 20, 14, 18], ⟨areaIndex (4,1,6), false, (59471/250000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (4,1,6), false, (59471/250000)⟩, ⟨areaIndex (4,5,6), false, (181433/500000)⟩, ⟨areaIndex (3,6,9), false, (67681/200000)⟩, ⟨areaIndex (3,5,6), false, (59179/125000)⟩, ⟨areaIndex (3,4,6), false, (181313/500000)⟩, ⟨areaIndex (0,2,6), true, (139363/1000000)⟩, ⟨areaIndex (0,1,6), true, (101259/1000000)⟩, ⟨areaIndex (5,1,6), true, (25467/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [13, 7, 343, 21, 13], ⟨areaIndex (5,1,6), false, (380883/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 332, 35, 346, 327, 10], ⟨areaIndex (0,3,7), false, (574851/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 333, 36, 347, 29, 44], ⟨areaIndex (0,5,7), true, (47087/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 334, 37, 348, 25, 10], ⟨areaIndex (5,1,7), true, (47927/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 0, 340, 342, 376, 46, 10], ⟨areaIndex (0,6,7), true, (117619/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 336, 339, 343, 51, 50, 11], ⟨areaIndex (0,1,7), true, (61153/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [7, 337, 340, 344, 18, 10], ⟨areaIndex (3,4,7), false, (24819/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [320, 39, 340, 343, 30, 94], ⟨areaIndex (3,4,7), true, (39097/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,4,7), true, (39097/250000)⟩, ⟨areaIndex (3,4,7), false, (24819/100000)⟩, ⟨areaIndex (0,1,7), true, (61153/500000)⟩, ⟨areaIndex (0,6,7), true, (117619/1000000)⟩, ⟨areaIndex (5,1,7), true, (47927/250000)⟩, ⟨areaIndex (0,5,7), true, (47087/250000)⟩, ⟨areaIndex (0,3,7), false, (574851/1000000)⟩, ⟨areaIndex (5,1,6), false, (380883/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,6, false⟩, [321, 40, 341, 344, 12, 351, 10], ⟨areaIndex (3,6,7), false, (273907/1000000)⟩⟩, ⟨.polynomial 44, [14, 51, 367], ⟨areaIndex (0,2,5), true, (448163/1000000)⟩⟩, ⟨.polynomial 62, [54, 52, 31], ⟨areaIndex (0,3,5), true, (148751/200000)⟩⟩, ⟨.polynomial 56, [55, 6, 45], ⟨areaIndex (0,3,7), true, (229787/500000)⟩⟩, ⟨.polynomial 45, [50, 9, 350], ⟨areaIndex (0,4,5), true, (399087/1000000)⟩⟩, ⟨.polynomial 46, [385, 376, 21], ⟨areaIndex (0,4,8), true, (105713/250000)⟩⟩, ⟨.polynomial 48, [6, 354, 347], ⟨areaIndex (3,4,9), true, (85597/250000)⟩⟩, ⟨.polynomial 63, [36, 358, 22], ⟨areaIndex (3,5,1), true, (726711/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,5,1), true, (726711/1000000)⟩, ⟨areaIndex (3,4,9), true, (85597/250000)⟩, ⟨areaIndex (0,4,8), true, (105713/250000)⟩, ⟨areaIndex (0,4,5), true, (399087/1000000)⟩, ⟨areaIndex (0,3,7), true, (229787/500000)⟩, ⟨areaIndex (0,3,5), true, (148751/200000)⟩, ⟨areaIndex (0,2,5), true, (448163/1000000)⟩, ⟨areaIndex (3,6,7), false, (273907/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 0, [354, 352, 12], ⟨areaIndex (4,5,1), true, (94427/250000)⟩⟩, ⟨.polynomial 2, [395, 62, 393, 6, 345], ⟨areaIndex (0,3,1), true, (115771/1000000)⟩⟩, ⟨.polynomial 4, [396, 65, 7, 380, 340], ⟨areaIndex (0,3,8), true, (56553/500000)⟩⟩, ⟨.polynomial 69, [35, 30, 368, 40, 23], ⟨areaIndex (3,5,8), true, (34797/250000)⟩⟩, ⟨.polynomial 7, [43, 353, 5, 356, 333], ⟨areaIndex (3,4,7), true, (156659/1000000)⟩⟩, ⟨.polynomial 9, [397, 39, 386, 382, 339], ⟨areaIndex (0,4,1), true, (8557/50000)⟩⟩, ⟨.polynomial 10, [4, 354, 387, 6, 337], ⟨areaIndex (0,5,1), true, (116917/1000000)⟩⟩, ⟨.polynomial 57, [65, 366, 29, 44, 22], ⟨areaIndex (0,3,6), true, (153461/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,3,6), true, (153461/1000000)⟩, ⟨areaIndex (0,5,1), true, (116917/1000000)⟩, ⟨areaIndex (0,4,1), true, (8557/50000)⟩, ⟨areaIndex (3,4,7), true, (156659/1000000)⟩, ⟨areaIndex (3,5,8), true, (34797/250000)⟩, ⟨areaIndex (0,3,8), true, (56553/500000)⟩, ⟨areaIndex (0,3,1), true, (115771/1000000)⟩, ⟨areaIndex (4,5,1), true, (94427/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 58, [12, 355, 19, 369, 15], ⟨areaIndex (0,5,7), true, (7839/40000)⟩⟩, ⟨.polynomial 64, [41, 31, 8, 1, 9, 397, 40], ⟨areaIndex (0,5,6), true, (224917/1000000)⟩⟩, ⟨.polynomial 59, [10, 21, 369, 1, 47, 20, 24], ⟨areaIndex (5,1,6), true, (261041/1000000)⟩⟩, ⟨.polynomial 15, [363, 379, 360, 57, 45, 380, 337], ⟨areaIndex (2,4,6), true, (88183/500000)⟩⟩, ⟨.polynomial 16, [6, 49, 34, 44, 400, 12, 354], ⟨areaIndex (4,1,6), true, (85587/500000)⟩⟩, ⟨.polynomial 17, [7, 374, 365, 18, 23, 45, 42], ⟨areaIndex (0,4,7), true, (120847/1000000)⟩⟩, ⟨.polynomial 70, [17, 41, 367, 6, 16, 51, 353], ⟨areaIndex (3,4,6), true, (247557/1000000)⟩⟩, ⟨.polynomial 53, [389, 49, 383, 14, 55, 2, 351], ⟨areaIndex (5,6,9), true, (162773/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (5,6,9), true, (162773/1000000)⟩, ⟨areaIndex (3,4,6), true, (247557/1000000)⟩, ⟨areaIndex (0,4,7), true, (120847/1000000)⟩, ⟨areaIndex (4,1,6), true, (85587/500000)⟩, ⟨areaIndex (2,4,6), true, (88183/500000)⟩, ⟨areaIndex (5,1,6), true, (261041/1000000)⟩, ⟨areaIndex (0,5,6), true, (224917/1000000)⟩, ⟨areaIndex (0,5,7), true, (7839/40000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 20, [53, 368, 363, 55, 377, 3, 46], ⟨areaIndex (3,6,7), true, (39641/200000)⟩⟩, ⟨.polynomial 21, [364, 51, 363, 4, 1, 369, 47], ⟨areaIndex (6,7,9), true, (26851/200000)⟩⟩, ⟨.polynomial 54, [370, 2, 367, 7, 52, 365, 35], ⟨areaIndex (1,7,9), true, (41241/200000)⟩⟩, ⟨.polynomial 23, [58, 366, 6, 380, 378, 373, 39], ⟨areaIndex (5,1,7), true, (197243/1000000)⟩⟩, ⟨.polynomial 55, [414, 9, 61, 42, 26, 379, 362], ⟨areaIndex (2,1,6), true, (2031/15625)⟩⟩, ⟨.polynomial 26, [42, 409, 9], ⟨areaIndex (0,2,4), true, (408729/1000000)⟩⟩, ⟨.polynomial 65, [36, 8, 31], ⟨areaIndex (0,3,4), false, (351097/500000)⟩⟩, ⟨.polynomial 66, [15, 13, 60], ⟨areaIndex (0,3,5), true, (757419/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,3,5), true, (757419/1000000)⟩, ⟨areaIndex (0,3,4), false, (351097/500000)⟩, ⟨areaIndex (0,2,4), true, (408729/1000000)⟩, ⟨areaIndex (2,1,6), true, (2031/15625)⟩, ⟨areaIndex (5,1,7), true, (197243/1000000)⟩, ⟨areaIndex (1,7,9), true, (41241/200000)⟩, ⟨areaIndex (6,7,9), true, (26851/200000)⟩, ⟨areaIndex (3,6,7), true, (39641/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 67, [366, 15, 385], ⟨areaIndex (0,3,7), false, (571817/1000000)⟩⟩, ⟨.polynomial 29, [399, 393, 9], ⟨areaIndex (2,5,9), true, (348773/1000000)⟩⟩, ⟨.polynomial 71, [11, 385, 13], ⟨areaIndex (3,4,1), true, (511731/1000000)⟩⟩, ⟨.polynomial 31, [22, 383, 376], ⟨areaIndex (3,4,9), true, (342659/1000000)⟩⟩, ⟨.polynomial 68, [65, 387, 17], ⟨areaIndex (3,5,1), true, (366541/500000)⟩⟩, ⟨.polynomial 32, [390, 12, 376], ⟨areaIndex (3,5,6), true, (76841/200000)⟩⟩, ⟨.polynomial 33, [389, 13, 56], ⟨areaIndex (3,1,7), true, (436681/1000000)⟩⟩, ⟨.polynomial 35, [385, 383, 11], ⟨areaIndex (4,5,1), true, (383243/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (4,5,1), true, (383243/1000000)⟩, ⟨areaIndex (3,1,7), true, (436681/1000000)⟩, ⟨areaIndex (3,5,6), true, (76841/200000)⟩, ⟨areaIndex (3,5,1), true, (366541/500000)⟩, ⟨areaIndex (3,4,9), true, (342659/1000000)⟩, ⟨areaIndex (3,4,1), true, (511731/1000000)⟩, ⟨areaIndex (2,5,9), true, (348773/1000000)⟩, ⟨areaIndex (0,3,7), false, (571817/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 36, [384, 381, 13], ⟨areaIndex (4,1,9), true, (78441/200000)⟩⟩, ⟨.polynomial 37, [383, 382, 15], ⟨areaIndex (4,6,9), true, (64051/200000)⟩⟩, ⟨.polynomial 38, [50, 363], ⟨areaIndex (4,6,9), false, (58499/125000)⟩⟩, ⟨.polynomial 60, [5, 52], ⟨areaIndex (3,4,6), true, (61981/250000)⟩⟩, ⟨.polynomial 61, [391, 55], ⟨areaIndex (3,4,5), true, (74941/500000)⟩⟩, ⟨.polynomial 42, [5], ⟨areaIndex (3,4,1), false, (616757/1000000)⟩⟩, ⟨.polynomial 42, [11], ⟨areaIndex (4,5,1), false, (488269/1000000)⟩⟩, ⟨.polynomial 43, [2], ⟨areaIndex (3,5,1), false, (425059/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,5,1), false, (425059/500000)⟩, ⟨areaIndex (4,5,1), false, (488269/1000000)⟩, ⟨areaIndex (3,4,1), false, (616757/1000000)⟩, ⟨areaIndex (3,4,5), true, (74941/500000)⟩, ⟨areaIndex (3,4,6), true, (61981/250000)⟩, ⟨areaIndex (4,6,9), false, (58499/125000)⟩, ⟨areaIndex (4,6,9), true, (64051/200000)⟩, ⟨areaIndex (4,1,9), true, (78441/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 43, [11], ⟨areaIndex (3,4,5), false, (133459/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [385, 415, 31, 62, 38, 419, 37], ⟨areaIndex (3,6,8), true, (52519/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [19, 6, 430, 34, 52, 11, 394], ⟨areaIndex (1,6,7), true, (2326/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [385, 13, 33, 35, 385], ⟨areaIndex (0,3,6), false, (25167/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [386, 14, 34, 36, 46, 409, 397], ⟨areaIndex (4,6,8), true, (9609/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [20, 28, 56, 37, 38, 16, 25], ⟨areaIndex (5,1,6), true, (53043/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [381, 12, 414, 34, 438, 40, 427], ⟨areaIndex (0,1,6), true, (50721/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 34, 406, 11, 441, 25, 439], ⟨areaIndex (0,2,6), true, (2197/15625)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,2,6), true, (2197/15625)⟩, ⟨areaIndex (0,1,6), true, (50721/500000)⟩, ⟨areaIndex (5,1,6), true, (53043/200000)⟩, ⟨areaIndex (4,6,8), true, (9609/40000)⟩, ⟨areaIndex (0,3,6), false, (25167/100000)⟩, ⟨areaIndex (1,6,7), true, (2326/15625)⟩, ⟨areaIndex (3,6,8), true, (52519/500000)⟩, ⟨areaIndex (3,4,5), false, (133459/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [10, 35, 407, 12, 10], ⟨areaIndex (3,4,6), false, (352583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 36, 408, 13, 12, 9], ⟨areaIndex (3,5,6), false, (463389/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, true⟩, [12, 37, 409, 14, 22, 381], ⟨areaIndex (3,6,9), false, (331429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 38, 410, 15, 10, 12], ⟨areaIndex (4,5,6), false, (353211/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [12, 6, 411, 22, 14, 20], ⟨areaIndex (4,1,6), false, (114311/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [13, 7, 412, 23, 13], ⟨areaIndex (5,1,6), false, (372913/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 401, 37, 415, 396, 10], ⟨areaIndex (0,3,7), false, (141447/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 402, 38, 416, 31, 45], ⟨areaIndex (0,5,7), true, (3943/20000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,5,7), true, (3943/20000)⟩, ⟨areaIndex (0,3,7), false, (141447/250000)⟩, ⟨areaIndex (5,1,6), false, (372913/1000000)⟩, ⟨areaIndex (4,1,6), false, (114311/500000)⟩, ⟨areaIndex (4,5,6), false, (353211/1000000)⟩, ⟨areaIndex (3,6,9), false, (331429/1000000)⟩, ⟨areaIndex (3,5,6), false, (463389/1000000)⟩, ⟨areaIndex (3,4,6), false, (352583/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 403, 39, 417, 27, 10], ⟨areaIndex (5,1,7), true, (200353/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 0, 409, 411, 445, 47, 10], ⟨areaIndex (0,6,7), true, (59867/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 405, 408, 412, 52, 51, 11], ⟨areaIndex (0,1,7), true, (123867/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [7, 406, 409, 413, 18, 10], ⟨areaIndex (3,4,7), false, (237193/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [389, 41, 409, 412, 33, 32], ⟨areaIndex (3,4,7), true, (9873/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, false⟩, [390, 42, 410, 413, 12, 420, 10], ⟨areaIndex (3,6,7), false, (16643/62500)⟩⟩, ⟨.polynomial 62, [54, 52, 32], ⟨areaIndex (0,3,5), true, (762583/1000000)⟩⟩, ⟨.polynomial 56, [55, 5, 46], ⟨areaIndex (0,3,7), true, (2357/5000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,3,7), true, (2357/5000)⟩, ⟨areaIndex (0,3,5), true, (762583/1000000)⟩, ⟨areaIndex (3,6,7), false, (16643/62500)⟩, ⟨areaIndex (3,4,7), true, (9873/62500)⟩, ⟨areaIndex (3,4,7), false, (237193/1000000)⟩, ⟨areaIndex (0,1,7), true, (123867/1000000)⟩, ⟨areaIndex (0,6,7), true, (59867/500000)⟩, ⟨areaIndex (5,1,7), true, (200353/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 45, [50, 8, 418], ⟨areaIndex (0,4,5), true, (410997/1000000)⟩⟩, ⟨.polynomial 46, [453, 444, 20], ⟨areaIndex (0,4,8), true, (17049/40000)⟩⟩, ⟨.polynomial 72, [30, 425, 53], ⟨areaIndex (3,4,1), true, (256049/500000)⟩⟩, ⟨.polynomial 48, [6, 423, 416], ⟨areaIndex (3,4,9), true, (10749/31250)⟩⟩, ⟨.polynomial 63, [38, 427, 22], ⟨areaIndex (3,5,1), true, (37121/50000)⟩⟩, ⟨.polynomial 0, [423, 421, 12], ⟨areaIndex (4,5,1), true, (386353/1000000)⟩⟩, ⟨.polynomial 2, [464, 63, 462, 7, 414], ⟨areaIndex (0,3,1), true, (118541/1000000)⟩⟩, ⟨.polynomial 4, [465, 67, 8, 449, 409], ⟨areaIndex (0,3,8), true, (116223/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,3,8), true, (116223/1000000)⟩, ⟨areaIndex (0,3,1), true, (118541/1000000)⟩, ⟨areaIndex (4,5,1), true, (386353/1000000)⟩, ⟨areaIndex (3,5,1), true, (37121/50000)⟩, ⟨areaIndex (3,4,9), true, (10749/31250)⟩, ⟨areaIndex (3,4,1), true, (256049/500000)⟩, ⟨areaIndex (0,4,8), true, (17049/40000)⟩, ⟨areaIndex (0,4,5), true, (410997/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 69, [35, 30, 437, 42, 23], ⟨areaIndex (3,5,8), true, (18249/125000)⟩⟩, ⟨.polynomial 7, [6, 422, 5, 425, 402], ⟨areaIndex (3,4,7), true, (79139/500000)⟩⟩, ⟨.polynomial 73, [5, 427, 1, 4, 402], ⟨areaIndex (3,4,5), true, (152877/1000000)⟩⟩, ⟨.polynomial 9, [467, 42, 456, 452, 409], ⟨areaIndex (0,4,1), true, (173373/1000000)⟩⟩, ⟨.polynomial 10, [5, 424, 457, 7, 407], ⟨areaIndex (0,5,1), true, (59741/500000)⟩⟩, ⟨.polynomial 57, [67, 436, 30, 47, 23], ⟨areaIndex (0,3,6), true, (32121/200000)⟩⟩, ⟨.polynomial 58, [14, 425, 20, 439, 16], ⟨areaIndex (0,5,7), true, (206451/1000000)⟩⟩, ⟨.polynomial 64, [4, 32, 9, 1, 10, 467, 41], ⟨areaIndex (0,5,6), true, (2377/10000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,5,6), true, (2377/10000)⟩, ⟨areaIndex (0,5,7), true, (206451/1000000)⟩, ⟨areaIndex (0,3,6), true, (32121/200000)⟩, ⟨areaIndex (0,5,1), true, (59741/500000)⟩, ⟨areaIndex (0,4,1), true, (173373/1000000)⟩, ⟨areaIndex (3,4,5), true, (152877/1000000)⟩, ⟨areaIndex (3,4,7), true, (79139/500000)⟩, ⟨areaIndex (3,5,8), true, (18249/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 59, [11, 22, 439, 1, 50, 21, 25], ⟨areaIndex (5,1,6), true, (275161/1000000)⟩⟩, ⟨.polynomial 15, [433, 449, 430, 60, 48, 450, 407], ⟨areaIndex (2,4,6), true, (564/3125)⟩⟩, ⟨.polynomial 16, [6, 52, 35, 7, 470, 13, 424], ⟨areaIndex (4,1,6), true, (17561/100000)⟩⟩, ⟨.polynomial 17, [7, 444, 435, 20, 24, 8, 43], ⟨areaIndex (0,4,7), true, (24933/200000)⟩⟩, ⟨.polynomial 70, [19, 42, 437, 6, 18, 54, 423], ⟨areaIndex (3,4,6), true, (254447/1000000)⟩⟩, ⟨.polynomial 53, [459, 52, 453, 15, 59, 2, 421], ⟨areaIndex (5,6,9), true, (83941/500000)⟩⟩, ⟨.polynomial 20, [56, 438, 433, 19, 447, 3, 47], ⟨areaIndex (3,6,7), true, (40833/200000)⟩⟩, ⟨.polynomial 21, [434, 54, 433, 4, 1, 439, 48], ⟨areaIndex (6,7,9), true, (140127/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (6,7,9), true, (140127/1000000)⟩, ⟨areaIndex (3,6,7), true, (40833/200000)⟩, ⟨areaIndex (5,6,9), true, (83941/500000)⟩, ⟨areaIndex (3,4,6), true, (254447/1000000)⟩, ⟨areaIndex (0,4,7), true, (24933/200000)⟩, ⟨areaIndex (4,1,6), true, (17561/100000)⟩, ⟨areaIndex (2,4,6), true, (564/3125)⟩, ⟨areaIndex (5,1,6), true, (275161/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 54, [440, 2, 437, 7, 55, 435, 36], ⟨areaIndex (1,7,9), true, (219919/1000000)⟩⟩, ⟨.polynomial 23, [22, 436, 6, 450, 448, 443, 40], ⟨areaIndex (5,1,7), true, (8237/40000)⟩⟩, ⟨.polynomial 74, [12, 478, 5], ⟨areaIndex (0,3,4), true, (127013/250000)⟩⟩, ⟨.polynomial 65, [36, 7, 31], ⟨areaIndex (0,3,4), false, (169579/250000)⟩⟩, ⟨.polynomial 66, [14, 12, 62], ⟨areaIndex (0,3,5), true, (78251/100000)⟩⟩, ⟨.polynomial 67, [435, 14, 454], ⟨areaIndex (0,3,7), false, (561341/1000000)⟩⟩, ⟨.polynomial 29, [468, 462, 8], ⟨areaIndex (2,5,9), true, (176941/500000)⟩⟩, ⟨.polynomial 71, [10, 454, 12], ⟨areaIndex (3,4,1), true, (523057/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,4,1), true, (523057/1000000)⟩, ⟨areaIndex (2,5,9), true, (176941/500000)⟩, ⟨areaIndex (0,3,7), false, (561341/1000000)⟩, ⟨areaIndex (0,3,5), true, (78251/100000)⟩, ⟨areaIndex (0,3,4), false, (169579/250000)⟩, ⟨areaIndex (0,3,4), true, (127013/250000)⟩, ⟨areaIndex (5,1,7), true, (8237/40000)⟩, ⟨areaIndex (1,7,9), true, (219919/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 31, [22, 452, 445], ⟨areaIndex (3,4,9), true, (172139/500000)⟩⟩, ⟨.polynomial 68, [67, 456, 16], ⟨areaIndex (3,5,1), true, (376183/500000)⟩⟩, ⟨.polynomial 32, [459, 11, 445], ⟨areaIndex (3,5,6), true, (78033/200000)⟩⟩, ⟨.polynomial 33, [458, 12, 56], ⟨areaIndex (3,1,7), true, (446029/1000000)⟩⟩, ⟨.polynomial 35, [454, 452, 10], ⟨areaIndex (4,5,1), true, (15677/40000)⟩⟩, ⟨.polynomial 36, [453, 450, 12], ⟨areaIndex (4,1,9), true, (405919/1000000)⟩⟩, ⟨.polynomial 37, [452, 451, 14], ⟨areaIndex (4,6,9), true, (326127/1000000)⟩⟩, ⟨.polynomial 75, [1, 68], ⟨areaIndex (1,6,9), true, (220223/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (1,6,9), true, (220223/1000000)⟩, ⟨areaIndex (4,6,9), true, (326127/1000000)⟩, ⟨areaIndex (4,1,9), true, (405919/1000000)⟩, ⟨areaIndex (4,5,1), true, (15677/40000)⟩, ⟨areaIndex (3,1,7), true, (446029/1000000)⟩, ⟨areaIndex (3,5,6), true, (78033/200000)⟩, ⟨areaIndex (3,5,1), true, (376183/500000)⟩, ⟨areaIndex (3,4,9), true, (172139/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 38, [51, 433], ⟨areaIndex (4,6,9), false, (449771/1000000)⟩⟩, ⟨.polynomial 60, [6, 53], ⟨areaIndex (3,4,6), true, (63863/250000)⟩⟩, ⟨.polynomial 42, [5], ⟨areaIndex (3,4,1), false, (24323/40000)⟩⟩, ⟨.polynomial 42, [11], ⟨areaIndex (4,5,1), false, (476943/1000000)⟩⟩, ⟨.polynomial 43, [33], ⟨areaIndex (3,5,1), false, (847123/1000000)⟩⟩, ⟨.polynomial 43, [11], ⟨areaIndex (3,4,5), false, (123817/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [454, 484, 30, 62, 38, 488, 37], ⟨areaIndex (3,6,8), true, (6683/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [19, 5, 499, 33, 52, 11, 463], ⟨areaIndex (1,6,7), true, (76513/500000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (1,6,7), true, (76513/500000)⟩, ⟨areaIndex (3,6,8), true, (6683/62500)⟩, ⟨areaIndex (3,4,5), false, (123817/500000)⟩, ⟨areaIndex (3,5,1), false, (847123/1000000)⟩, ⟨areaIndex (4,5,1), false, (476943/1000000)⟩, ⟨areaIndex (3,4,1), false, (24323/40000)⟩, ⟨areaIndex (3,4,6), true, (63863/250000)⟩, ⟨areaIndex (4,6,9), false, (449771/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [454, 13, 32, 34, 454], ⟨areaIndex (0,3,6), false, (232927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [455, 14, 33, 35, 455], ⟨areaIndex (0,5,6), false, (155011/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [456, 15, 34, 36, 23, 39], ⟨areaIndex (3,4,6), true, (64701/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [21, 28, 57, 37, 38, 17, 25], ⟨areaIndex (5,1,6), true, (34901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [451, 13, 484, 34, 508, 40, 497], ⟨areaIndex (0,1,6), true, (101683/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [10, 34, 476, 2, 10], ⟨areaIndex (3,4,6), false, (67893/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 35, 477, 3, 43, 9], ⟨areaIndex (3,5,6), false, (7024/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, true⟩, [12, 36, 478, 4, 22, 450], ⟨areaIndex (3,6,9), false, (321457/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (3,6,9), false, (321457/1000000)⟩, ⟨areaIndex (3,5,6), false, (7024/15625)⟩, ⟨areaIndex (3,4,6), false, (67893/200000)⟩, ⟨areaIndex (0,1,6), true, (101683/1000000)⟩, ⟨areaIndex (5,1,6), true, (34901/125000)⟩, ⟨areaIndex (3,4,6), true, (64701/250000)⟩, ⟨areaIndex (0,5,6), false, (155011/500000)⟩, ⟨areaIndex (0,3,6), false, (232927/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 37, 479, 5, 10, 12], ⟨areaIndex (4,5,6), false, (13511/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [12, 5, 480, 22, 12], ⟨areaIndex (5,1,6), false, (181979/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [3, 469, 35, 483, 464, 9], ⟨areaIndex (0,3,7), false, (552819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 470, 36, 484, 30, 43], ⟨areaIndex (0,5,7), true, (211061/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [5, 471, 37, 485, 26, 8], ⟨areaIndex (5,1,7), true, (53353/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [17, 0, 477, 479, 513, 45, 8], ⟨areaIndex (0,6,7), true, (30727/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [5, 473, 476, 480, 50, 49, 9], ⟨areaIndex (0,1,7), true, (63161/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, false⟩, [456, 38, 476, 479, 9, 486, 7], ⟨areaIndex (3,6,7), false, (256177/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (3,6,7), false, (256177/1000000)⟩, ⟨areaIndex (0,1,7), true, (63161/500000)⟩, ⟨areaIndex (0,6,7), true, (30727/250000)⟩, ⟨areaIndex (5,1,7), true, (53353/250000)⟩, ⟨areaIndex (0,5,7), true, (211061/1000000)⟩, ⟨areaIndex (0,3,7), false, (552819/1000000)⟩, ⟨areaIndex (5,1,6), false, (181979/500000)⟩, ⟨areaIndex (4,5,6), false, (13511/40000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [457, 39, 477, 480, 20, 476], ⟨areaIndex (5,1,7), false, (35423/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,9, false⟩, [458, 40, 478, 481, 24, 25], ⟨areaIndex (6,7,9), false, (121369/500000)⟩⟩, ⟨.polynomial 56, [52, 4, 43], ⟨areaIndex (0,3,7), true, (243839/500000)⟩⟩, ⟨.polynomial 45, [47, 7, 485], ⟨areaIndex (0,4,5), true, (214363/500000)⟩⟩, ⟨.polynomial 72, [17, 491, 49], ⟨areaIndex (3,4,1), true, (263707/500000)⟩⟩, ⟨.polynomial 63, [34, 492, 17], ⟨areaIndex (3,5,1), true, (762373/1000000)⟩⟩, ⟨.polynomial 0, [488, 486, 9], ⟨areaIndex (4,5,1), true, (99853/250000)⟩⟩, ⟨.polynomial 76, [3, 18, 523, 58, 21], ⟨areaIndex (0,4,1), true, (88229/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,4,1), true, (88229/500000)⟩, ⟨areaIndex (4,5,1), true, (99853/250000)⟩, ⟨areaIndex (3,5,1), true, (762373/1000000)⟩, ⟨areaIndex (3,4,1), true, (263707/500000)⟩, ⟨areaIndex (0,4,5), true, (214363/500000)⟩, ⟨areaIndex (0,3,7), true, (243839/500000)⟩, ⟨areaIndex (6,7,9), false, (121369/500000)⟩, ⟨areaIndex (5,1,7), false, (35423/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 69, [61, 25, 501, 37, 18], ⟨areaIndex (3,5,8), true, (38761/250000)⟩⟩, ⟨.polynomial 73, [3, 490, 0, 2, 465], ⟨areaIndex (3,4,5), true, (40467/250000)⟩⟩, ⟨.polynomial 77, [60, 493, 526, 39, 20], ⟨areaIndex (0,5,6), true, (29861/125000)⟩⟩, ⟨.polynomial 57, [0, 498, 22, 40, 17], ⟨areaIndex (0,3,6), true, (85023/500000)⟩⟩, ⟨.polynomial 78, [509, 36, 508, 28, 10], ⟨areaIndex (2,1,6), true, (71501/500000)⟩⟩, ⟨.polynomial 58, [10, 488, 15, 502, 13], ⟨areaIndex (0,5,7), true, (221661/1000000)⟩⟩, ⟨.polynomial 64, [4, 25, 7, 2, 8, 530, 35], ⟨areaIndex (0,5,6), true, (798/3125)⟩⟩, ⟨.polynomial 59, [9, 17, 502, 1, 44, 16, 20], ⟨areaIndex (5,1,6), true, (147971/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (5,1,6), true, (147971/500000)⟩, ⟨areaIndex (0,5,6), true, (798/3125)⟩, ⟨areaIndex (0,5,7), true, (221661/1000000)⟩, ⟨areaIndex (2,1,6), true, (71501/500000)⟩, ⟨areaIndex (0,3,6), true, (85023/500000)⟩, ⟨areaIndex (0,5,6), true, (29861/125000)⟩, ⟨areaIndex (3,4,5), true, (40467/250000)⟩, ⟨areaIndex (3,5,8), true, (38761/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 15, [496, 512, 493, 3, 42, 513, 470], ⟨areaIndex (2,4,6), true, (188323/1000000)⟩⟩, ⟨.polynomial 16, [9, 46, 28, 7, 533, 11, 487], ⟨areaIndex (4,1,6), true, (181469/1000000)⟩⟩, ⟨.polynomial 53, [520, 44, 514, 11, 51, 0, 482], ⟨areaIndex (5,6,9), true, (174741/1000000)⟩⟩, ⟨.polynomial 20, [48, 499, 494, 14, 508, 1, 39], ⟨areaIndex (3,6,7), true, (42861/200000)⟩⟩, ⟨.polynomial 21, [495, 46, 494, 2, 1, 500, 40], ⟨areaIndex (6,7,9), true, (2322/15625)⟩⟩, ⟨.polynomial 23, [16, 496, 3, 510, 508, 503, 20], ⟨areaIndex (3,4,6), true, (263159/1000000)⟩⟩, ⟨.polynomial 23, [17, 497, 4, 511, 509, 504, 32], ⟨areaIndex (5,1,7), true, (54921/250000)⟩⟩, ⟨.polynomial 74, [11, 539, 1], ⟨areaIndex (0,3,4), true, (105241/200000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,3,4), true, (105241/200000)⟩, ⟨areaIndex (5,1,7), true, (54921/250000)⟩, ⟨areaIndex (3,4,6), true, (263159/1000000)⟩, ⟨areaIndex (6,7,9), true, (2322/15625)⟩, ⟨areaIndex (3,6,7), true, (42861/200000)⟩, ⟨areaIndex (5,6,9), true, (174741/1000000)⟩, ⟨areaIndex (4,1,6), true, (181469/1000000)⟩, ⟨areaIndex (2,4,6), true, (188323/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 71, [2, 511, 6], ⟨areaIndex (3,4,1), true, (134407/250000)⟩⟩, ⟨.polynomial 68, [54, 512, 9], ⟨areaIndex (3,5,1), true, (779107/1000000)⟩⟩, ⟨.polynomial 32, [515, 6, 501], ⟨areaIndex (3,5,6), true, (80061/200000)⟩⟩, ⟨.polynomial 35, [509, 507, 4], ⟨areaIndex (4,5,1), true, (101421/250000)⟩⟩, ⟨.polynomial 37, [506, 505, 7], ⟨areaIndex (4,6,9), true, (20913/62500)⟩⟩, ⟨.polynomial 42, [1], ⟨areaIndex (3,4,1), false, (148579/250000)⟩⟩, ⟨.polynomial 42, [5], ⟨areaIndex (4,5,1), false, (115593/250000)⟩⟩, ⟨.polynomial 43, [21], ⟨areaIndex (3,5,1), false, (209533/250000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,5,1), false, (209533/250000)⟩, ⟨areaIndex (4,5,1), false, (115593/250000)⟩, ⟨areaIndex (3,4,1), false, (148579/250000)⟩, ⟨areaIndex (4,6,9), true, (20913/62500)⟩, ⟨areaIndex (4,5,1), true, (101421/250000)⟩, ⟨areaIndex (3,5,6), true, (80061/200000)⟩, ⟨areaIndex (3,5,1), true, (779107/1000000)⟩, ⟨areaIndex (3,4,1), true, (134407/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [502, 5, 17, 20, 502], ⟨areaIndex (0,5,6), false, (290441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [503, 6, 18, 21, 9, 23], ⟨areaIndex (3,4,6), true, (69171/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [497, 5, 530, 17, 554, 26, 543], ⟨areaIndex (0,1,6), true, (1594/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [5, 17, 522, 1, 25, 3], ⟨areaIndex (3,5,6), false, (212867/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [6, 18, 523, 2, 10, 8], ⟨areaIndex (5,1,6), true, (2411/8000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [1, 512, 17, 526, 25, 4], ⟨areaIndex (0,6,7), false, (31601/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [2, 513, 18, 527, 28, 521], ⟨areaIndex (4,5,7), true, (19261/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [3, 514, 19, 528, 13, 2], ⟨areaIndex (5,1,7), true, (236027/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (5,1,7), true, (236027/1000000)⟩, ⟨areaIndex (4,5,7), true, (19261/200000)⟩, ⟨areaIndex (0,6,7), false, (31601/250000)⟩, ⟨areaIndex (5,1,6), true, (2411/8000)⟩, ⟨areaIndex (3,5,6), false, (212867/500000)⟩, ⟨areaIndex (0,1,6), true, (1594/15625)⟩, ⟨areaIndex (3,4,6), true, (69171/250000)⟩, ⟨areaIndex (0,5,6), false, (290441/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [9, 0, 520, 1, 556, 25, 5], ⟨areaIndex (0,6,7), true, (63767/500000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,6,7), true, (63767/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 0) (u := 3) (low := (63767/500000)) (high := (31601/250000))
    hstate62 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpppmm
