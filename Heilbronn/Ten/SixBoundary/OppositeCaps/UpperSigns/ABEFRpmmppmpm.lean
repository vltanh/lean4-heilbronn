module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmpp

/-! The scalar contradiction of the AB/EF route Rpmmppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmppmpm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf9 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb10 := (Bracket.fact (7,2,5) false) :: tb9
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
  have hf12 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb13 := (Bracket.fact (7,8,0) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb14 := (Bracket.fact (7,8,1) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,9,2) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (7,9,3) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb17 := (Bracket.fact (6,9,4) false) :: tb16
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
  exact ht18

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,8), false, (1329069793/2761000000)⟩, ⟨areaIndex (3,8,9), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (171962279149/302500000000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,7), false, (48400/63001)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (71975803/125500000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (347/500)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1329069793/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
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
    cap_seed hs (0,3,7) true (48400/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((48400/63001))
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
    cap_seed hs (0,2,9) true (71975803/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((71975803/125500000))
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
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 2 5 3 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 1 3 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 7 3 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 9 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 3 4 9
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (5,6,2,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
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
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (3,7,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 2 7 0 3 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 3 6 2 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 4 1 3 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 4 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.six 4 9 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.supportPent (9,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 2 7 3 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 4 9 2 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 4 9 2 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.supportPent (3,7,5,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def terms : SignedPoly := earSupportTerms (3,4,5,6,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C95

namespace C96
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,0,1,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.six 3 5 0 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.six 3 5 1 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C113

namespace C114
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [(rel.index facts false).getD []]
end C115

namespace C116
def rel : Relation := Relation.six 5 6 0 2 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C118

namespace C119
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C119

namespace C120
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨3,1,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨4,5,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨6,4,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨7,2,3,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨7,2,3,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨9,0,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨9,5,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C147

namespace C148
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C148

namespace C149
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C149

namespace C150
def rel : Relation := Relation.six 0 1 2 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C150

namespace C151
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C151

namespace C152
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C152

namespace C153
def rel : Relation := Relation.six 0 7 5 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C153

namespace C154
def rel : Relation := Relation.six 2 4 0 3 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C154

namespace C155
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C155

namespace C156
def rel : Relation := Relation.six 2 4 0 3 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C156

namespace C157
def rel : Relation := Relation.six 2 4 3 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C157

namespace C158
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C158

namespace C159
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C159

namespace C160
def rel : Relation := Relation.six 2 5 0 3 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C160

namespace C161
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C161

namespace C162
def rel : Relation := Relation.six 2 5 0 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C162

namespace C163
def rel : Relation := Relation.six 2 5 0 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C163

namespace C164
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C164

namespace C165
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C165

namespace C166
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C166

namespace C167
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C167

namespace C168
def rel : Relation := Relation.six 2 5 1 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C168

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.1
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.2
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,5,6,2) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 4 5 6 2 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,6) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,6,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,6,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel false (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel false (by decide) (by decide +kernel),
    equation_clause hs C106.rel false (by decide) (by decide +kernel),
    equation_clause hs C107.rel false (by decide) (by decide +kernel),
    equation_clause hs C108.rel false (by decide) (by decide +kernel),
    equation_clause hs C109.rel false (by decide) (by decide +kernel),
    equation_clause hs C110.rel true (by decide) (by decide +kernel),
    equation_clause hs C111.rel true (by decide) (by decide +kernel),
    equation_clause hs C112.rel true (by decide) (by decide +kernel),
    equation_clause hs C113.rel false (by decide) (by decide +kernel),
    equation_clause hs C114.rel true (by decide) (by decide +kernel),
    equation_clause hs C115.rel false (by decide) (by decide +kernel),
    equation_clause hs C116.rel true (by decide) (by decide +kernel),
    equation_clause hs C117.rel true (by decide) (by decide +kernel),
    equation_clause hs C118.rel false (by decide) (by decide +kernel),
    equation_clause hs C119.rel true (by decide) (by decide +kernel),
    equation_clause hs C120.rel false (by decide) (by decide +kernel),
    equation_clause hs C121.rel true (by decide) (by decide +kernel),
    equation_clause hs C122.rel false (by decide) (by decide +kernel),
    equation_clause hs C123.rel false (by decide) (by decide +kernel),
    equation_clause hs C124.rel false (by decide) (by decide +kernel),
    equation_clause hs C125.rel false (by decide) (by decide +kernel),
    equation_clause hs C126.rel false (by decide) (by decide +kernel),
    equation_clause hs C127.rel false (by decide) (by decide +kernel),
    equation_clause hs C128.rel true (by decide) (by decide +kernel),
    equation_clause hs C129.rel true (by decide) (by decide +kernel),
    equation_clause hs C130.rel true (by decide) (by decide +kernel),
    equation_clause hs C131.rel false (by decide) (by decide +kernel),
    equation_clause hs C132.rel true (by decide) (by decide +kernel),
    equation_clause hs C133.rel true (by decide) (by decide +kernel),
    equation_clause hs C134.rel false (by decide) (by decide +kernel),
    equation_clause hs C135.rel true (by decide) (by decide +kernel),
    equation_clause hs C136.rel true (by decide) (by decide +kernel),
    equation_clause hs C137.rel false (by decide) (by decide +kernel),
    equation_clause hs C138.rel true (by decide) (by decide +kernel),
    equation_clause hs C139.rel true (by decide) (by decide +kernel),
    equation_clause hs C140.rel false (by decide) (by decide +kernel),
    equation_clause hs C141.rel false (by decide) (by decide +kernel),
    equation_clause hs C142.rel true (by decide) (by decide +kernel),
    equation_clause hs C143.rel false (by decide) (by decide +kernel),
    equation_clause hs C144.rel false (by decide) (by decide +kernel),
    equation_clause hs C145.rel false (by decide) (by decide +kernel),
    equation_clause hs C146.rel true (by decide) (by decide +kernel),
    equation_clause hs C147.rel false (by decide) (by decide +kernel),
    equation_clause hs C148.rel true (by decide) (by decide +kernel),
    equation_clause hs C149.rel true (by decide) (by decide +kernel),
    equation_clause hs C150.rel true (by decide) (by decide +kernel),
    equation_clause hs C151.rel true (by decide) (by decide +kernel),
    equation_clause hs C152.rel true (by decide) (by decide +kernel),
    equation_clause hs C153.rel true (by decide) (by decide +kernel),
    equation_clause hs C154.rel false (by decide) (by decide +kernel),
    equation_clause hs C155.rel true (by decide) (by decide +kernel),
    equation_clause hs C156.rel true (by decide) (by decide +kernel),
    equation_clause hs C157.rel false (by decide) (by decide +kernel),
    equation_clause hs C158.rel false (by decide) (by decide +kernel),
    equation_clause hs C159.rel true (by decide) (by decide +kernel),
    equation_clause hs C160.rel true (by decide) (by decide +kernel),
    equation_clause hs C161.rel false (by decide) (by decide +kernel),
    equation_clause hs C162.rel false (by decide) (by decide +kernel),
    equation_clause hs C163.rel false (by decide) (by decide +kernel),
    equation_clause hs C164.rel false (by decide) (by decide +kernel),
    equation_clause hs C165.rel false (by decide) (by decide +kernel),
    equation_clause hs C166.rel false (by decide) (by decide +kernel),
    equation_clause hs C167.rel true (by decide) (by decide +kernel),
    equation_clause hs C168.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 48, 24], ⟨areaIndex (2,7,9), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [1, 30, 25], ⟨areaIndex (1,7,9), false, (194791/500000)⟩⟩, ⟨.polynomial 2, [79, 49, 74, 58, 20], ⟨areaIndex (2,3,9), true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [79, 47, 78, 50, 13], ⟨areaIndex (0,2,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [55, 44, 1, 45, 6], ⟨areaIndex (2,3,4), true, (21567/200000)⟩⟩, ⟨.polynomial 5, [54, 29, 52, 34, 5], ⟨areaIndex (2,4,7), true, (180709/1000000)⟩⟩, ⟨.polynomial 6, [48, 30, 46, 35, 6], ⟨areaIndex (3,4,7), true, (180709/1000000)⟩⟩, ⟨.polynomial 7, [46, 39, 44, 41, 13], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (3,4,7), true, (180709/1000000)⟩, ⟨areaIndex (2,4,7), true, (180709/1000000)⟩, ⟨areaIndex (2,3,4), true, (21567/200000)⟩, ⟨areaIndex (0,2,9), true, (103239/1000000)⟩, ⟨areaIndex (2,3,9), true, (106073/1000000)⟩, ⟨areaIndex (1,7,9), false, (194791/500000)⟩, ⟨areaIndex (2,7,9), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [83, 36, 67, 57, 15], ⟨areaIndex (0,4,1), true, (115077/1000000)⟩⟩, ⟨.polynomial 9, [5, 37, 68, 56, 21], ⟨areaIndex (2,1,9), true, (55607/500000)⟩⟩, ⟨.polynomial 10, [7, 38, 0, 50, 19], ⟨areaIndex (3,1,9), true, (60911/500000)⟩⟩, ⟨.polynomial 11, [8, 37, 58, 46, 15], ⟨areaIndex (2,6,9), true, (28039/250000)⟩⟩, ⟨.polynomial 12, [40, 89, 2, 83, 59, 81, 22], ⟨areaIndex (0,3,9), true, (1733/12500)⟩⟩, ⟨.polynomial 13, [59, 76, 1, 80, 58, 79, 31], ⟨areaIndex (5,6,9), true, (60279/500000)⟩⟩, ⟨.polynomial 14, [42, 82, 3, 80, 54, 75, 19], ⟨areaIndex (0,6,9), true, (23233/200000)⟩⟩, ⟨.polynomial 15, [41, 70, 50, 65, 55, 61, 23], ⟨areaIndex (3,4,6), true, (154631/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,4,6), true, (154631/1000000)⟩, ⟨areaIndex (0,6,9), true, (23233/200000)⟩, ⟨areaIndex (5,6,9), true, (60279/500000)⟩, ⟨areaIndex (0,3,9), true, (1733/12500)⟩, ⟨areaIndex (2,6,9), true, (28039/250000)⟩, ⟨areaIndex (3,1,9), true, (60911/500000)⟩, ⟨areaIndex (2,1,9), true, (55607/500000)⟩, ⟨areaIndex (0,4,1), true, (115077/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [0, 6, 42, 70, 51, 65, 20], ⟨areaIndex (2,1,6), true, (98429/1000000)⟩⟩, ⟨.polynomial 17, [43, 69, 52, 11, 57, 60, 16], ⟨areaIndex (3,4,6), true, (38847/250000)⟩⟩, ⟨.polynomial 18, [83, 54, 42, 88, 81, 55, 24], ⟨areaIndex (0,7,9), true, (79367/500000)⟩⟩, ⟨.polynomial 19, [48, 55, 43, 58, 47, 56, 25], ⟨areaIndex (1,7,9), true, (79367/500000)⟩⟩, ⟨.polynomial 20, [47, 56, 44, 58, 46, 57, 26], ⟨areaIndex (6,7,9), true, (21037/200000)⟩⟩, ⟨.polynomial 21, [70, 56, 49, 74, 11, 3, 30], ⟨areaIndex (3,1,6), true, (5897/62500)⟩⟩, ⟨.polynomial 22, [89, 57, 55, 9, 88, 58, 26], ⟨areaIndex (0,5,6), true, (13489/125000)⟩⟩, ⟨.polynomial 23, [73, 58, 56, 20, 69, 63, 26], ⟨areaIndex (2,4,6), true, (6379/40000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,4,6), true, (6379/40000)⟩, ⟨areaIndex (0,5,6), true, (13489/125000)⟩, ⟨areaIndex (3,1,6), true, (5897/62500)⟩, ⟨areaIndex (6,7,9), true, (21037/200000)⟩, ⟨areaIndex (1,7,9), true, (79367/500000)⟩, ⟨areaIndex (0,7,9), true, (79367/500000)⟩, ⟨areaIndex (3,4,6), true, (38847/250000)⟩, ⟨areaIndex (2,1,6), true, (98429/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [19, 10, 64, 70, 21, 57, 33], ⟨areaIndex (3,5,6), true, (122233/1000000)⟩⟩, ⟨.polynomial 25, [20, 4, 65, 68, 22, 52, 34], ⟨areaIndex (3,6,7), true, (12229/125000)⟩⟩, ⟨.polynomial 26, [94, 92, 8], ⟨areaIndex (0,3,4), true, (85347/250000)⟩⟩, ⟨.polynomial 27, [95, 85, 1], ⟨areaIndex (0,3,7), true, (35479/125000)⟩⟩, ⟨.polynomial 28, [93, 9, 52], ⟨areaIndex (0,4,9), true, (172367/500000)⟩⟩, ⟨.polynomial 29, [23, 38, 53], ⟨areaIndex (2,7,9), false, (301393/500000)⟩⟩, ⟨.polynomial 30, [76, 18, 16], ⟨areaIndex (2,5,9), true, (162857/500000)⟩⟩, ⟨.polynomial 31, [14, 74, 51], ⟨areaIndex (2,1,7), true, (284429/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,1,7), true, (284429/1000000)⟩, ⟨areaIndex (2,5,9), true, (162857/500000)⟩, ⟨areaIndex (2,7,9), false, (301393/500000)⟩, ⟨areaIndex (0,4,9), true, (172367/500000)⟩, ⟨areaIndex (0,3,7), true, (35479/125000)⟩, ⟨areaIndex (0,3,4), true, (85347/250000)⟩, ⟨areaIndex (3,6,7), true, (12229/125000)⟩, ⟨areaIndex (3,5,6), true, (122233/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [75, 20, 11], ⟨areaIndex (2,7,9), true, (310341/1000000)⟩⟩, ⟨.polynomial 33, [26, 70, 65], ⟨areaIndex (3,4,5), true, (366709/1000000)⟩⟩, ⟨.polynomial 34, [27, 38, 58], ⟨areaIndex (3,7,9), false, (565621/1000000)⟩⟩, ⟨.polynomial 35, [10, 70, 21], ⟨areaIndex (3,5,9), true, (335791/1000000)⟩⟩, ⟨.polynomial 36, [10, 71, 15], ⟨areaIndex (3,7,9), true, (296017/1000000)⟩⟩, ⟨.polynomial 37, [69, 66, 29], ⟨areaIndex (4,5,1), true, (59931/200000)⟩⟩, ⟨.polynomial 38, [67, 62, 18], ⟨areaIndex (4,1,9), true, (172367/500000)⟩⟩, ⟨.polynomial 39, [66, 63, 18], ⟨areaIndex (4,6,9), true, (58237/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,6,9), true, (58237/200000)⟩, ⟨areaIndex (4,1,9), true, (172367/500000)⟩, ⟨areaIndex (4,5,1), true, (59931/200000)⟩, ⟨areaIndex (3,7,9), true, (296017/1000000)⟩, ⟨areaIndex (3,5,9), true, (335791/1000000)⟩, ⟨areaIndex (3,7,9), false, (565621/1000000)⟩, ⟨areaIndex (3,4,5), true, (366709/1000000)⟩, ⟨areaIndex (2,7,9), true, (310341/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [9, 57], ⟨areaIndex (0,5,9), true, (13253/125000)⟩⟩, ⟨.polynomial 41, [114, 11], ⟨areaIndex (0,2,9), true, (114603/1000000)⟩⟩, ⟨.polynomial 42, [2, 42], ⟨areaIndex (4,1,6), true, (15919/125000)⟩⟩, ⟨.polynomial 43, [76, 44], ⟨areaIndex (5,6,8), true, (36929/250000)⟩⟩, ⟨.polynomial 44, [39], ⟨areaIndex (2,3,1), true, (21567/200000)⟩⟩, ⟨.polynomial 45, [7], ⟨areaIndex (3,4,1), false, (140069/200000)⟩⟩, ⟨.polynomial 46, [12], ⟨areaIndex (3,5,1), false, (633291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [65, 23, 113, 121, 6, 16, 77], ⟨areaIndex (5,6,9), true, (1019/8000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,6,9), true, (1019/8000)⟩, ⟨areaIndex (3,5,1), false, (633291/1000000)⟩, ⟨areaIndex (3,4,1), false, (140069/200000)⟩, ⟨areaIndex (2,3,1), true, (21567/200000)⟩, ⟨areaIndex (5,6,8), true, (36929/250000)⟩, ⟨areaIndex (4,1,6), true, (15919/125000)⟩, ⟨areaIndex (0,2,9), true, (114603/1000000)⟩, ⟨areaIndex (0,5,9), true, (13253/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [66, 24, 114, 122, 108, 16, 77], ⟨areaIndex (1,6,7), true, (118801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [66, 95, 26, 123, 22, 44, 15], ⟨areaIndex (3,4,6), true, (34841/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [67, 96, 27, 124, 22, 102, 87], ⟨areaIndex (3,6,7), true, (371/3125)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [66, 1, 117, 119, 113, 90, 13], ⟨areaIndex (5,1,6), true, (152619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [66, 1, 110, 120, 116, 93, 77], ⟨areaIndex (4,6,8), true, (121743/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [66, 0, 110, 119, 130, 48, 104], ⟨areaIndex (2,3,6), true, (5927/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [66, 78, 35, 119, 131, 49, 51], ⟨areaIndex (2,3,7), true, (48627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [64, 15, 43, 31, 130, 46, 114], ⟨areaIndex (0,1,6), true, (5989/62500)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,1,6), true, (5989/62500)⟩, ⟨areaIndex (2,3,7), true, (48627/500000)⟩, ⟨areaIndex (2,3,6), true, (5927/62500)⟩, ⟨areaIndex (4,6,8), true, (121743/1000000)⟩, ⟨areaIndex (5,1,6), true, (152619/1000000)⟩, ⟨areaIndex (3,6,7), true, (371/3125)⟩, ⟨areaIndex (3,4,6), true, (34841/200000)⟩, ⟨areaIndex (1,6,7), true, (118801/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [65, 80, 23, 50, 74, 72], ⟨areaIndex (0,2,7), false, (148193/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 81, 24, 51, 132, 48, 116], ⟨areaIndex (0,1,7), true, (6301/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [66, 10, 46, 104, 53, 24, 98], ⟨areaIndex (3,4,6), true, (218789/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [67, 11, 47, 105, 4, 96, 22], ⟨areaIndex (3,6,7), true, (118793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [66, 92, 97, 53, 6, 36, 106], ⟨areaIndex (2,6,7), true, (26009/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [67, 93, 98, 54, 15, 14], ⟨areaIndex (3,1,7), false, (113227/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [68, 94, 99, 55, 101, 24], ⟨areaIndex (5,1,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [67, 23, 98, 4, 18, 112, 53], ⟨areaIndex (2,1,6), true, (71897/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,1,6), true, (71897/500000)⟩, ⟨areaIndex (5,1,7), true, (1828/15625)⟩, ⟨areaIndex (3,1,7), false, (113227/200000)⟩, ⟨areaIndex (2,6,7), true, (26009/250000)⟩, ⟨areaIndex (3,6,7), true, (118793/1000000)⟩, ⟨areaIndex (3,4,6), true, (218789/1000000)⟩, ⟨areaIndex (0,1,7), true, (6301/62500)⟩, ⟨areaIndex (0,2,7), false, (148193/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [68, 24, 99, 5, 18, 25], ⟨areaIndex (4,1,6), false, (350323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [69, 25, 100, 6, 69], ⟨areaIndex (4,6,9), false, (527541/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [4, 17, 6, 44, 30, 89, 87], ⟨areaIndex (5,6,9), true, (35987/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,2, false⟩, [32, 46, 102, 7, 144, 140, 25], ⟨areaIndex (0,2,6), true, (128119/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [68, 48, 92, 97, 134, 12, 53], ⟨areaIndex (0,6,7), true, (97199/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,9, false⟩, [69, 49, 93, 98, 81, 128], ⟨areaIndex (0,7,9), false, (553073/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [70, 50, 94, 99, 65, 25, 67], ⟨areaIndex (2,3,7), true, (106843/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [71, 51, 95, 100, 80, 61], ⟨areaIndex (2,7,9), false, (115057/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,7,9), false, (115057/200000)⟩, ⟨areaIndex (2,3,7), true, (106843/1000000)⟩, ⟨areaIndex (0,7,9), false, (553073/1000000)⟩, ⟨areaIndex (0,6,7), true, (97199/1000000)⟩, ⟨areaIndex (0,2,6), true, (128119/1000000)⟩, ⟨areaIndex (5,6,9), true, (35987/250000)⟩, ⟨areaIndex (4,6,9), false, (527541/1000000)⟩, ⟨areaIndex (4,1,6), false, (350323/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,9, false⟩, [72, 52, 96, 101, 76, 61], ⟨areaIndex (3,7,9), false, (8569/15625)⟩⟩, ⟨.polynomial 47, [5, 139, 49], ⟨areaIndex (0,2,4), true, (190297/500000)⟩⟩, ⟨.polynomial 48, [6, 5, 13], ⟨areaIndex (0,2,7), true, (164677/500000)⟩⟩, ⟨.polynomial 49, [143, 141, 16], ⟨areaIndex (0,3,4), true, (404789/1000000)⟩⟩, ⟨.polynomial 50, [142, 133, 23], ⟨areaIndex (0,4,8), true, (307743/1000000)⟩⟩, ⟨.polynomial 51, [53, 13, 34], ⟨areaIndex (2,4,1), true, (430621/1000000)⟩⟩, ⟨.polynomial 52, [124, 14, 26], ⟨areaIndex (2,5,1), true, (389413/1000000)⟩⟩, ⟨.polynomial 53, [15, 18, 30], ⟨areaIndex (2,1,7), true, (366631/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,1,7), true, (366631/1000000)⟩, ⟨areaIndex (2,5,1), true, (389413/1000000)⟩, ⟨areaIndex (2,4,1), true, (430621/1000000)⟩, ⟨areaIndex (0,4,8), true, (307743/1000000)⟩, ⟨areaIndex (0,3,4), true, (404789/1000000)⟩, ⟨areaIndex (0,2,7), true, (164677/500000)⟩, ⟨areaIndex (0,2,4), true, (190297/500000)⟩, ⟨areaIndex (3,7,9), false, (8569/15625)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [21, 58, 37], ⟨areaIndex (3,4,1), true, (440493/1000000)⟩⟩, ⟨.polynomial 55, [56, 116, 14], ⟨areaIndex (3,5,9), true, (359181/1000000)⟩⟩, ⟨.polynomial 56, [60, 22, 33], ⟨areaIndex (3,1,7), true, (165973/500000)⟩⟩, ⟨.polynomial 57, [23, 118, 62], ⟨areaIndex (3,7,9), true, (158489/500000)⟩⟩, ⟨.polynomial 58, [116, 113, 21], ⟨areaIndex (4,5,1), true, (18937/62500)⟩⟩, ⟨.polynomial 3, [11, 75, 160, 132, 95], ⟨areaIndex (0,2,9), true, (15241/125000)⟩⟩, ⟨.polynomial 59, [81, 125, 41, 52, 40], ⟨areaIndex (2,3,5), true, (121813/1000000)⟩⟩, ⟨.polynomial 60, [82, 76, 42, 127, 41], ⟨areaIndex (2,3,9), true, (25123/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,3,9), true, (25123/200000)⟩, ⟨areaIndex (2,3,5), true, (121813/1000000)⟩, ⟨areaIndex (0,2,9), true, (15241/125000)⟩, ⟨areaIndex (4,5,1), true, (18937/62500)⟩, ⟨areaIndex (3,7,9), true, (158489/500000)⟩, ⟨areaIndex (3,1,7), true, (165973/500000)⟩, ⟨areaIndex (3,5,9), true, (359181/1000000)⟩, ⟨areaIndex (3,4,1), true, (440493/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [139, 128, 0, 129, 90], ⟨areaIndex (2,3,4), true, (110469/1000000)⟩⟩, ⟨.polynomial 61, [98, 43, 0, 50, 129], ⟨areaIndex (2,4,1), false, (414817/500000)⟩⟩, ⟨.polynomial 5, [12, 114, 137, 119, 90], ⟨areaIndex (2,4,7), true, (181711/1000000)⟩⟩, ⟨.polynomial 6, [10, 115, 131, 120, 91], ⟨areaIndex (3,4,7), true, (91653/500000)⟩⟩, ⟨.polynomial 8, [167, 53, 151, 14, 99], ⟨areaIndex (0,4,1), true, (25369/200000)⟩⟩, ⟨.polynomial 9, [7, 54, 152, 140, 105], ⟨areaIndex (2,1,9), true, (1984/15625)⟩⟩, ⟨.polynomial 10, [6, 55, 0, 134, 103], ⟨areaIndex (3,1,9), true, (18743/125000)⟩⟩, ⟨.polynomial 62, [61, 39, 10, 163, 134, 161, 49], ⟨areaIndex (0,5,6), true, (9173/62500)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,6), true, (9173/62500)⟩, ⟨areaIndex (3,1,9), true, (18743/125000)⟩, ⟨areaIndex (2,1,9), true, (1984/15625)⟩, ⟨areaIndex (0,4,1), true, (25369/200000)⟩, ⟨areaIndex (3,4,7), true, (91653/500000)⟩, ⟨areaIndex (2,4,7), true, (181711/1000000)⟩, ⟨areaIndex (2,4,1), false, (414817/500000)⟩, ⟨areaIndex (2,3,4), true, (110469/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 14, [57, 164, 1, 162, 136, 40, 50], ⟨areaIndex (0,6,9), true, (40161/250000)⟩⟩, ⟨.polynomial 63, [21, 3, 137, 172, 68, 52, 7], ⟨areaIndex (0,3,9), true, (184557/1000000)⟩⟩, ⟨.polynomial 64, [64, 34, 13, 44, 17, 144, 51], ⟨areaIndex (2,4,6), true, (193323/1000000)⟩⟩, ⟨.polynomial 65, [134, 24, 2, 28, 1, 38, 27], ⟨areaIndex (0,3,6), true, (116453/1000000)⟩⟩, ⟨.polynomial 66, [7, 18, 61, 170, 159, 66, 53], ⟨areaIndex (0,4,9), true, (356827/1000000)⟩⟩, ⟨.polynomial 18, [166, 19, 125, 171, 0, 138, 107], ⟨areaIndex (0,7,9), true, (36853/200000)⟩⟩, ⟨.polynomial 19, [131, 20, 126, 141, 63, 139, 108], ⟨areaIndex (1,7,9), true, (182311/1000000)⟩⟩, ⟨.polynomial 67, [23, 138, 0, 49, 9, 43, 31], ⟨areaIndex (3,1,6), true, (115541/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,1,6), true, (115541/1000000)⟩, ⟨areaIndex (1,7,9), true, (182311/1000000)⟩, ⟨areaIndex (0,7,9), true, (36853/200000)⟩, ⟨areaIndex (0,4,9), true, (356827/1000000)⟩, ⟨areaIndex (0,3,6), true, (116453/1000000)⟩, ⟨areaIndex (2,4,6), true, (193323/1000000)⟩, ⟨areaIndex (0,3,9), true, (184557/1000000)⟩, ⟨areaIndex (0,6,9), true, (40161/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [50, 65, 139, 26, 16, 61, 58], ⟨areaIndex (2,6,9), true, (7919/62500)⟩⟩, ⟨.polynomial 69, [80, 66, 140, 20, 23, 62, 59], ⟨areaIndex (5,6,9), true, (41429/250000)⟩⟩, ⟨.polynomial 70, [46, 67, 22, 63, 141, 135, 60], ⟨areaIndex (6,7,9), true, (128463/1000000)⟩⟩, ⟨.polynomial 71, [182, 67, 13, 173, 166, 8, 42], ⟨areaIndex (0,2,9), true, (16233/100000)⟩⟩, ⟨.polynomial 72, [178, 137, 170, 16, 177, 140, 61], ⟨areaIndex (0,4,7), true, (51451/500000)⟩⟩, ⟨.polynomial 73, [62, 118, 22, 70, 64, 139, 149], ⟨areaIndex (2,5,1), false, (362431/500000)⟩⟩, ⟨.polynomial 74, [149, 134, 27, 140, 147, 71, 114], ⟨areaIndex (5,1,7), true, (30501/250000)⟩⟩, ⟨.polynomial 24, [22, 5, 151, 157, 23, 144, 120], ⟨areaIndex (3,5,6), true, (134507/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,5,6), true, (134507/1000000)⟩, ⟨areaIndex (5,1,7), true, (30501/250000)⟩, ⟨areaIndex (2,5,1), false, (362431/500000)⟩, ⟨areaIndex (0,4,7), true, (51451/500000)⟩, ⟨areaIndex (0,2,9), true, (16233/100000)⟩, ⟨areaIndex (6,7,9), true, (128463/1000000)⟩, ⟨areaIndex (5,6,9), true, (41429/250000)⟩, ⟨areaIndex (2,6,9), true, (7919/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [3, 10, 136], ⟨areaIndex (0,4,9), true, (380167/1000000)⟩⟩, ⟨.polynomial 32, [52, 8, 6], ⟨areaIndex (2,7,9), true, (359203/1000000)⟩⟩, ⟨.polynomial 33, [22, 151, 146], ⟨areaIndex (3,4,5), true, (184653/500000)⟩⟩, ⟨.polynomial 75, [56, 11, 72], ⟨areaIndex (3,4,1), true, (230841/500000)⟩⟩, ⟨.polynomial 35, [4, 151, 10], ⟨areaIndex (3,5,9), true, (393223/1000000)⟩⟩, ⟨.polynomial 76, [13, 57, 68], ⟨areaIndex (3,1,7), true, (70627/200000)⟩⟩, ⟨.polynomial 37, [150, 147, 7], ⟨areaIndex (4,5,1), true, (77001/250000)⟩⟩, ⟨.polynomial 38, [148, 143, 16], ⟨areaIndex (4,1,9), true, (368311/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (4,1,9), true, (368311/1000000)⟩, ⟨areaIndex (4,5,1), true, (77001/250000)⟩, ⟨areaIndex (3,1,7), true, (70627/200000)⟩, ⟨areaIndex (3,5,9), true, (393223/1000000)⟩, ⟨areaIndex (3,4,1), true, (230841/500000)⟩, ⟨areaIndex (3,4,5), true, (184653/500000)⟩, ⟨areaIndex (2,7,9), true, (359203/1000000)⟩, ⟨areaIndex (0,4,9), true, (380167/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [147, 144, 13], ⟨areaIndex (4,6,9), true, (314463/1000000)⟩⟩, ⟨.polynomial 77, [44, 139], ⟨areaIndex (2,4,8), true, (50087/500000)⟩⟩, ⟨.polynomial 78, [2, 56], ⟨areaIndex (1,6,9), true, (8919/50000)⟩⟩, ⟨.polynomial 42, [2, 123], ⟨areaIndex (4,1,6), true, (137533/1000000)⟩⟩, ⟨.polynomial 44, [35], ⟨areaIndex (2,3,1), true, (110469/1000000)⟩⟩, ⟨.polynomial 45, [6], ⟨areaIndex (3,4,1), false, (172999/250000)⟩⟩, ⟨.polynomial 46, [11], ⟨areaIndex (3,5,1), false, (315347/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [145, 28, 193, 59, 189, 48, 8], ⟨areaIndex (5,1,6), true, (172873/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,1,6), true, (172873/1000000)⟩, ⟨areaIndex (3,5,1), false, (315347/500000)⟩, ⟨areaIndex (3,4,1), false, (172999/250000)⟩, ⟨areaIndex (2,3,1), true, (110469/1000000)⟩, ⟨areaIndex (4,1,6), true, (137533/1000000)⟩, ⟨areaIndex (1,6,9), true, (8919/50000)⟩, ⟨areaIndex (2,4,8), true, (50087/500000)⟩, ⟨areaIndex (4,6,9), true, (314463/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [146, 29, 194, 60, 70, 48, 157], ⟨areaIndex (1,6,7), true, (13207/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [72, 68, 60, 61, 52, 7, 154], ⟨areaIndex (4,6,8), true, (26373/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [141, 86, 187, 34, 207, 43, 181], ⟨areaIndex (2,3,6), true, (96057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [140, 10, 26, 32, 206, 38, 190], ⟨areaIndex (0,1,6), true, (24473/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [141, 156, 18, 41, 150, 148], ⟨areaIndex (0,2,7), false, (592639/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [142, 157, 19, 42, 208, 40, 192], ⟨areaIndex (0,1,7), true, (10687/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [24, 6, 70, 180, 63, 171, 16], ⟨areaIndex (3,6,7), true, (32419/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [63, 28, 30, 74, 46, 43, 175], ⟨areaIndex (3,4,6), true, (116019/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,4,6), true, (116019/500000)⟩, ⟨areaIndex (3,6,7), true, (32419/250000)⟩, ⟨areaIndex (0,1,7), true, (10687/100000)⟩, ⟨areaIndex (0,2,7), false, (592639/1000000)⟩, ⟨areaIndex (0,1,6), true, (24473/250000)⟩, ⟨areaIndex (2,3,6), true, (96057/1000000)⟩, ⟨areaIndex (4,6,8), true, (26373/200000)⟩, ⟨areaIndex (1,6,7), true, (13207/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [142, 168, 173, 44, 5, 37, 182], ⟨areaIndex (2,6,7), true, (109703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,4, true⟩, [141, 16, 172, 1, 141], ⟨areaIndex (3,4,6), false, (431867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [142, 17, 173, 2, 142], ⟨areaIndex (4,6,9), false, (128573/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,2, false⟩, [66, 32, 174, 4, 216, 64, 31], ⟨areaIndex (0,2,6), true, (74737/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [67, 33, 175, 5, 15, 60, 46], ⟨areaIndex (2,1,6), true, (157811/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [68, 34, 176, 6, 15, 170, 21], ⟨areaIndex (4,1,6), false, (154081/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [142, 39, 166, 171, 208, 10, 45], ⟨areaIndex (0,6,7), true, (1309/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [143, 40, 167, 172, 54, 18, 55], ⟨areaIndex (2,3,7), true, (28229/250000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,7), true, (28229/250000)⟩, ⟨areaIndex (0,6,7), true, (1309/12500)⟩, ⟨areaIndex (4,1,6), false, (154081/500000)⟩, ⟨areaIndex (2,1,6), true, (157811/1000000)⟩, ⟨areaIndex (0,2,6), true, (74737/500000)⟩, ⟨areaIndex (4,6,9), false, (128573/250000)⟩, ⟨areaIndex (3,4,6), false, (431867/1000000)⟩, ⟨areaIndex (2,6,7), true, (109703/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [144, 41, 168, 173, 153, 50], ⟨areaIndex (2,7,9), false, (286369/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [145, 42, 169, 174, 29, 185], ⟨areaIndex (3,4,7), true, (18673/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, false⟩, [146, 43, 170, 175, 8, 42, 181], ⟨areaIndex (3,6,7), false, (129307/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,9, false⟩, [147, 44, 171, 176, 151, 52], ⟨areaIndex (3,7,9), false, (8498/15625)⟩⟩, ⟨.polynomial 48, [8, 5, 11], ⟨areaIndex (0,2,7), true, (363897/1000000)⟩⟩, ⟨.polynomial 49, [49, 215, 13], ⟨areaIndex (0,3,4), true, (441491/1000000)⟩⟩, ⟨.polynomial 50, [216, 207, 20], ⟨areaIndex (0,4,8), true, (63573/200000)⟩⟩, ⟨.polynomial 51, [52, 10, 27], ⟨areaIndex (2,4,1), true, (488667/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,4,1), true, (488667/1000000)⟩, ⟨areaIndex (0,4,8), true, (63573/200000)⟩, ⟨areaIndex (0,3,4), true, (441491/1000000)⟩, ⟨areaIndex (0,2,7), true, (363897/1000000)⟩, ⟨areaIndex (3,7,9), false, (8498/15625)⟩, ⟨areaIndex (3,6,7), false, (129307/500000)⟩, ⟨areaIndex (3,4,7), true, (18673/100000)⟩, ⟨areaIndex (2,7,9), false, (286369/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [198, 11, 24], ⟨areaIndex (2,5,1), true, (105921/250000)⟩⟩, ⟨.polynomial 53, [12, 16, 24], ⟨areaIndex (2,1,7), true, (12487/31250)⟩⟩, ⟨.polynomial 79, [9, 17, 47], ⟨areaIndex (2,6,9), false, (83643/250000)⟩⟩, ⟨.polynomial 80, [9, 192, 187], ⟨areaIndex (3,4,5), true, (37273/100000)⟩⟩, ⟨.polynomial 54, [20, 52, 32], ⟨areaIndex (3,4,1), true, (60639/125000)⟩⟩, ⟨.polynomial 57, [22, 192, 50], ⟨areaIndex (3,7,9), true, (351139/1000000)⟩⟩, ⟨.polynomial 59, [69, 197, 33, 2, 32], ⟨areaIndex (2,3,5), true, (25451/200000)⟩⟩, ⟨.polynomial 60, [70, 64, 34, 199, 33], ⟨areaIndex (2,3,9), true, (5389/40000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,3,9), true, (5389/40000)⟩, ⟨areaIndex (2,3,5), true, (25451/200000)⟩, ⟨areaIndex (3,7,9), true, (351139/1000000)⟩, ⟨areaIndex (3,4,1), true, (60639/125000)⟩, ⟨areaIndex (3,4,5), true, (37273/100000)⟩, ⟨areaIndex (2,6,9), false, (83643/250000)⟩, ⟨areaIndex (2,1,7), true, (12487/31250)⟩, ⟨areaIndex (2,5,1), true, (105921/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 4, [211, 200, 0, 201, 162], ⟨areaIndex (2,3,4), true, (111697/1000000)⟩⟩, ⟨.polynomial 61, [170, 35, 0, 41, 201], ⟨areaIndex (2,4,1), false, (162937/200000)⟩⟩, ⟨.polynomial 5, [10, 186, 209, 191, 162], ⟨areaIndex (2,4,7), true, (19109/100000)⟩⟩, ⟨.polynomial 6, [6, 187, 203, 192, 163], ⟨areaIndex (3,4,7), true, (38103/200000)⟩⟩, ⟨.polynomial 8, [239, 44, 223, 12, 171], ⟨areaIndex (0,4,1), true, (70099/500000)⟩⟩, ⟨.polynomial 81, [10, 27, 66, 200, 44], ⟨areaIndex (2,3,6), false, (40231/100000)⟩⟩, ⟨.polynomial 9, [58, 46, 225, 213, 178], ⟨areaIndex (2,1,9), true, (14813/100000)⟩⟩, ⟨.polynomial 10, [7, 47, 0, 207, 176], ⟨areaIndex (3,1,9), true, (1739/10000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,1,9), true, (1739/10000)⟩, ⟨areaIndex (2,1,9), true, (14813/100000)⟩, ⟨areaIndex (2,3,6), false, (40231/100000)⟩, ⟨areaIndex (0,4,1), true, (70099/500000)⟩, ⟨areaIndex (3,4,7), true, (38103/200000)⟩, ⟨areaIndex (2,4,7), true, (19109/100000)⟩, ⟨areaIndex (2,4,1), false, (162937/200000)⟩, ⟨areaIndex (2,3,4), true, (111697/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [12, 36, 49, 68, 207, 234, 42], ⟨areaIndex (0,5,6), true, (161599/1000000)⟩⟩, ⟨.polynomial 14, [49, 69, 1, 235, 209, 37, 43], ⟨areaIndex (0,6,9), true, (22941/125000)⟩⟩, ⟨.polynomial 63, [20, 3, 210, 245, 57, 45, 8], ⟨areaIndex (0,3,9), true, (105523/500000)⟩⟩, ⟨.polynomial 64, [15, 30, 52, 40, 14, 217, 44], ⟨areaIndex (2,4,6), true, (105853/500000)⟩⟩, ⟨.polynomial 65, [207, 23, 2, 28, 1, 35, 27], ⟨areaIndex (0,3,6), true, (27139/200000)⟩⟩, ⟨.polynomial 82, [50, 29, 208, 19, 5, 36, 28], ⟨areaIndex (3,1,6), true, (1667/12500)⟩⟩, ⟨.polynomial 19, [203, 57, 198, 213, 54, 211, 180], ⟨areaIndex (1,7,9), true, (9581/50000)⟩⟩, ⟨.polynomial 69, [63, 55, 210, 56, 58, 51, 49], ⟨areaIndex (5,6,9), true, (5973/31250)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (5,6,9), true, (5973/31250)⟩, ⟨areaIndex (1,7,9), true, (9581/50000)⟩, ⟨areaIndex (3,1,6), true, (1667/12500)⟩, ⟨areaIndex (0,3,6), true, (27139/200000)⟩, ⟨areaIndex (2,4,6), true, (105853/500000)⟩, ⟨areaIndex (0,3,9), true, (105523/500000)⟩, ⟨areaIndex (0,6,9), true, (22941/125000)⟩, ⟨areaIndex (0,5,6), true, (161599/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 70, [41, 56, 18, 52, 211, 205, 50], ⟨areaIndex (6,7,9), true, (75653/500000)⟩⟩, ⟨.polynomial 71, [252, 56, 10, 243, 236, 5, 35], ⟨areaIndex (0,2,9), true, (25437/125000)⟩⟩, ⟨.polynomial 73, [51, 187, 19, 58, 53, 208, 218], ⟨areaIndex (2,5,1), false, (714203/1000000)⟩⟩, ⟨.polynomial 83, [20, 203, 216, 226, 35, 209, 183], ⟨areaIndex (2,5,7), true, (25877/250000)⟩⟩, ⟨.polynomial 84, [27, 204, 26, 210, 0, 60, 189], ⟨areaIndex (5,1,7), true, (130847/1000000)⟩⟩, ⟨.polynomial 24, [20, 5, 221, 227, 21, 214, 190], ⟨areaIndex (3,5,6), true, (70439/500000)⟩⟩, ⟨.polynomial 85, [21, 59, 30, 217, 57, 61, 56], ⟨areaIndex (2,6,9), true, (72333/500000)⟩⟩, ⟨.polynomial 86, [10, 14, 1], ⟨areaIndex (0,3,5), true, (109543/250000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,3,5), true, (109543/250000)⟩, ⟨areaIndex (2,6,9), true, (72333/500000)⟩, ⟨areaIndex (3,5,6), true, (70439/500000)⟩, ⟨areaIndex (5,1,7), true, (130847/1000000)⟩, ⟨areaIndex (2,5,7), true, (25877/250000)⟩, ⟨areaIndex (2,5,1), false, (714203/1000000)⟩, ⟨areaIndex (0,2,9), true, (25437/125000)⟩, ⟨areaIndex (6,7,9), true, (75653/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 32, [47, 1, 7], ⟨areaIndex (2,7,9), true, (16227/40000)⟩⟩, ⟨.polynomial 33, [21, 222, 217], ⟨areaIndex (3,4,5), true, (75303/200000)⟩⟩, ⟨.polynomial 75, [50, 12, 62], ⟨areaIndex (3,4,1), true, (502931/1000000)⟩⟩, ⟨.polynomial 87, [61, 227, 187], ⟨areaIndex (3,1,9), false, (286789/500000)⟩⟩, ⟨.polynomial 88, [6, 14, 60], ⟨areaIndex (3,5,1), true, (447111/1000000)⟩⟩, ⟨.polynomial 35, [7, 224, 13], ⟨areaIndex (3,5,9), true, (212507/500000)⟩⟩, ⟨.polynomial 76, [16, 55, 61], ⟨areaIndex (3,1,7), true, (197553/500000)⟩⟩, ⟨.polynomial 37, [223, 220, 10], ⟨areaIndex (4,5,1), true, (316847/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,5,1), true, (316847/1000000)⟩, ⟨areaIndex (3,1,7), true, (197553/500000)⟩, ⟨areaIndex (3,5,9), true, (212507/500000)⟩, ⟨areaIndex (3,5,1), true, (447111/1000000)⟩, ⟨areaIndex (3,1,9), false, (286789/500000)⟩, ⟨areaIndex (3,4,1), true, (502931/1000000)⟩, ⟨areaIndex (3,4,5), true, (75303/200000)⟩, ⟨areaIndex (2,7,9), true, (16227/40000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 38, [221, 216, 17], ⟨areaIndex (4,1,9), true, (18881/50000)⟩⟩, ⟨.polynomial 39, [220, 217, 16], ⟨areaIndex (4,6,9), true, (168653/500000)⟩⟩, ⟨.polynomial 77, [43, 212], ⟨areaIndex (2,4,8), true, (103469/1000000)⟩⟩, ⟨.polynomial 78, [2, 56], ⟨areaIndex (1,6,9), true, (187779/1000000)⟩⟩, ⟨.polynomial 42, [2, 196], ⟨areaIndex (4,1,6), true, (147523/1000000)⟩⟩, ⟨.polynomial 89, [50, 31], ⟨areaIndex (2,3,7), false, (426239/1000000)⟩⟩, ⟨.polynomial 44, [37], ⟨areaIndex (2,3,1), true, (111697/1000000)⟩⟩, ⟨.polynomial 45, [7], ⟨areaIndex (3,4,1), false, (683153/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,4,1), false, (683153/1000000)⟩, ⟨areaIndex (2,3,1), true, (111697/1000000)⟩, ⟨areaIndex (2,3,7), false, (426239/1000000)⟩, ⟨areaIndex (4,1,6), true, (147523/1000000)⟩, ⟨areaIndex (1,6,9), true, (187779/1000000)⟩, ⟨areaIndex (2,4,8), true, (103469/1000000)⟩, ⟨areaIndex (4,6,9), true, (168653/500000)⟩, ⟨areaIndex (4,1,9), true, (18881/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 45, [13], ⟨areaIndex (4,5,1), false, (497069/1000000)⟩⟩, ⟨.polynomial 46, [15], ⟨areaIndex (3,5,1), false, (124697/200000)⟩⟩, ⟨.polynomial 46, [13], ⟨areaIndex (3,4,5), false, (552889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [221, 31, 269, 63, 265, 50, 11], ⟨areaIndex (5,1,6), true, (93031/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [222, 32, 270, 64, 70, 50, 233], ⟨areaIndex (1,6,7), true, (138577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 2,3, true⟩, [72, 68, 62, 65, 224, 7], ⟨areaIndex (2,3,6), false, (44377/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [73, 69, 63, 66, 55, 11, 231], ⟨areaIndex (4,6,8), true, (68237/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [218, 163, 264, 38, 284, 48, 258], ⟨areaIndex (2,3,6), true, (48317/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,3,6), true, (48317/500000)⟩, ⟨areaIndex (4,6,8), true, (68237/500000)⟩, ⟨areaIndex (2,3,6), false, (44377/125000)⟩, ⟨areaIndex (1,6,7), true, (138577/1000000)⟩, ⟨areaIndex (5,1,6), true, (93031/500000)⟩, ⟨areaIndex (3,4,5), false, (552889/1000000)⟩, ⟨areaIndex (3,5,1), false, (124697/200000)⟩, ⟨areaIndex (4,5,1), false, (497069/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [217, 14, 25, 36, 283, 43, 267], ⟨areaIndex (0,1,6), true, (10079/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [218, 233, 24, 46, 227, 225], ⟨areaIndex (0,2,7), false, (18481/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [219, 234, 25, 47, 285, 45, 269], ⟨areaIndex (0,1,7), true, (22969/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [32, 7, 70, 257, 67, 248, 20], ⟨areaIndex (3,6,7), true, (137527/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [67, 35, 29, 75, 51, 48, 252], ⟨areaIndex (3,4,6), true, (12157/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 245, 250, 49, 5, 41, 259], ⟨areaIndex (2,6,7), true, (56789/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [14, 17, 40, 1, 14], ⟨areaIndex (3,4,6), false, (40227/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [15, 18, 41, 2, 27, 215], ⟨areaIndex (1,6,9), false, (74059/200000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,6,9), false, (74059/200000)⟩, ⟨areaIndex (3,4,6), false, (40227/100000)⟩, ⟨areaIndex (2,6,7), true, (56789/500000)⟩, ⟨areaIndex (3,4,6), true, (12157/50000)⟩, ⟨areaIndex (3,6,7), true, (137527/1000000)⟩, ⟨areaIndex (0,1,7), true, (22969/200000)⟩, ⟨areaIndex (0,2,7), false, (18481/31250)⟩, ⟨areaIndex (0,1,6), true, (10079/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 0,2, false⟩, [68, 39, 251, 4, 293, 67, 38], ⟨areaIndex (0,2,6), true, (167263/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [69, 40, 252, 5, 18, 63, 50], ⟨areaIndex (2,1,6), true, (170137/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [70, 41, 253, 6, 18, 247, 25], ⟨areaIndex (4,1,6), false, (1411/5000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [18, 38, 248, 251, 19, 17], ⟨areaIndex (3,1,7), false, (272087/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [220, 45, 244, 249, 286, 11, 50], ⟨areaIndex (0,6,7), true, (21777/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [221, 46, 245, 250, 60, 22, 61], ⟨areaIndex (2,3,7), true, (115417/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [222, 47, 246, 251, 231, 55], ⟨areaIndex (2,7,9), false, (14233/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [223, 48, 247, 252, 36, 263], ⟨areaIndex (3,4,7), true, (96697/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,7), true, (96697/500000)⟩, ⟨areaIndex (2,7,9), false, (14233/25000)⟩, ⟨areaIndex (2,3,7), true, (115417/1000000)⟩, ⟨areaIndex (0,6,7), true, (21777/200000)⟩, ⟨areaIndex (3,1,7), false, (272087/500000)⟩, ⟨areaIndex (4,1,6), false, (1411/5000)⟩, ⟨areaIndex (2,1,6), true, (170137/1000000)⟩, ⟨areaIndex (0,2,6), true, (167263/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,6, false⟩, [224, 49, 248, 253, 9, 50, 259], ⟨areaIndex (3,6,7), false, (117851/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,9, false⟩, [225, 50, 249, 254, 229, 57], ⟨areaIndex (3,7,9), false, (270001/500000)⟩⟩, ⟨.polynomial 90, [11, 20], ⟨areaIndex (2,3,4), false, (15557/31250)⟩⟩, ⟨.polynomial 47, [10, 293, 55], ⟨areaIndex (0,2,4), true, (471969/1000000)⟩⟩, ⟨.polynomial 48, [11, 7, 14], ⟨areaIndex (0,2,7), true, (194863/500000)⟩⟩, ⟨.polynomial 49, [56, 295, 16], ⟨areaIndex (0,3,4), true, (94367/200000)⟩⟩, ⟨.polynomial 50, [296, 287, 23], ⟨areaIndex (0,4,8), true, (161237/500000)⟩⟩, ⟨.polynomial 51, [59, 13, 34], ⟨areaIndex (2,4,1), true, (264683/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,4,1), true, (264683/500000)⟩, ⟨areaIndex (0,4,8), true, (161237/500000)⟩, ⟨areaIndex (0,3,4), true, (94367/200000)⟩, ⟨areaIndex (0,2,7), true, (194863/500000)⟩, ⟨areaIndex (0,2,4), true, (471969/1000000)⟩, ⟨areaIndex (2,3,4), false, (15557/31250)⟩, ⟨areaIndex (3,7,9), false, (270001/500000)⟩, ⟨areaIndex (3,6,7), false, (117851/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 52, [278, 14, 28], ⟨areaIndex (2,5,1), true, (449199/1000000)⟩⟩, ⟨.polynomial 53, [15, 19, 28], ⟨areaIndex (2,1,7), true, (105573/250000)⟩⟩, ⟨.polynomial 79, [20, 51, 57], ⟨areaIndex (2,7,9), true, (8191/20000)⟩⟩, ⟨.polynomial 79, [12, 21, 58], ⟨areaIndex (2,6,9), false, (76109/250000)⟩⟩, ⟨.polynomial 80, [12, 273, 268], ⟨areaIndex (3,4,5), true, (189697/500000)⟩⟩, ⟨.polynomial 54, [24, 63, 40], ⟨areaIndex (3,4,1), true, (524023/1000000)⟩⟩, ⟨.polynomial 91, [56, 64, 34], ⟨areaIndex (3,5,1), true, (4603/10000)⟩⟩, ⟨.polynomial 56, [65, 27, 34], ⟨areaIndex (3,1,7), true, (51183/125000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,1,7), true, (51183/125000)⟩, ⟨areaIndex (3,5,1), true, (4603/10000)⟩, ⟨areaIndex (3,4,1), true, (524023/1000000)⟩, ⟨areaIndex (3,4,5), true, (189697/500000)⟩, ⟨areaIndex (2,6,9), false, (76109/250000)⟩, ⟨areaIndex (2,7,9), true, (8191/20000)⟩, ⟨areaIndex (2,1,7), true, (105573/250000)⟩, ⟨areaIndex (2,5,1), true, (449199/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 56, [20, 28, 35], ⟨areaIndex (3,1,6), false, (26807/100000)⟩⟩, ⟨.polynomial 57, [29, 276, 64], ⟨areaIndex (3,7,9), true, (381833/1000000)⟩⟩, ⟨.polynomial 59, [81, 3, 43, 5, 42], ⟨areaIndex (2,3,5), true, (137291/1000000)⟩⟩, ⟨.polynomial 60, [82, 75, 44, 283, 43], ⟨areaIndex (2,3,9), true, (141903/1000000)⟩⟩, ⟨.polynomial 4, [295, 284, 0, 285, 246], ⟨areaIndex (2,3,4), true, (22533/200000)⟩⟩, ⟨.polynomial 4, [296, 285, 1, 286, 18], ⟨areaIndex (3,8,9), true, (156157/1000000)⟩⟩, ⟨.polynomial 92, [287, 276, 286, 277, 43], ⟨areaIndex (4,8,9), true, (132379/1000000)⟩⟩, ⟨.polynomial 6, [9, 271, 287, 276, 247], ⟨areaIndex (3,4,7), true, (98401/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,4,7), true, (98401/500000)⟩, ⟨areaIndex (4,8,9), true, (132379/1000000)⟩, ⟨areaIndex (3,8,9), true, (156157/1000000)⟩, ⟨areaIndex (2,3,4), true, (22533/200000)⟩, ⟨areaIndex (2,3,9), true, (141903/1000000)⟩, ⟨areaIndex (2,3,5), true, (137291/1000000)⟩, ⟨areaIndex (3,7,9), true, (381833/1000000)⟩, ⟨areaIndex (3,1,6), false, (26807/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 8, [323, 55, 307, 16, 255], ⟨areaIndex (0,4,1), true, (7419/50000)⟩⟩, ⟨.polynomial 81, [13, 34, 77, 284, 55], ⟨areaIndex (2,3,6), false, (3047/10000)⟩⟩, ⟨.polynomial 93, [16, 274, 15, 279, 248], ⟨areaIndex (2,4,7), true, (7943/40000)⟩⟩, ⟨.polynomial 9, [73, 58, 310, 298, 263], ⟨areaIndex (2,1,9), true, (168451/1000000)⟩⟩, ⟨.polynomial 10, [8, 59, 0, 292, 261], ⟨areaIndex (3,1,9), true, (97257/500000)⟩⟩, ⟨.polynomial 62, [16, 44, 61, 80, 14, 319, 53], ⟨areaIndex (0,5,6), true, (45393/250000)⟩⟩, ⟨.polynomial 64, [17, 36, 62, 46, 16, 300, 52], ⟨areaIndex (2,4,6), true, (230801/1000000)⟩⟩, ⟨.polynomial 82, [59, 33, 290, 21, 2, 41, 32], ⟨areaIndex (3,1,6), true, (29171/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,1,6), true, (29171/200000)⟩, ⟨areaIndex (2,4,6), true, (230801/1000000)⟩, ⟨areaIndex (0,5,6), true, (45393/250000)⟩, ⟨areaIndex (3,1,9), true, (97257/500000)⟩, ⟨areaIndex (2,1,9), true, (168451/1000000)⟩, ⟨areaIndex (2,4,7), true, (7943/40000)⟩, ⟨areaIndex (2,3,6), false, (3047/10000)⟩, ⟨areaIndex (0,4,1), true, (7419/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 66, [7, 66, 63, 72, 315, 19, 54], ⟨areaIndex (0,4,9), true, (423121/1000000)⟩⟩, ⟨.polynomial 19, [286, 67, 281, 18, 64, 294, 54], ⟨areaIndex (1,7,9), true, (106217/500000)⟩⟩, ⟨.polynomial 94, [30, 293, 1, 50, 80, 45, 267], ⟨areaIndex (0,3,6), true, (153177/1000000)⟩⟩, ⟨.polynomial 69, [77, 66, 294, 67, 69, 62, 59], ⟨areaIndex (5,6,9), true, (13299/62500)⟩⟩, ⟨.polynomial 70, [48, 67, 18, 63, 295, 289, 60], ⟨areaIndex (6,7,9), true, (85567/500000)⟩⟩, ⟨.polynomial 71, [336, 67, 9, 327, 320, 6, 42], ⟨areaIndex (0,2,9), true, (48547/200000)⟩⟩, ⟨.polynomial 72, [78, 291, 324, 14, 331, 294, 60], ⟨areaIndex (0,4,7), true, (21717/200000)⟩⟩, ⟨.polynomial 73, [61, 272, 20, 70, 64, 293, 303], ⟨areaIndex (2,5,1), false, (348883/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,5,1), false, (348883/500000)⟩, ⟨areaIndex (0,4,7), true, (21717/200000)⟩, ⟨areaIndex (0,2,9), true, (48547/200000)⟩, ⟨areaIndex (6,7,9), true, (85567/500000)⟩, ⟨areaIndex (5,6,9), true, (13299/62500)⟩, ⟨areaIndex (0,3,6), true, (153177/1000000)⟩, ⟨areaIndex (1,7,9), true, (106217/500000)⟩, ⟨areaIndex (0,4,9), true, (423121/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 74, [25, 288, 24, 294, 301, 71, 268], ⟨areaIndex (5,1,7), true, (138213/1000000)⟩⟩, ⟨.polynomial 24, [20, 5, 305, 311, 21, 298, 274], ⟨areaIndex (3,5,6), true, (146157/1000000)⟩⟩, ⟨.polynomial 85, [21, 70, 34, 301, 67, 72, 66], ⟨areaIndex (2,6,9), true, (158183/1000000)⟩⟩, ⟨.polynomial 95, [37, 9, 18, 25, 336, 291, 67], ⟨areaIndex (0,7,9), true, (60579/250000)⟩⟩, ⟨.polynomial 96, [51, 334, 13], ⟨areaIndex (0,2,4), true, (61383/125000)⟩⟩, ⟨.polynomial 86, [10, 15, 3], ⟨areaIndex (0,3,5), true, (240453/500000)⟩⟩, ⟨.polynomial 28, [7, 2, 294], ⟨areaIndex (0,4,9), true, (443901/1000000)⟩⟩, ⟨.polynomial 97, [16, 280, 4], ⟨areaIndex (4,6,9), false, (487511/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (4,6,9), false, (487511/1000000)⟩, ⟨areaIndex (0,4,9), true, (443901/1000000)⟩, ⟨areaIndex (0,3,5), true, (240453/500000)⟩, ⟨areaIndex (0,2,4), true, (61383/125000)⟩, ⟨areaIndex (0,7,9), true, (60579/250000)⟩, ⟨areaIndex (2,6,9), true, (158183/1000000)⟩, ⟨areaIndex (3,5,6), true, (146157/1000000)⟩, ⟨areaIndex (5,1,7), true, (138213/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 30, [318, 5, 12], ⟨areaIndex (2,5,9), true, (463967/1000000)⟩⟩, ⟨.polynomial 32, [59, 6, 12], ⟨areaIndex (2,7,9), true, (88579/200000)⟩⟩, ⟨.polynomial 33, [26, 311, 306], ⟨areaIndex (3,4,5), true, (191401/500000)⟩⟩, ⟨.polynomial 75, [62, 19, 78], ⟨areaIndex (3,4,1), true, (268259/500000)⟩⟩, ⟨.polynomial 88, [10, 20, 72], ⟨areaIndex (3,5,1), true, (239037/500000)⟩⟩, ⟨.polynomial 35, [11, 312, 17], ⟨areaIndex (3,5,9), true, (451941/1000000)⟩⟩, ⟨.polynomial 76, [22, 66, 73], ⟨areaIndex (3,1,7), true, (421959/1000000)⟩⟩, ⟨.polynomial 98, [38, 314, 63], ⟨areaIndex (3,1,9), false, (109073/200000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,1,9), false, (109073/200000)⟩, ⟨areaIndex (3,1,7), true, (421959/1000000)⟩, ⟨areaIndex (3,5,9), true, (451941/1000000)⟩, ⟨areaIndex (3,5,1), true, (239037/500000)⟩, ⟨areaIndex (3,4,1), true, (268259/500000)⟩, ⟨areaIndex (3,4,5), true, (191401/500000)⟩, ⟨areaIndex (2,7,9), true, (88579/200000)⟩, ⟨areaIndex (2,5,9), true, (463967/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 37, [312, 309, 15], ⟨areaIndex (4,5,1), true, (324213/1000000)⟩⟩, ⟨.polynomial 38, [310, 305, 23], ⟨areaIndex (4,1,9), true, (199217/500000)⟩⟩, ⟨.polynomial 39, [309, 306, 21], ⟨areaIndex (4,6,9), true, (178567/500000)⟩⟩, ⟨.polynomial 77, [52, 301], ⟨areaIndex (2,4,8), true, (104969/1000000)⟩⟩, ⟨.polynomial 78, [2, 12], ⟨areaIndex (1,6,9), true, (2607/12500)⟩⟩, ⟨.polynomial 42, [2, 285], ⟨areaIndex (4,1,6), true, (31239/200000)⟩⟩, ⟨.polynomial 89, [61, 36], ⟨areaIndex (2,3,7), false, (167843/500000)⟩⟩, ⟨.polynomial 44, [42], ⟨areaIndex (2,3,1), true, (22533/200000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,3,1), true, (22533/200000)⟩, ⟨areaIndex (2,3,7), false, (167843/500000)⟩, ⟨areaIndex (4,1,6), true, (31239/200000)⟩, ⟨areaIndex (1,6,9), true, (2607/12500)⟩, ⟨areaIndex (2,4,8), true, (104969/1000000)⟩, ⟨areaIndex (4,6,9), true, (178567/500000)⟩, ⟨areaIndex (4,1,9), true, (199217/500000)⟩, ⟨areaIndex (4,5,1), true, (324213/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 45, [7], ⟨areaIndex (3,4,1), false, (675787/1000000)⟩⟩, ⟨.polynomial 45, [13], ⟨areaIndex (4,5,1), false, (231741/500000)⟩⟩, ⟨.polynomial 46, [15], ⟨areaIndex (3,5,1), false, (308599/500000)⟩⟩, ⟨.polynomial 46, [14], ⟨areaIndex (3,4,5), false, (260963/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [310, 37, 358, 75, 354, 59, 11], ⟨areaIndex (5,1,6), true, (197057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [311, 38, 359, 76, 82, 59, 322], ⟨areaIndex (1,6,7), true, (144689/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [84, 80, 73, 77, 63, 10, 319], ⟨areaIndex (4,6,8), true, (69637/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [306, 251, 352, 41, 372, 52, 346], ⟨areaIndex (2,3,6), true, (97699/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,3,6), true, (97699/1000000)⟩, ⟨areaIndex (4,6,8), true, (69637/500000)⟩, ⟨areaIndex (1,6,7), true, (144689/1000000)⟩, ⟨areaIndex (5,1,6), true, (197057/1000000)⟩, ⟨areaIndex (3,4,5), false, (260963/500000)⟩, ⟨areaIndex (3,5,1), false, (308599/500000)⟩, ⟨areaIndex (4,5,1), false, (231741/500000)⟩, ⟨areaIndex (3,4,1), false, (675787/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [305, 13, 29, 41, 371, 47, 355], ⟨areaIndex (0,1,6), true, (51497/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [306, 14, 30, 42, 348, 338, 51], ⟨areaIndex (3,6,8), true, (10963/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [307, 322, 24, 47, 29, 310], ⟨areaIndex (0,4,7), false, (137027/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [308, 323, 25, 48, 374, 50, 358], ⟨areaIndex (0,1,7), true, (120983/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [309, 324, 26, 49, 38, 29], ⟨areaIndex (0,7,9), true, (250059/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [310, 325, 27, 50, 310], ⟨areaIndex (2,4,7), false, (1703/5000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [311, 326, 28, 51, 50, 20], ⟨areaIndex (1,7,9), true, (219203/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [39, 10, 85, 349, 81, 340, 24], ⟨areaIndex (3,6,7), true, (5727/40000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,6,7), true, (5727/40000)⟩, ⟨areaIndex (1,7,9), true, (219203/1000000)⟩, ⟨areaIndex (2,4,7), false, (1703/5000)⟩, ⟨areaIndex (0,7,9), true, (250059/1000000)⟩, ⟨areaIndex (0,1,7), true, (120983/1000000)⟩, ⟨areaIndex (0,4,7), false, (137027/500000)⟩, ⟨areaIndex (3,6,8), true, (10963/100000)⟩, ⟨areaIndex (0,1,6), true, (51497/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [81, 43, 37, 90, 59, 56, 344], ⟨areaIndex (3,4,6), true, (252017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [13, 337, 342, 57, 9, 50, 351], ⟨areaIndex (2,6,7), true, (118391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [14, 338, 343, 58, 17, 15], ⟨areaIndex (3,1,7), false, (3333/6250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [15, 339, 344, 59, 30, 26], ⟨areaIndex (5,1,7), true, (35739/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [1, 14, 4, 52, 17, 345], ⟨areaIndex (3,5,6), false, (127749/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,2, false⟩, [83, 48, 344, 5, 386, 80, 47], ⟨areaIndex (0,2,6), true, (183803/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [84, 49, 345, 6, 22, 76, 58], ⟨areaIndex (2,1,6), true, (9039/50000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [85, 50, 346, 7, 22, 340, 29], ⟨areaIndex (4,1,6), false, (258569/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (4,1,6), false, (258569/1000000)⟩, ⟨areaIndex (2,1,6), true, (9039/50000)⟩, ⟨areaIndex (0,2,6), true, (183803/1000000)⟩, ⟨areaIndex (3,5,6), false, (127749/500000)⟩, ⟨areaIndex (5,1,7), true, (35739/250000)⟩, ⟨areaIndex (3,1,7), false, (3333/6250)⟩, ⟨areaIndex (2,6,7), true, (118391/1000000)⟩, ⟨areaIndex (3,4,6), true, (252017/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 4, 341, 344, 378, 58, 15], ⟨areaIndex (0,6,7), true, (112777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [23, 5, 342, 345, 68, 70, 25], ⟨areaIndex (2,3,7), true, (58803/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [24, 6, 343, 346, 25, 23], ⟨areaIndex (3,1,7), false, (528431/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [315, 12, 339, 344, 324, 63], ⟨areaIndex (2,7,9), false, (566037/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [316, 13, 340, 345, 40, 356], ⟨areaIndex (3,4,7), true, (198821/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,8, false⟩, [45, 56, 341, 344, 358, 19, 71], ⟨areaIndex (3,7,8), true, (5411/50000)⟩⟩, ⟨.polynomial 47, [8, 384, 63], ⟨areaIndex (0,2,4), true, (126901/250000)⟩⟩, ⟨.polynomial 48, [9, 6, 13], ⟨areaIndex (0,2,7), true, (414971/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,2,7), true, (414971/1000000)⟩, ⟨areaIndex (0,2,4), true, (126901/250000)⟩, ⟨areaIndex (3,7,8), true, (5411/50000)⟩, ⟨areaIndex (3,4,7), true, (198821/1000000)⟩, ⟨areaIndex (2,7,9), false, (566037/1000000)⟩, ⟨areaIndex (3,1,7), false, (528431/1000000)⟩, ⟨areaIndex (2,3,7), true, (58803/500000)⟩, ⟨areaIndex (0,6,7), true, (112777/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 99, [61, 7, 16], ⟨areaIndex (0,3,7), true, (409129/1000000)⟩⟩, ⟨.polynomial 50, [387, 378, 26], ⟨areaIndex (0,4,8), true, (162637/500000)⟩⟩, ⟨.polynomial 100, [59, 21, 346], ⟨areaIndex (0,4,9), true, (112911/250000)⟩⟩, ⟨.polynomial 51, [68, 12, 37], ⟨areaIndex (2,4,1), true, (17743/31250)⟩⟩, ⟨.polynomial 101, [69, 57, 41], ⟨areaIndex (2,4,9), true, (373059/500000)⟩⟩, ⟨.polynomial 53, [14, 19, 31], ⟨areaIndex (2,1,7), true, (22193/50000)⟩⟩, ⟨.polynomial 79, [20, 59, 65], ⟨areaIndex (2,7,9), true, (111927/250000)⟩⟩, ⟨.polynomial 80, [10, 364, 359], ⟨areaIndex (3,4,5), true, (384821/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,4,5), true, (384821/1000000)⟩, ⟨areaIndex (2,7,9), true, (111927/250000)⟩, ⟨areaIndex (2,1,7), true, (22193/50000)⟩, ⟨areaIndex (2,4,9), true, (373059/500000)⟩, ⟨areaIndex (2,4,1), true, (17743/31250)⟩, ⟨areaIndex (0,4,9), true, (112911/250000)⟩, ⟨areaIndex (0,4,8), true, (162637/500000)⟩, ⟨areaIndex (0,3,7), true, (409129/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 54, [23, 72, 42], ⟨areaIndex (3,4,1), true, (554067/1000000)⟩⟩, ⟨.polynomial 102, [24, 364, 46], ⟨areaIndex (3,4,9), true, (702151/1000000)⟩⟩, ⟨.polynomial 91, [64, 74, 37], ⟨areaIndex (3,5,1), true, (489069/1000000)⟩⟩, ⟨.polynomial 56, [16, 27, 37], ⟨areaIndex (3,1,6), false, (240567/1000000)⟩⟩, ⟨.polynomial 58, [364, 361, 24], ⟨areaIndex (4,5,1), true, (82239/250000)⟩⟩, ⟨.polynomial 1, [362, 357, 30], ⟨areaIndex (4,1,9), true, (405203/1000000)⟩⟩, ⟨.polynomial 103, [15, 393, 409, 11, 350], ⟨areaIndex (0,4,1), true, (3111/20000)⟩⟩, ⟨.polynomial 104, [412, 17, 14, 386, 48], ⟨areaIndex (0,3,8), true, (4479/31250)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,3,8), true, (4479/31250)⟩, ⟨areaIndex (0,4,1), true, (3111/20000)⟩, ⟨areaIndex (4,1,9), true, (405203/1000000)⟩, ⟨areaIndex (4,5,1), true, (82239/250000)⟩, ⟨areaIndex (3,1,6), false, (240567/1000000)⟩, ⟨areaIndex (3,5,1), true, (489069/1000000)⟩, ⟨areaIndex (3,4,9), true, (702151/1000000)⟩, ⟨areaIndex (3,4,1), true, (554067/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 59, [91, 5, 48, 8, 47], ⟨areaIndex (2,3,5), true, (36423/250000)⟩⟩, ⟨.polynomial 60, [92, 84, 49, 7, 48], ⟨areaIndex (2,3,9), true, (149489/1000000)⟩⟩, ⟨.polynomial 4, [389, 8, 0, 379, 340], ⟨areaIndex (2,3,4), true, (57393/500000)⟩⟩, ⟨.polynomial 105, [4, 92, 17, 5, 351], ⟨areaIndex (4,1,8), true, (36313/200000)⟩⟩, ⟨.polynomial 106, [1, 0, 16, 381, 51], ⟨areaIndex (2,4,8), true, (4359/40000)⟩⟩, ⟨.polynomial 6, [12, 365, 11, 370, 341], ⟨areaIndex (3,4,7), true, (101487/500000)⟩⟩, ⟨.polynomial 7, [11, 374, 379, 9, 50], ⟨areaIndex (5,1,7), true, (911/6250)⟩⟩, ⟨.polynomial 107, [412, 9, 402, 14, 63], ⟨areaIndex (0,4,1), true, (81791/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,4,1), true, (81791/500000)⟩, ⟨areaIndex (5,1,7), true, (911/6250)⟩, ⟨areaIndex (3,4,7), true, (101487/500000)⟩, ⟨areaIndex (2,4,8), true, (4359/40000)⟩, ⟨areaIndex (4,1,8), true, (36313/200000)⟩, ⟨areaIndex (2,3,4), true, (57393/500000)⟩, ⟨areaIndex (2,3,9), true, (149489/1000000)⟩, ⟨areaIndex (2,3,5), true, (36423/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 108, [413, 367, 403, 13, 64], ⟨areaIndex (0,5,1), true, (99259/1000000)⟩⟩, ⟨.polynomial 109, [31, 2, 19, 382, 30], ⟨areaIndex (2,5,7), true, (27639/250000)⟩⟩, ⟨.polynomial 110, [0, 375, 20, 378, 44], ⟨areaIndex (5,1,7), true, (151381/1000000)⟩⟩, ⟨.polynomial 93, [21, 371, 20, 376, 345], ⟨areaIndex (2,4,7), true, (6651/31250)⟩⟩, ⟨.polynomial 93, [22, 372, 21, 377, 46], ⟨areaIndex (1,7,9), true, (3043/12500)⟩⟩, ⟨.polynomial 9, [87, 15, 408, 24, 361], ⟨areaIndex (2,1,9), true, (199857/1000000)⟩⟩, ⟨.polynomial 10, [12, 16, 0, 20, 359], ⟨areaIndex (3,1,9), true, (57303/250000)⟩⟩, ⟨.polynomial 62, [23, 54, 18, 92, 20, 417, 62], ⟨areaIndex (0,5,6), true, (50129/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,5,6), true, (50129/250000)⟩, ⟨areaIndex (3,1,9), true, (57303/250000)⟩, ⟨areaIndex (2,1,9), true, (199857/1000000)⟩, ⟨areaIndex (1,7,9), true, (3043/12500)⟩, ⟨areaIndex (2,4,7), true, (6651/31250)⟩, ⟨areaIndex (5,1,7), true, (151381/1000000)⟩, ⟨areaIndex (2,5,7), true, (27639/250000)⟩, ⟨areaIndex (0,5,1), true, (99259/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 64, [24, 41, 19, 56, 23, 398, 61], ⟨areaIndex (2,4,6), true, (9931/40000)⟩⟩, ⟨.polynomial 17, [70, 39, 388, 5, 23, 47, 37], ⟨areaIndex (3,4,6), true, (25603/100000)⟩⟩, ⟨.polynomial 111, [21, 87, 68, 81, 387, 4, 363], ⟨areaIndex (5,1,6), true, (41133/200000)⟩⟩, ⟨.polynomial 112, [55, 77, 6, 85, 414, 392, 64], ⟨areaIndex (0,7,9), true, (58457/200000)⟩⟩, ⟨.polynomial 113, [62, 78, 7, 90, 71, 393, 65], ⟨areaIndex (6,7,9), true, (97511/500000)⟩⟩, ⟨.polynomial 21, [366, 25, 33, 392, 23, 61, 3], ⟨areaIndex (2,1,9), false, (231349/500000)⟩⟩, ⟨.polynomial 67, [32, 393, 9, 62, 8, 54, 42], ⟨areaIndex (3,1,6), true, (20687/125000)⟩⟩, ⟨.polynomial 69, [93, 25, 394, 26, 81, 73, 70], ⟨areaIndex (5,6,9), true, (237363/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (5,6,9), true, (237363/1000000)⟩, ⟨areaIndex (3,1,6), true, (20687/125000)⟩, ⟨areaIndex (2,1,9), false, (231349/500000)⟩, ⟨areaIndex (6,7,9), true, (97511/500000)⟩, ⟨areaIndex (0,7,9), true, (58457/200000)⟩, ⟨areaIndex (5,1,6), true, (41133/200000)⟩, ⟨areaIndex (3,4,6), true, (25603/100000)⟩, ⟨areaIndex (2,4,6), true, (9931/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 71, [435, 77, 10, 426, 419, 7, 48], ⟨areaIndex (0,2,9), true, (289631/1000000)⟩⟩, ⟨.polynomial 114, [436, 385, 420, 13, 0, 390, 62], ⟨areaIndex (2,1,9), true, (202069/1000000)⟩⟩, ⟨.polynomial 114, [437, 386, 421, 14, 1, 391, 4], ⟨areaIndex (0,4,7), true, (23937/200000)⟩⟩, ⟨.polynomial 73, [72, 372, 26, 29, 75, 393, 33], ⟨areaIndex (2,5,1), false, (83931/125000)⟩⟩, ⟨.polynomial 115, [441, 320, 415, 12, 28, 410, 55], ⟨areaIndex (0,2,8), true, (7157/40000)⟩⟩, ⟨.polynomial 116, [24, 13, 43, 411, 0, 398, 383], ⟨areaIndex (5,6,8), true, (147857/1000000)⟩⟩, ⟨.polynomial 24, [27, 6, 36, 412, 28, 399, 375], ⟨areaIndex (3,5,6), true, (15317/100000)⟩⟩, ⟨.polynomial 85, [28, 82, 43, 402, 79, 84, 78], ⟨areaIndex (2,6,9), true, (173101/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,6,9), true, (173101/1000000)⟩, ⟨areaIndex (3,5,6), true, (15317/100000)⟩, ⟨areaIndex (5,6,8), true, (147857/1000000)⟩, ⟨areaIndex (0,2,8), true, (7157/40000)⟩, ⟨areaIndex (2,5,1), false, (83931/125000)⟩, ⟨areaIndex (0,4,7), true, (23937/200000)⟩, ⟨areaIndex (2,1,9), true, (202069/1000000)⟩, ⟨areaIndex (0,2,9), true, (289631/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 28, [5, 12, 392], ⟨areaIndex (0,4,9), true, (50497/100000)⟩⟩, ⟨.polynomial 97, [16, 378, 1], ⟨areaIndex (4,6,9), false, (455119/1000000)⟩⟩, ⟨.polynomial 117, [416, 59, 15], ⟨areaIndex (2,5,1), true, (95889/200000)⟩⟩, ⟨.polynomial 32, [65, 3, 14], ⟨areaIndex (2,7,9), true, (243257/500000)⟩⟩, ⟨.polynomial 33, [30, 409, 404], ⟨areaIndex (3,4,5), true, (194487/500000)⟩⟩, ⟨.polynomial 75, [19, 14, 87], ⟨areaIndex (3,4,1), true, (577721/1000000)⟩⟩, ⟨.polynomial 118, [20, 409, 91], ⟨areaIndex (3,4,9), true, (176541/250000)⟩⟩, ⟨.polynomial 88, [8, 16, 20], ⟨areaIndex (3,5,1), true, (524331/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,5,1), true, (524331/1000000)⟩, ⟨areaIndex (3,4,9), true, (176541/250000)⟩, ⟨areaIndex (3,4,1), true, (577721/1000000)⟩, ⟨areaIndex (3,4,5), true, (194487/500000)⟩, ⟨areaIndex (2,7,9), true, (243257/500000)⟩, ⟨areaIndex (2,5,1), true, (95889/200000)⟩, ⟨areaIndex (4,6,9), false, (455119/1000000)⟩, ⟨areaIndex (0,4,9), true, (50497/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 76, [17, 72, 82], ⟨areaIndex (3,1,7), true, (5667/12500)⟩⟩, ⟨.polynomial 36, [73, 412, 20], ⟨areaIndex (3,7,9), true, (431197/1000000)⟩⟩, ⟨.polynomial 37, [410, 407, 31], ⟨areaIndex (4,5,1), true, (337381/1000000)⟩⟩, ⟨.polynomial 38, [408, 403, 30], ⟨areaIndex (4,1,9), true, (1342/3125)⟩⟩, ⟨.polynomial 39, [407, 404, 23], ⟨areaIndex (4,6,9), true, (190511/500000)⟩⟩, ⟨.polynomial 78, [1, 11], ⟨areaIndex (1,6,9), true, (238387/1000000)⟩⟩, ⟨.polynomial 42, [1, 382], ⟨areaIndex (4,1,6), true, (166643/1000000)⟩⟩, ⟨.polynomial 44, [44], ⟨areaIndex (2,3,1), true, (57393/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,3,1), true, (57393/500000)⟩, ⟨areaIndex (4,1,6), true, (166643/1000000)⟩, ⟨areaIndex (1,6,9), true, (238387/1000000)⟩, ⟨areaIndex (4,6,9), true, (190511/500000)⟩, ⟨areaIndex (4,1,9), true, (1342/3125)⟩, ⟨areaIndex (4,5,1), true, (337381/1000000)⟩, ⟨areaIndex (3,7,9), true, (431197/1000000)⟩, ⟨areaIndex (3,1,7), true, (5667/12500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 45, [5], ⟨areaIndex (3,4,1), false, (662619/1000000)⟩⟩, ⟨.polynomial 45, [11], ⟨areaIndex (4,5,1), false, (422279/1000000)⟩⟩, ⟨.polynomial 46, [13], ⟨areaIndex (3,5,1), false, (305513/500000)⟩⟩, ⟨.polynomial 46, [11], ⟨areaIndex (3,4,5), false, (475669/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [406, 35, 454, 78, 43, 17, 9], ⟨areaIndex (5,1,6), true, (53483/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [407, 36, 455, 79, 89, 63, 418], ⟨areaIndex (1,6,7), true, (75179/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [401, 24, 447, 38, 467, 53, 441], ⟨areaIndex (2,3,6), true, (9859/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [400, 10, 23, 38, 466, 47, 450], ⟨areaIndex (0,1,6), true, (106939/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,1,6), true, (106939/1000000)⟩, ⟨areaIndex (2,3,6), true, (9859/100000)⟩, ⟨areaIndex (1,6,7), true, (75179/500000)⟩, ⟨areaIndex (5,1,6), true, (53483/250000)⟩, ⟨areaIndex (3,4,5), false, (475669/1000000)⟩, ⟨areaIndex (3,5,1), false, (305513/500000)⟩, ⟨areaIndex (4,5,1), false, (422279/1000000)⟩, ⟨areaIndex (3,4,1), false, (662619/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [401, 11, 24, 39, 401], ⟨areaIndex (2,4,6), false, (80593/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [402, 12, 25, 40, 402], ⟨areaIndex (2,6,9), false, (123599/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [403, 418, 22, 46, 33, 25], ⟨areaIndex (0,7,9), true, (311023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [404, 419, 23, 47, 404], ⟨areaIndex (2,4,7), false, (296981/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [405, 420, 24, 48, 58, 400], ⟨areaIndex (3,7,9), false, (132651/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [406, 421, 25, 49, 35, 17], ⟨areaIndex (1,7,9), true, (8119/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [34, 9, 87, 444, 84, 435, 21], ⟨areaIndex (3,6,7), true, (4711/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [83, 42, 31, 93, 60, 57, 24], ⟨areaIndex (3,4,6), true, (132723/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (3,4,6), true, (132723/500000)⟩, ⟨areaIndex (3,6,7), true, (4711/31250)⟩, ⟨areaIndex (1,7,9), true, (8119/31250)⟩, ⟨areaIndex (3,7,9), false, (132651/250000)⟩, ⟨areaIndex (2,4,7), false, (296981/1000000)⟩, ⟨areaIndex (0,7,9), true, (311023/1000000)⟩, ⟨areaIndex (2,6,9), false, (123599/500000)⟩, ⟨areaIndex (2,4,6), false, (80593/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [12, 432, 437, 58, 9, 47, 446], ⟨areaIndex (2,6,7), true, (124451/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [13, 433, 438, 59, 16, 14], ⟨areaIndex (3,1,7), false, (511053/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [14, 434, 439, 60, 26, 23], ⟨areaIndex (5,1,7), true, (42119/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [18, 20, 44, 3, 18], ⟨areaIndex (3,4,6), false, (4131/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [19, 21, 45, 4, 28, 25], ⟨areaIndex (5,1,6), true, (216129/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 0, 46, 38, 18], ⟨areaIndex (5,1,6), false, (7309/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,9, false⟩, [4, 16, 7, 47, 55, 9], ⟨areaIndex (3,6,9), false, (150361/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 7,9, false⟩, [5, 17, 8, 48, 29, 9], ⟨areaIndex (6,7,9), true, (101751/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (6,7,9), true, (101751/500000)⟩, ⟨areaIndex (3,6,9), false, (150361/1000000)⟩, ⟨areaIndex (5,1,6), false, (7309/25000)⟩, ⟨areaIndex (5,1,6), true, (216129/1000000)⟩, ⟨areaIndex (3,4,6), false, (4131/12500)⟩, ⟨areaIndex (5,1,7), true, (42119/250000)⟩, ⟨areaIndex (3,1,7), false, (511053/1000000)⟩, ⟨areaIndex (2,6,7), true, (124451/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 0,2, false⟩, [11, 0, 443, 9, 485, 88, 47], ⟨areaIndex (0,2,6), true, (102649/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [12, 1, 444, 10, 25, 83, 47], ⟨areaIndex (2,1,6), true, (197261/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [13, 2, 445, 11, 25, 439, 30], ⟨areaIndex (4,1,6), false, (219911/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [25, 8, 440, 443, 477, 59, 19], ⟨areaIndex (0,6,7), true, (29937/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [26, 9, 441, 444, 73, 75, 28], ⟨areaIndex (2,3,7), true, (15199/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [27, 10, 442, 445, 40, 39], ⟨areaIndex (3,4,7), true, (106449/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [28, 11, 443, 446, 29, 27], ⟨areaIndex (3,1,7), false, (252663/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [29, 12, 444, 447, 448, 32], ⟨areaIndex (4,6,7), true, (19629/200000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (4,6,7), true, (19629/200000)⟩, ⟨areaIndex (3,1,7), false, (252663/500000)⟩, ⟨areaIndex (3,4,7), true, (106449/500000)⟩, ⟨areaIndex (2,3,7), true, (15199/125000)⟩, ⟨areaIndex (0,6,7), true, (29937/250000)⟩, ⟨areaIndex (4,1,6), false, (219911/1000000)⟩, ⟨areaIndex (2,1,6), true, (197261/1000000)⟩, ⟨areaIndex (0,2,6), true, (102649/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,1, true⟩, [30, 13, 445, 448, 30], ⟨areaIndex (5,1,7), false, (236279/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, false⟩, [47, 9, 441, 1, 426, 23], ⟨areaIndex (2,7,9), false, (55889/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,6, false⟩, [48, 10, 442, 2, 14, 453], ⟨areaIndex (3,6,7), false, (171627/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, false⟩, [49, 11, 443, 3, 423, 12], ⟨areaIndex (3,7,9), false, (258773/500000)⟩⟩, ⟨.polynomial 47, [11, 486, 67], ⟨areaIndex (0,2,4), true, (546573/1000000)⟩⟩, ⟨.polynomial 100, [58, 26, 445], ⟨areaIndex (0,4,9), true, (130927/250000)⟩⟩, ⟨.polynomial 51, [69, 12, 39], ⟨areaIndex (2,4,1), true, (612179/1000000)⟩⟩, ⟨.polynomial 101, [70, 55, 42], ⟨areaIndex (2,4,9), true, (401199/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,4,9), true, (401199/500000)⟩, ⟨areaIndex (2,4,1), true, (612179/1000000)⟩, ⟨areaIndex (0,4,9), true, (130927/250000)⟩, ⟨areaIndex (0,2,4), true, (546573/1000000)⟩, ⟨areaIndex (3,7,9), false, (258773/500000)⟩, ⟨areaIndex (3,6,7), false, (171627/1000000)⟩, ⟨areaIndex (2,7,9), false, (55889/100000)⟩, ⟨areaIndex (5,1,7), false, (236279/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 52, [470, 14, 19], ⟨areaIndex (2,5,1), true, (50639/100000)⟩⟩, ⟨.polynomial 53, [15, 24, 35], ⟨areaIndex (2,1,7), true, (47207/100000)⟩⟩, ⟨.polynomial 79, [8, 25, 18], ⟨areaIndex (2,6,9), false, (230937/1000000)⟩⟩, ⟨.polynomial 79, [9, 26, 59], ⟨areaIndex (6,7,9), false, (130669/500000)⟩⟩, ⟨.polynomial 80, [14, 465, 460], ⟨areaIndex (3,4,5), true, (199449/500000)⟩⟩, ⟨.polynomial 54, [29, 70, 46], ⟨areaIndex (3,4,1), true, (119517/200000)⟩⟩, ⟨.polynomial 102, [30, 465, 49], ⟨areaIndex (3,4,9), true, (184867/250000)⟩⟩, ⟨.polynomial 91, [64, 72, 26], ⟨areaIndex (3,5,1), true, (106959/200000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (3,5,1), true, (106959/200000)⟩, ⟨areaIndex (3,4,9), true, (184867/250000)⟩, ⟨areaIndex (3,4,1), true, (119517/200000)⟩, ⟨areaIndex (3,4,5), true, (199449/500000)⟩, ⟨areaIndex (6,7,9), false, (130669/500000)⟩, ⟨areaIndex (2,6,9), false, (230937/1000000)⟩, ⟨areaIndex (2,1,7), true, (47207/100000)⟩, ⟨areaIndex (2,5,1), true, (50639/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 56, [73, 33, 42], ⟨areaIndex (3,1,7), true, (233303/500000)⟩⟩, ⟨.polynomial 56, [18, 34, 43], ⟨areaIndex (3,1,6), false, (25527/125000)⟩⟩, ⟨.polynomial 57, [35, 469, 26], ⟨areaIndex (3,7,9), true, (223627/500000)⟩⟩, ⟨.polynomial 58, [467, 464, 32], ⟨areaIndex (4,5,1), true, (88619/250000)⟩⟩, ⟨.polynomial 119, [468, 20, 458], ⟨areaIndex (4,5,6), true, (56829/200000)⟩⟩, ⟨.polynomial 1, [466, 461, 39], ⟨areaIndex (4,1,9), true, (27863/62500)⟩⟩, ⟨.polynomial 120, [22, 462, 30], ⟨areaIndex (4,6,9), true, (394647/1000000)⟩⟩, ⟨.polynomial 103, [18, 498, 514, 17, 455], ⟨areaIndex (0,4,1), true, (34711/200000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,4,1), true, (34711/200000)⟩, ⟨areaIndex (4,6,9), true, (394647/1000000)⟩, ⟨areaIndex (4,1,9), true, (27863/62500)⟩, ⟨areaIndex (4,5,6), true, (56829/200000)⟩, ⟨areaIndex (4,5,1), true, (88619/250000)⟩, ⟨areaIndex (3,7,9), true, (223627/500000)⟩, ⟨areaIndex (3,1,6), false, (25527/125000)⟩, ⟨areaIndex (3,1,7), true, (233303/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 121, [101, 73, 49, 11, 36], ⟨areaIndex (2,3,5), true, (172201/1000000)⟩⟩, ⟨.polynomial 60, [102, 90, 57, 10, 56], ⟨areaIndex (2,3,9), true, (33561/200000)⟩⟩, ⟨.polynomial 4, [493, 11, 0, 483, 444], ⟨areaIndex (2,3,4), true, (30571/250000)⟩⟩, ⟨.polynomial 122, [56, 24, 480, 84, 10], ⟨areaIndex (3,5,6), false, (191763/1000000)⟩⟩, ⟨.polynomial 123, [10, 24, 11, 479, 45], ⟨areaIndex (3,1,9), false, (413241/1000000)⟩⟩, ⟨.polynomial 124, [457, 34, 511, 7, 6], ⟨areaIndex (0,4,1), false, (45331/125000)⟩⟩, ⟨.polynomial 61, [455, 61, 3, 8, 15], ⟨areaIndex (2,4,1), false, (711683/1000000)⟩⟩, ⟨.polynomial 125, [10, 476, 479, 64, 61], ⟨areaIndex (4,6,7), true, (49639/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,6,7), true, (49639/500000)⟩, ⟨areaIndex (2,4,1), false, (711683/1000000)⟩, ⟨areaIndex (0,4,1), false, (45331/125000)⟩, ⟨areaIndex (3,1,9), false, (413241/1000000)⟩, ⟨areaIndex (3,5,6), false, (191763/1000000)⟩, ⟨areaIndex (2,3,4), true, (30571/250000)⟩, ⟨areaIndex (2,3,9), true, (33561/200000)⟩, ⟨areaIndex (2,3,5), true, (172201/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 7, [16, 480, 485, 12, 60], ⟨areaIndex (5,1,7), true, (34773/200000)⟩⟩, ⟨.polynomial 126, [524, 19, 9, 65, 2], ⟨areaIndex (0,3,1), true, (53041/500000)⟩⟩, ⟨.polynomial 8, [525, 12, 509, 27, 4], ⟨areaIndex (2,1,9), true, (271317/1000000)⟩⟩, ⟨.polynomial 107, [1, 13, 510, 21, 6], ⟨areaIndex (0,4,1), true, (7779/31250)⟩⟩, ⟨.polynomial 127, [2, 54, 511, 19, 7], ⟨areaIndex (0,1,7), true, (21463/125000)⟩⟩, ⟨.polynomial 128, [519, 94, 61, 53, 42], ⟨areaIndex (0,3,6), true, (199069/1000000)⟩⟩, ⟨.polynomial 129, [0, 72, 62, 489, 20], ⟨areaIndex (0,6,9), true, (140539/500000)⟩⟩, ⟨.polynomial 130, [43, 490, 0, 56, 27], ⟨areaIndex (0,3,6), true, (12797/62500)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,3,6), true, (12797/62500)⟩, ⟨areaIndex (0,6,9), true, (140539/500000)⟩, ⟨areaIndex (0,3,6), true, (199069/1000000)⟩, ⟨areaIndex (0,1,7), true, (21463/125000)⟩, ⟨areaIndex (0,4,1), true, (7779/31250)⟩, ⟨areaIndex (2,1,9), true, (271317/1000000)⟩, ⟨areaIndex (0,3,1), true, (53041/500000)⟩, ⟨areaIndex (5,1,7), true, (34773/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 131, [65, 19, 502, 56, 12], ⟨areaIndex (2,4,6), true, (13741/50000)⟩⟩, ⟨.polynomial 131, [66, 20, 503, 57, 64], ⟨areaIndex (3,5,6), true, (40869/250000)⟩⟩, ⟨.polynomial 132, [67, 68, 57, 99, 39], ⟨areaIndex (2,1,6), true, (206377/1000000)⟩⟩, ⟨.polynomial 133, [68, 77, 0, 494, 25], ⟨areaIndex (2,6,9), true, (20907/100000)⟩⟩, ⟨.polynomial 133, [69, 78, 1, 495, 33], ⟨areaIndex (3,1,6), true, (2311/12500)⟩⟩, ⟨.polynomial 133, [34, 27, 70, 79, 496], ⟨areaIndex (2,1,6), false, (254393/1000000)⟩⟩, ⟨.polynomial 134, [61, 80, 2, 72, 34], ⟨areaIndex (2,1,6), true, (233807/1000000)⟩⟩, ⟨.polynomial 134, [1, 35, 62, 81, 3], ⟨areaIndex (1,6,7), false, (17609/100000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (1,6,7), false, (17609/100000)⟩, ⟨areaIndex (2,1,6), true, (233807/1000000)⟩, ⟨areaIndex (2,1,6), false, (254393/1000000)⟩, ⟨areaIndex (3,1,6), true, (2311/12500)⟩, ⟨areaIndex (2,6,9), true, (20907/100000)⟩, ⟨areaIndex (2,1,6), true, (206377/1000000)⟩, ⟨areaIndex (3,5,6), true, (40869/250000)⟩, ⟨areaIndex (2,4,6), true, (13741/50000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 135, [6, 74, 3, 486, 45], ⟨areaIndex (5,1,6), true, (121699/500000)⟩⟩, ⟨.polynomial 136, [7, 83, 500, 0, 31], ⟨areaIndex (5,6,9), true, (301673/1000000)⟩⟩, ⟨.polynomial 137, [67, 84, 501, 76, 32], ⟨areaIndex (6,7,9), true, (4889/20000)⟩⟩, ⟨.polynomial 137, [33, 39, 502, 77, 85], ⟨areaIndex (3,6,7), false, (8261/50000)⟩⟩, ⟨.polynomial 137, [34, 40, 503, 78, 69], ⟨areaIndex (1,6,9), false, (52253/200000)⟩⟩, ⟨.polynomial 138, [32, 87, 86, 3, 63], ⟨areaIndex (4,6,9), true, (403639/1000000)⟩⟩, ⟨.polynomial 139, [17, 22, 58, 499, 6], ⟨areaIndex (0,4,7), true, (10003/62500)⟩⟩, ⟨.polynomial 140, [18, 493, 59, 22, 7], ⟨areaIndex (0,5,7), true, (104459/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,5,7), true, (104459/500000)⟩, ⟨areaIndex (0,4,7), true, (10003/62500)⟩, ⟨areaIndex (4,6,9), true, (403639/1000000)⟩, ⟨areaIndex (1,6,9), false, (52253/200000)⟩, ⟨areaIndex (3,6,7), false, (8261/50000)⟩, ⟨areaIndex (6,7,9), true, (4889/20000)⟩, ⟨areaIndex (5,6,9), true, (301673/1000000)⟩, ⟨areaIndex (5,1,6), true, (121699/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 141, [59, 494, 71, 509, 4], ⟨areaIndex (2,5,7), true, (69247/500000)⟩⟩, ⟨.polynomial 142, [60, 6, 72, 38, 5], ⟨areaIndex (2,7,9), true, (516791/1000000)⟩⟩, ⟨.polynomial 142, [61, 7, 73, 39, 56], ⟨areaIndex (3,6,7), true, (76387/500000)⟩⟩, ⟨.polynomial 93, [49, 499, 1, 504, 79], ⟨areaIndex (1,7,9), true, (309663/1000000)⟩⟩, ⟨.polynomial 143, [75, 500, 2, 28, 48], ⟨areaIndex (2,4,7), true, (240607/1000000)⟩⟩, ⟨.polynomial 144, [59, 60, 4, 1, 51], ⟨areaIndex (5,7,9), false, (188887/1000000)⟩⟩, ⟨.polynomial 145, [3, 502, 43, 30, 50], ⟨areaIndex (3,4,7), true, (22427/100000)⟩⟩, ⟨.polynomial 146, [409, 10, 538, 12, 3], ⟨areaIndex (0,6,9), false, (196609/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,6,9), false, (196609/500000)⟩, ⟨areaIndex (3,4,7), true, (22427/100000)⟩, ⟨areaIndex (5,7,9), false, (188887/1000000)⟩, ⟨areaIndex (2,4,7), true, (240607/1000000)⟩, ⟨areaIndex (1,7,9), true, (309663/1000000)⟩, ⟨areaIndex (3,6,7), true, (76387/500000)⟩, ⟨areaIndex (2,7,9), true, (516791/1000000)⟩, ⟨areaIndex (2,5,7), true, (69247/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 10, [38, 42, 29, 49, 489], ⟨areaIndex (3,1,9), true, (1257/4000)⟩⟩, ⟨.polynomial 147, [15, 5, 3, 12, 53], ⟨areaIndex (5,1,9), true, (84311/500000)⟩⟩, ⟨.polynomial 148, [19, 11, 81, 30, 56, 548, 18], ⟨areaIndex (0,2,4), true, (318877/500000)⟩⟩, ⟨.polynomial 149, [55, 501, 9, 549, 23, 12, 82], ⟨areaIndex (0,4,9), false, (793891/1000000)⟩⟩, ⟨.polynomial 150, [27, 543, 14, 559, 24, 32, 493], ⟨areaIndex (0,1,6), true, (32841/250000)⟩⟩, ⟨.polynomial 151, [8, 544, 509, 560, 11, 33, 494], ⟨areaIndex (0,1,7), true, (22771/125000)⟩⟩, ⟨.polynomial 152, [515, 30, 53, 552, 7, 1, 101], ⟨areaIndex (0,6,7), true, (138687/1000000)⟩⟩, ⟨.polynomial 14, [49, 31, 6, 553, 56, 2, 102], ⟨areaIndex (0,6,9), true, (328461/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,6,9), true, (328461/1000000)⟩, ⟨areaIndex (0,6,7), true, (138687/1000000)⟩, ⟨areaIndex (0,1,7), true, (22771/125000)⟩, ⟨areaIndex (0,1,6), true, (32841/250000)⟩, ⟨areaIndex (0,4,9), false, (793891/1000000)⟩, ⟨areaIndex (0,2,4), true, (318877/500000)⟩, ⟨areaIndex (5,1,9), true, (84311/500000)⟩, ⟨areaIndex (3,1,9), true, (1257/4000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 14, [103, 8, 7, 554, 57, 3, 50], ⟨areaIndex (0,3,6), false, (150501/500000)⟩⟩, ⟨.polynomial 153, [107, 17, 23, 3, 7, 2, 83], ⟨areaIndex (0,7,9), true, (438309/1000000)⟩⟩, ⟨.polynomial 154, [40, 66, 9, 7, 549, 47, 43], ⟨areaIndex (0,3,9), true, (417189/1000000)⟩⟩, ⟨.polynomial 155, [526, 8, 3, 48, 0, 34, 500], ⟨areaIndex (0,3,6), true, (244301/1000000)⟩⟩, ⟨.polynomial 156, [57, 9, 2, 49, 1, 15, 501], ⟨areaIndex (0,3,7), true, (31319/62500)⟩⟩, ⟨.polynomial 157, [35, 16, 515, 50, 530, 36, 25], ⟨areaIndex (2,4,5), true, (461591/1000000)⟩⟩, ⟨.polynomial 158, [112, 51, 529, 71, 13, 37, 503], ⟨areaIndex (3,1,6), true, (24593/125000)⟩⟩, ⟨.polynomial 159, [3, 22, 8, 54, 2, 541, 27], ⟨areaIndex (0,2,5), true, (315697/500000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,2,5), true, (315697/500000)⟩, ⟨areaIndex (3,1,6), true, (24593/125000)⟩, ⟨areaIndex (2,4,5), true, (461591/1000000)⟩, ⟨areaIndex (0,3,7), true, (31319/62500)⟩, ⟨areaIndex (0,3,6), true, (244301/1000000)⟩, ⟨areaIndex (0,3,9), true, (417189/1000000)⟩, ⟨areaIndex (0,7,9), true, (438309/1000000)⟩, ⟨areaIndex (0,3,6), false, (150501/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 160, [531, 0, 8, 55, 5, 542, 7], ⟨areaIndex (2,5,9), true, (31993/62500)⟩⟩, ⟨.polynomial 161, [45, 543, 12, 3, 563, 72, 514], ⟨areaIndex (4,1,6), true, (94841/500000)⟩⟩, ⟨.polynomial 162, [46, 1, 60, 2, 557, 4, 14], ⟨areaIndex (2,5,1), true, (113827/200000)⟩⟩, ⟨.polynomial 163, [14, 26, 12, 0, 13, 545, 516], ⟨areaIndex (1,6,7), true, (165313/1000000)⟩⟩, ⟨.polynomial 163, [36, 517, 15, 27, 14, 546, 13], ⟨areaIndex (2,5,1), false, (622751/1000000)⟩⟩, ⟨.polynomial 164, [6, 28, 1, 60, 68, 547, 33], ⟨areaIndex (2,5,1), true, (299931/500000)⟩⟩, ⟨.polynomial 165, [120, 61, 537, 0, 21, 548, 68], ⟨areaIndex (2,5,9), true, (617301/1000000)⟩⟩, ⟨.polynomial 166, [133, 2, 5, 0, 65, 549, 121], ⟨areaIndex (2,4,5), false, (523833/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (2,4,5), false, (523833/1000000)⟩, ⟨areaIndex (2,5,9), true, (617301/1000000)⟩, ⟨areaIndex (2,5,1), true, (299931/500000)⟩, ⟨areaIndex (2,5,1), false, (622751/1000000)⟩, ⟨areaIndex (1,6,7), true, (165313/1000000)⟩, ⟨areaIndex (2,5,1), true, (113827/200000)⟩, ⟨areaIndex (4,1,6), true, (94841/500000)⟩, ⟨areaIndex (2,5,9), true, (31993/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 167, [533, 1, 528, 2, 66, 31, 0], ⟨areaIndex (1,7,9), true, (333957/1000000)⟩⟩, ⟨.polynomial 168, [77, 4, 0, 551, 123, 32, 2], ⟨areaIndex (1,6,7), false, (3197/20000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (1,6,7), false, (3197/20000)⟩, ⟨areaIndex (1,7,9), true, (333957/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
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
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  exact false_of_endpoints (index := areaIndex (1,6,7))
    (l := 6) (u := 0) (low := (165313/1000000)) (high := (3197/20000))
    hstate63 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmppmpm
