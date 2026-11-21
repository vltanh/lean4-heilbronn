module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmpp

/-! The scalar contradiction of the AB/EF route Rpmmppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmppmmp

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (7,3,9) false, Bracket.fact (4,6,9) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,9) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf10 : SFact.Holds W (Bracket.fact (7,2,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 2) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 1) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,2,9) false
    exact h
  let tb11 := (Bracket.fact (7,2,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,2,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (6,8,5) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,3,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 3) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 2) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 3 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,4,9)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,3,9) false
    exact h
  let tb15 := (Bracket.fact (7,3,9) false) :: tb14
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
  have hf16 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb17 := (Bracket.fact (7,8,0) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,9) false
    exact h
  let tb18 := (Bracket.fact (7,8,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb19 := (Bracket.fact (7,8,1) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,5,9), false, (1329069793/2761000000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (171962279149/302500000000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,9), false, (189/251)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,9), false, (26374112553/31500500000)⟩, ⟨areaIndex (0,3,7), false, (48400/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (71975803/125500000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,8,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,9), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (26374112553/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26374112553/31500500000))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 3 4 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (4,6,0,1,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := earSupportTerms (5,9,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := earSupportTerms (2,3,4,5,9) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := earSupportTerms (1,9,5,4,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨6,3,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,6,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (2,6,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (5,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C69

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C17.terms (by
      have h := p.upper_area.1
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C18.terms (by
      have h := p.upper_area.2
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C19.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C20.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C20.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C21.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C22.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 9 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 5 9 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 9 5 4 3 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,8,3,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,6,9,1,0) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [0, 32, 27], ⟨areaIndex (5,7,9), false, (295373/1000000)⟩⟩, ⟨.polynomial 1, [56, 48, 53, 52, 12], ⟨areaIndex (2,3,5), true, (29603/250000)⟩⟩, ⟨.polynomial 2, [44, 32, 43, 34, 3], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 3, [45, 32, 44, 34, 4], ⟨areaIndex (3,4,9), true, (125403/500000)⟩⟩, ⟨.polynomial 4, [76, 36, 70, 42, 11], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩, ⟨.polynomial 5, [44, 37, 43, 39, 12], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 6, [48, 32, 45, 37, 7], ⟨areaIndex (3,5,9), true, (125403/500000)⟩⟩, ⟨.polynomial 7, [55, 34, 50, 39, 6], ⟨areaIndex (2,4,7), true, (58563/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,4,7), true, (58563/500000)⟩, ⟨areaIndex (3,5,9), true, (125403/500000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (0,5,7), true, (22731/200000)⟩, ⟨areaIndex (3,4,9), true, (125403/500000)⟩, ⟨areaIndex (3,4,7), true, (22731/200000)⟩, ⟨areaIndex (2,3,5), true, (29603/250000)⟩, ⟨areaIndex (5,7,9), false, (295373/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 34, 44, 39, 11], ⟨areaIndex (4,1,9), true, (8397/62500)⟩⟩, ⟨.polynomial 9, [51, 70, 43, 79, 48, 74, 15], ⟨areaIndex (0,5,6), true, (104239/1000000)⟩⟩, ⟨.polynomial 10, [42, 62, 35, 65, 37, 8, 10], ⟨areaIndex (2,3,7), true, (47373/500000)⟩⟩, ⟨.polynomial 11, [53, 57, 45, 65, 52, 60, 15], ⟨areaIndex (2,4,6), true, (104239/1000000)⟩⟩, ⟨.polynomial 12, [84, 39, 74, 9, 79, 44, 15], ⟨areaIndex (0,4,7), true, (20183/200000)⟩⟩, ⟨.polynomial 13, [52, 40, 39, 10, 49, 45, 16], ⟨areaIndex (4,1,7), true, (20183/200000)⟩⟩, ⟨.polynomial 14, [11, 52, 46], ⟨areaIndex (3,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 15, [47, 1, 9], ⟨areaIndex (4,5,1), true, (30757/100000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,5,1), true, (30757/100000)⟩, ⟨areaIndex (3,4,5), true, (59931/200000)⟩, ⟨areaIndex (4,1,7), true, (20183/200000)⟩, ⟨areaIndex (0,4,7), true, (20183/200000)⟩, ⟨areaIndex (2,4,6), true, (104239/1000000)⟩, ⟨areaIndex (2,3,7), true, (47373/500000)⟩, ⟨areaIndex (0,5,6), true, (104239/1000000)⟩, ⟨areaIndex (4,1,9), true, (8397/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [49, 17], ⟨areaIndex (4,1,6), true, (122023/1000000)⟩⟩, ⟨.polynomial 17, [1], ⟨areaIndex (3,4,1), false, (69243/100000)⟩⟩, ⟨.polynomial 18, [3], ⟨areaIndex (3,5,1), false, (140069/200000)⟩⟩, ⟨.polynomial 19, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩, ⟨.polynomial 20, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.polynomial 21, [], ⟨areaIndex (5,1,9), false, (249/1000)⟩⟩, ⟨.polynomial 22, [], ⟨areaIndex (0,2,1), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [46, 11, 88, 98, 83, 68, 9], ⟨areaIndex (1,6,7), true, (3723/31250)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,6,7), true, (3723/31250)⟩, ⟨areaIndex (0,2,1), false, (249/1000)⟩, ⟨areaIndex (5,1,9), false, (249/1000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (3,5,1), false, (140069/200000)⟩, ⟨areaIndex (3,4,1), false, (69243/100000)⟩, ⟨areaIndex (4,1,6), true, (122023/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [46, 73, 14, 99, 97, 79, 9], ⟨areaIndex (3,4,6), true, (145923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [47, 74, 15, 100, 94, 14, 63], ⟨areaIndex (3,6,7), true, (118333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [46, 1, 91, 96, 89, 65, 10], ⟨areaIndex (5,1,6), true, (19187/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [47, 2, 92, 97, 86, 63, 18], ⟨areaIndex (1,6,9), true, (118191/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [46, 2, 86, 98, 92, 68, 56], ⟨areaIndex (4,6,8), true, (121649/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [45, 61, 24, 16, 88, 20, 55], ⟨areaIndex (1,7,9), true, (99811/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [45, 54, 86, 87, 107, 83, 82], ⟨areaIndex (2,3,6), true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,7, false⟩, [45, 66, 75, 0, 23, 28, 58], ⟨areaIndex (4,6,7), true, (9853/100000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,6,7), true, (9853/100000)⟩, ⟨areaIndex (2,3,6), true, (22547/200000)⟩, ⟨areaIndex (1,7,9), true, (99811/1000000)⟩, ⟨areaIndex (4,6,8), true, (121649/1000000)⟩, ⟨areaIndex (1,6,9), true, (118191/1000000)⟩, ⟨areaIndex (5,1,6), true, (19187/125000)⟩, ⟨areaIndex (3,6,7), true, (118333/1000000)⟩, ⟨areaIndex (3,4,6), true, (145923/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 7,9, false⟩, [44, 15, 78, 20, 75, 59, 2], ⟨areaIndex (6,7,9), true, (14963/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [43, 6, 79, 82, 88, 18, 74], ⟨areaIndex (3,4,6), true, (152619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [41, 66, 72, 31, 54, 53], ⟨areaIndex (0,3,7), false, (72887/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [42, 67, 73, 32, 4, 23, 84], ⟨areaIndex (2,6,7), true, (24501/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [43, 68, 74, 33, 18, 17], ⟨areaIndex (3,1,7), false, (146477/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [44, 69, 75, 34, 76, 21], ⟨areaIndex (5,1,7), true, (118271/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [20, 21, 75, 4, 31, 69, 64], ⟨areaIndex (5,6,9), true, (14579/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 15, 13, 76, 116, 115, 113], ⟨areaIndex (0,2,6), true, (122523/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,6), true, (122523/1000000)⟩, ⟨areaIndex (5,6,9), true, (14579/100000)⟩, ⟨areaIndex (5,1,7), true, (118271/1000000)⟩, ⟨areaIndex (3,1,7), false, (146477/250000)⟩, ⟨areaIndex (2,6,7), true, (24501/250000)⟩, ⟨areaIndex (0,3,7), false, (72887/100000)⟩, ⟨areaIndex (3,4,6), true, (152619/1000000)⟩, ⟨areaIndex (6,7,9), true, (14963/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [42, 12, 75, 77, 78, 2, 65], ⟨areaIndex (5,6,7), true, (48203/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [42, 3, 27, 73, 26, 82], ⟨areaIndex (3,4,7), true, (121113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [42, 67, 69, 74, 115, 114, 109], ⟨areaIndex (0,3,7), true, (153547/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [43, 68, 70, 75, 108, 33, 99], ⟨areaIndex (0,6,7), true, (95171/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [44, 69, 71, 76, 99, 42, 96], ⟨areaIndex (2,3,7), true, (33461/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [45, 70, 72, 77, 46, 71], ⟨areaIndex (5,1,7), false, (335213/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [46, 71, 73, 78, 29, 19, 18], ⟨areaIndex (1,6,7), true, (15719/125000)⟩⟩, ⟨.polynomial 23, [78, 26], ⟨areaIndex (5,8,9), true, (241439/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,8,9), true, (241439/1000000)⟩, ⟨areaIndex (1,6,7), true, (15719/125000)⟩, ⟨areaIndex (5,1,7), false, (335213/1000000)⟩, ⟨areaIndex (2,3,7), true, (33461/250000)⟩, ⟨areaIndex (0,6,7), true, (95171/1000000)⟩, ⟨areaIndex (0,3,7), true, (153547/500000)⟩, ⟨areaIndex (3,4,7), true, (121113/1000000)⟩, ⟨areaIndex (5,6,7), true, (48203/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 24, [100, 57], ⟨areaIndex (2,3,5), true, (20677/125000)⟩⟩, ⟨.polynomial 25, [85, 31], ⟨areaIndex (4,1,9), true, (174551/1000000)⟩⟩, ⟨.polynomial 26, [120, 115, 16], ⟨areaIndex (0,3,4), true, (338619/1000000)⟩⟩, ⟨.polynomial 27, [116, 108, 22], ⟨areaIndex (0,4,8), true, (307649/1000000)⟩⟩, ⟨.polynomial 28, [21, 96, 87], ⟨areaIndex (2,3,9), true, (59747/200000)⟩⟩, ⟨.polynomial 29, [102, 99, 26], ⟨areaIndex (2,5,1), true, (42437/125000)⟩⟩, ⟨.polynomial 30, [103, 98, 15], ⟨areaIndex (2,5,9), true, (33179/100000)⟩⟩, ⟨.polynomial 31, [19, 99, 22], ⟨areaIndex (2,7,9), true, (77677/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,7,9), true, (77677/250000)⟩, ⟨areaIndex (2,5,9), true, (33179/100000)⟩, ⟨areaIndex (2,5,1), true, (42437/125000)⟩, ⟨areaIndex (2,3,9), true, (59747/200000)⟩, ⟨areaIndex (0,4,8), true, (307649/1000000)⟩, ⟨areaIndex (0,3,4), true, (338619/1000000)⟩, ⟨areaIndex (4,1,9), true, (174551/1000000)⟩, ⟨areaIndex (2,3,5), true, (20677/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [14, 94, 88], ⟨areaIndex (3,4,5), true, (307113/1000000)⟩⟩, ⟨.polynomial 33, [94, 31, 10], ⟨areaIndex (3,1,7), true, (67417/200000)⟩⟩, ⟨.polynomial 34, [95, 93, 30], ⟨areaIndex (3,1,9), true, (304191/1000000)⟩⟩, ⟨.polynomial 35, [91, 45, 21], ⟨areaIndex (4,5,1), true, (156093/500000)⟩⟩, ⟨.polynomial 36, [92, 28, 19], ⟨areaIndex (4,5,6), true, (4499/15625)⟩⟩, ⟨.polynomial 2, [4, 47, 102, 93, 62], ⟨areaIndex (3,4,7), true, (6121/50000)⟩⟩, ⟨.polynomial 5, [101, 94, 100, 2, 69], ⟨areaIndex (5,1,7), true, (119017/1000000)⟩⟩, ⟨.polynomial 6, [6, 89, 102, 94, 64], ⟨areaIndex (3,5,9), true, (63837/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,5,9), true, (63837/250000)⟩, ⟨areaIndex (5,1,7), true, (119017/1000000)⟩, ⟨areaIndex (3,4,7), true, (6121/50000)⟩, ⟨areaIndex (4,5,6), true, (4499/15625)⟩, ⟨areaIndex (4,5,1), true, (156093/500000)⟩, ⟨areaIndex (3,1,9), true, (304191/1000000)⟩, ⟨areaIndex (3,1,7), true, (67417/200000)⟩, ⟨areaIndex (3,4,5), true, (307113/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [140, 14, 123, 114, 72], ⟨areaIndex (0,4,1), true, (97989/1000000)⟩⟩, ⟨.polynomial 38, [106, 91, 6, 5, 46], ⟨areaIndex (4,1,9), true, (38391/200000)⟩⟩, ⟨.polynomial 7, [114, 93, 10, 98, 65], ⟨areaIndex (2,4,7), true, (127109/1000000)⟩⟩, ⟨.polynomial 9, [10, 128, 7, 137, 106, 132, 49], ⟨areaIndex (0,5,6), true, (140181/1000000)⟩⟩, ⟨.polynomial 39, [94, 138, 9, 0, 4, 129, 49], ⟨areaIndex (0,6,9), true, (13393/125000)⟩⟩, ⟨.polynomial 11, [12, 115, 9, 38, 110, 118, 50], ⟨areaIndex (2,4,6), true, (73697/500000)⟩⟩, ⟨.polynomial 40, [96, 8, 4, 108, 101, 12, 71], ⟨areaIndex (3,7,9), true, (214189/1000000)⟩⟩, ⟨.polynomial 41, [97, 37, 12, 10, 7, 54, 52], ⟨areaIndex (4,6,9), true, (189819/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,6,9), true, (189819/1000000)⟩, ⟨areaIndex (3,7,9), true, (214189/1000000)⟩, ⟨areaIndex (2,4,6), true, (73697/500000)⟩, ⟨areaIndex (0,6,9), true, (13393/125000)⟩, ⟨areaIndex (0,5,6), true, (140181/1000000)⟩, ⟨areaIndex (2,4,7), true, (127109/1000000)⟩, ⟨areaIndex (4,1,9), true, (38391/200000)⟩, ⟨areaIndex (0,4,1), true, (97989/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [111, 99, 98, 10, 13, 104, 75], ⟨areaIndex (4,1,7), true, (26277/250000)⟩⟩, ⟨.polynomial 42, [33, 138, 3], ⟨areaIndex (0,2,4), true, (362917/1000000)⟩⟩, ⟨.polynomial 14, [12, 112, 106], ⟨areaIndex (3,4,5), true, (15421/50000)⟩⟩, ⟨.polynomial 43, [56, 16, 53], ⟨areaIndex (3,5,9), false, (322577/500000)⟩⟩, ⟨.polynomial 15, [108, 3, 13], ⟨areaIndex (4,5,1), true, (2537/8000)⟩⟩, ⟨.polynomial 44, [56], ⟨areaIndex (0,5,8), true, (99/200)⟩⟩, ⟨.polynomial 45, [57], ⟨areaIndex (3,5,8), true, (1/5)⟩⟩, ⟨.polynomial 46, [24, 101], ⟨areaIndex (0,5,9), true, (54001/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,5,9), true, (54001/500000)⟩, ⟨areaIndex (3,5,8), true, (1/5)⟩, ⟨areaIndex (0,5,8), true, (99/200)⟩, ⟨areaIndex (4,5,1), true, (2537/8000)⟩, ⟨areaIndex (3,5,9), false, (322577/500000)⟩, ⟨areaIndex (3,4,5), true, (15421/50000)⟩, ⟨areaIndex (0,2,4), true, (362917/1000000)⟩, ⟨areaIndex (4,1,7), true, (26277/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 16, [19, 81], ⟨areaIndex (4,1,6), true, (125931/1000000)⟩⟩, ⟨.polynomial 17, [4], ⟨areaIndex (3,4,1), false, (5463/8000)⟩⟩, ⟨.polynomial 18, [7], ⟨areaIndex (3,5,1), false, (34579/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [106, 13, 148, 43, 146, 29, 6], ⟨areaIndex (5,1,6), true, (166021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [107, 14, 149, 44, 4, 29, 115], ⟨areaIndex (5,6,9), true, (10533/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [107, 134, 17, 45, 34, 140, 10], ⟨areaIndex (3,4,6), true, (164357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [108, 135, 18, 46, 43, 41, 124], ⟨areaIndex (3,6,7), true, (65077/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [109, 136, 19, 47, 155, 140, 8], ⟨areaIndex (3,6,8), true, (111999/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,6,8), true, (111999/1000000)⟩, ⟨areaIndex (3,6,7), true, (65077/500000)⟩, ⟨areaIndex (3,4,6), true, (164357/1000000)⟩, ⟨areaIndex (5,6,9), true, (10533/62500)⟩, ⟨areaIndex (5,1,6), true, (166021/1000000)⟩, ⟨areaIndex (3,5,1), false, (34579/50000)⟩, ⟨areaIndex (3,4,1), false, (5463/8000)⟩, ⟨areaIndex (4,1,6), true, (125931/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [108, 2, 153, 158, 147, 29, 22], ⟨areaIndex (1,6,9), true, (25473/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [54, 2, 45, 159, 37, 129, 117], ⟨areaIndex (4,6,8), true, (131329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [107, 125, 21, 160, 12, 11, 42], ⟨areaIndex (5,6,8), true, (23737/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [106, 115, 22, 148, 168, 144, 38], ⟨areaIndex (2,3,6), true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,7, false⟩, [106, 127, 136, 0, 25, 30, 119], ⟨areaIndex (4,6,7), true, (50423/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [104, 21, 137, 23, 169, 28, 152], ⟨areaIndex (0,1,6), true, (93529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [101, 126, 132, 32, 2, 24, 143], ⟨areaIndex (2,6,7), true, (21063/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [102, 127, 133, 33, 13, 12], ⟨areaIndex (3,1,7), false, (9038/15625)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,1,7), false, (9038/15625)⟩, ⟨areaIndex (2,6,7), true, (21063/200000)⟩, ⟨areaIndex (0,1,6), true, (93529/1000000)⟩, ⟨areaIndex (4,6,7), true, (50423/500000)⟩, ⟨areaIndex (2,3,6), true, (114829/1000000)⟩, ⟨areaIndex (5,6,8), true, (23737/100000)⟩, ⟨areaIndex (4,6,8), true, (131329/1000000)⟩, ⟨areaIndex (1,6,9), true, (25473/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [103, 128, 134, 34, 135, 19], ⟨areaIndex (5,1,7), true, (23963/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [104, 129, 135, 35, 38, 31, 123], ⟨areaIndex (1,7,9), true, (17889/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 17, 135, 12, 175, 24, 174], ⟨areaIndex (0,2,6), true, (129759/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [3, 52, 12, 136, 16, 137], ⟨areaIndex (3,5,6), false, (207543/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [102, 11, 135, 137, 138, 3, 125], ⟨areaIndex (5,6,7), true, (48307/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [102, 4, 28, 133, 26, 142], ⟨areaIndex (3,4,7), true, (3903/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [103, 5, 29, 134, 20, 19], ⟨areaIndex (3,1,7), false, (289013/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [103, 128, 130, 135, 168, 35, 34], ⟨areaIndex (0,6,7), true, (104847/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,6,7), true, (104847/1000000)⟩, ⟨areaIndex (3,1,7), false, (289013/500000)⟩, ⟨areaIndex (3,4,7), true, (3903/31250)⟩, ⟨areaIndex (5,6,7), true, (48307/500000)⟩, ⟨areaIndex (3,5,6), false, (207543/500000)⟩, ⟨areaIndex (0,2,6), true, (129759/1000000)⟩, ⟨areaIndex (1,7,9), true, (17889/125000)⟩, ⟨areaIndex (5,1,7), true, (23963/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [104, 129, 131, 136, 159, 55, 51], ⟨areaIndex (2,3,7), true, (73369/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [105, 130, 132, 137, 24, 21, 16], ⟨areaIndex (1,6,7), true, (133953/1000000)⟩⟩, ⟨.polynomial 24, [53, 115], ⟨areaIndex (2,3,5), true, (177117/1000000)⟩⟩, ⟨.polynomial 47, [8, 3, 12], ⟨areaIndex (0,2,7), true, (339921/1000000)⟩⟩, ⟨.polynomial 26, [178, 173, 22], ⟨areaIndex (0,3,4), true, (350357/1000000)⟩⟩, ⟨.polynomial 48, [179, 5, 22], ⟨areaIndex (0,3,7), true, (328001/1000000)⟩⟩, ⟨.polynomial 27, [175, 167, 20], ⟨areaIndex (0,4,8), true, (317329/1000000)⟩⟩, ⟨.polynomial 28, [19, 155, 146], ⟨areaIndex (2,3,9), true, (300829/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,3,9), true, (300829/1000000)⟩, ⟨areaIndex (0,4,8), true, (317329/1000000)⟩, ⟨areaIndex (0,3,7), true, (328001/1000000)⟩, ⟨areaIndex (0,3,4), true, (350357/1000000)⟩, ⟨areaIndex (0,2,7), true, (339921/1000000)⟩, ⟨areaIndex (2,3,5), true, (177117/1000000)⟩, ⟨areaIndex (1,6,7), true, (133953/1000000)⟩, ⟨areaIndex (2,3,7), true, (73369/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [161, 158, 28], ⟨areaIndex (2,5,1), true, (352021/1000000)⟩⟩, ⟨.polynomial 30, [162, 157, 28], ⟨areaIndex (2,5,9), true, (11079/31250)⟩⟩, ⟨.polynomial 32, [12, 152, 146], ⟨areaIndex (3,4,5), true, (19431/62500)⟩⟩, ⟨.polynomial 33, [152, 28, 9], ⟨areaIndex (3,1,7), true, (357107/1000000)⟩⟩, ⟨.polynomial 34, [153, 151, 27], ⟨areaIndex (3,1,9), true, (62673/200000)⟩⟩, ⟨.polynomial 35, [149, 44, 20], ⟨areaIndex (4,5,1), true, (317923/1000000)⟩⟩, ⟨.polynomial 36, [150, 25, 17], ⟨areaIndex (4,5,6), true, (14523/50000)⟩⟩, ⟨.polynomial 5, [158, 151, 157, 1, 126], ⟨areaIndex (5,1,7), true, (14993/125000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,1,7), true, (14993/125000)⟩, ⟨areaIndex (4,5,6), true, (14523/50000)⟩, ⟨areaIndex (4,5,1), true, (317923/1000000)⟩, ⟨areaIndex (3,1,9), true, (62673/200000)⟩, ⟨areaIndex (3,1,7), true, (357107/1000000)⟩, ⟨areaIndex (3,4,5), true, (19431/62500)⟩, ⟨areaIndex (2,5,9), true, (11079/31250)⟩, ⟨areaIndex (2,5,1), true, (352021/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 6, [5, 146, 159, 151, 121], ⟨areaIndex (3,5,9), true, (6399/25000)⟩⟩, ⟨.polynomial 37, [197, 55, 180, 171, 129], ⟨areaIndex (0,4,1), true, (25209/250000)⟩⟩, ⟨.polynomial 38, [163, 148, 5, 4, 39], ⟨areaIndex (4,1,9), true, (201129/1000000)⟩⟩, ⟨.polynomial 49, [35, 38, 158, 32, 23], ⟨areaIndex (6,8,9), true, (19731/200000)⟩⟩, ⟨.polynomial 50, [162, 51, 8, 156, 78], ⟨areaIndex (3,4,7), true, (64117/500000)⟩⟩, ⟨.polynomial 9, [10, 31, 7, 195, 164, 190, 43], ⟨areaIndex (0,5,6), true, (449/3125)⟩⟩, ⟨.polynomial 51, [28, 196, 55, 32, 9, 22, 23], ⟨areaIndex (0,6,9), true, (114523/1000000)⟩⟩, ⟨.polynomial 11, [12, 173, 9, 35, 168, 176, 44], ⟨areaIndex (2,4,6), true, (37917/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,4,6), true, (37917/250000)⟩, ⟨areaIndex (0,6,9), true, (114523/1000000)⟩, ⟨areaIndex (0,5,6), true, (449/3125)⟩, ⟨areaIndex (3,4,7), true, (64117/500000)⟩, ⟨areaIndex (6,8,9), true, (19731/200000)⟩, ⟨areaIndex (4,1,9), true, (201129/1000000)⟩, ⟨areaIndex (0,4,1), true, (25209/250000)⟩, ⟨areaIndex (3,5,9), true, (6399/25000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [154, 3, 5, 166, 159, 12, 129], ⟨areaIndex (3,7,9), true, (56579/250000)⟩⟩, ⟨.polynomial 13, [168, 156, 155, 4, 12, 161, 53], ⟨areaIndex (4,1,7), true, (124837/1000000)⟩⟩, ⟨.polynomial 52, [15, 41, 12, 165, 171, 45, 47], ⟨areaIndex (4,6,9), true, (203433/1000000)⟩⟩, ⟨.polynomial 14, [6, 169, 163], ⟨areaIndex (3,4,5), true, (157117/500000)⟩⟩, ⟨.polynomial 43, [49, 11, 110], ⟨areaIndex (3,1,9), false, (34231/50000)⟩⟩, ⟨.polynomial 43, [50, 16, 111], ⟨areaIndex (3,5,9), false, (125443/200000)⟩⟩, ⟨.polynomial 15, [166, 4, 14], ⟨areaIndex (4,5,1), true, (337781/1000000)⟩⟩, ⟨.polynomial 53, [36, 115], ⟨areaIndex (0,3,6), true, (3927/40000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,3,6), true, (3927/40000)⟩, ⟨areaIndex (4,5,1), true, (337781/1000000)⟩, ⟨areaIndex (3,5,9), false, (125443/200000)⟩, ⟨areaIndex (3,1,9), false, (34231/50000)⟩, ⟨areaIndex (3,4,5), true, (157117/500000)⟩, ⟨areaIndex (4,6,9), true, (203433/1000000)⟩, ⟨areaIndex (4,1,7), true, (124837/1000000)⟩, ⟨areaIndex (3,7,9), true, (56579/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [22, 158], ⟨areaIndex (0,5,9), true, (115403/1000000)⟩⟩, ⟨.polynomial 54, [38, 114], ⟨areaIndex (2,1,6), true, (3927/40000)⟩⟩, ⟨.polynomial 16, [19, 139], ⟨areaIndex (4,1,6), true, (25407/200000)⟩⟩, ⟨.polynomial 17, [4], ⟨areaIndex (3,4,1), false, (662219/1000000)⟩⟩, ⟨.polynomial 18, [8], ⟨areaIndex (3,5,1), false, (342883/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [164, 13, 206, 42, 204, 28, 6], ⟨areaIndex (5,1,6), true, (21743/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [165, 14, 207, 43, 5, 28, 173], ⟨areaIndex (5,6,9), true, (89199/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [165, 192, 17, 44, 34, 198, 11], ⟨areaIndex (3,4,6), true, (169291/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,4,6), true, (169291/1000000)⟩, ⟨areaIndex (5,6,9), true, (89199/500000)⟩, ⟨areaIndex (5,1,6), true, (21743/125000)⟩, ⟨areaIndex (3,5,1), false, (342883/500000)⟩, ⟨areaIndex (3,4,1), false, (662219/1000000)⟩, ⟨areaIndex (4,1,6), true, (25407/200000)⟩, ⟨areaIndex (2,1,6), true, (3927/40000)⟩, ⟨areaIndex (0,5,9), true, (115403/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [166, 193, 18, 45, 34, 39, 182], ⟨areaIndex (3,6,7), true, (16983/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [167, 194, 19, 46, 213, 198, 66], ⟨areaIndex (3,6,8), true, (56561/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [111, 1, 42, 10, 35, 186, 174], ⟨areaIndex (4,6,8), true, (26963/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [112, 2, 43, 11, 206, 30, 49], ⟨areaIndex (1,6,9), true, (131449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [165, 183, 21, 12, 70, 69, 100], ⟨areaIndex (5,6,8), true, (118813/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [164, 25, 22, 206, 226, 202, 37], ⟨areaIndex (2,3,6), true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [161, 19, 194, 22, 226, 28, 209], ⟨areaIndex (0,1,6), true, (93831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [158, 183, 189, 26, 11, 10], ⟨areaIndex (3,1,7), false, (571159/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,1,7), false, (571159/1000000)⟩, ⟨areaIndex (0,1,6), true, (93831/1000000)⟩, ⟨areaIndex (2,3,6), true, (115051/1000000)⟩, ⟨areaIndex (5,6,8), true, (118813/500000)⟩, ⟨areaIndex (1,6,9), true, (131449/1000000)⟩, ⟨areaIndex (4,6,8), true, (26963/200000)⟩, ⟨areaIndex (3,6,8), true, (56561/500000)⟩, ⟨areaIndex (3,6,7), true, (16983/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [159, 184, 190, 27, 191, 17], ⟨areaIndex (5,1,7), true, (7697/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [160, 185, 191, 28, 36, 30, 179], ⟨areaIndex (1,7,9), true, (36519/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 15, 191, 10, 161, 155], ⟨areaIndex (4,5,6), false, (494749/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 49, 10, 192, 232, 231, 47], ⟨areaIndex (0,2,6), true, (26641/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [4, 50, 11, 193, 15, 194], ⟨areaIndex (3,5,6), false, (398131/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,7, false⟩, [24, 9, 192, 194, 32, 27, 184], ⟨areaIndex (4,6,7), true, (104089/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [25, 10, 193, 195, 196, 5, 183], ⟨areaIndex (5,6,7), true, (19419/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [160, 6, 29, 191, 27, 200], ⟨areaIndex (3,4,7), true, (136729/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,7), true, (136729/1000000)⟩, ⟨areaIndex (5,6,7), true, (19419/200000)⟩, ⟨areaIndex (4,6,7), true, (104089/1000000)⟩, ⟨areaIndex (3,5,6), false, (398131/1000000)⟩, ⟨areaIndex (0,2,6), true, (26641/200000)⟩, ⟨areaIndex (4,5,6), false, (494749/1000000)⟩, ⟨areaIndex (1,7,9), true, (36519/250000)⟩, ⟨areaIndex (5,1,7), true, (7697/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [161, 7, 30, 192, 20, 19], ⟨areaIndex (3,1,7), false, (22797/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [161, 186, 188, 193, 226, 35, 34], ⟨areaIndex (0,6,7), true, (106949/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [162, 187, 189, 194, 217, 55, 50], ⟨areaIndex (2,3,7), true, (149403/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [163, 188, 190, 195, 24, 21, 15], ⟨areaIndex (1,6,7), true, (2739/20000)⟩⟩, ⟨.polynomial 24, [52, 173], ⟨areaIndex (2,3,5), true, (89179/500000)⟩⟩, ⟨.polynomial 25, [48, 25], ⟨areaIndex (4,1,9), true, (201169/1000000)⟩⟩, ⟨.polynomial 26, [30, 231, 22], ⟨areaIndex (0,3,4), true, (180233/500000)⟩⟩, ⟨.polynomial 48, [31, 5, 22], ⟨areaIndex (0,3,7), true, (85247/250000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,7), true, (85247/250000)⟩, ⟨areaIndex (0,3,4), true, (180233/500000)⟩, ⟨areaIndex (4,1,9), true, (201169/1000000)⟩, ⟨areaIndex (2,3,5), true, (89179/500000)⟩, ⟨areaIndex (1,6,7), true, (2739/20000)⟩, ⟨areaIndex (2,3,7), true, (149403/1000000)⟩, ⟨areaIndex (0,6,7), true, (106949/1000000)⟩, ⟨areaIndex (3,1,7), false, (22797/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [32, 41, 203], ⟨areaIndex (0,3,9), true, (152849/500000)⟩⟩, ⟨.polynomial 27, [234, 226, 22], ⟨areaIndex (0,4,8), true, (64163/200000)⟩⟩, ⟨.polynomial 28, [20, 214, 205], ⟨areaIndex (2,3,9), true, (301051/1000000)⟩⟩, ⟨.polynomial 30, [220, 215, 28], ⟨areaIndex (2,5,9), true, (182199/500000)⟩⟩, ⟨.polynomial 32, [12, 210, 204], ⟨areaIndex (3,4,5), true, (322729/1000000)⟩⟩, ⟨.polynomial 33, [210, 28, 9], ⟨areaIndex (3,1,7), true, (182907/500000)⟩⟩, ⟨.polynomial 34, [211, 209, 26], ⟨areaIndex (3,1,9), true, (317449/1000000)⟩⟩, ⟨.polynomial 35, [207, 45, 22], ⟨areaIndex (4,5,1), true, (340989/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,5,1), true, (340989/1000000)⟩, ⟨areaIndex (3,1,9), true, (317449/1000000)⟩, ⟨areaIndex (3,1,7), true, (182907/500000)⟩, ⟨areaIndex (3,4,5), true, (322729/1000000)⟩, ⟨areaIndex (2,5,9), true, (182199/500000)⟩, ⟨areaIndex (2,3,9), true, (301051/1000000)⟩, ⟨areaIndex (0,4,8), true, (64163/200000)⟩, ⟨areaIndex (0,3,9), true, (152849/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 36, [208, 18, 17], ⟨areaIndex (4,5,6), true, (36773/125000)⟩⟩, ⟨.polynomial 2, [4, 47, 218, 209, 178], ⟨areaIndex (3,4,7), true, (138571/1000000)⟩⟩, ⟨.polynomial 3, [5, 12, 219, 209, 179], ⟨areaIndex (3,4,9), true, (159261/500000)⟩⟩, ⟨.polynomial 5, [218, 211, 217, 3, 186], ⟨areaIndex (5,1,7), true, (123671/1000000)⟩⟩, ⟨.polynomial 6, [7, 206, 219, 211, 181], ⟨areaIndex (3,5,9), true, (16117/62500)⟩⟩, ⟨.polynomial 56, [252, 5, 244, 222, 40], ⟨areaIndex (0,4,1), true, (519/5000)⟩⟩, ⟨.polynomial 38, [223, 208, 7, 6, 41], ⟨areaIndex (4,1,9), true, (43081/200000)⟩⟩, ⟨.polynomial 49, [37, 40, 218, 34, 26], ⟨areaIndex (6,8,9), true, (26549/250000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (6,8,9), true, (26549/250000)⟩, ⟨areaIndex (4,1,9), true, (43081/200000)⟩, ⟨areaIndex (0,4,1), true, (519/5000)⟩, ⟨areaIndex (3,5,9), true, (16117/62500)⟩, ⟨areaIndex (5,1,7), true, (123671/1000000)⟩, ⟨areaIndex (3,4,9), true, (159261/500000)⟩, ⟨areaIndex (3,4,7), true, (138571/1000000)⟩, ⟨areaIndex (4,5,6), true, (36773/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 9, [11, 33, 8, 48, 223, 249, 44], ⟨areaIndex (0,5,6), true, (38971/250000)⟩⟩, ⟨.polynomial 51, [31, 49, 56, 34, 10, 23, 24], ⟨areaIndex (0,6,9), true, (121993/1000000)⟩⟩, ⟨.polynomial 57, [13, 245, 10, 17, 227, 49, 45], ⟨areaIndex (0,4,9), true, (133597/500000)⟩⟩, ⟨.polynomial 11, [14, 49, 11, 37, 228, 236, 46], ⟨areaIndex (2,4,6), true, (160967/1000000)⟩⟩, ⟨.polynomial 40, [214, 10, 5, 226, 219, 14, 189], ⟨areaIndex (3,7,9), true, (234513/1000000)⟩⟩, ⟨.polynomial 13, [228, 216, 215, 11, 14, 221, 55], ⟨areaIndex (4,1,7), true, (65273/500000)⟩⟩, ⟨.polynomial 58, [245, 47, 11, 239, 19, 13, 201], ⟨areaIndex (3,5,6), true, (153769/1000000)⟩⟩, ⟨.polynomial 52, [18, 43, 15, 226, 232, 48, 50], ⟨areaIndex (4,6,9), true, (109257/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,6,9), true, (109257/500000)⟩, ⟨areaIndex (3,5,6), true, (153769/1000000)⟩, ⟨areaIndex (4,1,7), true, (65273/500000)⟩, ⟨areaIndex (3,7,9), true, (234513/1000000)⟩, ⟨areaIndex (2,4,6), true, (160967/1000000)⟩, ⟨areaIndex (0,4,9), true, (133597/500000)⟩, ⟨areaIndex (0,6,9), true, (121993/1000000)⟩, ⟨areaIndex (0,5,6), true, (38971/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 42, [36, 257, 4], ⟨areaIndex (0,2,4), true, (96793/250000)⟩⟩, ⟨.polynomial 14, [15, 231, 225], ⟨areaIndex (3,4,5), true, (324571/1000000)⟩⟩, ⟨.polynomial 43, [53, 13, 172], ⟨areaIndex (3,1,9), false, (338447/500000)⟩⟩, ⟨.polynomial 43, [54, 20, 173], ⟨areaIndex (3,5,9), false, (617317/1000000)⟩⟩, ⟨.polynomial 15, [228, 6, 16], ⟨areaIndex (4,5,1), true, (347217/1000000)⟩⟩, ⟨.polynomial 53, [41, 177], ⟨areaIndex (0,3,6), true, (50391/500000)⟩⟩, ⟨.polynomial 46, [26, 220], ⟨areaIndex (0,5,9), true, (14827/125000)⟩⟩, ⟨.polynomial 54, [43, 176], ⟨areaIndex (2,1,6), true, (50391/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,1,6), true, (50391/500000)⟩, ⟨areaIndex (0,5,9), true, (14827/125000)⟩, ⟨areaIndex (0,3,6), true, (50391/500000)⟩, ⟨areaIndex (4,5,1), true, (347217/1000000)⟩, ⟨areaIndex (3,5,9), false, (617317/1000000)⟩, ⟨areaIndex (3,1,9), false, (338447/500000)⟩, ⟨areaIndex (3,4,5), true, (324571/1000000)⟩, ⟨areaIndex (0,2,4), true, (96793/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 59, [3, 45], ⟨areaIndex (5,1,6), true, (179293/1000000)⟩⟩, ⟨.polynomial 16, [24, 202], ⟨areaIndex (4,1,6), true, (128663/1000000)⟩⟩, ⟨.polynomial 17, [5], ⟨areaIndex (3,4,1), false, (652783/1000000)⟩⟩, ⟨.polynomial 18, [9], ⟨areaIndex (3,5,1), false, (675429/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [227, 16, 269, 48, 5, 32, 235], ⟨areaIndex (5,6,9), true, (36541/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [227, 254, 20, 49, 38, 260, 11], ⟨areaIndex (3,4,6), true, (86877/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [228, 255, 21, 50, 38, 43, 244], ⟨areaIndex (3,6,7), true, (69583/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [229, 256, 22, 51, 275, 260, 128], ⟨areaIndex (3,6,8), true, (14207/125000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,6,8), true, (14207/125000)⟩, ⟨areaIndex (3,6,7), true, (69583/500000)⟩, ⟨areaIndex (3,4,6), true, (86877/500000)⟩, ⟨areaIndex (5,6,9), true, (36541/200000)⟩, ⟨areaIndex (3,5,1), false, (675429/1000000)⟩, ⟨areaIndex (3,4,1), false, (652783/1000000)⟩, ⟨areaIndex (4,1,6), true, (128663/1000000)⟩, ⟨areaIndex (5,1,6), true, (179293/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [173, 1, 46, 10, 38, 248, 236], ⟨areaIndex (4,6,8), true, (136497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [174, 2, 47, 11, 268, 34, 55], ⟨areaIndex (1,6,9), true, (16659/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [227, 245, 24, 12, 132, 131, 162], ⟨areaIndex (5,6,8), true, (47551/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [226, 27, 25, 268, 288, 264, 40], ⟨areaIndex (2,3,6), true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [223, 20, 256, 24, 288, 30, 271], ⟨areaIndex (0,1,6), true, (18829/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [220, 245, 251, 35, 1, 25, 262], ⟨areaIndex (2,6,7), true, (26887/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [221, 246, 252, 36, 11, 10], ⟨areaIndex (3,1,7), false, (281319/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [222, 247, 253, 37, 254, 18], ⟨areaIndex (5,1,7), true, (124677/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (5,1,7), true, (124677/1000000)⟩, ⟨areaIndex (3,1,7), false, (281319/500000)⟩, ⟨areaIndex (2,6,7), true, (26887/250000)⟩, ⟨areaIndex (0,1,6), true, (18829/200000)⟩, ⟨areaIndex (2,3,6), true, (4603/40000)⟩, ⟨areaIndex (5,6,8), true, (47551/200000)⟩, ⟨areaIndex (1,6,9), true, (16659/125000)⟩, ⟨areaIndex (4,6,8), true, (136497/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [223, 248, 254, 38, 41, 33, 242], ⟨areaIndex (1,7,9), true, (149043/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 15, 254, 11, 294, 24, 293], ⟨areaIndex (0,2,6), true, (134909/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [15, 16, 255, 12, 225, 219], ⟨areaIndex (4,5,6), false, (493581/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [4, 55, 12, 256, 15, 257], ⟨areaIndex (3,5,6), false, (38401/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,7, false⟩, [25, 10, 255, 257, 42, 30, 247], ⟨areaIndex (4,6,7), true, (10713/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [26, 11, 256, 258, 259, 5, 246], ⟨areaIndex (5,6,7), true, (12169/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [223, 6, 32, 254, 28, 263], ⟨areaIndex (3,4,7), true, (14219/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [224, 7, 33, 255, 20, 19], ⟨areaIndex (3,1,7), false, (561391/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,1,7), false, (561391/1000000)⟩, ⟨areaIndex (3,4,7), true, (14219/100000)⟩, ⟨areaIndex (5,6,7), true, (12169/125000)⟩, ⟨areaIndex (4,6,7), true, (10713/100000)⟩, ⟨areaIndex (3,5,6), false, (38401/100000)⟩, ⟨areaIndex (4,5,6), false, (493581/1000000)⟩, ⟨areaIndex (0,2,6), true, (134909/1000000)⟩, ⟨areaIndex (1,7,9), true, (149043/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [224, 249, 251, 256, 289, 39, 38], ⟨areaIndex (0,6,7), true, (443/4000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [225, 250, 252, 257, 280, 60, 54], ⟨areaIndex (2,3,7), true, (29937/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [226, 251, 253, 258, 24, 25, 16], ⟨areaIndex (1,6,7), true, (27867/200000)⟩⟩, ⟨.polynomial 24, [56, 236], ⟨areaIndex (2,3,5), true, (17849/100000)⟩⟩, ⟨.polynomial 60, [10, 293, 40], ⟨areaIndex (0,2,4), true, (97219/250000)⟩⟩, ⟨.polynomial 47, [11, 4, 15], ⟨areaIndex (0,2,7), true, (353207/1000000)⟩⟩, ⟨.polynomial 26, [32, 295, 24], ⟨areaIndex (0,3,4), true, (22971/62500)⟩⟩, ⟨.polynomial 48, [33, 6, 24], ⟨areaIndex (0,3,7), true, (175349/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,7), true, (175349/500000)⟩, ⟨areaIndex (0,3,4), true, (22971/62500)⟩, ⟨areaIndex (0,2,7), true, (353207/1000000)⟩, ⟨areaIndex (0,2,4), true, (97219/250000)⟩, ⟨areaIndex (2,3,5), true, (17849/100000)⟩, ⟨areaIndex (1,6,7), true, (27867/200000)⟩, ⟨areaIndex (2,3,7), true, (29937/200000)⟩, ⟨areaIndex (0,6,7), true, (443/4000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [34, 46, 267], ⟨areaIndex (0,3,9), true, (12631/40000)⟩⟩, ⟨.polynomial 27, [298, 290, 24], ⟨areaIndex (0,4,8), true, (322497/1000000)⟩⟩, ⟨.polynomial 28, [22, 278, 269], ⟨areaIndex (2,3,9), true, (12043/40000)⟩⟩, ⟨.polynomial 30, [284, 279, 30], ⟨areaIndex (2,5,9), true, (73741/200000)⟩⟩, ⟨.polynomial 32, [13, 274, 268], ⟨areaIndex (3,4,5), true, (32819/100000)⟩⟩, ⟨.polynomial 61, [46, 274, 36], ⟨areaIndex (3,5,1), true, (213031/500000)⟩⟩, ⟨.polynomial 33, [275, 31, 11], ⟨areaIndex (3,1,7), true, (371501/1000000)⟩⟩, ⟨.polynomial 34, [276, 274, 29], ⟨areaIndex (3,1,9), true, (39909/125000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,1,9), true, (39909/125000)⟩, ⟨areaIndex (3,1,7), true, (371501/1000000)⟩, ⟨areaIndex (3,5,1), true, (213031/500000)⟩, ⟨areaIndex (3,4,5), true, (32819/100000)⟩, ⟨areaIndex (2,5,9), true, (73741/200000)⟩, ⟨areaIndex (2,3,9), true, (12043/40000)⟩, ⟨areaIndex (0,4,8), true, (322497/1000000)⟩, ⟨areaIndex (0,3,9), true, (12631/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 35, [272, 50, 24], ⟨areaIndex (4,5,1), true, (348223/1000000)⟩⟩, ⟨.polynomial 36, [273, 20, 19], ⟨areaIndex (4,5,6), true, (148741/500000)⟩⟩, ⟨.polynomial 62, [13, 301, 318, 55, 263], ⟨areaIndex (0,4,1), true, (106387/1000000)⟩⟩, ⟨.polynomial 2, [6, 53, 284, 275, 244], ⟨areaIndex (3,4,7), true, (143011/1000000)⟩⟩, ⟨.polynomial 3, [7, 61, 285, 275, 245], ⟨areaIndex (3,4,9), true, (82137/250000)⟩⟩, ⟨.polynomial 5, [7, 277, 283, 4, 252], ⟨areaIndex (5,1,7), true, (25021/200000)⟩⟩, ⟨.polynomial 6, [9, 272, 8, 277, 247], ⟨areaIndex (3,5,9), true, (259551/1000000)⟩⟩, ⟨.polynomial 38, [288, 273, 7, 6, 43], ⟨areaIndex (4,1,9), true, (223041/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,1,9), true, (223041/1000000)⟩, ⟨areaIndex (3,5,9), true, (259551/1000000)⟩, ⟨areaIndex (5,1,7), true, (25021/200000)⟩, ⟨areaIndex (3,4,9), true, (82137/250000)⟩, ⟨areaIndex (3,4,7), true, (143011/1000000)⟩, ⟨areaIndex (0,4,1), true, (106387/1000000)⟩, ⟨areaIndex (4,5,6), true, (148741/500000)⟩, ⟨areaIndex (4,5,1), true, (348223/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 49, [40, 43, 283, 37, 28], ⟨areaIndex (6,8,9), true, (22331/200000)⟩⟩, ⟨.polynomial 9, [12, 36, 8, 51, 11, 314, 46], ⟨areaIndex (0,5,6), true, (161793/1000000)⟩⟩, ⟨.polynomial 51, [33, 52, 61, 37, 10, 25, 26], ⟨areaIndex (0,6,9), true, (129069/1000000)⟩⟩, ⟨.polynomial 57, [14, 310, 10, 18, 292, 52, 47], ⟨areaIndex (0,4,9), true, (282523/1000000)⟩⟩, ⟨.polynomial 11, [15, 52, 11, 40, 293, 301, 48], ⟨areaIndex (2,4,6), true, (33347/200000)⟩⟩, ⟨.polynomial 40, [279, 9, 5, 291, 284, 14, 254], ⟨areaIndex (3,7,9), true, (239221/1000000)⟩⟩, ⟨.polynomial 13, [16, 281, 280, 10, 14, 286, 58], ⟨areaIndex (4,1,7), true, (13383/100000)⟩⟩, ⟨.polynomial 58, [310, 50, 10, 304, 20, 13, 266], ⟨areaIndex (3,5,6), true, (156431/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,5,6), true, (156431/1000000)⟩, ⟨areaIndex (4,1,7), true, (13383/100000)⟩, ⟨areaIndex (3,7,9), true, (239221/1000000)⟩, ⟨areaIndex (2,4,6), true, (33347/200000)⟩, ⟨areaIndex (0,4,9), true, (282523/1000000)⟩, ⟨areaIndex (0,6,9), true, (129069/1000000)⟩, ⟨areaIndex (0,5,6), true, (161793/1000000)⟩, ⟨areaIndex (6,8,9), true, (22331/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 52, [19, 46, 15, 291, 297, 51, 52], ⟨areaIndex (4,6,9), true, (227509/1000000)⟩⟩, ⟨.polynomial 63, [59, 6, 292], ⟨areaIndex (0,3,9), true, (322851/1000000)⟩⟩, ⟨.polynomial 64, [5, 302, 1], ⟨areaIndex (2,4,9), true, (121811/250000)⟩⟩, ⟨.polynomial 14, [15, 297, 291], ⟨areaIndex (3,4,5), true, (329011/1000000)⟩⟩, ⟨.polynomial 65, [4, 297, 59], ⟨areaIndex (3,5,1), true, (107181/250000)⟩⟩, ⟨.polynomial 43, [57, 14, 239], ⟨areaIndex (3,1,9), false, (332439/500000)⟩⟩, ⟨.polynomial 43, [58, 22, 240], ⟨areaIndex (3,5,9), false, (605157/1000000)⟩⟩, ⟨.polynomial 15, [295, 8, 17], ⟨areaIndex (4,5,1), true, (70387/200000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,5,1), true, (70387/200000)⟩, ⟨areaIndex (3,5,9), false, (605157/1000000)⟩, ⟨areaIndex (3,1,9), false, (332439/500000)⟩, ⟨areaIndex (3,5,1), true, (107181/250000)⟩, ⟨areaIndex (3,4,5), true, (329011/1000000)⟩, ⟨areaIndex (2,4,9), true, (121811/250000)⟩, ⟨areaIndex (0,3,9), true, (322851/1000000)⟩, ⟨areaIndex (4,6,9), true, (227509/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 53, [46, 244], ⟨areaIndex (0,3,6), true, (102071/1000000)⟩⟩, ⟨.polynomial 46, [29, 287], ⟨areaIndex (0,5,9), true, (60009/500000)⟩⟩, ⟨.polynomial 54, [48, 243], ⟨areaIndex (2,1,6), true, (102071/1000000)⟩⟩, ⟨.polynomial 59, [3, 48], ⟨areaIndex (5,1,6), true, (45533/250000)⟩⟩, ⟨.polynomial 16, [26, 269], ⟨areaIndex (4,1,6), true, (65053/500000)⟩⟩, ⟨.polynomial 17, [5], ⟨areaIndex (3,4,1), false, (129613/200000)⟩⟩, ⟨.polynomial 18, [10], ⟨areaIndex (3,5,1), false, (670989/1000000)⟩⟩, ⟨.polynomial 18, [10], ⟨areaIndex (3,4,5), false, (142819/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,4,5), false, (142819/250000)⟩, ⟨areaIndex (3,5,1), false, (670989/1000000)⟩, ⟨areaIndex (3,4,1), false, (129613/200000)⟩, ⟨areaIndex (4,1,6), true, (65053/500000)⟩, ⟨areaIndex (5,1,6), true, (45533/250000)⟩, ⟨areaIndex (2,1,6), true, (102071/1000000)⟩, ⟨areaIndex (0,5,9), true, (60009/500000)⟩, ⟨areaIndex (0,3,6), true, (102071/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [295, 19, 337, 54, 6, 36, 303], ⟨areaIndex (5,6,9), true, (9231/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [295, 322, 23, 55, 42, 328, 13], ⟨areaIndex (3,4,6), true, (176147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [296, 323, 24, 56, 42, 48, 312], ⟨areaIndex (3,6,7), true, (4407/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [240, 0, 50, 10, 41, 315, 303], ⟨areaIndex (4,6,8), true, (137403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [241, 1, 51, 11, 335, 36, 59], ⟨areaIndex (1,6,9), true, (135229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [292, 28, 26, 334, 354, 330, 42], ⟨areaIndex (2,3,6), true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [289, 21, 322, 25, 354, 35, 337], ⟨areaIndex (0,1,6), true, (4721/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [7, 311, 317, 35, 299, 298], ⟨areaIndex (0,3,7), false, (727757/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,3,7), false, (727757/1000000)⟩, ⟨areaIndex (0,1,6), true, (4721/50000)⟩, ⟨areaIndex (2,3,6), true, (115077/1000000)⟩, ⟨areaIndex (1,6,9), true, (135229/1000000)⟩, ⟨areaIndex (4,6,8), true, (137403/1000000)⟩, ⟨areaIndex (3,6,7), true, (4407/31250)⟩, ⟨areaIndex (3,4,6), true, (176147/1000000)⟩, ⟨areaIndex (5,6,9), true, (9231/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [8, 312, 318, 36, 22, 28, 14], ⟨areaIndex (0,7,9), true, (44873/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [9, 313, 319, 37, 3, 28, 330], ⟨areaIndex (2,6,7), true, (108597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [10, 314, 320, 38, 47, 23, 46], ⟨areaIndex (2,7,9), true, (43539/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 315, 321, 39, 13, 12], ⟨areaIndex (3,1,7), false, (22321/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [12, 316, 322, 40, 23, 20], ⟨areaIndex (5,1,7), true, (63543/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [13, 317, 323, 41, 45, 37, 311], ⟨areaIndex (1,7,9), true, (30201/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [16, 17, 323, 12, 14, 287], ⟨areaIndex (4,5,6), false, (12303/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 60, 12, 324, 364, 363, 57], ⟨areaIndex (0,2,6), true, (27273/200000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,2,6), true, (27273/200000)⟩, ⟨areaIndex (4,5,6), false, (12303/25000)⟩, ⟨areaIndex (1,7,9), true, (30201/200000)⟩, ⟨areaIndex (5,1,7), true, (63543/500000)⟩, ⟨areaIndex (3,1,7), false, (22321/40000)⟩, ⟨areaIndex (2,7,9), true, (43539/125000)⟩, ⟨areaIndex (2,6,7), true, (108597/1000000)⟩, ⟨areaIndex (0,7,9), true, (44873/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,7, false⟩, [26, 11, 323, 325, 44, 33, 315], ⟨areaIndex (4,6,7), true, (54441/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [27, 12, 324, 326, 327, 4, 314], ⟨areaIndex (5,6,7), true, (97767/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [291, 5, 35, 322, 30, 331], ⟨areaIndex (3,4,7), true, (72537/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [292, 6, 36, 323, 21, 20], ⟨areaIndex (3,1,7), false, (557513/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [292, 317, 319, 324, 357, 42, 41], ⟨areaIndex (0,6,7), true, (113259/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [293, 318, 320, 325, 348, 65, 58], ⟨areaIndex (2,3,7), true, (37429/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [294, 319, 321, 326, 25, 26, 17], ⟨areaIndex (1,6,7), true, (141147/1000000)⟩⟩, ⟨.polynomial 24, [60, 304], ⟨areaIndex (2,3,5), true, (22313/125000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,3,5), true, (22313/125000)⟩, ⟨areaIndex (1,6,7), true, (141147/1000000)⟩, ⟨areaIndex (2,3,7), true, (37429/250000)⟩, ⟨areaIndex (0,6,7), true, (113259/1000000)⟩, ⟨areaIndex (3,1,7), false, (557513/1000000)⟩, ⟨areaIndex (3,4,7), true, (72537/500000)⟩, ⟨areaIndex (5,6,7), true, (97767/1000000)⟩, ⟨areaIndex (4,6,7), true, (54441/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 60, [8, 361, 43], ⟨areaIndex (0,2,4), true, (3961/10000)⟩⟩, ⟨.polynomial 47, [9, 4, 15], ⟨areaIndex (0,2,7), true, (358221/1000000)⟩⟩, ⟨.polynomial 26, [33, 363, 24], ⟨areaIndex (0,3,4), true, (185609/500000)⟩⟩, ⟨.polynomial 48, [34, 6, 24], ⟨areaIndex (0,3,7), true, (178177/500000)⟩⟩, ⟨.polynomial 55, [35, 49, 335], ⟨areaIndex (0,3,9), true, (16207/50000)⟩⟩, ⟨.polynomial 27, [366, 358, 25], ⟨areaIndex (0,4,8), true, (323403/1000000)⟩⟩, ⟨.polynomial 28, [24, 346, 337], ⟨areaIndex (2,3,9), true, (301077/1000000)⟩⟩, ⟨.polynomial 30, [352, 347, 30], ⟨areaIndex (2,5,9), true, (18531/50000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,5,9), true, (18531/50000)⟩, ⟨areaIndex (2,3,9), true, (301077/1000000)⟩, ⟨areaIndex (0,4,8), true, (323403/1000000)⟩, ⟨areaIndex (0,3,9), true, (16207/50000)⟩, ⟨areaIndex (0,3,7), true, (178177/500000)⟩, ⟨areaIndex (0,3,4), true, (185609/500000)⟩, ⟨areaIndex (0,2,7), true, (358221/1000000)⟩, ⟨areaIndex (0,2,4), true, (3961/10000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 32, [13, 342, 336], ⟨areaIndex (3,4,5), true, (165537/500000)⟩⟩, ⟨.polynomial 61, [49, 342, 37], ⟨areaIndex (3,5,1), true, (431563/1000000)⟩⟩, ⟨.polynomial 33, [343, 31, 11], ⟨areaIndex (3,1,7), true, (375171/1000000)⟩⟩, ⟨.polynomial 34, [344, 342, 30], ⟨areaIndex (3,1,9), true, (321229/1000000)⟩⟩, ⟨.polynomial 35, [340, 53, 23], ⟨areaIndex (4,5,1), true, (88479/250000)⟩⟩, ⟨.polynomial 36, [341, 20, 19], ⟨areaIndex (4,5,6), true, (299649/1000000)⟩⟩, ⟨.polynomial 62, [13, 369, 386, 58, 331], ⟨areaIndex (0,4,1), true, (27511/250000)⟩⟩, ⟨.polynomial 2, [6, 56, 352, 343, 312], ⟨areaIndex (3,4,7), true, (72777/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,4,7), true, (72777/500000)⟩, ⟨areaIndex (0,4,1), true, (27511/250000)⟩, ⟨areaIndex (4,5,6), true, (299649/1000000)⟩, ⟨areaIndex (4,5,1), true, (88479/250000)⟩, ⟨areaIndex (3,1,9), true, (321229/1000000)⟩, ⟨areaIndex (3,1,7), true, (375171/1000000)⟩, ⟨areaIndex (3,5,1), true, (431563/1000000)⟩, ⟨areaIndex (3,4,5), true, (165537/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 3, [7, 64, 353, 343, 313], ⟨areaIndex (3,4,9), true, (334019/1000000)⟩⟩, ⟨.polynomial 5, [7, 345, 351, 4, 41], ⟨areaIndex (5,1,7), true, (12787/100000)⟩⟩, ⟨.polynomial 6, [9, 340, 8, 345, 315], ⟨areaIndex (3,5,9), true, (262683/1000000)⟩⟩, ⟨.polynomial 38, [356, 341, 7, 6, 44], ⟨areaIndex (4,1,9), true, (114129/500000)⟩⟩, ⟨.polynomial 9, [11, 37, 7, 51, 10, 381, 46], ⟨areaIndex (0,5,6), true, (165909/1000000)⟩⟩, ⟨.polynomial 51, [31, 52, 63, 38, 9, 24, 25], ⟨areaIndex (0,6,9), true, (66709/500000)⟩⟩, ⟨.polynomial 57, [13, 377, 9, 17, 359, 52, 47], ⟨areaIndex (0,4,9), true, (29277/100000)⟩⟩, ⟨.polynomial 11, [14, 52, 10, 41, 360, 368, 48], ⟨areaIndex (2,4,6), true, (33977/200000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,4,6), true, (33977/200000)⟩, ⟨areaIndex (0,4,9), true, (29277/100000)⟩, ⟨areaIndex (0,6,9), true, (66709/500000)⟩, ⟨areaIndex (0,5,6), true, (165909/1000000)⟩, ⟨areaIndex (4,1,9), true, (114129/500000)⟩, ⟨areaIndex (3,5,9), true, (262683/1000000)⟩, ⟨areaIndex (5,1,7), true, (12787/100000)⟩, ⟨areaIndex (3,4,9), true, (334019/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [346, 8, 4, 358, 351, 13, 321], ⟨areaIndex (3,7,9), true, (121127/500000)⟩⟩, ⟨.polynomial 13, [15, 348, 347, 9, 13, 353, 58], ⟨areaIndex (4,1,7), true, (138057/1000000)⟩⟩, ⟨.polynomial 58, [377, 49, 9, 371, 19, 12, 333], ⟨areaIndex (3,5,6), true, (157959/1000000)⟩⟩, ⟨.polynomial 66, [378, 348, 64, 361, 20, 355, 328], ⟨areaIndex (2,5,7), true, (24413/250000)⟩⟩, ⟨.polynomial 52, [19, 47, 15, 359, 365, 51, 53], ⟨areaIndex (4,6,9), true, (232553/1000000)⟩⟩, ⟨.polynomial 63, [60, 7, 360], ⟨areaIndex (0,3,9), true, (328489/1000000)⟩⟩, ⟨.polynomial 64, [6, 370, 1], ⟨areaIndex (2,4,9), true, (247719/500000)⟩⟩, ⟨.polynomial 14, [15, 365, 359], ⟨areaIndex (3,4,5), true, (165777/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,4,5), true, (165777/500000)⟩, ⟨areaIndex (2,4,9), true, (247719/500000)⟩, ⟨areaIndex (0,3,9), true, (328489/1000000)⟩, ⟨areaIndex (4,6,9), true, (232553/1000000)⟩, ⟨areaIndex (2,5,7), true, (24413/250000)⟩, ⟨areaIndex (3,5,6), true, (157959/1000000)⟩, ⟨areaIndex (4,1,7), true, (138057/1000000)⟩, ⟨areaIndex (3,7,9), true, (121127/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 65, [5, 365, 60], ⟨areaIndex (3,5,1), true, (433091/1000000)⟩⟩, ⟨.polynomial 43, [58, 14, 307], ⟨areaIndex (3,1,9), false, (328653/500000)⟩⟩, ⟨.polynomial 43, [59, 22, 308], ⟨areaIndex (3,5,9), false, (14969/25000)⟩⟩, ⟨.polynomial 15, [363, 9, 17], ⟨areaIndex (4,5,1), true, (358927/1000000)⟩⟩, ⟨.polynomial 53, [44, 312], ⟨areaIndex (0,3,6), true, (103173/1000000)⟩⟩, ⟨.polynomial 46, [29, 355], ⟨areaIndex (0,5,9), true, (120641/1000000)⟩⟩, ⟨.polynomial 54, [46, 311], ⟨areaIndex (2,1,6), true, (103173/1000000)⟩⟩, ⟨.polynomial 59, [3, 48], ⟨areaIndex (5,1,6), true, (186263/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (5,1,6), true, (186263/1000000)⟩, ⟨areaIndex (2,1,6), true, (103173/1000000)⟩, ⟨areaIndex (0,5,9), true, (120641/1000000)⟩, ⟨areaIndex (0,3,6), true, (103173/1000000)⟩, ⟨areaIndex (4,5,1), true, (358927/1000000)⟩, ⟨areaIndex (3,5,9), false, (14969/25000)⟩, ⟨areaIndex (3,1,9), false, (328653/500000)⟩, ⟨areaIndex (3,5,1), true, (433091/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 16, [26, 337], ⟨areaIndex (4,1,6), true, (65527/500000)⟩⟩, ⟨.polynomial 17, [5], ⟨areaIndex (3,4,1), false, (641073/1000000)⟩⟩, ⟨.polynomial 18, [10], ⟨areaIndex (3,5,1), false, (334223/500000)⟩⟩, ⟨.polynomial 18, [10], ⟨areaIndex (3,4,5), false, (566909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [363, 20, 405, 52, 6, 36, 371], ⟨areaIndex (5,6,9), true, (18563/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [364, 21, 406, 53, 60, 58, 368], ⟨areaIndex (6,7,9), true, (74353/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [364, 391, 25, 54, 43, 397, 14], ⟨areaIndex (3,4,6), true, (44411/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [365, 392, 26, 55, 43, 49, 381], ⟨areaIndex (3,6,7), true, (35533/250000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,6,7), true, (35533/250000)⟩, ⟨areaIndex (3,4,6), true, (44411/250000)⟩, ⟨areaIndex (6,7,9), true, (74353/500000)⟩, ⟨areaIndex (5,6,9), true, (18563/100000)⟩, ⟨areaIndex (3,4,5), false, (566909/1000000)⟩, ⟨areaIndex (3,5,1), false, (334223/500000)⟩, ⟨areaIndex (3,4,1), false, (641073/1000000)⟩, ⟨areaIndex (4,1,6), true, (65527/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [64, 0, 51, 11, 42, 384, 372], ⟨areaIndex (4,6,8), true, (68999/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [65, 1, 52, 12, 404, 37, 59], ⟨areaIndex (1,6,9), true, (136741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [357, 21, 390, 26, 422, 35, 405], ⟨areaIndex (0,1,6), true, (11851/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [7, 379, 385, 35, 367, 366], ⟨areaIndex (0,3,7), false, (726611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [8, 380, 386, 36, 22, 29, 14], ⟨areaIndex (0,7,9), true, (7319/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [9, 381, 387, 37, 404, 362], ⟨areaIndex (2,4,7), false, (448359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 382, 388, 38, 72, 30, 399], ⟨areaIndex (2,6,7), true, (54617/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 383, 389, 39, 13, 12], ⟨areaIndex (3,1,7), false, (554299/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,1,7), false, (554299/1000000)⟩, ⟨areaIndex (2,6,7), true, (54617/500000)⟩, ⟨areaIndex (2,4,7), false, (448359/1000000)⟩, ⟨areaIndex (0,7,9), true, (7319/40000)⟩, ⟨areaIndex (0,3,7), false, (726611/1000000)⟩, ⟨areaIndex (0,1,6), true, (11851/125000)⟩, ⟨areaIndex (1,6,9), true, (136741/1000000)⟩, ⟨areaIndex (4,6,8), true, (68999/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [12, 384, 390, 40, 393, 353], ⟨areaIndex (4,1,7), false, (39639/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [13, 385, 391, 41, 24, 21], ⟨areaIndex (5,1,7), true, (16241/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [14, 386, 392, 42, 46, 38, 380], ⟨areaIndex (1,7,9), true, (152629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [17, 18, 392, 12, 15, 356], ⟨areaIndex (4,5,6), false, (49031/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 61, 12, 393, 433, 432, 58], ⟨areaIndex (0,2,6), true, (68749/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,7, false⟩, [27, 11, 392, 394, 45, 35, 384], ⟨areaIndex (4,6,7), true, (110307/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [28, 12, 393, 395, 396, 4, 383], ⟨areaIndex (5,6,7), true, (6139/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [360, 5, 37, 391, 31, 400], ⟨areaIndex (3,4,7), true, (1481/10000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,4,7), true, (1481/10000)⟩, ⟨areaIndex (5,6,7), true, (6139/62500)⟩, ⟨areaIndex (4,6,7), true, (110307/1000000)⟩, ⟨areaIndex (0,2,6), true, (68749/500000)⟩, ⟨areaIndex (4,5,6), false, (49031/100000)⟩, ⟨areaIndex (1,7,9), true, (152629/1000000)⟩, ⟨areaIndex (5,1,7), true, (16241/125000)⟩, ⟨areaIndex (4,1,7), false, (39639/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [361, 6, 38, 392, 22, 21], ⟨areaIndex (3,1,7), false, (554263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [361, 386, 388, 393, 426, 44, 43], ⟨areaIndex (0,6,7), true, (57447/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [362, 387, 389, 394, 417, 66, 59], ⟨areaIndex (2,3,7), true, (149719/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [363, 388, 390, 395, 26, 27, 17], ⟨areaIndex (1,6,7), true, (71409/500000)⟩⟩, ⟨.polynomial 60, [7, 429, 44], ⟨areaIndex (0,2,4), true, (400383/1000000)⟩⟩, ⟨.polynomial 26, [32, 430, 22], ⟨areaIndex (0,3,4), true, (373817/1000000)⟩⟩, ⟨.polynomial 48, [33, 4, 22], ⟨areaIndex (0,3,7), true, (360199/1000000)⟩⟩, ⟨.polynomial 55, [34, 49, 402], ⟨areaIndex (0,3,9), true, (329591/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,3,9), true, (329591/1000000)⟩, ⟨areaIndex (0,3,7), true, (360199/1000000)⟩, ⟨areaIndex (0,3,4), true, (373817/1000000)⟩, ⟨areaIndex (0,2,4), true, (400383/1000000)⟩, ⟨areaIndex (1,6,7), true, (71409/500000)⟩, ⟨areaIndex (2,3,7), true, (149719/1000000)⟩, ⟨areaIndex (0,6,7), true, (57447/500000)⟩, ⟨areaIndex (3,1,7), false, (554263/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 27, [433, 425, 23], ⟨areaIndex (0,4,8), true, (161999/500000)⟩⟩, ⟨.polynomial 30, [418, 413, 28], ⟨areaIndex (2,5,9), true, (37163/100000)⟩⟩, ⟨.polynomial 31, [19, 414, 28], ⟨areaIndex (2,7,9), true, (17547/50000)⟩⟩, ⟨.polynomial 32, [11, 409, 403], ⟨areaIndex (3,4,5), true, (3341/10000)⟩⟩, ⟨.polynomial 61, [49, 409, 36], ⟨areaIndex (3,5,1), true, (218611/500000)⟩⟩, ⟨.polynomial 33, [410, 29, 9], ⟨areaIndex (3,1,7), true, (7559/20000)⟩⟩, ⟨.polynomial 34, [411, 409, 28], ⟨areaIndex (3,1,9), true, (322741/1000000)⟩⟩, ⟨.polynomial 35, [407, 53, 21], ⟨areaIndex (4,5,1), true, (72197/200000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (4,5,1), true, (72197/200000)⟩, ⟨areaIndex (3,1,9), true, (322741/1000000)⟩, ⟨areaIndex (3,1,7), true, (7559/20000)⟩, ⟨areaIndex (3,5,1), true, (218611/500000)⟩, ⟨areaIndex (3,4,5), true, (3341/10000)⟩, ⟨areaIndex (2,7,9), true, (17547/50000)⟩, ⟨areaIndex (2,5,9), true, (37163/100000)⟩, ⟨areaIndex (0,4,8), true, (161999/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 36, [408, 18, 17], ⟨areaIndex (4,5,6), true, (301531/1000000)⟩⟩, ⟨.polynomial 62, [12, 436, 453, 58, 398], ⟨areaIndex (0,4,1), true, (281/2500)⟩⟩, ⟨.polynomial 2, [6, 56, 419, 410, 379], ⟨areaIndex (3,4,7), true, (148711/1000000)⟩⟩, ⟨.polynomial 3, [7, 63, 420, 410, 380], ⟨areaIndex (3,4,9), true, (16911/50000)⟩⟩, ⟨.polynomial 5, [7, 412, 418, 4, 40], ⟨areaIndex (5,1,7), true, (130943/1000000)⟩⟩, ⟨.polynomial 38, [422, 407, 6, 5, 42], ⟨areaIndex (4,1,9), true, (11667/50000)⟩⟩, ⟨.polynomial 7, [58, 409, 11, 414, 32], ⟨areaIndex (5,7,9), true, (11631/125000)⟩⟩, ⟨.polynomial 9, [11, 36, 7, 50, 10, 448, 45], ⟨areaIndex (0,5,6), true, (170933/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,5,6), true, (170933/1000000)⟩, ⟨areaIndex (5,7,9), true, (11631/125000)⟩, ⟨areaIndex (4,1,9), true, (11667/50000)⟩, ⟨areaIndex (5,1,7), true, (130943/1000000)⟩, ⟨areaIndex (3,4,9), true, (16911/50000)⟩, ⟨areaIndex (3,4,7), true, (148711/1000000)⟩, ⟨areaIndex (0,4,1), true, (281/2500)⟩, ⟨areaIndex (4,5,6), true, (301531/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 51, [29, 51, 63, 37, 9, 22, 23], ⟨areaIndex (0,6,9), true, (547/4000)⟩⟩, ⟨.polynomial 57, [13, 444, 9, 17, 426, 51, 46], ⟨areaIndex (0,4,9), true, (18817/62500)⟩⟩, ⟨.polynomial 11, [14, 51, 10, 108, 427, 435, 47], ⟨areaIndex (2,4,6), true, (172761/1000000)⟩⟩, ⟨.polynomial 40, [413, 8, 5, 425, 418, 13, 388], ⟨areaIndex (3,7,9), true, (61233/250000)⟩⟩, ⟨.polynomial 13, [15, 415, 414, 9, 13, 420, 35], ⟨areaIndex (3,5,9), true, (33311/125000)⟩⟩, ⟨.polynomial 13, [16, 416, 415, 10, 14, 421, 58], ⟨areaIndex (4,1,7), true, (8821/62500)⟩⟩, ⟨.polynomial 58, [445, 49, 10, 439, 87, 13, 401], ⟨areaIndex (3,5,6), true, (159159/1000000)⟩⟩, ⟨.polynomial 66, [446, 8, 64, 429, 88, 423, 396], ⟨areaIndex (2,5,7), true, (49283/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,5,7), true, (49283/500000)⟩, ⟨areaIndex (3,5,6), true, (159159/1000000)⟩, ⟨areaIndex (4,1,7), true, (8821/62500)⟩, ⟨areaIndex (3,5,9), true, (33311/125000)⟩, ⟨areaIndex (3,7,9), true, (61233/250000)⟩, ⟨areaIndex (2,4,6), true, (172761/1000000)⟩, ⟨areaIndex (0,4,9), true, (18817/62500)⟩, ⟨areaIndex (0,6,9), true, (547/4000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 52, [20, 46, 16, 427, 433, 51, 53], ⟨areaIndex (4,6,9), true, (236431/1000000)⟩⟩, ⟨.polynomial 42, [36, 458, 6], ⟨areaIndex (0,2,4), true, (403259/1000000)⟩⟩, ⟨.polynomial 63, [61, 9, 429], ⟨areaIndex (0,3,9), true, (332923/1000000)⟩⟩, ⟨.polynomial 64, [8, 439, 2], ⟨areaIndex (2,4,9), true, (31387/62500)⟩⟩, ⟨.polynomial 14, [17, 434, 428], ⟨areaIndex (3,4,5), true, (334711/1000000)⟩⟩, ⟨.polynomial 65, [6, 434, 61], ⟨areaIndex (3,5,1), true, (219211/500000)⟩⟩, ⟨.polynomial 43, [59, 9, 376], ⟨areaIndex (3,1,9), false, (325479/500000)⟩⟩, ⟨.polynomial 43, [60, 24, 377], ⟨areaIndex (3,5,9), false, (118941/200000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (3,5,9), false, (118941/200000)⟩, ⟨areaIndex (3,1,9), false, (325479/500000)⟩, ⟨areaIndex (3,5,1), true, (219211/500000)⟩, ⟨areaIndex (3,4,5), true, (334711/1000000)⟩, ⟨areaIndex (2,4,9), true, (31387/62500)⟩, ⟨areaIndex (0,3,9), true, (332923/1000000)⟩, ⟨areaIndex (0,2,4), true, (403259/1000000)⟩, ⟨areaIndex (4,6,9), true, (236431/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 15, [432, 10, 19], ⟨areaIndex (4,5,1), true, (365079/1000000)⟩⟩, ⟨.polynomial 67, [433, 428, 18], ⟨areaIndex (4,5,9), true, (34881/125000)⟩⟩, ⟨.polynomial 53, [45, 382], ⟨areaIndex (0,3,6), true, (10403/100000)⟩⟩, ⟨.polynomial 46, [33, 425], ⟨areaIndex (0,5,9), true, (12097/100000)⟩⟩, ⟨.polynomial 54, [47, 381], ⟨areaIndex (2,1,6), true, (10403/100000)⟩⟩, ⟨.polynomial 59, [4, 49], ⟨areaIndex (5,1,6), true, (190101/1000000)⟩⟩, ⟨.polynomial 16, [29, 407], ⟨areaIndex (4,1,6), true, (131877/1000000)⟩⟩, ⟨.polynomial 17, [6], ⟨areaIndex (3,4,1), false, (634921/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,4,1), false, (634921/1000000)⟩, ⟨areaIndex (4,1,6), true, (131877/1000000)⟩, ⟨areaIndex (5,1,6), true, (190101/1000000)⟩, ⟨areaIndex (2,1,6), true, (10403/100000)⟩, ⟨areaIndex (0,5,9), true, (12097/100000)⟩, ⟨areaIndex (0,3,6), true, (10403/100000)⟩, ⟨areaIndex (4,5,9), true, (34881/125000)⟩, ⟨areaIndex (4,5,1), true, (365079/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 18, [11], ⟨areaIndex (3,5,1), false, (665289/1000000)⟩⟩, ⟨.polynomial 18, [11], ⟨areaIndex (3,4,5), false, (280789/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [433, 23, 475, 53, 6, 40, 8], ⟨areaIndex (5,6,9), true, (37251/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [434, 24, 476, 54, 62, 40, 438], ⟨areaIndex (6,7,9), true, (150293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [434, 461, 28, 55, 46, 467, 15], ⟨areaIndex (3,4,6), true, (35803/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [435, 462, 29, 56, 46, 50, 451], ⟨areaIndex (3,6,7), true, (17883/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [66, 0, 52, 11, 45, 454, 442], ⟨areaIndex (4,6,8), true, (138481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [67, 1, 53, 12, 474, 40, 60], ⟨areaIndex (1,6,9), true, (17233/125000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (1,6,9), true, (17233/125000)⟩, ⟨areaIndex (4,6,8), true, (138481/1000000)⟩, ⟨areaIndex (3,6,7), true, (17883/125000)⟩, ⟨areaIndex (3,4,6), true, (35803/200000)⟩, ⟨areaIndex (6,7,9), true, (150293/1000000)⟩, ⟨areaIndex (5,6,9), true, (37251/200000)⟩, ⟨areaIndex (3,4,5), false, (280789/500000)⟩, ⟨areaIndex (3,5,1), false, (665289/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [427, 23, 460, 29, 492, 38, 475], ⟨areaIndex (0,1,6), true, (47529/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [7, 449, 455, 38, 437, 436], ⟨areaIndex (0,3,7), false, (181297/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [8, 450, 456, 39, 23, 32, 14], ⟨areaIndex (0,7,9), true, (23237/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [9, 451, 457, 40, 474, 432], ⟨areaIndex (2,4,7), false, (89213/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 452, 458, 41, 142, 33, 469], ⟨areaIndex (2,6,7), true, (13733/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 453, 459, 42, 13, 12], ⟨areaIndex (3,1,7), false, (110017/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [12, 454, 460, 43, 463, 423], ⟨areaIndex (4,1,7), false, (157329/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [13, 455, 461, 44, 25, 22], ⟨areaIndex (5,1,7), true, (133063/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (5,1,7), true, (133063/1000000)⟩, ⟨areaIndex (4,1,7), false, (157329/500000)⟩, ⟨areaIndex (3,1,7), false, (110017/200000)⟩, ⟨areaIndex (2,6,7), true, (13733/125000)⟩, ⟨areaIndex (2,4,7), false, (89213/200000)⟩, ⟨areaIndex (0,7,9), true, (23237/125000)⟩, ⟨areaIndex (0,3,7), false, (181297/250000)⟩, ⟨areaIndex (0,1,6), true, (47529/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [14, 456, 462, 45, 49, 42, 450], ⟨areaIndex (1,7,9), true, (154287/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 18, 462, 12, 502, 31, 501], ⟨areaIndex (0,2,6), true, (27689/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 19, 463, 13, 16, 427], ⟨areaIndex (4,5,6), false, (97673/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,7, false⟩, [28, 11, 462, 464, 48, 37, 454], ⟨areaIndex (4,6,7), true, (4467/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [29, 12, 463, 465, 466, 4, 45], ⟨areaIndex (5,6,7), true, (9873/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [430, 5, 39, 461, 32, 470], ⟨areaIndex (3,4,7), true, (18831/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [430, 47, 457, 462, 495, 46, 45], ⟨areaIndex (0,6,7), true, (29127/250000)⟩⟩, ⟨.polynomial 60, [5, 496, 44], ⟨areaIndex (0,2,4), true, (202103/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,2,4), true, (202103/500000)⟩, ⟨areaIndex (0,6,7), true, (29127/250000)⟩, ⟨areaIndex (3,4,7), true, (18831/125000)⟩, ⟨areaIndex (5,6,7), true, (9873/100000)⟩, ⟨areaIndex (4,6,7), true, (4467/40000)⟩, ⟨areaIndex (4,5,6), false, (97673/200000)⟩, ⟨areaIndex (0,2,6), true, (27689/200000)⟩, ⟨areaIndex (1,7,9), true, (154287/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 26, [29, 497, 19], ⟨areaIndex (0,3,4), true, (75209/200000)⟩⟩, ⟨.polynomial 48, [30, 2, 19], ⟨areaIndex (0,3,7), true, (181801/500000)⟩⟩, ⟨.polynomial 55, [31, 49, 469], ⟨areaIndex (0,3,9), true, (16689/50000)⟩⟩, ⟨.polynomial 27, [500, 492, 20], ⟨areaIndex (0,4,8), true, (324481/1000000)⟩⟩, ⟨.polynomial 30, [485, 480, 25], ⟨areaIndex (2,5,9), true, (74451/200000)⟩⟩, ⟨.polynomial 31, [16, 481, 25], ⟨areaIndex (2,7,9), true, (353157/1000000)⟩⟩, ⟨.polynomial 32, [8, 476, 470], ⟨areaIndex (3,4,5), true, (42081/125000)⟩⟩, ⟨.polynomial 61, [48, 476, 33], ⟨areaIndex (3,5,1), true, (22113/50000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (3,5,1), true, (22113/50000)⟩, ⟨areaIndex (3,4,5), true, (42081/125000)⟩, ⟨areaIndex (2,7,9), true, (353157/1000000)⟩, ⟨areaIndex (2,5,9), true, (74451/200000)⟩, ⟨areaIndex (0,4,8), true, (324481/1000000)⟩, ⟨areaIndex (0,3,9), true, (16689/50000)⟩, ⟨areaIndex (0,3,7), true, (181801/500000)⟩, ⟨areaIndex (0,3,4), true, (75209/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 34, [477, 475, 24], ⟨areaIndex (3,1,9), true, (40483/125000)⟩⟩, ⟨.polynomial 35, [473, 51, 17], ⟨areaIndex (4,5,1), true, (367199/1000000)⟩⟩, ⟨.polynomial 36, [474, 14, 13], ⟨areaIndex (4,5,6), true, (60681/200000)⟩⟩, ⟨.polynomial 62, [11, 502, 519, 57, 464], ⟨areaIndex (0,4,1), true, (57183/500000)⟩⟩, ⟨.polynomial 2, [5, 54, 485, 476, 445], ⟨areaIndex (3,4,7), true, (151123/1000000)⟩⟩, ⟨.polynomial 3, [6, 63, 486, 43, 446], ⟨areaIndex (3,4,9), true, (171119/500000)⟩⟩, ⟨.polynomial 5, [6, 478, 484, 4, 36], ⟨areaIndex (5,1,7), true, (2681/20000)⟩⟩, ⟨.polynomial 38, [488, 473, 6, 5, 38], ⟨areaIndex (4,1,9), true, (119041/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,1,9), true, (119041/500000)⟩, ⟨areaIndex (5,1,7), true, (2681/20000)⟩, ⟨areaIndex (3,4,9), true, (171119/500000)⟩, ⟨areaIndex (3,4,7), true, (151123/1000000)⟩, ⟨areaIndex (0,4,1), true, (57183/500000)⟩, ⟨areaIndex (4,5,6), true, (60681/200000)⟩, ⟨areaIndex (4,5,1), true, (367199/1000000)⟩, ⟨areaIndex (3,1,9), true, (40483/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 7, [56, 475, 10, 480, 28], ⟨areaIndex (5,7,9), true, (94179/1000000)⟩⟩, ⟨.polynomial 9, [10, 32, 7, 46, 9, 514, 41], ⟨areaIndex (0,5,6), true, (87673/500000)⟩⟩, ⟨.polynomial 51, [25, 47, 62, 33, 9, 19, 28], ⟨areaIndex (0,6,9), true, (70049/500000)⟩⟩, ⟨.polynomial 57, [12, 510, 9, 16, 492, 47, 42], ⟨areaIndex (0,4,9), true, (154229/500000)⟩⟩, ⟨.polynomial 11, [13, 47, 10, 174, 493, 501, 43], ⟨areaIndex (2,4,6), true, (35097/200000)⟩⟩, ⟨.polynomial 13, [13, 480, 479, 8, 12, 485, 30], ⟨areaIndex (3,5,9), true, (2711/10000)⟩⟩, ⟨.polynomial 13, [14, 481, 480, 9, 13, 486, 54], ⟨areaIndex (4,1,7), true, (143439/1000000)⟩⟩, ⟨.polynomial 58, [510, 44, 9, 504, 152, 12, 466], ⟨areaIndex (3,5,6), true, (32059/200000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (3,5,6), true, (32059/200000)⟩, ⟨areaIndex (4,1,7), true, (143439/1000000)⟩, ⟨areaIndex (3,5,9), true, (2711/10000)⟩, ⟨areaIndex (2,4,6), true, (35097/200000)⟩, ⟨areaIndex (0,4,9), true, (154229/500000)⟩, ⟨areaIndex (0,6,9), true, (70049/500000)⟩, ⟨areaIndex (0,5,6), true, (87673/500000)⟩, ⟨areaIndex (5,7,9), true, (94179/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 66, [511, 7, 60, 494, 153, 488, 461], ⟨areaIndex (2,5,7), true, (99439/1000000)⟩⟩, ⟨.polynomial 52, [18, 41, 15, 492, 498, 46, 48], ⟨areaIndex (4,6,9), true, (29989/125000)⟩⟩, ⟨.polynomial 42, [32, 523, 5], ⟨areaIndex (0,2,4), true, (40693/100000)⟩⟩, ⟨.polynomial 63, [56, 8, 494], ⟨areaIndex (0,3,9), true, (42141/125000)⟩⟩, ⟨.polynomial 14, [15, 498, 492], ⟨areaIndex (3,4,5), true, (337123/1000000)⟩⟩, ⟨.polynomial 65, [5, 498, 55], ⟨areaIndex (3,5,1), true, (110849/250000)⟩⟩, ⟨.polynomial 43, [53, 8, 440], ⟨areaIndex (3,1,9), false, (643189/1000000)⟩⟩, ⟨.polynomial 43, [54, 22, 441], ⟨areaIndex (3,5,9), false, (23617/40000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,5,9), false, (23617/40000)⟩, ⟨areaIndex (3,1,9), false, (643189/1000000)⟩, ⟨areaIndex (3,5,1), true, (110849/250000)⟩, ⟨areaIndex (3,4,5), true, (337123/1000000)⟩, ⟨areaIndex (0,3,9), true, (42141/125000)⟩, ⟨areaIndex (0,2,4), true, (40693/100000)⟩, ⟨areaIndex (4,6,9), true, (29989/125000)⟩, ⟨areaIndex (2,5,7), true, (99439/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 15, [496, 9, 17], ⟨areaIndex (4,5,1), true, (370489/1000000)⟩⟩, ⟨.polynomial 67, [497, 492, 16], ⟨areaIndex (4,5,9), true, (280179/1000000)⟩⟩, ⟨.polynomial 53, [40, 446], ⟨areaIndex (0,3,6), true, (104747/1000000)⟩⟩, ⟨.polynomial 46, [30, 489], ⟨areaIndex (0,5,9), true, (121173/1000000)⟩⟩, ⟨.polynomial 54, [42, 445], ⟨areaIndex (2,1,6), true, (104747/1000000)⟩⟩, ⟨.polynomial 59, [4, 42], ⟨areaIndex (5,1,6), true, (193623/1000000)⟩⟩, ⟨.polynomial 16, [27, 471], ⟨areaIndex (4,1,6), true, (16587/125000)⟩⟩, ⟨.polynomial 17, [6], ⟨areaIndex (3,4,1), false, (629511/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (3,4,1), false, (629511/1000000)⟩, ⟨areaIndex (4,1,6), true, (16587/125000)⟩, ⟨areaIndex (5,1,6), true, (193623/1000000)⟩, ⟨areaIndex (2,1,6), true, (104747/1000000)⟩, ⟨areaIndex (0,5,9), true, (121173/1000000)⟩, ⟨areaIndex (0,3,6), true, (104747/1000000)⟩, ⟨areaIndex (4,5,9), true, (280179/1000000)⟩, ⟨areaIndex (4,5,1), true, (370489/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 18, [11], ⟨areaIndex (3,5,1), false, (662877/1000000)⟩⟩, ⟨.polynomial 18, [11], ⟨areaIndex (3,4,5), false, (139151/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [497, 21, 539, 48, 6, 37, 8], ⟨areaIndex (5,6,9), true, (93459/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [498, 22, 540, 49, 56, 37, 502], ⟨areaIndex (6,7,9), true, (15169/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [498, 525, 26, 50, 43, 531, 15], ⟨areaIndex (3,4,6), true, (180131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [499, 526, 27, 51, 43, 114, 515], ⟨areaIndex (3,6,7), true, (71943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [497, 22, 28, 11, 537, 37, 504], ⟨areaIndex (1,6,9), true, (27837/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [61, 1, 48, 12, 43, 519, 507], ⟨areaIndex (4,6,8), true, (8683/62500)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (4,6,8), true, (8683/62500)⟩, ⟨areaIndex (1,6,9), true, (27837/200000)⟩, ⟨areaIndex (3,6,7), true, (71943/500000)⟩, ⟨areaIndex (3,4,6), true, (180131/1000000)⟩, ⟨areaIndex (6,7,9), true, (15169/100000)⟩, ⟨areaIndex (5,6,9), true, (93459/500000)⟩, ⟨areaIndex (3,4,5), false, (139151/250000)⟩, ⟨areaIndex (3,5,1), false, (662877/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [491, 22, 524, 27, 556, 36, 539], ⟨areaIndex (0,1,6), true, (95267/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [7, 513, 519, 36, 501, 500], ⟨areaIndex (0,3,7), false, (180959/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [8, 514, 520, 37, 22, 30, 14], ⟨areaIndex (0,7,9), true, (47137/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [9, 515, 521, 38, 538, 496], ⟨areaIndex (2,4,7), false, (88777/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 516, 522, 39, 206, 31, 533], ⟨areaIndex (2,6,7), true, (11047/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [11, 517, 523, 40, 23, 20], ⟨areaIndex (5,1,7), true, (135987/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 15, 523, 9, 563, 27, 562], ⟨areaIndex (0,2,6), true, (69689/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [15, 16, 524, 10, 13, 488], ⟨areaIndex (4,5,6), false, (486549/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (4,5,6), false, (486549/1000000)⟩, ⟨areaIndex (0,2,6), true, (69689/500000)⟩, ⟨areaIndex (5,1,7), true, (135987/1000000)⟩, ⟨areaIndex (2,6,7), true, (11047/100000)⟩, ⟨areaIndex (2,4,7), false, (88777/200000)⟩, ⟨areaIndex (0,7,9), true, (47137/250000)⟩, ⟨areaIndex (0,3,7), false, (180959/250000)⟩, ⟨areaIndex (0,1,6), true, (95267/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [25, 9, 523, 525, 27, 23, 22], ⟨areaIndex (4,5,6), true, (305559/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [490, 3, 34, 521, 28, 530], ⟨areaIndex (3,4,7), true, (152589/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [490, 41, 517, 522, 555, 40, 39], ⟨areaIndex (0,6,7), true, (14751/125000)⟩⟩, ⟨.polynomial 26, [24, 556, 14], ⟨areaIndex (0,3,4), true, (188939/500000)⟩⟩, ⟨.polynomial 48, [25, 1, 14], ⟨areaIndex (0,3,7), true, (366641/1000000)⟩⟩, ⟨.polynomial 27, [558, 550, 13], ⟨areaIndex (0,4,8), true, (5077/15625)⟩⟩, ⟨.polynomial 30, [543, 538, 19], ⟨areaIndex (2,5,9), true, (186459/500000)⟩⟩, ⟨.polynomial 31, [10, 539, 19], ⟨areaIndex (2,7,9), true, (8879/25000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,7,9), true, (8879/25000)⟩, ⟨areaIndex (2,5,9), true, (186459/500000)⟩, ⟨areaIndex (0,4,8), true, (5077/15625)⟩, ⟨areaIndex (0,3,7), true, (366641/1000000)⟩, ⟨areaIndex (0,3,4), true, (188939/500000)⟩, ⟨areaIndex (0,6,7), true, (14751/125000)⟩, ⟨areaIndex (3,4,7), true, (152589/1000000)⟩, ⟨areaIndex (4,5,6), true, (305559/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 32, [6, 534, 528], ⟨areaIndex (3,4,5), true, (338589/1000000)⟩⟩, ⟨.polynomial 61, [41, 534, 27], ⟨areaIndex (3,5,1), true, (223459/500000)⟩⟩, ⟨.polynomial 34, [535, 533, 19], ⟨areaIndex (3,1,9), true, (65037/200000)⟩⟩, ⟨.polynomial 35, [531, 44, 13], ⟨areaIndex (4,5,1), true, (186213/500000)⟩⟩, ⟨.polynomial 2, [3, 45, 541, 532, 501], ⟨areaIndex (3,4,7), true, (76477/500000)⟩⟩, ⟨.polynomial 3, [4, 53, 542, 35, 502], ⟨areaIndex (3,4,9), true, (346649/1000000)⟩⟩, ⟨.polynomial 5, [4, 534, 540, 2, 28], ⟨areaIndex (5,1,7), true, (136899/1000000)⟩⟩, ⟨.polynomial 7, [46, 530, 7, 535, 19], ⟨areaIndex (5,7,9), true, (23811/250000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (5,7,9), true, (23811/250000)⟩, ⟨areaIndex (5,1,7), true, (136899/1000000)⟩, ⟨areaIndex (3,4,9), true, (346649/1000000)⟩, ⟨areaIndex (3,4,7), true, (76477/500000)⟩, ⟨areaIndex (4,5,1), true, (186213/500000)⟩, ⟨areaIndex (3,1,9), true, (65037/200000)⟩, ⟨areaIndex (3,5,1), true, (223459/500000)⟩, ⟨areaIndex (3,4,5), true, (338589/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 9, [7, 23, 4, 37, 6, 569, 32], ⟨areaIndex (0,5,6), true, (89617/500000)⟩⟩, ⟨.polynomial 11, [8, 36, 5, 227, 546, 554, 32], ⟨areaIndex (2,4,6), true, (88851/500000)⟩⟩, ⟨.polynomial 13, [8, 533, 532, 5, 7, 538, 42], ⟨areaIndex (4,1,7), true, (145709/1000000)⟩⟩, ⟨.polynomial 58, [562, 32, 5, 556, 204, 18, 518], ⟨areaIndex (3,5,6), true, (161573/1000000)⟩⟩, ⟨.polynomial 42, [21, 573, 2], ⟨areaIndex (0,2,4), true, (2563/6250)⟩⟩, ⟨.polynomial 14, [8, 547, 541], ⟨areaIndex (3,4,5), true, (169477/500000)⟩⟩, ⟨.polynomial 65, [2, 547, 40], ⟨areaIndex (3,5,1), true, (112049/250000)⟩⟩, ⟨.polynomial 43, [38, 12, 489], ⟨areaIndex (3,5,9), false, (146673/250000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (3,5,9), false, (146673/250000)⟩, ⟨areaIndex (3,5,1), true, (112049/250000)⟩, ⟨areaIndex (3,4,5), true, (169477/500000)⟩, ⟨areaIndex (0,2,4), true, (2563/6250)⟩, ⟨areaIndex (3,5,6), true, (161573/1000000)⟩, ⟨areaIndex (4,1,7), true, (145709/1000000)⟩, ⟨areaIndex (2,4,6), true, (88851/500000)⟩, ⟨areaIndex (0,5,6), true, (89617/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 15, [544, 5, 9], ⟨areaIndex (4,5,1), true, (46951/125000)⟩⟩, ⟨.polynomial 67, [545, 540, 9], ⟨areaIndex (4,5,9), true, (70311/250000)⟩⟩, ⟨.polynomial 53, [27, 494], ⟨areaIndex (0,3,6), true, (105453/1000000)⟩⟩, ⟨.polynomial 46, [20, 537], ⟨areaIndex (0,5,9), true, (121389/1000000)⟩⟩, ⟨.polynomial 54, [29, 493], ⟨areaIndex (2,1,6), true, (105453/1000000)⟩⟩, ⟨.polynomial 59, [4, 29], ⟨areaIndex (5,1,6), true, (39393/200000)⟩⟩, ⟨.polynomial 16, [29, 519], ⟨areaIndex (4,1,6), true, (66819/500000)⟩⟩, ⟨.polynomial 17, [6], ⟨areaIndex (3,4,1), false, (78049/125000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (3,4,1), false, (78049/125000)⟩, ⟨areaIndex (4,1,6), true, (66819/500000)⟩, ⟨areaIndex (5,1,6), true, (39393/200000)⟩, ⟨areaIndex (2,1,6), true, (105453/1000000)⟩, ⟨areaIndex (0,5,9), true, (121389/1000000)⟩, ⟨areaIndex (0,3,6), true, (105453/1000000)⟩, ⟨areaIndex (4,5,9), true, (70311/250000)⟩, ⟨areaIndex (4,5,1), true, (46951/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 18, [10], ⟨areaIndex (3,5,1), false, (330523/500000)⟩⟩, ⟨.polynomial 18, [10], ⟨areaIndex (3,4,5), false, (137951/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [545, 16, 587, 35, 6, 27, 8], ⟨areaIndex (5,6,9), true, (9379/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [546, 17, 588, 36, 40, 27, 550], ⟨areaIndex (6,7,9), true, (152941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [546, 573, 19, 37, 32, 579, 14], ⟨areaIndex (3,4,6), true, (90539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [547, 574, 20, 38, 32, 162, 563], ⟨areaIndex (3,6,7), true, (28923/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [545, 18, 21, 11, 585, 27, 552], ⟨areaIndex (1,6,9), true, (140479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [45, 1, 36, 12, 33, 567, 555], ⟨areaIndex (4,6,8), true, (17417/125000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (4,6,8), true, (17417/125000)⟩, ⟨areaIndex (1,6,9), true, (140479/1000000)⟩, ⟨areaIndex (3,6,7), true, (28923/200000)⟩, ⟨areaIndex (3,4,6), true, (90539/500000)⟩, ⟨areaIndex (6,7,9), true, (152941/1000000)⟩, ⟨areaIndex (5,6,9), true, (9379/50000)⟩, ⟨areaIndex (3,4,5), false, (137951/250000)⟩, ⟨areaIndex (3,5,1), false, (330523/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [6, 560, 566, 27, 583, 541], ⟨areaIndex (2,4,7), false, (27609/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [7, 561, 567, 28, 251, 23, 578], ⟨areaIndex (2,6,7), true, (27749/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [8, 562, 568, 29, 10, 9], ⟨areaIndex (3,1,7), false, (543457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [9, 563, 569, 30, 20, 18], ⟨areaIndex (5,1,7), true, (69421/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 13, 569, 7, 609, 23, 608], ⟨areaIndex (0,2,6), true, (140227/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [534, 1, 26, 565, 23, 574], ⟨areaIndex (3,4,7), true, (77191/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [534, 30, 561, 566, 15, 16, 7], ⟨areaIndex (1,6,7), true, (73597/500000)⟩⟩, ⟨.polynomial 27, [600, 592, 7], ⟨areaIndex (0,4,8), true, (40667/125000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,4,8), true, (40667/125000)⟩, ⟨areaIndex (1,6,7), true, (73597/500000)⟩, ⟨areaIndex (3,4,7), true, (77191/500000)⟩, ⟨areaIndex (0,2,6), true, (140227/1000000)⟩, ⟨areaIndex (5,1,7), true, (69421/500000)⟩, ⟨areaIndex (3,1,7), false, (543457/1000000)⟩, ⟨areaIndex (2,6,7), true, (27749/250000)⟩, ⟨areaIndex (2,4,7), false, (27609/62500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 30, [585, 580, 13], ⟨areaIndex (2,5,9), true, (18679/50000)⟩⟩, ⟨.polynomial 68, [20, 7, 2], ⟨areaIndex (2,1,7), true, (363643/1000000)⟩⟩, ⟨.polynomial 31, [8, 582, 14], ⟨areaIndex (2,7,9), true, (356937/1000000)⟩⟩, ⟨.polynomial 32, [5, 577, 571], ⟨areaIndex (3,4,5), true, (170191/500000)⟩⟩, ⟨.polynomial 61, [32, 577, 22], ⟨areaIndex (3,5,1), true, (225769/500000)⟩⟩, ⟨.polynomial 34, [578, 576, 14], ⟨areaIndex (3,1,9), true, (326479/1000000)⟩⟩, ⟨.polynomial 35, [574, 35, 10], ⟨areaIndex (4,5,1), true, (377551/1000000)⟩⟩, ⟨.polynomial 2, [3, 36, 584, 575, 544], ⟨areaIndex (3,4,7), true, (154743/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (3,4,7), true, (154743/1000000)⟩, ⟨areaIndex (4,5,1), true, (377551/1000000)⟩, ⟨areaIndex (3,1,9), true, (326479/1000000)⟩, ⟨areaIndex (3,5,1), true, (225769/500000)⟩, ⟨areaIndex (3,4,5), true, (170191/500000)⟩, ⟨areaIndex (2,7,9), true, (356937/1000000)⟩, ⟨areaIndex (2,1,7), true, (363643/1000000)⟩, ⟨areaIndex (2,5,9), true, (18679/50000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 5, [3, 576, 582, 1, 22], ⟨areaIndex (5,1,7), true, (139733/1000000)⟩⟩, ⟨.polynomial 38, [586, 571, 3, 2, 24], ⟨areaIndex (4,1,9), true, (9847/40000)⟩⟩, ⟨.polynomial 69, [183, 1, 8, 584, 15], ⟨areaIndex (2,5,7), true, (25181/250000)⟩⟩, ⟨.polynomial 7, [0, 574, 8, 579, 18], ⟨areaIndex (5,7,9), true, (1927/20000)⟩⟩, ⟨.polynomial 11, [8, 31, 5, 270, 589, 597, 27], ⟨areaIndex (2,4,6), true, (89867/500000)⟩⟩, ⟨.polynomial 13, [8, 576, 575, 5, 7, 581, 37], ⟨areaIndex (4,1,7), true, (147857/1000000)⟩⟩, ⟨.polynomial 42, [17, 615, 1], ⟨areaIndex (0,2,4), true, (412961/1000000)⟩⟩, ⟨.polynomial 67, [583, 578, 3], ⟨areaIndex (4,5,9), true, (5647/20000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (4,5,9), true, (5647/20000)⟩, ⟨areaIndex (0,2,4), true, (412961/1000000)⟩, ⟨areaIndex (4,1,7), true, (147857/1000000)⟩, ⟨areaIndex (2,4,6), true, (89867/500000)⟩, ⟨areaIndex (5,7,9), true, (1927/20000)⟩, ⟨areaIndex (2,5,7), true, (25181/250000)⟩, ⟨areaIndex (4,1,9), true, (9847/40000)⟩, ⟨areaIndex (5,1,7), true, (139733/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-40667/125000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-301077/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-18679/50000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-1/5),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((14353/20000),[]), (1,[3, 12])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-9847/40000),[])]
def factor7 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-147857/1000000),[])]
def factor8 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor18 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor19 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor20 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]),(-1,[3])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (2,4,5,6) [7] false
end CoordinateRelation30
def factor30 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 7]), (-1,[1, 7]), (-1,[6])]
namespace CoordinateRelation31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation31
def factor31 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor32 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-412961/1000000),[])]
def factor33 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,8), true, (40667/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((40667/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,9), true, (301077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((301077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (18679/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((18679/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,8), true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,9), true, (5647/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((5647/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (9847/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((9847/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (147857/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((147857/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation31.terms (by simpa [CoordinateRelation31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (0,2,4), true, (412961/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((412961/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((179999/1000000),(110263/200000)), ((27113/200000),(18037/40000)), ((508559/1000000),(25909/31250)), ((215169/500000),(677503/1000000)), ((508559/1000000),(25909/31250)), ((215169/500000),(27063/31250)), ((227979/1000000),(28659/50000)), ((242869/1000000),(265917/500000)), ((590399/1000000),(13622/15625)), ((143279/250000),(220/251)), ((358893/500000),1), ((66683/500000),(362239/1000000)), ((27113/200000),(218993/500000)), ((335717/500000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((212291/500000),(220/251)), ((23343/55000),(790903/1000000)), ((223673/500000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(10786/15625)), ((43301/200000),(690307/1000000)), ((383893/1000000),(220/251)), ((258709/500000),(220/251)), ((627393/1000000),1), ((31/251),(551159/1000000)), ((31/251),(100583/200000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(551159/1000000)⟩, ⟨1,1,false,(287709/500000)⟩, ⟨1,2,true,(212291/500000)⟩, ⟨2,4,true,(223673/500000)⟩, ⟨2,12,false,(100583/200000)⟩, ⟨3,10,true,(76471/125000)⟩, ⟨4,10,true,(627393/1000000)⟩, ⟨5,3,false,(790903/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((223673/500000),(860653/1000000)), ((23343/55000),(790903/1000000)), ((223673/500000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(690253/1000000)), ((43301/200000),(78901/125000)), ((530609/1000000),(220/251)), ((22891/40000),(220/251)), ((627393/1000000),1), ((31/251),(551159/1000000)), ((31/251),(469283/1000000)), ((670593/1000000),1)]
def cutGroup1 : List Cut := [⟨5,12,false,(469283/1000000)⟩, ⟨6,13,true,(670593/1000000)⟩, ⟨7,9,true,(22891/40000)⟩, ⟨8,6,false,(690253/1000000)⟩, ⟨9,8,true,(530609/1000000)⟩, ⟨10,7,false,(78901/125000)⟩, ⟨11,2,true,(223673/500000)⟩, ⟨12,2,false,(860653/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(567771/1000000)), ((24789/200000),(132413/250000)), ((223673/500000),(860653/1000000)), ((42463/100000),(790903/1000000)), ((223673/500000),(860653/1000000)), ((23343/55000),(436919/500000)), ((43301/200000),(336719/500000)), ((43301/200000),(78901/125000)), ((530609/1000000),(220/251)), ((22891/40000),(220/251)), ((627393/1000000),1), ((31/251),(551159/1000000)), ((24789/200000),(469283/1000000)), ((670593/1000000),1)]
def cutGroup2 : List Cut := [⟨13,4,false,(860653/1000000)⟩, ⟨14,5,false,(436919/500000)⟩, ⟨15,12,true,(24789/200000)⟩, ⟨16,1,true,(24789/200000)⟩, ⟨17,6,false,(336719/500000)⟩, ⟨18,1,false,(132413/250000)⟩, ⟨18,3,true,(42463/100000)⟩, ⟨19,0,false,(567771/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((126237/1000000),(567771/1000000)), ((124397/1000000),(132413/250000)), ((223673/500000),(26877/31250)), ((42463/100000),(790903/1000000)), ((482417/1000000),(860653/1000000)), ((23343/55000),(436919/500000)), ((43301/200000),(336719/500000)), ((43301/200000),(78901/125000)), ((530609/1000000),(220/251)), ((22891/40000),(220/251)), ((163299/250000),1), ((63157/500000),(465567/1000000)), ((124397/1000000),(469283/1000000)), ((670593/1000000),1)]
def cutGroup3 : List Cut := [⟨20,0,true,(126237/1000000)⟩, ⟨21,1,true,(124397/1000000)⟩, ⟨0,11,false,(465567/1000000)⟩, ⟨22,12,true,(124397/1000000)⟩, ⟨23,11,true,(63157/500000)⟩, ⟨2,4,true,(482417/1000000)⟩, ⟨3,2,false,(26877/31250)⟩, ⟨3,10,true,(163299/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126237/1000000),(567771/1000000)), ((124397/1000000),(132413/250000)), ((223673/500000),(26877/31250)), ((42463/100000),(27503/40000)), ((482417/1000000),(860653/1000000)), ((23343/55000),(436843/500000)), ((217397/1000000),(645583/1000000)), ((219253/1000000),(78901/125000)), ((530609/1000000),(220/251)), ((572387/1000000),(220/251)), ((163299/250000),1), ((63157/500000),(465567/1000000)), ((124397/1000000),(56213/125000)), ((670619/1000000),1)]
def cutGroup4 : List Cut := [⟨5,3,false,(27503/40000)⟩, ⟨5,12,false,(56213/125000)⟩, ⟨6,13,true,(670619/1000000)⟩, ⟨24,5,false,(436843/500000)⟩, ⟨7,9,true,(572387/1000000)⟩, ⟨25,7,true,(219253/1000000)⟩, ⟨8,6,false,(645583/1000000)⟩, ⟨26,6,true,(217397/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((25283/200000),(567771/1000000)), ((124397/1000000),(132413/250000)), ((482417/1000000),(26071/31250)), ((42463/100000),(27503/40000)), ((482417/1000000),(26877/31250)), ((42463/100000),(436843/500000)), ((217397/1000000),(645583/1000000)), ((219253/1000000),(110423/200000)), ((28021/50000),(220/251)), ((572387/1000000),(220/251)), ((163299/250000),1), ((25283/200000),(465567/1000000)), ((124397/1000000),(56213/125000)), ((670619/1000000),1)]
def cutGroup5 : List Cut := [⟨9,8,true,(28021/50000)⟩, ⟨10,7,false,(110423/200000)⟩, ⟨27,5,true,(42463/100000)⟩, ⟨11,2,true,(482417/1000000)⟩, ⟨11,4,false,(26877/31250)⟩, ⟨28,0,true,(25283/200000)⟩, ⟨29,11,true,(25283/200000)⟩, ⟨12,2,false,(26071/31250)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25283/200000),(554103/1000000)), ((125239/1000000),(458969/1000000)), ((482417/1000000),(26071/31250)), ((425259/1000000),(27503/40000)), ((482417/1000000),(26071/31250)), ((42463/100000),(13578/15625)), ((217397/1000000),(320473/500000)), ((219253/1000000),(110423/200000)), ((28021/50000),(220/251)), ((572387/1000000),(220/251)), ((163299/250000),1), ((25283/200000),(465567/1000000)), ((125239/1000000),(56213/125000)), ((670619/1000000),1)]
def cutGroup6 : List Cut := [⟨13,4,false,(26071/31250)⟩, ⟨14,5,false,(13578/15625)⟩, ⟨15,12,true,(125239/1000000)⟩, ⟨16,1,true,(125239/1000000)⟩, ⟨18,1,false,(458969/1000000)⟩, ⟨18,3,true,(425259/1000000)⟩, ⟨19,0,false,(554103/1000000)⟩, ⟨30,6,false,(320473/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((179999/1000000),(554103/1000000)), ((134979/1000000),(458969/1000000)), ((482417/1000000),(26071/31250)), ((425259/1000000),(27503/40000)), ((508559/1000000),(26071/31250)), ((425259/1000000),(13578/15625)), ((217397/1000000),(320473/500000)), ((219253/1000000),(110423/200000)), ((28021/50000),(220/251)), ((572387/1000000),(220/251)), ((163299/250000),1), ((132991/1000000),(362239/1000000)), ((134979/1000000),(56213/125000)), ((670619/1000000),1)]
def cutGroup7 : List Cut := [⟨31,5,true,(425259/1000000)⟩, ⟨20,0,true,(32791/250000)⟩, ⟨32,0,true,(179999/1000000)⟩, ⟨21,1,true,(134979/1000000)⟩, ⟨0,11,false,(362239/1000000)⟩, ⟨22,12,true,(134979/1000000)⟩, ⟨23,11,true,(132991/1000000)⟩, ⟨2,4,true,(508559/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((179999/1000000),(554103/1000000)), ((134979/1000000),(458969/1000000)), ((482417/1000000),(832307/1000000)), ((425259/1000000),(677503/1000000)), ((508559/1000000),(26071/31250)), ((425259/1000000),(867009/1000000)), ((217397/1000000),(320473/500000)), ((219253/1000000),(110423/200000)), ((28021/50000),(13622/15625)), ((143279/250000),(220/251)), ((358893/500000),1), ((132991/1000000),(362239/1000000)), ((134979/1000000),(218993/500000)), ((335717/500000),1)]
def cutGroup8 : List Cut := [⟨3,2,false,(832307/1000000)⟩, ⟨3,10,true,(358893/500000)⟩, ⟨5,3,false,(677503/1000000)⟩, ⟨5,12,false,(218993/500000)⟩, ⟨6,13,true,(335717/500000)⟩, ⟨24,5,false,(867009/1000000)⟩, ⟨33,8,false,(13622/15625)⟩, ⟨7,9,true,(143279/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((179999/1000000),(554103/1000000)), ((134979/1000000),(458969/1000000)), ((508559/1000000),(832307/1000000)), ((425259/1000000),(677503/1000000)), ((508559/1000000),(832307/1000000)), ((425259/1000000),(867009/1000000)), ((227979/1000000),(28659/50000)), ((242869/1000000),(265917/500000)), ((590399/1000000),(13622/15625)), ((143279/250000),(220/251)), ((358893/500000),1), ((66683/500000),(362239/1000000)), ((134979/1000000),(218993/500000)), ((335717/500000),1)]
def cutGroup9 : List Cut := [⟨25,7,true,(242869/1000000)⟩, ⟨8,6,false,(28659/50000)⟩, ⟨26,6,true,(227979/1000000)⟩, ⟨9,8,true,(590399/1000000)⟩, ⟨10,7,false,(265917/500000)⟩, ⟨11,2,true,(508559/1000000)⟩, ⟨11,4,false,(832307/1000000)⟩, ⟨29,11,true,(66683/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((179999/1000000),(110263/200000)), ((27113/200000),(18037/40000)), ((508559/1000000),(25909/31250)), ((215169/500000),(677503/1000000)), ((508559/1000000),(25909/31250)), ((425259/1000000),(27063/31250)), ((227979/1000000),(28659/50000)), ((242869/1000000),(265917/500000)), ((590399/1000000),(13622/15625)), ((143279/250000),(220/251)), ((358893/500000),1), ((66683/500000),(362239/1000000)), ((27113/200000),(218993/500000)), ((335717/500000),1)]
def cutGroup10 : List Cut := [⟨12,2,false,(25909/31250)⟩, ⟨13,4,false,(25909/31250)⟩, ⟨14,5,false,(27063/31250)⟩, ⟨15,12,true,(27113/200000)⟩, ⟨16,1,true,(27113/200000)⟩, ⟨18,1,false,(18037/40000)⟩, ⟨18,3,true,(215169/500000)⟩, ⟨19,0,false,(110263/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨31,5,true,(215169/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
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
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  exact coordinate_bounds p hbox hs hstate68


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (6,0,3) true, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-76548604501/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((1378292311/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((8412388889/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-61647794521/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((17947936343179/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((83559099311/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-17089176527/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((534930873/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-482071839/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-2530131000239/62750000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((64621/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((1817773271/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-379197499/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-327736031/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-4529437023/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,0,3) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb17 := (Bracket.fact (7,2,5) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,8,9) false
    exact h
  let tb19 := (Bracket.fact (7,8,9) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,5,9), false, (225614785709/500000000000)⟩, ⟨areaIndex (4,5,1), false, (284831/500000)⟩, ⟨areaIndex (3,1,9), false, (165195486881/250000000000)⟩, ⟨areaIndex (3,5,9), false, (693523/1000000)⟩, ⟨areaIndex (3,5,8), false, (491441/1000000)⟩, ⟨areaIndex (3,4,9), false, (372072776991/500000000000)⟩, ⟨areaIndex (3,4,1), false, (770146017233/1000000000000)⟩, ⟨areaIndex (3,4,5), false, (491441/1000000)⟩, ⟨areaIndex (2,8,9), false, (172887/200000)⟩, ⟨areaIndex (2,1,9), false, (222678428309/500000000000)⟩, ⟨areaIndex (2,5,9), false, (693523/1000000)⟩, ⟨areaIndex (2,5,8), false, (203672570549/250000000000)⟩, ⟨areaIndex (2,5,1), false, (24325631519/31250000000)⟩, ⟨areaIndex (2,4,9), false, (172887/200000)⟩, ⟨areaIndex (2,3,4), false, (469863913069/1000000000000)⟩, ⟨areaIndex (0,8,9), false, (420212800569/500000000000)⟩, ⟨areaIndex (0,4,8), false, (544137/1000000)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,9), false, (379345015551/500000000000)⟩, ⟨areaIndex (0,3,5), false, (25909/31250)⟩, ⟨areaIndex (0,3,4), false, (10248999321/15625000000)⟩, ⟨areaIndex (0,2,9), false, (448595992939/1000000000000)⟩, ⟨areaIndex (0,2,5), false, (131882386869/200000000000)⟩, ⟨areaIndex (0,2,4), false, (6082163239/10000000000)⟩, ⟨areaIndex (6,8,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (279/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (508559/1000000)⟩, ⟨areaIndex (3,4,9), true, (70765545071/250000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (215169/500000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (215169/500000)⟩, ⟨areaIndex (2,4,5), true, (292868433011/1000000000000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (5376000679/15625000000)⟩, ⟨areaIndex (0,3,9), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (76548604501/250000000000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (508559/1000000)⟩, ⟨areaIndex (0,3,4), true, (307311151501/1000000000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (225614785709/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((225614785709/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (284831/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((284831/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (165195486881/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((165195486881/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (693523/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((693523/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (491441/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((491441/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (372072776991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((372072776991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (770146017233/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((770146017233/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (491441/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((491441/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (172887/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((172887/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (222678428309/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((222678428309/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (693523/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((693523/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (203672570549/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((203672570549/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (24325631519/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((24325631519/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (172887/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((172887/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (469863913069/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((469863913069/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (420212800569/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((420212800569/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (544137/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((544137/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (379345015551/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((379345015551/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (25909/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((25909/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (10248999321/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((10248999321/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (448595992939/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((448595992939/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (131882386869/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((131882386869/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (6082163239/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((6082163239/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (508559/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-508559/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (70765545071/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-70765545071/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (215169/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-215169/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (215169/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-215169/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (292868433011/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-292868433011/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5376000679/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5376000679/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (76548604501/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-76548604501/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (508559/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-508559/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (307311151501/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-307311151501/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 2 3 4 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (4,6,0,1,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (4,6,0,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (5,6,2,3,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (3,1,9,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (5,9,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (2,3,4,5,9) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (1,9,5,4,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨0,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 0 4 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 0 4 3 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (0,6,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (5,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (4,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,3,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 1 6 0 2 3 7
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨3,2,4,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.affine (4,5,1,9)
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C112

namespace C113
def rel : Relation := Relation.supportPent (9,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C114

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,3,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,1,9,7,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.1
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.2
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 9 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 5 9 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 9 5 4 3 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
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
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,8,3,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C74.terms (by simpa [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel true (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel true (by decide) (by decide +kernel),
    equation_clause hs C109.rel true (by decide) (by decide +kernel),
    equation_clause hs C110.rel true (by decide) (by decide +kernel),
    equation_clause hs C111.rel true (by decide) (by decide +kernel),
    equation_clause hs C112.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (9,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 37, 31], ⟨areaIndex (3,4,7), false, (305441/1000000)⟩⟩, ⟨.polynomial 1, [53, 46, 50, 49, 14], ⟨areaIndex (2,3,5), true, (6227/50000)⟩⟩, ⟨.polynomial 2, [68, 42, 64, 44, 22], ⟨areaIndex (3,5,8), true, (111661/1000000)⟩⟩, ⟨.polynomial 3, [53, 42, 52, 43, 17], ⟨areaIndex (3,8,9), true, (6953/62500)⟩⟩, ⟨.polynomial 4, [46, 30, 43, 35, 4], ⟨areaIndex (3,4,7), true, (57921/500000)⟩⟩, ⟨.polynomial 5, [71, 36, 65, 42, 12], ⟨areaIndex (0,5,7), true, (161349/1000000)⟩⟩, ⟨.polynomial 6, [66, 31, 63, 35, 7], ⟨areaIndex (0,5,9), true, (50859/500000)⟩⟩, ⟨.polynomial 7, [45, 38, 44, 40, 14], ⟨areaIndex (5,1,7), true, (149037/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,1,7), true, (149037/1000000)⟩, ⟨areaIndex (0,5,9), true, (50859/500000)⟩, ⟨areaIndex (0,5,7), true, (161349/1000000)⟩, ⟨areaIndex (3,4,7), true, (57921/500000)⟩, ⟨areaIndex (3,8,9), true, (6953/62500)⟩, ⟨areaIndex (3,5,8), true, (111661/1000000)⟩, ⟨areaIndex (2,3,5), true, (6227/50000)⟩, ⟨areaIndex (3,4,7), false, (305441/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 33, 46, 37, 9], ⟨areaIndex (3,5,9), true, (147311/500000)⟩⟩, ⟨.polynomial 9, [46, 38, 0, 40, 16], ⟨areaIndex (5,7,9), true, (108551/1000000)⟩⟩, ⟨.polynomial 10, [80, 38, 65, 57, 19], ⟨areaIndex (0,4,1), true, (27321/250000)⟩⟩, ⟨.polynomial 11, [72, 40, 4, 50, 14], ⟨areaIndex (0,4,9), true, (38439/250000)⟩⟩, ⟨.polynomial 12, [51, 37, 47, 41, 15], ⟨areaIndex (4,1,9), true, (75099/500000)⟩⟩, ⟨.polynomial 13, [11, 71, 10, 84, 63, 73, 33], ⟨areaIndex (2,5,8), true, (149249/1000000)⟩⟩, ⟨.polynomial 14, [60, 2, 57, 74, 59, 73, 37], ⟨areaIndex (5,6,9), true, (5939/50000)⟩⟩, ⟨.polynomial 15, [46, 64, 5, 67, 41, 13, 15], ⟨areaIndex (2,3,7), true, (105543/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,3,7), true, (105543/1000000)⟩, ⟨areaIndex (5,6,9), true, (5939/50000)⟩, ⟨areaIndex (2,5,8), true, (149249/1000000)⟩, ⟨areaIndex (4,1,9), true, (75099/500000)⟩, ⟨areaIndex (0,4,9), true, (38439/250000)⟩, ⟨areaIndex (0,4,1), true, (27321/250000)⟩, ⟨areaIndex (5,7,9), true, (108551/1000000)⟩, ⟨areaIndex (3,5,9), true, (147311/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 2, 70, 64, 74, 62, 38], ⟨areaIndex (4,6,8), true, (50851/500000)⟩⟩, ⟨.polynomial 17, [59, 60, 46, 68, 56, 63, 20], ⟨areaIndex (2,4,6), true, (7049/62500)⟩⟩, ⟨.polynomial 18, [78, 54, 50, 83, 77, 56, 24], ⟨areaIndex (0,5,6), true, (2733/20000)⟩⟩, ⟨.polynomial 19, [85, 45, 12, 14, 80, 50, 22], ⟨areaIndex (0,4,7), true, (613/5000)⟩⟩, ⟨.polynomial 20, [58, 46, 45, 15, 55, 51, 23], ⟨areaIndex (4,1,7), true, (15143/125000)⟩⟩, ⟨.polynomial 21, [1, 15, 52], ⟨areaIndex (0,4,5), true, (376949/1000000)⟩⟩, ⟨.polynomial 22, [81, 76, 5], ⟨areaIndex (0,4,8), true, (143851/500000)⟩⟩, ⟨.polynomial 23, [69, 66, 8], ⟨areaIndex (2,5,9), true, (15239/50000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,9), true, (15239/50000)⟩, ⟨areaIndex (0,4,8), true, (143851/500000)⟩, ⟨areaIndex (0,4,5), true, (376949/1000000)⟩, ⟨areaIndex (4,1,7), true, (15143/125000)⟩, ⟨areaIndex (0,4,7), true, (613/5000)⟩, ⟨areaIndex (0,5,6), true, (2733/20000)⟩, ⟨areaIndex (2,4,6), true, (7049/62500)⟩, ⟨areaIndex (4,6,8), true, (50851/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [19, 61, 55], ⟨areaIndex (3,4,5), true, (150921/500000)⟩⟩, ⟨.polynomial 25, [56, 4, 17], ⟨areaIndex (4,5,1), true, (363181/1000000)⟩⟩, ⟨.polynomial 26, [57, 52, 16], ⟨areaIndex (4,5,9), true, (294551/1000000)⟩⟩, ⟨.polynomial 27, [3, 49], ⟨areaIndex (0,5,9), true, (54161/500000)⟩⟩, ⟨.polynomial 28, [60, 29], ⟨areaIndex (4,1,6), true, (123637/1000000)⟩⟩, ⟨.polynomial 29, [7, 29], ⟨areaIndex (0,4,9), true, (105341/500000)⟩⟩, ⟨.polynomial 30, [62, 30], ⟨areaIndex (4,6,9), true, (155937/1000000)⟩⟩, ⟨.polynomial 31, [63, 38], ⟨areaIndex (3,5,6), true, (14497/100000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,5,6), true, (14497/100000)⟩, ⟨areaIndex (4,6,9), true, (155937/1000000)⟩, ⟨areaIndex (0,4,9), true, (105341/500000)⟩, ⟨areaIndex (4,1,6), true, (123637/1000000)⟩, ⟨areaIndex (0,5,9), true, (54161/500000)⟩, ⟨areaIndex (4,5,9), true, (294551/1000000)⟩, ⟨areaIndex (4,5,1), true, (363181/1000000)⟩, ⟨areaIndex (3,4,5), true, (150921/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [73, 31], ⟨areaIndex (3,1,7), true, (6037/20000)⟩⟩, ⟨.polynomial 33, [7], ⟨areaIndex (3,4,1), false, (636819/1000000)⟩⟩, ⟨.polynomial 34, [9], ⟨areaIndex (3,5,1), false, (349079/500000)⟩⟩, ⟨.polynomial 35, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩, ⟨.polynomial 36, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.polynomial 37, [], ⟨areaIndex (5,1,9), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [61, 20, 97, 107, 10, 14, 11], ⟨areaIndex (5,6,9), true, (166837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [61, 85, 20, 108, 106, 91, 14], ⟨areaIndex (3,4,6), true, (152679/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,4,6), true, (152679/1000000)⟩, ⟨areaIndex (5,6,9), true, (166837/1000000)⟩, ⟨areaIndex (5,1,9), false, (249/1000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (3,5,1), false, (349079/500000)⟩, ⟨areaIndex (3,4,1), false, (636819/1000000)⟩, ⟨areaIndex (3,1,7), true, (6037/20000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [62, 86, 21, 109, 103, 24, 77], ⟨areaIndex (3,6,7), true, (125667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [61, 1, 100, 105, 98, 79, 15], ⟨areaIndex (5,1,6), true, (7609/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [62, 2, 101, 106, 98, 9, 21], ⟨areaIndex (1,6,7), true, (126601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [63, 3, 102, 107, 98, 78, 30], ⟨areaIndex (1,6,9), true, (127481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 12, 25, 108, 21, 84, 74], ⟨areaIndex (4,6,8), true, (31761/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [60, 69, 98, 99, 117, 95, 94], ⟨areaIndex (2,3,6), true, (56791/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [59, 15, 89, 28, 116, 35, 101], ⟨areaIndex (0,1,6), true, (94751/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [59, 5, 91, 93, 99, 22, 88], ⟨areaIndex (3,4,6), true, (158253/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,6), true, (158253/1000000)⟩, ⟨areaIndex (0,1,6), true, (94751/1000000)⟩, ⟨areaIndex (2,3,6), true, (56791/500000)⟩, ⟨areaIndex (4,6,8), true, (31761/250000)⟩, ⟨areaIndex (1,6,9), true, (127481/1000000)⟩, ⟨areaIndex (1,6,7), true, (126601/1000000)⟩, ⟨areaIndex (5,1,6), true, (7609/40000)⟩, ⟨areaIndex (3,6,7), true, (125667/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [58, 9, 91, 94, 98, 45, 44], ⟨areaIndex (3,6,8), true, (97949/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [56, 80, 86, 44, 69, 68], ⟨areaIndex (0,3,7), false, (25577/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [57, 81, 87, 45, 116, 28], ⟨areaIndex (0,5,7), true, (167573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [58, 82, 88, 46, 112, 21, 23], ⟨areaIndex (0,7,9), true, (159991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [59, 83, 89, 47, 6, 34, 98], ⟨areaIndex (2,6,7), true, (50319/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [60, 84, 90, 48, 19, 18], ⟨areaIndex (3,1,7), false, (8663/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [61, 85, 91, 49, 95, 55], ⟨areaIndex (4,1,7), false, (272621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [62, 86, 92, 50, 93, 29], ⟨areaIndex (5,1,7), true, (164967/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,1,7), true, (164967/1000000)⟩, ⟨areaIndex (4,1,7), false, (272621/1000000)⟩, ⟨areaIndex (3,1,7), false, (8663/15625)⟩, ⟨areaIndex (2,6,7), true, (50319/500000)⟩, ⟨areaIndex (0,7,9), true, (159991/1000000)⟩, ⟨areaIndex (0,5,7), true, (167573/1000000)⟩, ⟨areaIndex (0,3,7), false, (25577/40000)⟩, ⟨areaIndex (3,6,8), true, (97949/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [63, 87, 93, 51, 47, 29], ⟨areaIndex (5,7,9), true, (55747/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [23, 28, 93, 9, 64, 58], ⟨areaIndex (4,5,6), false, (117821/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 15, 17, 94, 130, 128, 126], ⟨areaIndex (0,2,6), true, (124199/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [61, 15, 93, 95, 34, 33, 32], ⟨areaIndex (4,5,6), true, (19101/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 4, 39, 91, 119, 41, 13], ⟨areaIndex (0,6,7), true, (12821/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [62, 5, 40, 92, 36, 102], ⟨areaIndex (3,4,7), true, (33611/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [62, 5, 88, 93, 129, 128, 123], ⟨areaIndex (0,3,7), true, (83327/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [63, 6, 89, 94, 115, 61, 112], ⟨areaIndex (2,3,7), true, (27567/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,7), true, (27567/200000)⟩, ⟨areaIndex (0,3,7), true, (83327/250000)⟩, ⟨areaIndex (3,4,7), true, (33611/250000)⟩, ⟨areaIndex (0,6,7), true, (12821/125000)⟩, ⟨areaIndex (4,5,6), true, (19101/62500)⟩, ⟨areaIndex (0,2,6), true, (124199/1000000)⟩, ⟨areaIndex (4,5,6), false, (117821/250000)⟩, ⟨areaIndex (5,7,9), true, (55747/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [64, 7, 90, 95, 105, 102, 99], ⟨areaIndex (3,1,7), true, (181853/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [65, 8, 91, 96, 66, 90], ⟨areaIndex (5,1,7), false, (78919/250000)⟩⟩, ⟨.polynomial 38, [39, 29], ⟨areaIndex (5,8,9), true, (254897/1000000)⟩⟩, ⟨.polynomial 39, [116, 77], ⟨areaIndex (2,3,5), true, (87193/500000)⟩⟩, ⟨.polynomial 40, [103, 34], ⟨areaIndex (4,1,9), true, (9147/50000)⟩⟩, ⟨.polynomial 41, [10, 50, 115], ⟨areaIndex (0,2,5), true, (353849/1000000)⟩⟩, ⟨.polynomial 42, [11, 9, 17], ⟨areaIndex (0,2,7), true, (65481/200000)⟩⟩, ⟨.polynomial 43, [135, 130, 23], ⟨areaIndex (0,3,4), true, (344253/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,4), true, (344253/1000000)⟩, ⟨areaIndex (0,2,7), true, (65481/200000)⟩, ⟨areaIndex (0,2,5), true, (353849/1000000)⟩, ⟨areaIndex (4,1,9), true, (9147/50000)⟩, ⟨areaIndex (2,3,5), true, (87193/500000)⟩, ⟨areaIndex (5,8,9), true, (254897/1000000)⟩, ⟨areaIndex (5,1,7), false, (78919/250000)⟩, ⟨areaIndex (3,1,7), true, (181853/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [52, 21, 103], ⟨areaIndex (0,4,5), true, (383173/1000000)⟩⟩, ⟨.polynomial 45, [132, 127, 28], ⟨areaIndex (0,4,8), true, (78261/250000)⟩⟩, ⟨.polynomial 46, [28, 117, 108], ⟨areaIndex (2,3,9), true, (149791/500000)⟩⟩, ⟨.polynomial 47, [121, 119, 33], ⟨areaIndex (2,5,1), true, (15049/40000)⟩⟩, ⟨.polynomial 48, [122, 119, 37], ⟨areaIndex (2,5,9), true, (352837/1000000)⟩⟩, ⟨.polynomial 0, [15, 114, 108], ⟨areaIndex (3,4,5), true, (80111/250000)⟩⟩, ⟨.polynomial 49, [114, 112, 34], ⟨areaIndex (3,1,9), true, (313481/1000000)⟩⟩, ⟨.polynomial 50, [110, 58, 23], ⟨areaIndex (4,5,1), true, (379111/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,5,1), true, (379111/1000000)⟩, ⟨areaIndex (3,1,9), true, (313481/1000000)⟩, ⟨areaIndex (3,4,5), true, (80111/250000)⟩, ⟨areaIndex (2,5,9), true, (352837/1000000)⟩, ⟨areaIndex (2,5,1), true, (15049/40000)⟩, ⟨areaIndex (2,3,9), true, (149791/500000)⟩, ⟨areaIndex (0,4,8), true, (78261/250000)⟩, ⟨areaIndex (0,4,5), true, (383173/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [111, 106, 23], ⟨areaIndex (4,5,9), true, (148747/500000)⟩⟩, ⟨.polynomial 52, [11, 136, 151, 53, 102], ⟨areaIndex (0,5,1), true, (47907/500000)⟩⟩, ⟨.polynomial 53, [152, 30, 11, 137, 103], ⟨areaIndex (0,1,7), true, (101043/1000000)⟩⟩, ⟨.polynomial 54, [15, 123, 133, 5, 87], ⟨areaIndex (2,3,4), true, (93641/1000000)⟩⟩, ⟨.polynomial 3, [134, 123, 9, 124, 98], ⟨areaIndex (3,8,9), true, (57661/500000)⟩⟩, ⟨.polynomial 5, [151, 116, 12, 122, 92], ⟨areaIndex (0,5,7), true, (27/160)⟩⟩, ⟨.polynomial 6, [13, 111, 4, 5, 87], ⟨areaIndex (0,5,9), true, (112591/1000000)⟩⟩, ⟨.polynomial 7, [125, 118, 124, 7, 94], ⟨areaIndex (5,1,7), true, (83991/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (5,1,7), true, (83991/500000)⟩, ⟨areaIndex (0,5,9), true, (112591/1000000)⟩, ⟨areaIndex (0,5,7), true, (27/160)⟩, ⟨areaIndex (3,8,9), true, (57661/500000)⟩, ⟨areaIndex (2,3,4), true, (93641/1000000)⟩, ⟨areaIndex (0,1,7), true, (101043/1000000)⟩, ⟨areaIndex (0,5,1), true, (47907/500000)⟩, ⟨areaIndex (4,5,9), true, (148747/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 8, [10, 113, 126, 7, 89], ⟨areaIndex (3,5,9), true, (158949/500000)⟩⟩, ⟨.polynomial 9, [126, 8, 0, 120, 96], ⟨areaIndex (5,7,9), true, (14557/125000)⟩⟩, ⟨.polynomial 10, [160, 21, 145, 137, 99], ⟨areaIndex (0,4,1), true, (25613/200000)⟩⟩, ⟨.polynomial 55, [161, 116, 146, 15, 100], ⟨areaIndex (0,5,1), true, (1531/15625)⟩⟩, ⟨.polynomial 56, [133, 117, 13, 12, 57], ⟨areaIndex (4,1,9), true, (227549/1000000)⟩⟩, ⟨.polynomial 57, [130, 72, 28, 124, 27], ⟨areaIndex (3,4,7), true, (142839/1000000)⟩⟩, ⟨.polynomial 58, [119, 22, 15, 21, 5, 3, 59], ⟨areaIndex (0,4,9), true, (276219/1000000)⟩⟩, ⟨.polynomial 59, [46, 0, 10, 154, 129, 21, 115], ⟨areaIndex (6,8,9), true, (101981/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (6,8,9), true, (101981/1000000)⟩, ⟨areaIndex (0,4,9), true, (276219/1000000)⟩, ⟨areaIndex (3,4,7), true, (142839/1000000)⟩, ⟨areaIndex (4,1,9), true, (227549/1000000)⟩, ⟨areaIndex (0,5,1), true, (1531/15625)⟩, ⟨areaIndex (0,4,1), true, (25613/200000)⟩, ⟨areaIndex (5,7,9), true, (14557/125000)⟩, ⟨areaIndex (3,5,9), true, (158949/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [18, 49, 16, 160, 134, 155, 62], ⟨areaIndex (0,5,6), true, (5541/31250)⟩⟩, ⟨.polynomial 61, [122, 161, 18, 0, 8, 50, 62], ⟨areaIndex (0,6,9), true, (135147/1000000)⟩⟩, ⟨.polynomial 62, [20, 142, 18, 52, 139, 144, 63], ⟨areaIndex (2,4,6), true, (80843/500000)⟩⟩, ⟨.polynomial 63, [26, 20, 18, 164, 12, 140, 64], ⟨areaIndex (0,4,9), true, (281077/1000000)⟩⟩, ⟨.polynomial 64, [125, 52, 21, 40, 11, 71, 65], ⟨areaIndex (4,6,9), true, (107301/500000)⟩⟩, ⟨.polynomial 19, [167, 127, 14, 7, 162, 132, 104], ⟨areaIndex (0,4,7), true, (128799/1000000)⟩⟩, ⟨.polynomial 20, [140, 128, 127, 8, 23, 133, 47], ⟨areaIndex (3,5,9), true, (329151/1000000)⟩⟩, ⟨.polynomial 20, [141, 129, 128, 9, 24, 134, 106], ⟨areaIndex (4,1,7), true, (32347/250000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,1,7), true, (32347/250000)⟩, ⟨areaIndex (3,5,9), true, (329151/1000000)⟩, ⟨areaIndex (0,4,7), true, (128799/1000000)⟩, ⟨areaIndex (4,6,9), true, (107301/500000)⟩, ⟨areaIndex (0,4,9), true, (281077/1000000)⟩, ⟨areaIndex (2,4,6), true, (80843/500000)⟩, ⟨areaIndex (0,6,9), true, (135147/1000000)⟩, ⟨areaIndex (0,5,6), true, (5541/31250)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [45, 163, 5], ⟨areaIndex (0,2,4), true, (75777/200000)⟩⟩, ⟨.polynomial 66, [169, 7, 139], ⟨areaIndex (0,3,9), true, (321147/1000000)⟩⟩, ⟨.polynomial 21, [4, 20, 137], ⟨areaIndex (0,4,5), true, (390549/1000000)⟩⟩, ⟨.polynomial 24, [13, 144, 138], ⟨areaIndex (3,4,5), true, (328839/1000000)⟩⟩, ⟨.polynomial 67, [73, 5, 70], ⟨areaIndex (3,1,9), false, (618007/1000000)⟩⟩, ⟨.polynomial 67, [74, 30, 71], ⟨areaIndex (3,5,9), false, (633677/1000000)⟩⟩, ⟨.polynomial 25, [141, 6, 22], ⟨areaIndex (4,5,1), true, (39037/100000)⟩⟩, ⟨.polynomial 26, [142, 137, 21], ⟨areaIndex (4,5,9), true, (37807/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,5,9), true, (37807/125000)⟩, ⟨areaIndex (4,5,1), true, (39037/100000)⟩, ⟨areaIndex (3,5,9), false, (633677/1000000)⟩, ⟨areaIndex (3,1,9), false, (618007/1000000)⟩, ⟨areaIndex (3,4,5), true, (328839/1000000)⟩, ⟨areaIndex (0,4,5), true, (390549/1000000)⟩, ⟨areaIndex (0,3,9), true, (321147/1000000)⟩, ⟨areaIndex (0,2,4), true, (75777/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [75], ⟨areaIndex (0,5,8), true, (99/200)⟩⟩, ⟨.polynomial 69, [76], ⟨areaIndex (3,5,8), true, (1/5)⟩⟩, ⟨.polynomial 70, [9, 130], ⟨areaIndex (0,2,8), true, (88677/500000)⟩⟩, ⟨.polynomial 71, [56, 79], ⟨areaIndex (0,3,6), true, (5873/62500)⟩⟩, ⟨.polynomial 27, [39, 138], ⟨areaIndex (0,5,9), true, (125403/1000000)⟩⟩, ⟨.polynomial 72, [6, 59], ⟨areaIndex (5,1,6), true, (210531/1000000)⟩⟩, ⟨.polynomial 28, [58, 119], ⟨areaIndex (4,1,6), true, (16929/125000)⟩⟩, ⟨.polynomial 73, [11, 61], ⟨areaIndex (3,4,6), true, (88673/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,4,6), true, (88673/500000)⟩, ⟨areaIndex (4,1,6), true, (16929/125000)⟩, ⟨areaIndex (5,1,6), true, (210531/1000000)⟩, ⟨areaIndex (0,5,9), true, (125403/1000000)⟩, ⟨areaIndex (0,3,6), true, (5873/62500)⟩, ⟨areaIndex (0,2,8), true, (88677/500000)⟩, ⟨areaIndex (3,5,8), true, (1/5)⟩, ⟨areaIndex (0,5,8), true, (99/200)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [28], ⟨areaIndex (0,3,1), true, (1531/15625)⟩⟩, ⟨.polynomial 33, [10], ⟨areaIndex (3,4,1), false, (60963/100000)⟩⟩, ⟨.polynomial 34, [14], ⟨areaIndex (3,5,1), false, (671161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [146, 24, 182, 64, 6, 46, 11], ⟨areaIndex (5,6,9), true, (196333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [146, 170, 27, 65, 61, 60, 161], ⟨areaIndex (3,6,7), true, (138947/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [147, 171, 28, 66, 187, 175, 11], ⟨areaIndex (3,6,8), true, (113153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [146, 6, 185, 10, 43, 61, 22], ⟨areaIndex (1,6,7), true, (17793/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [147, 7, 186, 11, 182, 48, 34], ⟨areaIndex (1,6,9), true, (28707/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,6,9), true, (28707/200000)⟩, ⟨areaIndex (1,6,7), true, (17793/125000)⟩, ⟨areaIndex (3,6,8), true, (113153/1000000)⟩, ⟨areaIndex (3,6,7), true, (138947/1000000)⟩, ⟨areaIndex (5,6,9), true, (196333/1000000)⟩, ⟨areaIndex (3,5,1), false, (671161/1000000)⟩, ⟨areaIndex (3,4,1), false, (60963/100000)⟩, ⟨areaIndex (0,3,1), true, (1531/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [78, 3, 67, 12, 54, 168, 155], ⟨areaIndex (4,6,8), true, (28163/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [147, 163, 31, 13, 16, 15, 62], ⟨areaIndex (5,6,8), true, (3037/12500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [147, 161, 44, 28, 153, 152], ⟨areaIndex (0,2,7), false, (111603/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [146, 35, 33, 185, 203, 181, 56], ⟨areaIndex (2,3,6), true, (115859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [145, 31, 175, 33, 202, 41, 187], ⟨areaIndex (0,1,6), true, (24193/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [140, 164, 170, 39, 199, 26], ⟨areaIndex (0,5,7), true, (85073/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [141, 165, 171, 40, 28, 34, 17], ⟨areaIndex (0,7,9), true, (38381/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [142, 166, 172, 41, 3, 36, 181], ⟨areaIndex (2,6,7), true, (110323/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,6,7), true, (110323/1000000)⟩, ⟨areaIndex (0,7,9), true, (38381/200000)⟩, ⟨areaIndex (0,5,7), true, (85073/500000)⟩, ⟨areaIndex (0,1,6), true, (24193/250000)⟩, ⟨areaIndex (2,3,6), true, (115859/1000000)⟩, ⟨areaIndex (0,2,7), false, (111603/200000)⟩, ⟨areaIndex (5,6,8), true, (3037/12500)⟩, ⟨areaIndex (4,6,8), true, (28163/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [143, 167, 173, 42, 14, 13], ⟨areaIndex (3,1,7), false, (532507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [144, 168, 174, 43, 175, 26], ⟨areaIndex (5,1,7), true, (2658/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [145, 169, 175, 44, 35, 26], ⟨areaIndex (5,7,9), true, (29881/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 20, 175, 19, 211, 34, 209], ⟨areaIndex (0,2,6), true, (34153/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 21, 176, 20, 147, 141], ⟨areaIndex (4,5,6), false, (465383/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [4, 14, 16, 177, 18, 178], ⟨areaIndex (3,5,6), false, (358297/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [33, 14, 176, 178, 34, 31, 30], ⟨areaIndex (4,5,6), true, (321813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [144, 5, 39, 174, 35, 184], ⟨areaIndex (3,4,7), true, (9059/62500)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,4,7), true, (9059/62500)⟩, ⟨areaIndex (4,5,6), true, (321813/1000000)⟩, ⟨areaIndex (3,5,6), false, (358297/1000000)⟩, ⟨areaIndex (4,5,6), false, (465383/1000000)⟩, ⟨areaIndex (0,2,6), true, (34153/250000)⟩, ⟨areaIndex (5,7,9), true, (29881/250000)⟩, ⟨areaIndex (5,1,7), true, (2658/15625)⟩, ⟨areaIndex (3,1,7), false, (532507/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [144, 5, 170, 175, 72, 210, 38], ⟨areaIndex (0,3,7), true, (365893/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [145, 6, 171, 176, 38, 45], ⟨areaIndex (0,4,7), true, (17303/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [146, 7, 172, 177, 205, 49, 48], ⟨areaIndex (0,6,7), true, (119063/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [147, 8, 173, 178, 63, 79, 72], ⟨areaIndex (2,3,7), true, (152727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [148, 9, 174, 179, 189, 186, 69], ⟨areaIndex (3,1,7), true, (1202/3125)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [149, 10, 175, 180, 30, 31, 21], ⟨areaIndex (1,6,7), true, (7629/50000)⟩⟩, ⟨.polynomial 38, [38, 113], ⟨areaIndex (5,8,9), true, (130869/500000)⟩⟩, ⟨.polynomial 39, [76, 161], ⟨areaIndex (2,3,5), true, (187251/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,3,5), true, (187251/1000000)⟩, ⟨areaIndex (5,8,9), true, (130869/500000)⟩, ⟨areaIndex (1,6,7), true, (7629/50000)⟩, ⟨areaIndex (3,1,7), true, (1202/3125)⟩, ⟨areaIndex (2,3,7), true, (152727/1000000)⟩, ⟨areaIndex (0,6,7), true, (119063/1000000)⟩, ⟨areaIndex (0,4,7), true, (17303/125000)⟩, ⟨areaIndex (0,3,7), true, (365893/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 75, [12, 211, 53], ⟨areaIndex (0,2,4), true, (195649/500000)⟩⟩, ⟨.polynomial 42, [13, 6, 17], ⟨areaIndex (0,2,7), true, (182999/500000)⟩⟩, ⟨.polynomial 43, [38, 213, 34], ⟨areaIndex (0,3,4), true, (182157/500000)⟩⟩, ⟨.polynomial 76, [39, 57, 189], ⟨areaIndex (0,3,9), true, (64423/200000)⟩⟩, ⟨.polynomial 44, [10, 22, 187], ⟨areaIndex (0,4,5), true, (40157/100000)⟩⟩, ⟨.polynomial 45, [216, 211, 28], ⟨areaIndex (0,4,8), true, (65363/200000)⟩⟩, ⟨.polynomial 77, [61, 212, 28], ⟨areaIndex (0,5,8), true, (64159/125000)⟩⟩, ⟨.polynomial 46, [27, 202, 193], ⟨areaIndex (2,3,9), true, (301859/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,3,9), true, (301859/1000000)⟩, ⟨areaIndex (0,5,8), true, (64159/125000)⟩, ⟨areaIndex (0,4,8), true, (65363/200000)⟩, ⟨areaIndex (0,4,5), true, (40157/100000)⟩, ⟨areaIndex (0,3,9), true, (64423/200000)⟩, ⟨areaIndex (0,3,4), true, (182157/500000)⟩, ⟨areaIndex (0,2,7), true, (182999/500000)⟩, ⟨areaIndex (0,2,4), true, (195649/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 48, [206, 203, 36], ⟨areaIndex (2,5,9), true, (382333/1000000)⟩⟩, ⟨.polynomial 0, [17, 198, 192], ⟨areaIndex (3,4,5), true, (5171/15625)⟩⟩, ⟨.polynomial 78, [25, 198, 12], ⟨areaIndex (3,6,7), false, (286927/1000000)⟩⟩, ⟨.polynomial 49, [199, 197, 35], ⟨areaIndex (3,1,9), true, (65907/200000)⟩⟩, ⟨.polynomial 50, [195, 60, 26], ⟨areaIndex (4,5,1), true, (157/400)⟩⟩, ⟨.polynomial 51, [196, 191, 26], ⟨areaIndex (4,5,9), true, (76381/250000)⟩⟩, ⟨.polynomial 79, [13, 221, 236, 66, 187], ⟨areaIndex (0,4,1), true, (2178/15625)⟩⟩, ⟨.polynomial 53, [237, 32, 13, 222, 188], ⟨areaIndex (0,1,7), true, (5783/50000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,1,7), true, (5783/50000)⟩, ⟨areaIndex (0,4,1), true, (2178/15625)⟩, ⟨areaIndex (4,5,9), true, (76381/250000)⟩, ⟨areaIndex (4,5,1), true, (157/400)⟩, ⟨areaIndex (3,1,9), true, (65907/200000)⟩, ⟨areaIndex (3,6,7), false, (286927/1000000)⟩, ⟨areaIndex (3,4,5), true, (5171/15625)⟩, ⟨areaIndex (2,5,9), true, (382333/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 54, [16, 208, 218, 6, 172], ⟨areaIndex (2,3,4), true, (49031/500000)⟩⟩, ⟨.polynomial 5, [235, 200, 12, 206, 176], ⟨areaIndex (0,5,7), true, (21529/125000)⟩⟩, ⟨.polynomial 7, [208, 201, 207, 5, 177], ⟨areaIndex (5,1,7), true, (34103/200000)⟩⟩, ⟨.polynomial 9, [208, 5, 68, 202, 178], ⟨areaIndex (5,7,9), true, (24021/200000)⟩⟩, ⟨.polynomial 56, [213, 197, 8, 7, 49], ⟨areaIndex (4,1,9), true, (31543/125000)⟩⟩, ⟨.polynomial 80, [41, 23, 37, 209, 10], ⟨areaIndex (2,1,6), true, (97369/1000000)⟩⟩, ⟨.polynomial 81, [48, 50, 208, 44, 32], ⟨areaIndex (6,8,9), true, (62533/500000)⟩⟩, ⟨.polynomial 57, [212, 71, 26, 206, 109], ⟨areaIndex (3,4,7), true, (30287/200000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,4,7), true, (30287/200000)⟩, ⟨areaIndex (6,8,9), true, (62533/500000)⟩, ⟨areaIndex (2,1,6), true, (97369/1000000)⟩, ⟨areaIndex (4,1,9), true, (31543/125000)⟩, ⟨areaIndex (5,7,9), true, (24021/200000)⟩, ⟨areaIndex (5,1,7), true, (34103/200000)⟩, ⟨areaIndex (0,5,7), true, (21529/125000)⟩, ⟨areaIndex (2,3,4), true, (49031/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 82, [61, 62, 17, 226, 187], ⟨areaIndex (0,3,8), true, (10213/100000)⟩⟩, ⟨.polynomial 60, [15, 44, 12, 61, 215, 236, 55], ⟨areaIndex (0,5,6), true, (95307/500000)⟩⟩, ⟨.polynomial 61, [203, 62, 14, 0, 75, 45, 55], ⟨areaIndex (0,6,9), true, (154069/1000000)⟩⟩, ⟨.polynomial 62, [17, 5, 14, 47, 220, 225, 56], ⟨areaIndex (2,4,6), true, (175397/1000000)⟩⟩, ⟨.polynomial 63, [23, 16, 14, 59, 63, 221, 57], ⟨areaIndex (0,4,9), true, (161089/500000)⟩⟩, ⟨.polynomial 19, [247, 207, 64, 5, 25, 212, 71], ⟨areaIndex (0,4,7), true, (3797/25000)⟩⟩, ⟨.polynomial 20, [220, 208, 207, 6, 18, 213, 127], ⟨areaIndex (3,5,9), true, (8439/25000)⟩⟩, ⟨.polynomial 20, [221, 209, 208, 7, 19, 214, 73], ⟨areaIndex (4,1,7), true, (5809/40000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,1,7), true, (5809/40000)⟩, ⟨areaIndex (3,5,9), true, (8439/25000)⟩, ⟨areaIndex (0,4,7), true, (3797/25000)⟩, ⟨areaIndex (0,4,9), true, (161089/500000)⟩, ⟨areaIndex (2,4,6), true, (175397/1000000)⟩, ⟨areaIndex (0,6,9), true, (154069/1000000)⟩, ⟨areaIndex (0,5,6), true, (95307/500000)⟩, ⟨areaIndex (0,3,8), true, (10213/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 83, [256, 34, 36, 51, 30, 220, 134], ⟨areaIndex (2,1,6), true, (98537/1000000)⟩⟩, ⟨.polynomial 84, [23, 57, 20, 219, 226, 61, 62], ⟨areaIndex (4,6,9), true, (31381/125000)⟩⟩, ⟨.polynomial 65, [46, 245, 6], ⟨areaIndex (0,2,4), true, (405009/1000000)⟩⟩, ⟨.polynomial 66, [71, 8, 221], ⟨areaIndex (0,3,9), true, (341037/1000000)⟩⟩, ⟨.polynomial 85, [10, 242, 58], ⟨areaIndex (0,5,8), true, (263287/500000)⟩⟩, ⟨.polynomial 86, [243, 10, 14], ⟨areaIndex (0,8,9), true, (74427/200000)⟩⟩, ⟨.polynomial 87, [10, 233, 4], ⟨areaIndex (2,4,9), true, (103889/200000)⟩⟩, ⟨.polynomial 88, [6, 55, 41], ⟨areaIndex (2,1,7), true, (2259/6250)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,1,7), true, (2259/6250)⟩, ⟨areaIndex (2,4,9), true, (103889/200000)⟩, ⟨areaIndex (0,8,9), true, (74427/200000)⟩, ⟨areaIndex (0,5,8), true, (263287/500000)⟩, ⟨areaIndex (0,3,9), true, (341037/1000000)⟩, ⟨areaIndex (0,2,4), true, (405009/1000000)⟩, ⟨areaIndex (4,6,9), true, (31381/125000)⟩, ⟨areaIndex (2,1,6), true, (98537/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [16, 229, 223], ⟨areaIndex (3,4,5), true, (67487/200000)⟩⟩, ⟨.polynomial 67, [70, 10, 155], ⟨areaIndex (3,1,9), false, (582601/1000000)⟩⟩, ⟨.polynomial 67, [71, 30, 156], ⟨areaIndex (3,5,9), false, (295313/500000)⟩⟩, ⟨.polynomial 25, [226, 11, 24], ⟨areaIndex (4,5,1), true, (20437/50000)⟩⟩, ⟨.polynomial 26, [227, 222, 24], ⟨areaIndex (4,5,9), true, (61221/200000)⟩⟩, ⟨.polynomial 89, [39, 220], ⟨areaIndex (2,4,8), true, (132509/1000000)⟩⟩, ⟨.polynomial 71, [58, 162], ⟨areaIndex (0,3,6), true, (323/3125)⟩⟩, ⟨.polynomial 27, [38, 221], ⟨areaIndex (0,5,9), true, (67943/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,5,9), true, (67943/500000)⟩, ⟨areaIndex (0,3,6), true, (323/3125)⟩, ⟨areaIndex (2,4,8), true, (132509/1000000)⟩, ⟨areaIndex (4,5,9), true, (61221/200000)⟩, ⟨areaIndex (4,5,1), true, (20437/50000)⟩, ⟨areaIndex (3,5,9), false, (295313/500000)⟩, ⟨areaIndex (3,1,9), false, (582601/1000000)⟩, ⟨areaIndex (3,4,5), true, (67487/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 72, [4, 59], ⟨areaIndex (5,1,6), true, (55699/250000)⟩⟩, ⟨.polynomial 28, [58, 202], ⟨areaIndex (4,1,6), true, (14261/100000)⟩⟩, ⟨.polynomial 33, [6], ⟨areaIndex (3,4,1), false, (29563/50000)⟩⟩, ⟨.polynomial 34, [10], ⟨areaIndex (3,5,1), false, (132513/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [227, 24, 263, 64, 4, 43, 7], ⟨areaIndex (5,6,9), true, (105901/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [228, 25, 264, 65, 37, 13, 21], ⟨areaIndex (1,6,7), true, (159881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [228, 252, 28, 66, 51, 37, 13], ⟨areaIndex (3,4,6), true, (46301/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [229, 253, 29, 67, 62, 59, 244], ⟨areaIndex (3,6,7), true, (9297/62500)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,6,7), true, (9297/62500)⟩, ⟨areaIndex (3,4,6), true, (46301/250000)⟩, ⟨areaIndex (1,6,7), true, (159881/1000000)⟩, ⟨areaIndex (5,6,9), true, (105901/500000)⟩, ⟨areaIndex (3,5,1), false, (132513/200000)⟩, ⟨areaIndex (3,4,1), false, (29563/50000)⟩, ⟨areaIndex (4,1,6), true, (14261/100000)⟩, ⟨areaIndex (5,1,6), true, (55699/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [230, 254, 30, 68, 31, 258, 94], ⟨areaIndex (3,6,8), true, (23291/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [78, 73, 62, 69, 51, 11, 236], ⟨areaIndex (4,6,8), true, (18457/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [230, 3, 269, 11, 265, 46, 37], ⟨areaIndex (1,6,9), true, (30329/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [229, 245, 32, 12, 22, 97, 60], ⟨areaIndex (5,6,8), true, (124221/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [229, 243, 42, 30, 235, 234], ⟨areaIndex (0,2,7), false, (139439/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [228, 38, 34, 267, 285, 263, 53], ⟨areaIndex (2,3,6), true, (116111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [227, 28, 257, 34, 284, 47, 269], ⟨areaIndex (0,1,6), true, (97991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,4, true⟩, [222, 246, 252, 39, 60, 232], ⟨areaIndex (0,4,7), false, (89977/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,4,7), false, (89977/250000)⟩, ⟨areaIndex (0,1,6), true, (97991/1000000)⟩, ⟨areaIndex (2,3,6), true, (116111/1000000)⟩, ⟨areaIndex (0,2,7), false, (139439/250000)⟩, ⟨areaIndex (5,6,8), true, (124221/500000)⟩, ⟨areaIndex (1,6,9), true, (30329/200000)⟩, ⟨areaIndex (4,6,8), true, (18457/125000)⟩, ⟨areaIndex (3,6,8), true, (23291/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [223, 247, 253, 40, 28, 35, 16], ⟨areaIndex (0,7,9), true, (104981/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [224, 248, 254, 41, 3, 37, 263], ⟨areaIndex (2,6,7), true, (56483/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [225, 249, 255, 42, 15, 14], ⟨areaIndex (3,1,7), false, (65461/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [226, 250, 256, 43, 257, 23], ⟨areaIndex (5,1,7), true, (173589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [227, 251, 257, 44, 37, 23], ⟨areaIndex (5,7,9), true, (60903/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 19, 257, 14, 293, 34, 291], ⟨areaIndex (0,2,6), true, (35519/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [3, 16, 14, 258, 18, 259], ⟨areaIndex (3,5,6), false, (326107/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [29, 12, 257, 259, 30, 27, 26], ⟨areaIndex (4,5,6), true, (330643/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,5,6), true, (330643/1000000)⟩, ⟨areaIndex (3,5,6), false, (326107/1000000)⟩, ⟨areaIndex (0,2,6), true, (35519/250000)⟩, ⟨areaIndex (5,7,9), true, (60903/500000)⟩, ⟨areaIndex (5,1,7), true, (173589/1000000)⟩, ⟨areaIndex (3,1,7), false, (65461/125000)⟩, ⟨areaIndex (2,6,7), true, (56483/500000)⟩, ⟨areaIndex (0,7,9), true, (104981/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [225, 4, 40, 255, 31, 265], ⟨areaIndex (3,4,7), true, (156277/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, false⟩, [226, 5, 41, 256, 230, 30, 61], ⟨areaIndex (3,7,9), false, (264863/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [226, 5, 252, 257, 71, 292, 38], ⟨areaIndex (0,3,7), true, (381847/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [227, 6, 253, 258, 286, 49, 48], ⟨areaIndex (0,6,7), true, (25141/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [228, 7, 254, 259, 59, 76, 68], ⟨areaIndex (2,3,7), true, (158447/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [229, 8, 255, 260, 27, 28, 18], ⟨areaIndex (1,6,7), true, (80499/500000)⟩⟩, ⟨.polynomial 39, [70, 240], ⟨areaIndex (2,3,5), true, (94337/500000)⟩⟩, ⟨.polynomial 75, [9, 290, 51], ⟨areaIndex (0,2,4), true, (410473/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,2,4), true, (410473/1000000)⟩, ⟨areaIndex (2,3,5), true, (94337/500000)⟩, ⟨areaIndex (1,6,7), true, (80499/500000)⟩, ⟨areaIndex (2,3,7), true, (158447/1000000)⟩, ⟨areaIndex (0,6,7), true, (25141/200000)⟩, ⟨areaIndex (0,3,7), true, (381847/1000000)⟩, ⟨areaIndex (3,7,9), false, (264863/500000)⟩, ⟨areaIndex (3,4,7), true, (156277/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [10, 54, 278], ⟨areaIndex (0,2,5), true, (42569/100000)⟩⟩, ⟨.polynomial 42, [11, 5, 15], ⟨areaIndex (0,2,7), true, (380747/1000000)⟩⟩, ⟨.polynomial 43, [35, 293, 27], ⟨areaIndex (0,3,4), true, (95391/250000)⟩⟩, ⟨.polynomial 76, [36, 56, 269], ⟨areaIndex (0,3,9), true, (350429/1000000)⟩⟩, ⟨.polynomial 45, [295, 290, 26], ⟨areaIndex (0,4,8), true, (41707/125000)⟩⟩, ⟨.polynomial 77, [59, 291, 25], ⟨areaIndex (0,5,8), true, (66507/125000)⟩⟩, ⟨.polynomial 46, [24, 281, 272], ⟨areaIndex (2,3,9), true, (302111/1000000)⟩⟩, ⟨.polynomial 48, [285, 282, 34], ⟨areaIndex (2,5,9), true, (198901/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,5,9), true, (198901/500000)⟩, ⟨areaIndex (2,3,9), true, (302111/1000000)⟩, ⟨areaIndex (0,5,8), true, (66507/125000)⟩, ⟨areaIndex (0,4,8), true, (41707/125000)⟩, ⟨areaIndex (0,3,9), true, (350429/1000000)⟩, ⟨areaIndex (0,3,4), true, (95391/250000)⟩, ⟨areaIndex (0,2,7), true, (380747/1000000)⟩, ⟨areaIndex (0,2,5), true, (42569/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 0, [15, 277, 271], ⟨areaIndex (3,4,5), true, (342277/1000000)⟩⟩, ⟨.polynomial 78, [277, 33, 11], ⟨areaIndex (3,1,7), true, (1611/4000)⟩⟩, ⟨.polynomial 78, [23, 278, 12], ⟨areaIndex (3,6,7), false, (26969/100000)⟩⟩, ⟨.polynomial 49, [279, 277, 32], ⟨areaIndex (3,1,9), true, (67529/200000)⟩⟩, ⟨.polynomial 50, [275, 60, 24], ⟨areaIndex (4,5,1), true, (205907/500000)⟩⟩, ⟨.polynomial 51, [276, 271, 24], ⟨areaIndex (4,5,9), true, (153903/500000)⟩⟩, ⟨.polynomial 79, [14, 301, 316, 65, 267], ⟨areaIndex (0,4,1), true, (9493/62500)⟩⟩, ⟨.polynomial 52, [14, 302, 317, 47, 268], ⟨areaIndex (0,5,1), true, (58211/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,5,1), true, (58211/500000)⟩, ⟨areaIndex (0,4,1), true, (9493/62500)⟩, ⟨areaIndex (4,5,9), true, (153903/500000)⟩, ⟨areaIndex (4,5,1), true, (205907/500000)⟩, ⟨areaIndex (3,1,9), true, (67529/200000)⟩, ⟨areaIndex (3,6,7), false, (26969/100000)⟩, ⟨areaIndex (3,1,7), true, (1611/4000)⟩, ⟨areaIndex (3,4,5), true, (342277/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 53, [318, 31, 14, 303, 269], ⟨areaIndex (0,1,7), true, (122461/1000000)⟩⟩, ⟨.polynomial 90, [299, 58, 10, 51, 257], ⟨areaIndex (2,3,4), true, (51097/500000)⟩⟩, ⟨.polynomial 91, [9, 6, 291, 67, 46], ⟨areaIndex (3,4,9), true, (393671/1000000)⟩⟩, ⟨.polynomial 92, [137, 285, 68, 42, 28], ⟨areaIndex (3,8,9), true, (177581/1000000)⟩⟩, ⟨.polynomial 7, [290, 283, 289, 7, 259], ⟨areaIndex (5,1,7), true, (17417/100000)⟩⟩, ⟨.polynomial 9, [290, 7, 70, 284, 260], ⟨areaIndex (5,7,9), true, (7633/62500)⟩⟩, ⟨.polynomial 56, [295, 279, 10, 9, 50], ⟨areaIndex (4,1,9), true, (54053/200000)⟩⟩, ⟨.polynomial 80, [41, 25, 37, 291, 12], ⟨areaIndex (2,1,6), true, (10827/100000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,1,6), true, (10827/100000)⟩, ⟨areaIndex (4,1,9), true, (54053/200000)⟩, ⟨areaIndex (5,7,9), true, (7633/62500)⟩, ⟨areaIndex (5,1,7), true, (17417/100000)⟩, ⟨areaIndex (3,8,9), true, (177581/1000000)⟩, ⟨areaIndex (3,4,9), true, (393671/1000000)⟩, ⟨areaIndex (2,3,4), true, (51097/500000)⟩, ⟨areaIndex (0,1,7), true, (122461/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 81, [47, 51, 290, 44, 33], ⟨areaIndex (6,8,9), true, (146487/1000000)⟩⟩, ⟨.polynomial 57, [294, 73, 15, 288, 191], ⟨areaIndex (3,4,7), true, (40359/250000)⟩⟩, ⟨.polynomial 60, [17, 43, 13, 59, 296, 317, 55], ⟨areaIndex (0,5,6), true, (52177/250000)⟩⟩, ⟨.polynomial 61, [284, 60, 15, 0, 76, 44, 55], ⟨areaIndex (0,6,9), true, (17079/100000)⟩⟩, ⟨.polynomial 93, [19, 315, 15, 24, 301, 60, 56], ⟨areaIndex (0,4,9), true, (354109/1000000)⟩⟩, ⟨.polynomial 62, [20, 5, 16, 47, 302, 307, 57], ⟨areaIndex (2,4,6), true, (188503/1000000)⟩⟩, ⟨.polynomial 94, [24, 288, 72, 293, 62, 289, 46], ⟨areaIndex (5,8,9), true, (53751/200000)⟩⟩, ⟨.polynomial 20, [301, 289, 288, 5, 19, 294, 208], ⟨areaIndex (3,5,9), true, (343739/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,5,9), true, (343739/1000000)⟩, ⟨areaIndex (5,8,9), true, (53751/200000)⟩, ⟨areaIndex (2,4,6), true, (188503/1000000)⟩, ⟨areaIndex (0,4,9), true, (354109/1000000)⟩, ⟨areaIndex (0,6,9), true, (17079/100000)⟩, ⟨areaIndex (0,5,6), true, (52177/250000)⟩, ⟨areaIndex (3,4,7), true, (40359/250000)⟩, ⟨areaIndex (6,8,9), true, (146487/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 20, [302, 290, 289, 6, 20, 295, 69], ⟨areaIndex (4,1,7), true, (158663/1000000)⟩⟩, ⟨.polynomial 95, [15, 60, 14, 311, 26, 41, 278], ⟨areaIndex (3,5,6), true, (45737/250000)⟩⟩, ⟨.polynomial 84, [25, 55, 21, 300, 307, 61, 62], ⟨areaIndex (4,6,9), true, (68427/250000)⟩⟩, ⟨.polynomial 65, [45, 326, 5], ⟨areaIndex (0,2,4), true, (423579/1000000)⟩⟩, ⟨.polynomial 66, [69, 8, 302], ⟨areaIndex (0,3,9), true, (7343/20000)⟩⟩, ⟨.polynomial 85, [10, 323, 57], ⟨areaIndex (0,5,8), true, (11003/20000)⟩⟩, ⟨.polynomial 87, [8, 313, 3], ⟨areaIndex (2,4,9), true, (555211/1000000)⟩⟩, ⟨.polynomial 96, [317, 15, 70], ⟨areaIndex (2,5,1), true, (212033/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,5,1), true, (212033/500000)⟩, ⟨areaIndex (2,4,9), true, (555211/1000000)⟩, ⟨areaIndex (0,5,8), true, (11003/20000)⟩, ⟨areaIndex (0,3,9), true, (7343/20000)⟩, ⟨areaIndex (0,2,4), true, (423579/1000000)⟩, ⟨areaIndex (4,6,9), true, (68427/250000)⟩, ⟨areaIndex (3,5,6), true, (45737/250000)⟩, ⟨areaIndex (4,1,7), true, (158663/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 88, [16, 54, 42], ⟨areaIndex (2,1,7), true, (191117/500000)⟩⟩, ⟨.polynomial 24, [15, 310, 304], ⟨areaIndex (3,4,5), true, (86859/250000)⟩⟩, ⟨.polynomial 97, [273, 48, 300], ⟨areaIndex (3,4,9), false, (742167/1000000)⟩⟩, ⟨.polynomial 67, [71, 11, 237], ⟨areaIndex (3,1,9), false, (283913/500000)⟩⟩, ⟨.polynomial 67, [72, 32, 238], ⟨areaIndex (3,5,9), false, (3587/6250)⟩⟩, ⟨.polynomial 25, [308, 12, 24], ⟨areaIndex (4,5,1), true, (425833/1000000)⟩⟩, ⟨.polynomial 26, [309, 304, 24], ⟨areaIndex (4,5,9), true, (9629/31250)⟩⟩, ⟨.polynomial 89, [42, 302], ⟨areaIndex (2,4,8), true, (135283/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,4,8), true, (135283/1000000)⟩, ⟨areaIndex (4,5,9), true, (9629/31250)⟩, ⟨areaIndex (4,5,1), true, (425833/1000000)⟩, ⟨areaIndex (3,5,9), false, (3587/6250)⟩, ⟨areaIndex (3,1,9), false, (283913/500000)⟩, ⟨areaIndex (3,4,9), false, (742167/1000000)⟩, ⟨areaIndex (3,4,5), true, (86859/250000)⟩, ⟨areaIndex (2,1,7), true, (191117/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 98, [41, 4], ⟨areaIndex (2,3,1), true, (134421/1000000)⟩⟩, ⟨.polynomial 71, [59, 245], ⟨areaIndex (0,3,6), true, (53747/500000)⟩⟩, ⟨.polynomial 27, [42, 304], ⟨areaIndex (0,5,9), true, (17673/125000)⟩⟩, ⟨.polynomial 28, [59, 284], ⟨areaIndex (4,1,6), true, (146523/1000000)⟩⟩, ⟨.polynomial 33, [6], ⟨areaIndex (3,4,1), false, (574167/1000000)⟩⟩, ⟨.polynomial 34, [11], ⟨areaIndex (3,5,1), false, (163141/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [309, 24, 345, 64, 38, 14, 8], ⟨areaIndex (5,1,6), true, (235739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [310, 25, 346, 65, 4, 47, 8], ⟨areaIndex (5,6,9), true, (109771/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (5,6,9), true, (109771/500000)⟩, ⟨areaIndex (5,1,6), true, (235739/1000000)⟩, ⟨areaIndex (3,5,1), false, (163141/250000)⟩, ⟨areaIndex (3,4,1), false, (574167/1000000)⟩, ⟨areaIndex (4,1,6), true, (146523/1000000)⟩, ⟨areaIndex (0,5,9), true, (17673/125000)⟩, ⟨areaIndex (0,3,6), true, (53747/500000)⟩, ⟨areaIndex (2,3,1), true, (134421/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [311, 26, 347, 66, 39, 15, 23], ⟨areaIndex (1,6,7), true, (85319/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [311, 335, 30, 67, 54, 39, 15], ⟨areaIndex (3,4,6), true, (97217/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [312, 336, 31, 68, 63, 61, 327], ⟨areaIndex (3,6,7), true, (154451/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [78, 73, 63, 69, 54, 11, 318], ⟨areaIndex (4,6,8), true, (151271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [312, 2, 351, 10, 347, 48, 37], ⟨areaIndex (1,6,9), true, (2449/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [311, 327, 33, 11, 23, 179, 30], ⟨areaIndex (5,6,8), true, (126331/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [309, 37, 34, 348, 366, 344, 55], ⟨areaIndex (2,3,6), true, (116139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [308, 28, 338, 33, 365, 48, 350], ⟨areaIndex (0,1,6), true, (19867/200000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,1,6), true, (19867/200000)⟩, ⟨areaIndex (2,3,6), true, (116139/1000000)⟩, ⟨areaIndex (5,6,8), true, (126331/500000)⟩, ⟨areaIndex (1,6,9), true, (2449/15625)⟩, ⟨areaIndex (4,6,8), true, (151271/1000000)⟩, ⟨areaIndex (3,6,7), true, (154451/1000000)⟩, ⟨areaIndex (3,4,6), true, (97217/500000)⟩, ⟨areaIndex (1,6,7), true, (85319/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [306, 8, 339, 342, 346, 182, 44], ⟨areaIndex (3,6,8), true, (11869/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [304, 328, 334, 39, 28, 36, 14], ⟨areaIndex (0,7,9), true, (224363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [305, 329, 335, 40, 3, 36, 344], ⟨areaIndex (2,6,7), true, (115451/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [306, 330, 336, 41, 14, 13], ⟨areaIndex (3,1,7), false, (257119/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [307, 331, 337, 42, 338, 22], ⟨areaIndex (5,1,7), true, (176823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [308, 332, 338, 43, 37, 22], ⟨areaIndex (5,7,9), true, (61679/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 18, 338, 12, 374, 34, 372], ⟨areaIndex (0,2,6), true, (29309/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,1, true⟩, [3, 14, 12, 339, 22, 30], ⟨areaIndex (2,1,6), true, (113731/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,1,6), true, (113731/1000000)⟩, ⟨areaIndex (0,2,6), true, (29309/200000)⟩, ⟨areaIndex (5,7,9), true, (61679/500000)⟩, ⟨areaIndex (5,1,7), true, (176823/1000000)⟩, ⟨areaIndex (3,1,7), false, (257119/500000)⟩, ⟨areaIndex (2,6,7), true, (115451/1000000)⟩, ⟨areaIndex (0,7,9), true, (224363/1000000)⟩, ⟨areaIndex (3,6,8), true, (11869/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [4, 15, 13, 340, 18, 341], ⟨areaIndex (3,5,6), false, (301191/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,7, true⟩, [5, 16, 14, 341, 5], ⟨areaIndex (3,6,7), false, (1253/5000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [30, 13, 340, 342, 32, 28, 27], ⟨areaIndex (4,5,6), true, (21141/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [308, 6, 42, 338, 33, 348], ⟨areaIndex (3,4,7), true, (167023/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, false⟩, [309, 7, 43, 339, 33, 31, 64], ⟨areaIndex (3,7,9), false, (519023/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [309, 7, 335, 340, 74, 375, 40], ⟨areaIndex (0,3,7), true, (80047/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [310, 8, 336, 341, 369, 51, 50], ⟨areaIndex (0,6,7), true, (1661/12500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [311, 9, 337, 342, 61, 80, 72], ⟨areaIndex (2,3,7), true, (161221/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,3,7), true, (161221/1000000)⟩, ⟨areaIndex (0,6,7), true, (1661/12500)⟩, ⟨areaIndex (0,3,7), true, (80047/200000)⟩, ⟨areaIndex (3,7,9), false, (519023/1000000)⟩, ⟨areaIndex (3,4,7), true, (167023/1000000)⟩, ⟨areaIndex (4,5,6), true, (21141/62500)⟩, ⟨areaIndex (3,6,7), false, (1253/5000)⟩, ⟨areaIndex (3,5,6), false, (301191/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 75, [9, 371, 50], ⟨areaIndex (0,2,4), true, (26753/62500)⟩⟩, ⟨.polynomial 41, [10, 54, 359], ⟨areaIndex (0,2,5), true, (448253/1000000)⟩⟩, ⟨.polynomial 42, [11, 3, 15], ⟨areaIndex (0,2,7), true, (98719/250000)⟩⟩, ⟨.polynomial 43, [33, 374, 25], ⟨areaIndex (0,3,4), true, (24683/62500)⟩⟩, ⟨.polynomial 76, [34, 56, 350], ⟨areaIndex (0,3,9), true, (92821/250000)⟩⟩, ⟨.polynomial 45, [376, 371, 25], ⟨areaIndex (0,4,8), true, (337271/1000000)⟩⟩, ⟨.polynomial 46, [23, 361, 352], ⟨areaIndex (2,3,9), true, (302139/1000000)⟩⟩, ⟨.polynomial 47, [365, 15, 32], ⟨areaIndex (2,5,1), true, (44247/100000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,5,1), true, (44247/100000)⟩, ⟨areaIndex (2,3,9), true, (302139/1000000)⟩, ⟨areaIndex (0,4,8), true, (337271/1000000)⟩, ⟨areaIndex (0,3,9), true, (92821/250000)⟩, ⟨areaIndex (0,3,4), true, (24683/62500)⟩, ⟨areaIndex (0,2,7), true, (98719/250000)⟩, ⟨areaIndex (0,2,5), true, (448253/1000000)⟩, ⟨areaIndex (0,2,4), true, (26753/62500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 48, [366, 363, 32], ⟨areaIndex (2,5,9), true, (202771/500000)⟩⟩, ⟨.polynomial 0, [13, 358, 352], ⟨areaIndex (3,4,5), true, (353023/1000000)⟩⟩, ⟨.polynomial 99, [32, 358, 38], ⟨areaIndex (3,4,1), true, (433957/1000000)⟩⟩, ⟨.polynomial 100, [57, 359, 36], ⟨areaIndex (3,5,1), true, (511687/1000000)⟩⟩, ⟨.polynomial 78, [360, 33, 35], ⟨areaIndex (3,1,7), true, (418089/1000000)⟩⟩, ⟨.polynomial 49, [361, 359, 32], ⟨areaIndex (3,1,9), true, (21421/62500)⟩⟩, ⟨.polynomial 50, [357, 61, 25], ⟨areaIndex (4,5,1), true, (214243/500000)⟩⟩, ⟨.polynomial 51, [358, 353, 25], ⟨areaIndex (4,5,9), true, (154679/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,5,9), true, (154679/500000)⟩, ⟨areaIndex (4,5,1), true, (214243/500000)⟩, ⟨areaIndex (3,1,9), true, (21421/62500)⟩, ⟨areaIndex (3,1,7), true, (418089/1000000)⟩, ⟨areaIndex (3,5,1), true, (511687/1000000)⟩, ⟨areaIndex (3,4,1), true, (433957/1000000)⟩, ⟨areaIndex (3,4,5), true, (353023/1000000)⟩, ⟨areaIndex (2,5,9), true, (202771/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 79, [15, 383, 398, 67, 349], ⟨areaIndex (0,4,1), true, (162151/1000000)⟩⟩, ⟨.polynomial 52, [15, 384, 399, 46, 350], ⟨areaIndex (0,5,1), true, (122239/1000000)⟩⟩, ⟨.polynomial 53, [400, 32, 15, 385, 351], ⟨areaIndex (0,1,7), true, (16047/125000)⟩⟩, ⟨.polynomial 90, [381, 60, 12, 51, 339], ⟨areaIndex (2,3,4), true, (13377/125000)⟩⟩, ⟨.polynomial 101, [0, 68, 13, 10, 57], ⟨areaIndex (2,3,5), true, (96641/500000)⟩⟩, ⟨.polynomial 91, [11, 7, 10, 69, 47], ⟨areaIndex (3,4,9), true, (207/500)⟩⟩, ⟨.polynomial 7, [10, 365, 371, 7, 341], ⟨areaIndex (5,1,7), true, (177917/1000000)⟩⟩, ⟨.polynomial 9, [372, 7, 71, 366, 342], ⟨areaIndex (5,7,9), true, (123591/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (5,7,9), true, (123591/1000000)⟩, ⟨areaIndex (5,1,7), true, (177917/1000000)⟩, ⟨areaIndex (3,4,9), true, (207/500)⟩, ⟨areaIndex (2,3,5), true, (96641/500000)⟩, ⟨areaIndex (2,3,4), true, (13377/125000)⟩, ⟨areaIndex (0,1,7), true, (16047/125000)⟩, ⟨areaIndex (0,5,1), true, (122239/1000000)⟩, ⟨areaIndex (0,4,1), true, (162151/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 80, [41, 47, 37, 372, 30], ⟨areaIndex (2,1,6), true, (60963/500000)⟩⟩, ⟨.polynomial 81, [40, 49, 371, 43, 32], ⟨areaIndex (6,8,9), true, (16453/100000)⟩⟩, ⟨.polynomial 57, [375, 73, 13, 369, 272], ⟨areaIndex (3,4,7), true, (84957/500000)⟩⟩, ⟨.polynomial 60, [17, 43, 12, 57, 15, 398, 54], ⟨areaIndex (0,5,6), true, (8967/40000)⟩⟩, ⟨.polynomial 61, [365, 58, 14, 0, 76, 44, 54], ⟨areaIndex (0,6,9), true, (23173/125000)⟩⟩, ⟨.polynomial 93, [19, 396, 14, 24, 18, 58, 55], ⟨areaIndex (0,4,9), true, (388123/1000000)⟩⟩, ⟨.polynomial 62, [20, 5, 15, 47, 19, 388, 56], ⟨areaIndex (2,4,6), true, (204063/1000000)⟩⟩, ⟨.polynomial 102, [16, 377, 368, 53, 15, 379, 38], ⟨areaIndex (4,1,9), true, (287863/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (4,1,9), true, (287863/1000000)⟩, ⟨areaIndex (2,4,6), true, (204063/1000000)⟩, ⟨areaIndex (0,4,9), true, (388123/1000000)⟩, ⟨areaIndex (0,6,9), true, (23173/125000)⟩, ⟨areaIndex (0,5,6), true, (8967/40000)⟩, ⟨areaIndex (3,4,7), true, (84957/500000)⟩, ⟨areaIndex (6,8,9), true, (16453/100000)⟩, ⟨areaIndex (2,1,6), true, (60963/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 103, [24, 403, 14, 1, 414, 37, 366], ⟨areaIndex (4,1,6), true, (147937/1000000)⟩⟩, ⟨.polynomial 20, [21, 371, 370, 6, 19, 376, 290], ⟨areaIndex (3,5,9), true, (69887/200000)⟩⟩, ⟨.polynomial 20, [22, 372, 371, 7, 20, 377, 69], ⟨areaIndex (4,1,7), true, (165987/1000000)⟩⟩, ⟨.polynomial 95, [15, 59, 13, 393, 28, 40, 360], ⟨areaIndex (3,5,6), true, (189947/1000000)⟩⟩, ⟨.polynomial 84, [26, 55, 21, 382, 25, 60, 62], ⟨areaIndex (4,6,9), true, (72963/250000)⟩⟩, ⟨.polynomial 65, [46, 408, 6], ⟨areaIndex (0,2,4), true, (55451/125000)⟩⟩, ⟨.polynomial 104, [68, 10, 2], ⟨areaIndex (0,3,5), true, (32601/62500)⟩⟩, ⟨.polynomial 66, [69, 10, 385], ⟨areaIndex (0,3,9), true, (192939/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,3,9), true, (192939/500000)⟩, ⟨areaIndex (0,3,5), true, (32601/62500)⟩, ⟨areaIndex (0,2,4), true, (55451/125000)⟩, ⟨areaIndex (4,6,9), true, (72963/250000)⟩, ⟨areaIndex (3,5,6), true, (189947/1000000)⟩, ⟨areaIndex (4,1,7), true, (165987/1000000)⟩, ⟨areaIndex (3,5,9), true, (69887/200000)⟩, ⟨areaIndex (4,1,6), true, (147937/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 87, [9, 395, 3], ⟨areaIndex (2,4,9), true, (117783/200000)⟩⟩, ⟨.polynomial 96, [399, 16, 66], ⟨areaIndex (2,5,1), true, (90133/200000)⟩⟩, ⟨.polynomial 88, [17, 55, 65], ⟨areaIndex (2,1,7), true, (81603/200000)⟩⟩, ⟨.polynomial 24, [16, 392, 386], ⟨areaIndex (3,4,5), true, (177957/500000)⟩⟩, ⟨.polynomial 105, [66, 392, 11], ⟨areaIndex (3,4,1), true, (435371/1000000)⟩⟩, ⟨.polynomial 97, [356, 48, 383], ⟨areaIndex (3,4,9), false, (91433/125000)⟩⟩, ⟨.polynomial 106, [10, 394, 71], ⟨areaIndex (3,5,1), true, (259343/500000)⟩⟩, ⟨.polynomial 67, [73, 13, 321], ⟨areaIndex (3,1,9), false, (552129/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,1,9), false, (552129/1000000)⟩, ⟨areaIndex (3,5,1), true, (259343/500000)⟩, ⟨areaIndex (3,4,9), false, (91433/125000)⟩, ⟨areaIndex (3,4,1), true, (435371/1000000)⟩, ⟨areaIndex (3,4,5), true, (177957/500000)⟩, ⟨areaIndex (2,1,7), true, (81603/200000)⟩, ⟨areaIndex (2,5,1), true, (90133/200000)⟩, ⟨areaIndex (2,4,9), true, (117783/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 67, [74, 34, 322], ⟨areaIndex (3,5,9), false, (139707/250000)⟩⟩, ⟨.polynomial 25, [392, 14, 26], ⟨areaIndex (4,5,1), true, (54613/125000)⟩⟩, ⟨.polynomial 26, [393, 388, 26], ⟨areaIndex (4,5,9), true, (309591/1000000)⟩⟩, ⟨.polynomial 89, [45, 386], ⟨areaIndex (2,4,8), true, (136749/1000000)⟩⟩, ⟨.polynomial 98, [45, 4], ⟨areaIndex (2,3,1), true, (139069/1000000)⟩⟩, ⟨.polynomial 71, [62, 329], ⟨areaIndex (0,3,6), true, (887/8000)⟩⟩, ⟨.polynomial 27, [45, 388], ⟨areaIndex (0,5,9), true, (28827/200000)⟩⟩, ⟨.polynomial 28, [60, 368], ⟨areaIndex (4,1,6), true, (18737/125000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (4,1,6), true, (18737/125000)⟩, ⟨areaIndex (0,5,9), true, (28827/200000)⟩, ⟨areaIndex (0,3,6), true, (887/8000)⟩, ⟨areaIndex (2,3,1), true, (139069/1000000)⟩, ⟨areaIndex (2,4,8), true, (136749/1000000)⟩, ⟨areaIndex (4,5,9), true, (309591/1000000)⟩, ⟨areaIndex (4,5,1), true, (54613/125000)⟩, ⟨areaIndex (3,5,9), false, (139707/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 33, [6], ⟨areaIndex (3,4,1), false, (70387/125000)⟩⟩, ⟨.polynomial 33, [12], ⟨areaIndex (4,5,1), false, (564629/1000000)⟩⟩, ⟨.polynomial 34, [14], ⟨areaIndex (3,5,1), false, (322043/500000)⟩⟩, ⟨.polynomial 34, [12], ⟨areaIndex (3,4,5), false, (240657/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [395, 29, 431, 69, 42, 18, 10], ⟨areaIndex (5,1,6), true, (248273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [396, 30, 432, 70, 6, 52, 10], ⟨areaIndex (5,6,9), true, (223971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [397, 31, 433, 71, 43, 19, 27], ⟨areaIndex (1,6,7), true, (45049/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [397, 421, 35, 72, 59, 43, 19], ⟨areaIndex (3,4,6), true, (40587/200000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,4,6), true, (40587/200000)⟩, ⟨areaIndex (1,6,7), true, (45049/250000)⟩, ⟨areaIndex (5,6,9), true, (223971/1000000)⟩, ⟨areaIndex (5,1,6), true, (248273/1000000)⟩, ⟨areaIndex (3,4,5), false, (240657/500000)⟩, ⟨areaIndex (3,5,1), false, (322043/500000)⟩, ⟨areaIndex (4,5,1), false, (564629/1000000)⟩, ⟨areaIndex (3,4,1), false, (70387/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [398, 422, 36, 73, 66, 64, 413], ⟨areaIndex (3,6,7), true, (159523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [397, 1, 436, 11, 432, 51, 33], ⟨areaIndex (1,6,9), true, (80673/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [393, 40, 37, 432, 450, 428, 59], ⟨areaIndex (2,3,6), true, (58071/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [392, 30, 422, 36, 449, 50, 434], ⟨areaIndex (0,1,6), true, (100439/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [8, 411, 417, 41, 28, 38, 13], ⟨areaIndex (0,7,9), true, (59497/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [9, 412, 418, 42, 2, 38, 427], ⟨areaIndex (2,6,7), true, (118931/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [10, 413, 419, 43, 10], ⟨areaIndex (3,4,7), false, (147657/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 414, 420, 44, 14, 12], ⟨areaIndex (3,1,7), false, (503987/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (3,1,7), false, (503987/1000000)⟩, ⟨areaIndex (3,4,7), false, (147657/500000)⟩, ⟨areaIndex (2,6,7), true, (118931/1000000)⟩, ⟨areaIndex (0,7,9), true, (59497/250000)⟩, ⟨areaIndex (0,1,6), true, (100439/1000000)⟩, ⟨areaIndex (2,3,6), true, (58071/500000)⟩, ⟨areaIndex (1,6,9), true, (80673/500000)⟩, ⟨areaIndex (3,6,7), true, (159523/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [12, 415, 421, 45, 27, 14], ⟨areaIndex (4,1,7), false, (26231/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [13, 416, 422, 46, 26, 23], ⟨areaIndex (5,1,7), true, (577/3125)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [14, 417, 423, 47, 40, 23], ⟨areaIndex (5,7,9), true, (127337/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [15, 418, 424, 48, 61, 43, 412], ⟨areaIndex (1,7,9), true, (35781/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 20, 424, 12, 460, 38, 458], ⟨areaIndex (0,2,6), true, (30181/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,1, true⟩, [5, 14, 12, 425, 24, 34], ⟨areaIndex (2,1,6), true, (125013/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [6, 15, 13, 426, 19, 427], ⟨areaIndex (3,5,6), false, (138893/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,7, true⟩, [7, 16, 14, 427, 7], ⟨areaIndex (3,6,7), false, (230791/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,6,7), false, (230791/1000000)⟩, ⟨areaIndex (3,5,6), false, (138893/500000)⟩, ⟨areaIndex (2,1,6), true, (125013/1000000)⟩, ⟨areaIndex (0,2,6), true, (30181/200000)⟩, ⟨areaIndex (1,7,9), true, (35781/200000)⟩, ⟨areaIndex (5,7,9), true, (127337/1000000)⟩, ⟨areaIndex (5,1,7), true, (577/3125)⟩, ⟨areaIndex (4,1,7), false, (26231/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [8, 17, 15, 428, 23, 45], ⟨areaIndex (4,1,6), false, (31291/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [33, 15, 427, 429, 37, 31, 30], ⟨areaIndex (4,5,6), true, (86143/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [24, 8, 47, 425, 38, 37], ⟨areaIndex (3,4,7), true, (176339/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, false⟩, [25, 9, 48, 426, 37, 34, 69], ⟨areaIndex (3,7,9), false, (251891/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,1, true⟩, [26, 10, 49, 427, 26], ⟨areaIndex (5,1,7), false, (152821/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [397, 10, 423, 428, 81, 46, 45], ⟨areaIndex (0,3,7), true, (416407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [398, 11, 424, 429, 457, 58, 57], ⟨areaIndex (0,6,7), true, (34769/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [399, 12, 425, 430, 67, 66, 80], ⟨areaIndex (2,3,7), true, (165011/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,3,7), true, (165011/1000000)⟩, ⟨areaIndex (0,6,7), true, (34769/250000)⟩, ⟨areaIndex (0,3,7), true, (416407/1000000)⟩, ⟨areaIndex (5,1,7), false, (152821/500000)⟩, ⟨areaIndex (3,7,9), false, (251891/500000)⟩, ⟨areaIndex (3,4,7), true, (176339/1000000)⟩, ⟨areaIndex (4,5,6), true, (86143/250000)⟩, ⟨areaIndex (4,1,6), false, (31291/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 41, [11, 60, 446], ⟨areaIndex (0,2,5), true, (5851/12500)⟩⟩, ⟨.polynomial 42, [12, 2, 19], ⟨areaIndex (0,2,7), true, (25557/62500)⟩⟩, ⟨.polynomial 46, [23, 445, 436], ⟨areaIndex (2,3,9), true, (151071/500000)⟩⟩, ⟨.polynomial 47, [449, 13, 30], ⟨areaIndex (2,5,1), true, (233143/500000)⟩⟩, ⟨.polynomial 0, [9, 441, 435], ⟨areaIndex (3,4,5), true, (362339/1000000)⟩⟩, ⟨.polynomial 99, [29, 441, 37], ⟨areaIndex (3,4,1), true, (445831/1000000)⟩⟩, ⟨.polynomial 100, [58, 442, 33], ⟨areaIndex (3,5,1), true, (26561/50000)⟩⟩, ⟨.polynomial 78, [443, 30, 32], ⟨areaIndex (3,1,7), true, (432719/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,1,7), true, (432719/1000000)⟩, ⟨areaIndex (3,5,1), true, (26561/50000)⟩, ⟨areaIndex (3,4,1), true, (445831/1000000)⟩, ⟨areaIndex (3,4,5), true, (362339/1000000)⟩, ⟨areaIndex (2,5,1), true, (233143/500000)⟩, ⟨areaIndex (2,3,9), true, (151071/500000)⟩, ⟨areaIndex (0,2,7), true, (25557/62500)⟩, ⟨areaIndex (0,2,5), true, (5851/12500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 49, [444, 442, 30], ⟨areaIndex (3,1,9), true, (173673/500000)⟩⟩, ⟨.polynomial 50, [440, 62, 23], ⟨areaIndex (4,5,1), true, (443627/1000000)⟩⟩, ⟨.polynomial 51, [441, 436, 23], ⟨areaIndex (4,5,9), true, (313337/1000000)⟩⟩, ⟨.polynomial 52, [10, 466, 481, 44, 432], ⟨areaIndex (0,5,1), true, (3173/25000)⟩⟩, ⟨.polynomial 53, [482, 31, 10, 467, 433], ⟨areaIndex (0,1,7), true, (134111/1000000)⟩⟩, ⟨.polynomial 90, [463, 60, 10, 49, 421], ⟨areaIndex (2,3,4), true, (22231/200000)⟩⟩, ⟨.polynomial 91, [9, 5, 8, 68, 43], ⟨areaIndex (3,4,9), true, (2733/6250)⟩⟩, ⟨.polynomial 107, [474, 451, 35, 39, 22], ⟨areaIndex (0,3,6), true, (57987/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,3,6), true, (57987/500000)⟩, ⟨areaIndex (3,4,9), true, (2733/6250)⟩, ⟨areaIndex (2,3,4), true, (22231/200000)⟩, ⟨areaIndex (0,1,7), true, (134111/1000000)⟩, ⟨areaIndex (0,5,1), true, (3173/25000)⟩, ⟨areaIndex (4,5,9), true, (313337/1000000)⟩, ⟨areaIndex (4,5,1), true, (443627/1000000)⟩, ⟨areaIndex (3,1,9), true, (173673/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 80, [37, 41, 34, 452, 24], ⟨areaIndex (2,1,6), true, (27721/200000)⟩⟩, ⟨.polynomial 57, [454, 70, 9, 448, 20], ⟨areaIndex (3,4,7), true, (45543/250000)⟩⟩, ⟨.polynomial 57, [455, 71, 10, 449, 35], ⟨areaIndex (5,1,7), true, (188543/1000000)⟩⟩, ⟨.polynomial 108, [450, 31, 445, 0, 34], ⟨areaIndex (5,7,9), true, (5211/40000)⟩⟩, ⟨.polynomial 60, [15, 40, 10, 4, 13, 479, 51], ⟨areaIndex (0,5,6), true, (243733/1000000)⟩⟩, ⟨.polynomial 62, [16, 4, 11, 42, 15, 467, 50], ⟨areaIndex (2,4,6), true, (111171/500000)⟩⟩, ⟨.polynomial 102, [12, 456, 447, 46, 11, 458, 31], ⟨areaIndex (4,1,9), true, (80341/250000)⟩⟩, ⟨.polynomial 103, [19, 482, 11, 1, 493, 29, 445], ⟨areaIndex (4,1,6), true, (78577/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (4,1,6), true, (78577/500000)⟩, ⟨areaIndex (4,1,9), true, (80341/250000)⟩, ⟨areaIndex (2,4,6), true, (111171/500000)⟩, ⟨areaIndex (0,5,6), true, (243733/1000000)⟩, ⟨areaIndex (5,7,9), true, (5211/40000)⟩, ⟨areaIndex (5,1,7), true, (188543/1000000)⟩, ⟨areaIndex (3,4,7), true, (45543/250000)⟩, ⟨areaIndex (2,1,6), true, (27721/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 20, [17, 450, 449, 6, 15, 455, 39], ⟨areaIndex (3,5,9), true, (94019/250000)⟩⟩, ⟨.polynomial 20, [18, 451, 450, 7, 16, 456, 64], ⟨areaIndex (4,1,7), true, (176527/1000000)⟩⟩, ⟨.polynomial 95, [12, 52, 11, 472, 23, 32, 439], ⟨areaIndex (3,5,6), true, (196281/1000000)⟩⟩, ⟨.polynomial 109, [11, 486, 51], ⟨areaIndex (0,3,4), true, (411909/1000000)⟩⟩, ⟨.polynomial 96, [474, 11, 55], ⟨areaIndex (2,5,1), true, (239939/500000)⟩⟩, ⟨.polynomial 88, [12, 47, 54], ⟨areaIndex (2,1,7), true, (109433/250000)⟩⟩, ⟨.polynomial 24, [12, 467, 461], ⟨areaIndex (3,4,5), true, (92043/250000)⟩⟩, ⟨.polynomial 105, [55, 467, 7], ⟨areaIndex (3,4,1), true, (453089/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (3,4,1), true, (453089/1000000)⟩, ⟨areaIndex (3,4,5), true, (92043/250000)⟩, ⟨areaIndex (2,1,7), true, (109433/250000)⟩, ⟨areaIndex (2,5,1), true, (239939/500000)⟩, ⟨areaIndex (0,3,4), true, (411909/1000000)⟩, ⟨areaIndex (3,5,6), true, (196281/1000000)⟩, ⟨areaIndex (4,1,7), true, (176527/1000000)⟩, ⟨areaIndex (3,5,9), true, (94019/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 97, [49, 36, 458], ⟨areaIndex (3,4,9), false, (44131/62500)⟩⟩, ⟨.polynomial 106, [6, 469, 60], ⟨areaIndex (3,5,1), true, (268777/500000)⟩⟩, ⟨.polynomial 67, [63, 25, 396], ⟨areaIndex (3,5,9), false, (27287/50000)⟩⟩, ⟨.polynomial 25, [466, 9, 16], ⟨areaIndex (4,5,1), true, (45807/100000)⟩⟩, ⟨.polynomial 110, [66, 25, 398], ⟨areaIndex (4,1,9), false, (125073/250000)⟩⟩, ⟨.polynomial 26, [468, 463, 17], ⟨areaIndex (4,5,9), true, (12651/40000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (3,4,1), false, (54193/100000)⟩⟩, ⟨.polynomial 33, [7], ⟨areaIndex (4,5,1), false, (546911/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (4,5,1), false, (546911/1000000)⟩, ⟨areaIndex (3,4,1), false, (54193/100000)⟩, ⟨areaIndex (4,5,9), true, (12651/40000)⟩, ⟨areaIndex (4,1,9), false, (125073/250000)⟩, ⟨areaIndex (4,5,1), true, (45807/100000)⟩, ⟨areaIndex (3,5,9), false, (27287/50000)⟩, ⟨areaIndex (3,5,1), true, (268777/500000)⟩, ⟨areaIndex (3,4,9), false, (44131/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 34, [9], ⟨areaIndex (3,5,1), false, (157957/250000)⟩⟩, ⟨.polynomial 34, [7], ⟨areaIndex (3,4,5), false, (231223/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [465, 20, 501, 53, 30, 13, 6], ⟨areaIndex (5,1,6), true, (263051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [466, 21, 502, 54, 30, 13, 17], ⟨areaIndex (1,6,7), true, (9553/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [466, 490, 23, 55, 16, 30, 13], ⟨areaIndex (3,4,6), true, (212389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [467, 491, 24, 56, 47, 45, 482], ⟨areaIndex (3,6,7), true, (41307/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [4, 477, 483, 28, 4], ⟨areaIndex (3,4,7), false, (138223/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [5, 478, 484, 29, 8, 6], ⟨areaIndex (3,1,7), false, (243343/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (3,1,7), false, (243343/500000)⟩, ⟨areaIndex (3,4,7), false, (138223/500000)⟩, ⟨areaIndex (3,6,7), true, (41307/250000)⟩, ⟨areaIndex (3,4,6), true, (212389/1000000)⟩, ⟨areaIndex (1,6,7), true, (9553/50000)⟩, ⟨areaIndex (5,1,6), true, (263051/1000000)⟩, ⟨areaIndex (3,4,5), false, (231223/500000)⟩, ⟨areaIndex (3,5,1), false, (157957/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [6, 479, 485, 30, 16, 8], ⟨areaIndex (4,1,7), false, (235821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [7, 480, 486, 31, 15, 13], ⟨areaIndex (5,1,7), true, (6257/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [8, 481, 487, 32, 25, 12], ⟨areaIndex (5,7,9), true, (69617/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [9, 482, 488, 33, 42, 28, 476], ⟨areaIndex (1,7,9), true, (7603/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,7, true⟩, [11, 9, 488, 25, 5, 483, 3], ⟨areaIndex (4,6,7), false, (209447/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [12, 10, 489, 26, 18, 415], ⟨areaIndex (5,6,9), false, (93307/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [6, 10, 8, 490, 13, 491], ⟨areaIndex (3,5,6), false, (245283/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [7, 11, 9, 491, 16, 29], ⟨areaIndex (4,1,6), false, (220659/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (4,1,6), false, (220659/1000000)⟩, ⟨areaIndex (3,5,6), false, (245283/1000000)⟩, ⟨areaIndex (5,6,9), false, (93307/250000)⟩, ⟨areaIndex (4,6,7), false, (209447/1000000)⟩, ⟨areaIndex (1,7,9), true, (7603/40000)⟩, ⟨areaIndex (5,7,9), true, (69617/500000)⟩, ⟨areaIndex (5,1,7), true, (6257/31250)⟩, ⟨areaIndex (4,1,7), false, (235821/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,9, true⟩, [8, 12, 10, 492, 23, 19, 482], ⟨areaIndex (4,6,9), false, (483529/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,9, true⟩, [9, 13, 11, 493, 48, 5], ⟨areaIndex (1,6,9), true, (172679/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,1, true⟩, [18, 8, 32, 489, 18], ⟨areaIndex (5,1,7), false, (34673/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,9, false⟩, [19, 9, 33, 490, 2, 5, 1], ⟨areaIndex (6,7,9), false, (168171/500000)⟩⟩, ⟨.polynomial 100, [33, 496, 17], ⟨areaIndex (3,5,1), true, (138083/250000)⟩⟩, ⟨.polynomial 78, [497, 15, 17], ⟨areaIndex (3,1,7), true, (56161/125000)⟩⟩, ⟨.polynomial 49, [498, 496, 4], ⟨areaIndex (3,1,9), true, (358679/1000000)⟩⟩, ⟨.polynomial 50, [494, 37, 13], ⟨areaIndex (4,5,1), true, (469751/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (4,5,1), true, (469751/1000000)⟩, ⟨areaIndex (3,1,9), true, (358679/1000000)⟩, ⟨areaIndex (3,1,7), true, (56161/125000)⟩, ⟨areaIndex (3,5,1), true, (138083/250000)⟩, ⟨areaIndex (6,7,9), false, (168171/500000)⟩, ⟨areaIndex (5,1,7), false, (34673/125000)⟩, ⟨areaIndex (1,6,9), true, (172679/1000000)⟩, ⟨areaIndex (4,6,9), false, (483529/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 51, [495, 490, 13], ⟨areaIndex (4,5,9), true, (162617/500000)⟩⟩, ⟨.polynomial 57, [502, 39, 3, 496, 6], ⟨areaIndex (3,4,7), true, (10491/50000)⟩⟩, ⟨.polynomial 102, [2, 500, 491, 21, 1, 502, 11], ⟨areaIndex (4,1,9), true, (381949/1000000)⟩⟩, ⟨.polynomial 20, [32, 18, 6, 493, 4, 498, 1], ⟨areaIndex (5,1,9), false, (8383/40000)⟩⟩, ⟨.polynomial 20, [7, 494, 493, 2, 5, 499, 19], ⟨areaIndex (3,5,9), true, (221009/500000)⟩⟩, ⟨.polynomial 67, [28, 0, 1], ⟨areaIndex (3,1,9), false, (79877/200000)⟩⟩, ⟨.polynomial 111, [506, 0, 504], ⟨areaIndex (1,6,9), false, (42677/200000)⟩⟩, ⟨.polynomial 112, [18, 497, 11], ⟨areaIndex (4,6,9), false, (452789/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (4,6,9), false, (452789/1000000)⟩, ⟨areaIndex (1,6,9), false, (42677/200000)⟩, ⟨areaIndex (3,1,9), false, (79877/200000)⟩, ⟨areaIndex (3,5,9), true, (221009/500000)⟩, ⟨areaIndex (5,1,9), false, (8383/40000)⟩, ⟨areaIndex (4,1,9), true, (381949/1000000)⟩, ⟨areaIndex (3,4,7), true, (10491/50000)⟩, ⟨areaIndex (4,5,9), true, (162617/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 113, [5, 1], ⟨areaIndex (4,6,9), true, (112869/250000)⟩⟩, ⟨.polynomial 113, [2, 1], ⟨areaIndex (4,1,9), false, (382829/1000000)⟩⟩, ⟨.polynomial 114, [1, 18], ⟨areaIndex (4,1,9), true, (8172/15625)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (4,1,9), true, (8172/15625)⟩, ⟨areaIndex (4,1,9), false, (382829/1000000)⟩, ⟨areaIndex (4,6,9), true, (112869/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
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
  exact false_of_endpoints (index := areaIndex (4,1,9))
    (l := 0) (u := 1) (low := (8172/15625)) (high := (382829/1000000))
    hstate59 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmppmmp
