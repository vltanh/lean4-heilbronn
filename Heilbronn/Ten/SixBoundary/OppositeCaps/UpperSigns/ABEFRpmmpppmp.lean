module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmpp

/-! The scalar contradiction of the AB/EF route Rpmmpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpppmp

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (7,3,9) false, Bracket.fact (4,6,9) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf9 : SFact.Holds W (Bracket.fact (7,2,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 2) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 1) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,9)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,2,9) false
    exact h
  let tb10 := (Bracket.fact (7,2,9) false) :: tb9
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
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,3,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 3) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 2) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 3 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,4,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,3,9) false
    exact h
  let tb14 := (Bracket.fact (7,3,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (7,8,5) true) :: tb15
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
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (5,8,9), false, (44601930313/63001000000)⟩, ⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,5,9), false, (1329069793/2761000000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,8,9), false, (220/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,9), false, (189/251)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (279/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,8,9), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (0,8,9), true, (279/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,9), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((44601930313/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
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
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 4 8 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 4 9 5 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 5 7 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 5 8 2 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.supportPent (5,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,3,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 2 3 0 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.six 4 7 0 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C100

namespace C101
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C102

namespace C103
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C108

namespace C109
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,5,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C115

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C50.terms (by simpa [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.1
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.2
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel false (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel true (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel false (by decide) (by decide +kernel),
    equation_clause hs C109.rel true (by decide) (by decide +kernel),
    equation_clause hs C110.rel true (by decide) (by decide +kernel),
    equation_clause hs C111.rel false (by decide) (by decide +kernel),
    equation_clause hs C112.rel true (by decide) (by decide +kernel),
    equation_clause hs C113.rel false (by decide) (by decide +kernel),
    equation_clause hs C114.rel true (by decide) (by decide +kernel),
    equation_clause hs C115.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 32, 29], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [81, 69, 79, 76, 21], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [82, 69, 81, 76, 20], ⟨areaIndex (0,2,8), true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [79, 69, 76, 75, 21], ⟨areaIndex (0,4,9), true, (29603/250000)⟩⟩, ⟨.polynomial 4, [76, 66, 74, 71, 20], ⟨areaIndex (0,5,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [85, 48, 3, 64, 23], ⟨areaIndex (2,3,1), true, (107401/1000000)⟩⟩, ⟨.polynomial 6, [86, 46, 81, 64, 19], ⟨areaIndex (0,3,8), true, (243/2500)⟩⟩, ⟨.polynomial 7, [82, 46, 5, 49, 13], ⟨areaIndex (0,3,6), true, (107401/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,6), true, (107401/1000000)⟩, ⟨areaIndex (0,3,8), true, (243/2500)⟩, ⟨areaIndex (2,3,1), true, (107401/1000000)⟩, ⟨areaIndex (0,5,6), true, (120173/1000000)⟩, ⟨areaIndex (0,4,9), true, (29603/250000)⟩, ⟨areaIndex (0,2,8), true, (103239/1000000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [2, 48, 66, 51, 21], ⟨areaIndex (3,1,8), true, (98979/1000000)⟩⟩, ⟨.polynomial 9, [55, 48, 54, 51, 15], ⟨areaIndex (3,4,6), true, (74101/500000)⟩⟩, ⟨.polynomial 10, [79, 40, 6, 41, 27], ⟨areaIndex (4,8,9), true, (32193/250000)⟩⟩, ⟨.polynomial 11, [90, 52, 86, 63, 24], ⟨areaIndex (0,5,7), true, (120173/1000000)⟩⟩, ⟨.polynomial 12, [87, 42, 78, 58, 29], ⟨areaIndex (3,5,9), true, (297263/1000000)⟩⟩, ⟨.polynomial 13, [88, 39, 81, 0, 19], ⟨areaIndex (0,5,9), true, (105177/1000000)⟩⟩, ⟨.polynomial 14, [81, 44, 0, 45, 14], ⟨areaIndex (0,4,5), true, (71829/250000)⟩⟩, ⟨.polynomial 14, [82, 45, 1, 46, 32], ⟨areaIndex (5,8,9), true, (294793/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (5,8,9), true, (294793/1000000)⟩, ⟨areaIndex (0,4,5), true, (71829/250000)⟩, ⟨areaIndex (0,5,9), true, (105177/1000000)⟩, ⟨areaIndex (3,5,9), true, (297263/1000000)⟩, ⟨areaIndex (0,5,7), true, (120173/1000000)⟩, ⟨areaIndex (4,8,9), true, (32193/250000)⟩, ⟨areaIndex (3,4,6), true, (74101/500000)⟩, ⟨areaIndex (3,1,8), true, (98979/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [84, 0, 83, 42, 17], ⟨areaIndex (0,5,9), true, (2739/25000)⟩⟩, ⟨.polynomial 16, [71, 58, 69, 60, 30], ⟨areaIndex (5,1,7), true, (120173/1000000)⟩⟩, ⟨.polynomial 17, [64, 44, 61, 48, 21], ⟨areaIndex (3,5,9), true, (89089/250000)⟩⟩, ⟨.polynomial 18, [17, 45, 83, 62, 23], ⟨areaIndex (0,5,1), true, (21567/200000)⟩⟩, ⟨.polynomial 19, [65, 46, 58, 54, 26], ⟨areaIndex (4,1,9), true, (66921/500000)⟩⟩, ⟨.polynomial 20, [14, 52, 88, 65, 37], ⟨areaIndex (3,5,8), true, (97719/1000000)⟩⟩, ⟨.polynomial 21, [59, 5, 57, 17, 58, 89, 40], ⟨areaIndex (6,8,9), true, (24503/250000)⟩⟩, ⟨.polynomial 22, [94, 65, 88, 69, 93, 66, 41], ⟨areaIndex (4,1,6), true, (14543/125000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,1,6), true, (14543/125000)⟩, ⟨areaIndex (6,8,9), true, (24503/250000)⟩, ⟨areaIndex (3,5,8), true, (97719/1000000)⟩, ⟨areaIndex (4,1,9), true, (66921/500000)⟩, ⟨areaIndex (0,5,1), true, (21567/200000)⟩, ⟨areaIndex (3,5,9), true, (89089/250000)⟩, ⟨areaIndex (5,1,7), true, (120173/1000000)⟩, ⟨areaIndex (0,5,9), true, (2739/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [45, 70, 51, 67, 3, 65, 29], ⟨areaIndex (4,1,7), true, (117499/1000000)⟩⟩, ⟨.polynomial 24, [10, 64, 58, 23, 95, 68, 32], ⟨areaIndex (0,5,6), true, (68943/500000)⟩⟩, ⟨.polynomial 25, [82, 65, 59, 20, 79, 71, 32], ⟨areaIndex (2,4,6), true, (108823/1000000)⟩⟩, ⟨.polynomial 26, [86, 2, 68, 82, 79, 72, 30], ⟨areaIndex (2,3,7), true, (97053/500000)⟩⟩, ⟨.polynomial 27, [70, 3, 53, 73, 69, 4, 31], ⟨areaIndex (3,6,7), true, (18041/125000)⟩⟩, ⟨.polynomial 28, [72, 99, 9, 19, 27, 62, 47], ⟨areaIndex (4,1,6), true, (62817/500000)⟩⟩, ⟨.polynomial 29, [56, 20, 68, 63, 11, 0, 36], ⟨areaIndex (4,6,9), true, (155613/1000000)⟩⟩, ⟨.polynomial 30, [98, 58, 91, 63, 14, 59, 31], ⟨areaIndex (0,4,7), true, (142209/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,7), true, (142209/1000000)⟩, ⟨areaIndex (4,6,9), true, (155613/1000000)⟩, ⟨areaIndex (4,1,6), true, (62817/500000)⟩, ⟨areaIndex (3,6,7), true, (18041/125000)⟩, ⟨areaIndex (2,3,7), true, (97053/500000)⟩, ⟨areaIndex (2,4,6), true, (108823/1000000)⟩, ⟨areaIndex (0,5,6), true, (68943/500000)⟩, ⟨areaIndex (4,1,7), true, (117499/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [75, 60, 23, 64, 10, 7, 33], ⟨areaIndex (3,4,7), true, (12693/125000)⟩⟩, ⟨.polynomial 32, [76, 60, 59, 0, 71, 65, 38], ⟨areaIndex (4,1,7), true, (66357/500000)⟩⟩, ⟨.polynomial 33, [76, 103, 8, 78, 26, 65, 52], ⟨areaIndex (4,6,8), true, (22967/200000)⟩⟩, ⟨.polynomial 34, [60, 24, 58, 4, 59, 62, 37], ⟨areaIndex (6,7,8), true, (27211/250000)⟩⟩, ⟨.polynomial 35, [81, 61, 6, 77, 75, 68, 35], ⟨areaIndex (3,4,6), true, (153507/1000000)⟩⟩, ⟨.polynomial 36, [92, 60, 3, 88, 86, 68, 38], ⟨areaIndex (2,4,7), true, (24411/200000)⟩⟩, ⟨.polynomial 37, [84, 59, 81, 65, 83, 60, 41], ⟨areaIndex (3,7,9), true, (25083/125000)⟩⟩, ⟨.polynomial 38, [116, 109, 12], ⟨areaIndex (0,2,4), true, (294823/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,4), true, (294823/1000000)⟩, ⟨areaIndex (3,7,9), true, (25083/125000)⟩, ⟨areaIndex (2,4,7), true, (24411/200000)⟩, ⟨areaIndex (3,4,6), true, (153507/1000000)⟩, ⟨areaIndex (6,7,8), true, (27211/250000)⟩, ⟨areaIndex (4,6,8), true, (22967/200000)⟩, ⟨areaIndex (4,1,7), true, (66357/500000)⟩, ⟨areaIndex (3,4,7), true, (12693/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [32, 110, 3], ⟨areaIndex (0,3,4), true, (88477/250000)⟩⟩, ⟨.polynomial 40, [59, 29, 82], ⟨areaIndex (0,3,7), false, (331661/500000)⟩⟩, ⟨.polynomial 41, [34, 105, 13], ⟨areaIndex (0,3,7), true, (344729/1000000)⟩⟩, ⟨.polynomial 42, [113, 105, 8], ⟨areaIndex (0,4,8), true, (60167/200000)⟩⟩, ⟨.polynomial 43, [16, 96, 85], ⟨areaIndex (2,3,5), true, (190053/500000)⟩⟩, ⟨.polynomial 44, [7, 97, 77], ⟨areaIndex (2,4,5), true, (61611/200000)⟩⟩, ⟨.polynomial 45, [87, 17, 71], ⟨areaIndex (3,5,6), true, (41291/125000)⟩⟩, ⟨.polynomial 46, [88, 8, 69], ⟨areaIndex (3,5,9), true, (48333/125000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,9), true, (48333/125000)⟩, ⟨areaIndex (3,5,6), true, (41291/125000)⟩, ⟨areaIndex (2,4,5), true, (61611/200000)⟩, ⟨areaIndex (2,3,5), true, (190053/500000)⟩, ⟨areaIndex (0,4,8), true, (60167/200000)⟩, ⟨areaIndex (0,3,7), true, (344729/1000000)⟩, ⟨areaIndex (0,3,7), false, (331661/500000)⟩, ⟨areaIndex (0,3,4), true, (88477/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [80, 14, 30], ⟨areaIndex (4,5,1), true, (345887/1000000)⟩⟩, ⟨.polynomial 48, [74, 72, 13], ⟨areaIndex (5,6,8), true, (73711/250000)⟩⟩, ⟨.polynomial 49, [5, 61], ⟨areaIndex (2,3,4), true, (123729/1000000)⟩⟩, ⟨.polynomial 50, [0], ⟨areaIndex (2,3,1), true, (123729/1000000)⟩⟩, ⟨.polynomial 51, [32], ⟨areaIndex (0,3,1), true, (21567/200000)⟩⟩, ⟨.polynomial 52, [4], ⟨areaIndex (3,4,1), false, (654113/1000000)⟩⟩, ⟨.polynomial 53, [97], ⟨areaIndex (3,4,5), false, (153/500)⟩⟩, ⟨.polynomial 54, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (3,4,5), false, (153/500)⟩, ⟨areaIndex (3,4,1), false, (654113/1000000)⟩, ⟨areaIndex (0,3,1), true, (21567/200000)⟩, ⟨areaIndex (2,3,1), true, (123729/1000000)⟩, ⟨areaIndex (2,3,4), true, (123729/1000000)⟩, ⟨areaIndex (5,6,8), true, (73711/250000)⟩, ⟨areaIndex (4,5,1), true, (345887/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.polynomial 56, [], ⟨areaIndex (5,1,9), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [78, 111, 32, 135, 17, 7, 104], ⟨areaIndex (3,4,6), true, (38651/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [79, 112, 33, 136, 52, 117, 37], ⟨areaIndex (3,6,8), true, (47101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [79, 1, 130, 52, 40, 103, 11], ⟨areaIndex (5,1,6), true, (50811/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 14, 35, 53, 17, 105, 92], ⟨areaIndex (4,6,8), true, (171327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [80, 103, 50, 19, 18, 106, 93], ⟨areaIndex (4,7,8), true, (28763/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 104, 51, 20, 127, 101, 89], ⟨areaIndex (1,7,9), true, (118501/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,7,9), true, (118501/1000000)⟩, ⟨areaIndex (4,7,8), true, (28763/250000)⟩, ⟨areaIndex (4,6,8), true, (171327/1000000)⟩, ⟨areaIndex (5,1,6), true, (50811/250000)⟩, ⟨areaIndex (3,6,8), true, (47101/500000)⟩, ⟨areaIndex (3,4,6), true, (38651/250000)⟩, ⟨areaIndex (5,1,9), false, (249/1000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [22, 35, 127, 56, 128, 102, 0], ⟨areaIndex (1,6,9), true, (61603/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [80, 15, 127, 39, 145, 20, 123], ⟨areaIndex (2,3,6), true, (123463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,7, false⟩, [80, 43, 127, 128, 34, 3, 93], ⟨areaIndex (4,6,7), true, (50421/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [80, 108, 119, 39, 64, 60, 82], ⟨areaIndex (0,7,8), false, (635231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [80, 104, 115, 2, 146, 15, 132], ⟨areaIndex (0,1,6), true, (5927/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [78, 8, 119, 122, 18, 115, 114], ⟨areaIndex (3,4,6), true, (156901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 40, 109, 0, 150, 30, 148], ⟨areaIndex (0,2,6), true, (60847/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [17, 41, 110, 1, 117, 77], ⟨areaIndex (3,5,6), false, (565971/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,5,6), false, (565971/1000000)⟩, ⟨areaIndex (0,2,6), true, (60847/500000)⟩, ⟨areaIndex (3,4,6), true, (156901/1000000)⟩, ⟨areaIndex (0,1,6), true, (5927/62500)⟩, ⟨areaIndex (0,7,8), false, (635231/1000000)⟩, ⟨areaIndex (4,6,7), true, (50421/500000)⟩, ⟨areaIndex (2,3,6), true, (123463/1000000)⟩, ⟨areaIndex (1,6,9), true, (61603/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 42, 111, 2, 17, 75], ⟨areaIndex (4,5,6), false, (44197/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [19, 43, 112, 3, 25, 103, 99], ⟨areaIndex (5,6,9), true, (21981/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [80, 13, 113, 27, 92, 54], ⟨areaIndex (0,5,6), false, (206263/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [81, 14, 114, 28, 121, 120], ⟨areaIndex (3,4,6), true, (2704/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 101, 47, 117, 151, 50], ⟨areaIndex (0,5,7), true, (68347/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [5, 102, 48, 118, 120, 16], ⟨areaIndex (5,1,7), true, (73717/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [6, 103, 49, 119, 116, 104, 13], ⟨areaIndex (1,7,9), true, (64263/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [82, 1, 45, 111, 149, 53, 10], ⟨areaIndex (0,6,7), true, (20729/200000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,6,7), true, (20729/200000)⟩, ⟨areaIndex (1,7,9), true, (64263/500000)⟩, ⟨areaIndex (5,1,7), true, (73717/500000)⟩, ⟨areaIndex (0,5,7), true, (68347/500000)⟩, ⟨areaIndex (3,4,6), true, (2704/15625)⟩, ⟨areaIndex (0,5,6), false, (206263/500000)⟩, ⟨areaIndex (5,6,9), true, (21981/125000)⟩, ⟨areaIndex (4,5,6), false, (44197/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [83, 2, 46, 112, 34, 135], ⟨areaIndex (2,4,7), true, (27921/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [8, 106, 14, 113, 111, 7], ⟨areaIndex (5,7,9), true, (95709/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [84, 0, 109, 114, 31, 37, 139], ⟨areaIndex (2,3,7), true, (101629/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [85, 1, 110, 115, 7, 36, 119], ⟨areaIndex (3,6,7), true, (9673/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [86, 2, 111, 116, 54, 23, 19], ⟨areaIndex (1,6,7), true, (139151/1000000)⟩⟩, ⟨.polynomial 57, [14, 59, 138], ⟨areaIndex (0,2,5), true, (17629/50000)⟩⟩, ⟨.polynomial 58, [15, 6, 134], ⟨areaIndex (0,2,7), true, (318339/1000000)⟩⟩, ⟨.polynomial 59, [55, 10, 119], ⟨areaIndex (0,4,5), true, (371903/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,4,5), true, (371903/1000000)⟩, ⟨areaIndex (0,2,7), true, (318339/1000000)⟩, ⟨areaIndex (0,2,5), true, (17629/50000)⟩, ⟨areaIndex (1,6,7), true, (139151/1000000)⟩, ⟨areaIndex (3,6,7), true, (9673/62500)⟩, ⟨areaIndex (2,3,7), true, (101629/500000)⟩, ⟨areaIndex (5,7,9), true, (95709/1000000)⟩, ⟨areaIndex (2,4,7), true, (27921/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [158, 150, 26], ⟨areaIndex (0,4,8), true, (357327/1000000)⟩⟩, ⟨.polynomial 61, [6, 141, 130], ⟨areaIndex (2,3,5), true, (194629/500000)⟩⟩, ⟨.polynomial 62, [9, 142, 122], ⟨areaIndex (2,4,5), true, (65121/200000)⟩⟩, ⟨.polynomial 63, [141, 139, 6], ⟨areaIndex (2,1,7), true, (325151/1000000)⟩⟩, ⟨.polynomial 64, [133, 8, 117], ⟨areaIndex (3,5,6), true, (10649/31250)⟩⟩, ⟨.polynomial 65, [134, 54, 11], ⟨areaIndex (3,5,9), true, (389373/1000000)⟩⟩, ⟨.polynomial 66, [133, 130, 29], ⟨areaIndex (3,1,9), true, (154603/500000)⟩⟩, ⟨.polynomial 0, [127, 61, 17], ⟨areaIndex (4,5,1), true, (93287/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,5,1), true, (93287/250000)⟩, ⟨areaIndex (3,1,9), true, (154603/500000)⟩, ⟨areaIndex (3,5,9), true, (389373/1000000)⟩, ⟨areaIndex (3,5,6), true, (10649/31250)⟩, ⟨areaIndex (2,1,7), true, (325151/1000000)⟩, ⟨areaIndex (2,4,5), true, (65121/200000)⟩, ⟨areaIndex (2,3,5), true, (194629/500000)⟩, ⟨areaIndex (0,4,8), true, (357327/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [128, 29, 121], ⟨areaIndex (4,5,6), true, (143421/500000)⟩⟩, ⟨.polynomial 68, [129, 124, 15], ⟨areaIndex (4,5,9), true, (281709/1000000)⟩⟩, ⟨.polynomial 1, [178, 78, 176, 173, 118], ⟨areaIndex (0,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [179, 166, 13, 92, 117], ⟨areaIndex (0,2,8), true, (3523/31250)⟩⟩, ⟨.polynomial 69, [178, 167, 0, 80, 120], ⟨areaIndex (0,1,8), true, (111157/1000000)⟩⟩, ⟨.polynomial 70, [13, 32, 171, 81, 26], ⟨areaIndex (0,4,1), true, (109803/1000000)⟩⟩, ⟨.polynomial 6, [182, 80, 177, 160, 115], ⟨areaIndex (0,3,8), true, (97783/1000000)⟩⟩, ⟨.polynomial 7, [178, 142, 4, 10, 109], ⟨areaIndex (0,3,6), true, (115653/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,3,6), true, (115653/1000000)⟩, ⟨areaIndex (0,3,8), true, (97783/1000000)⟩, ⟨areaIndex (0,4,1), true, (109803/1000000)⟩, ⟨areaIndex (0,1,8), true, (111157/1000000)⟩, ⟨areaIndex (0,2,8), true, (3523/31250)⟩, ⟨areaIndex (0,3,1), true, (108073/1000000)⟩, ⟨areaIndex (4,5,9), true, (281709/1000000)⟩, ⟨areaIndex (4,5,6), true, (143421/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [52, 82, 162, 147, 117], ⟨areaIndex (3,1,8), true, (101771/1000000)⟩⟩, ⟨.polynomial 71, [151, 0, 149, 148, 51], ⟨areaIndex (3,5,8), true, (58943/500000)⟩⟩, ⟨.polynomial 13, [181, 132, 86, 12, 112], ⟨areaIndex (0,5,9), true, (121541/1000000)⟩⟩, ⟨.polynomial 72, [150, 138, 1, 11, 108], ⟨areaIndex (3,4,5), true, (64653/500000)⟩⟩, ⟨.polynomial 73, [140, 34, 10, 133, 35], ⟨areaIndex (5,7,9), true, (96279/1000000)⟩⟩, ⟨.polynomial 18, [10, 135, 173, 152, 113], ⟨areaIndex (0,5,1), true, (21621/200000)⟩⟩, ⟨.polynomial 74, [2, 41, 14, 6, 153, 180, 56], ⟨areaIndex (0,5,6), true, (183393/1000000)⟩⟩, ⟨.polynomial 75, [137, 7, 16, 0, 17, 42, 117], ⟨areaIndex (0,6,9), true, (14887/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,6,9), true, (14887/125000)⟩, ⟨areaIndex (0,5,6), true, (183393/1000000)⟩, ⟨areaIndex (0,5,1), true, (21621/200000)⟩, ⟨areaIndex (5,7,9), true, (96279/1000000)⟩, ⟨areaIndex (3,4,5), true, (64653/500000)⟩, ⟨areaIndex (0,5,9), true, (121541/1000000)⟩, ⟨areaIndex (3,5,8), true, (58943/500000)⟩, ⟨areaIndex (3,1,8), true, (101771/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [138, 9, 17, 179, 18, 11, 118], ⟨areaIndex (0,8,9), true, (152291/500000)⟩⟩, ⟨.polynomial 77, [7, 42, 180, 47, 10, 166, 131], ⟨areaIndex (2,6,8), true, (124499/1000000)⟩⟩, ⟨.polynomial 22, [12, 21, 45, 6, 184, 157, 132], ⟨areaIndex (4,1,6), true, (32579/250000)⟩⟩, ⟨.polynomial 78, [170, 156, 81, 25, 23, 7, 121], ⟨areaIndex (2,4,7), true, (7597/50000)⟩⟩, ⟨.polynomial 24, [28, 155, 19, 17, 186, 159, 62], ⟨areaIndex (0,5,6), true, (198939/1000000)⟩⟩, ⟨.polynomial 25, [26, 156, 20, 65, 170, 162, 123], ⟨areaIndex (2,4,6), true, (15009/125000)⟩⟩, ⟨.polynomial 79, [30, 58, 149, 14, 29, 25, 133], ⟨areaIndex (3,4,6), true, (38233/200000)⟩⟩, ⟨.polynomial 26, [29, 85, 160, 174, 171, 164, 122], ⟨areaIndex (2,3,7), true, (226903/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,7), true, (226903/1000000)⟩, ⟨areaIndex (3,4,6), true, (38233/200000)⟩, ⟨areaIndex (2,4,6), true, (15009/125000)⟩, ⟨areaIndex (0,5,6), true, (198939/1000000)⟩, ⟨areaIndex (2,4,7), true, (7597/50000)⟩, ⟨areaIndex (4,1,6), true, (32579/250000)⟩, ⟨areaIndex (2,6,8), true, (124499/1000000)⟩, ⟨areaIndex (0,8,9), true, (152291/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 27, [27, 86, 145, 165, 161, 5, 123], ⟨areaIndex (3,6,7), true, (168203/1000000)⟩⟩, ⟨.polynomial 28, [164, 191, 11, 2, 22, 24, 139], ⟨areaIndex (4,1,6), true, (66291/500000)⟩⟩, ⟨.polynomial 30, [189, 149, 9, 154, 15, 59, 122], ⟨areaIndex (0,4,7), true, (150929/1000000)⟩⟩, ⟨.polynomial 31, [166, 60, 18, 155, 17, 89, 124], ⟨areaIndex (3,4,7), true, (125047/1000000)⟩⟩, ⟨.polynomial 32, [167, 151, 150, 0, 29, 156, 129], ⟨areaIndex (4,1,7), true, (34837/250000)⟩⟩, ⟨.polynomial 33, [32, 36, 8, 169, 21, 156, 143], ⟨areaIndex (4,6,8), true, (172303/1000000)⟩⟩, ⟨.polynomial 80, [206, 65, 36, 57, 40, 165, 144], ⟨areaIndex (2,1,6), true, (101091/1000000)⟩⟩, ⟨.polynomial 81, [21, 15, 194, 163, 24, 53, 145], ⟨areaIndex (6,8,9), true, (13659/125000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (6,8,9), true, (13659/125000)⟩, ⟨areaIndex (2,1,6), true, (101091/1000000)⟩, ⟨areaIndex (4,6,8), true, (172303/1000000)⟩, ⟨areaIndex (4,1,7), true, (34837/250000)⟩, ⟨areaIndex (3,4,7), true, (125047/1000000)⟩, ⟨areaIndex (0,4,7), true, (150929/1000000)⟩, ⟨areaIndex (4,1,6), true, (66291/500000)⟩, ⟨areaIndex (3,6,7), true, (168203/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [20, 49, 171, 155, 173, 19, 131], ⟨areaIndex (3,7,9), true, (53/250)⟩⟩, ⟨.polynomial 38, [58, 199, 11], ⟨areaIndex (0,2,4), true, (167383/500000)⟩⟩, ⟨.polynomial 41, [26, 50, 9], ⟨areaIndex (0,3,7), true, (387501/1000000)⟩⟩, ⟨.polynomial 42, [201, 193, 5], ⟨areaIndex (0,4,8), true, (358303/1000000)⟩⟩, ⟨.polynomial 82, [194, 20, 4], ⟨areaIndex (0,8,9), true, (40171/125000)⟩⟩, ⟨.polynomial 43, [13, 185, 174], ⟨areaIndex (2,3,5), true, (412903/1000000)⟩⟩, ⟨.polynomial 44, [18, 186, 166], ⟨areaIndex (2,4,5), true, (16897/50000)⟩⟩, ⟨.polynomial 45, [176, 14, 160], ⟨areaIndex (3,5,6), true, (354203/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,5,6), true, (354203/1000000)⟩, ⟨areaIndex (2,4,5), true, (16897/50000)⟩, ⟨areaIndex (2,3,5), true, (412903/1000000)⟩, ⟨areaIndex (0,8,9), true, (40171/125000)⟩, ⟨areaIndex (0,4,8), true, (358303/1000000)⟩, ⟨areaIndex (0,3,7), true, (387501/1000000)⟩, ⟨areaIndex (0,2,4), true, (167383/500000)⟩, ⟨areaIndex (3,7,9), true, (53/250)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [177, 7, 27], ⟨areaIndex (3,5,9), true, (401279/1000000)⟩⟩, ⟨.polynomial 47, [169, 12, 59], ⟨areaIndex (4,5,1), true, (189891/500000)⟩⟩, ⟨.polynomial 83, [170, 165, 29], ⟨areaIndex (4,5,9), true, (282279/1000000)⟩⟩, ⟨.polynomial 84, [52, 71], ⟨areaIndex (0,2,8), true, (60333/500000)⟩⟩, ⟨.polynomial 85, [2, 67], ⟨areaIndex (5,1,6), true, (215703/1000000)⟩⟩, ⟨.polynomial 49, [7, 152], ⟨areaIndex (2,3,4), true, (26881/200000)⟩⟩, ⟨.polynomial 86, [6, 69], ⟨areaIndex (3,4,6), true, (8047/40000)⟩⟩, ⟨.polynomial 50, [1], ⟨areaIndex (2,3,1), true, (26881/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,1), true, (26881/200000)⟩, ⟨areaIndex (3,4,6), true, (8047/40000)⟩, ⟨areaIndex (2,3,4), true, (26881/200000)⟩, ⟨areaIndex (5,1,6), true, (215703/1000000)⟩, ⟨areaIndex (0,2,8), true, (60333/500000)⟩, ⟨areaIndex (4,5,9), true, (282279/1000000)⟩, ⟨areaIndex (4,5,1), true, (189891/500000)⟩, ⟨areaIndex (3,5,9), true, (401279/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [6], ⟨areaIndex (3,4,1), false, (310109/500000)⟩⟩, ⟨.polynomial 53, [37], ⟨areaIndex (3,5,1), false, (435347/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [166, 199, 29, 75, 43, 204, 40], ⟨areaIndex (3,6,8), true, (98033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [165, 11, 30, 43, 165], ⟨areaIndex (0,3,6), false, (323353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [166, 12, 31, 44, 16, 192, 179], ⟨areaIndex (4,6,8), true, (50053/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [167, 13, 32, 45, 213, 54, 175], ⟨areaIndex (1,6,9), true, (17759/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [168, 191, 73, 19, 18, 194, 181], ⟨areaIndex (4,7,8), true, (121149/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [159, 23, 198, 37, 229, 50, 215], ⟨areaIndex (0,1,6), true, (47463/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,1,6), true, (47463/500000)⟩, ⟨areaIndex (4,7,8), true, (121149/1000000)⟩, ⟨areaIndex (1,6,9), true, (17759/125000)⟩, ⟨areaIndex (4,6,8), true, (50053/250000)⟩, ⟨areaIndex (0,3,6), false, (323353/1000000)⟩, ⟨areaIndex (3,6,8), true, (98033/1000000)⟩, ⟨areaIndex (3,5,1), false, (435347/500000)⟩, ⟨areaIndex (3,4,1), false, (310109/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 30, 191, 9, 232, 22, 230], ⟨areaIndex (0,2,6), true, (32313/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [8, 31, 192, 10, 45, 7], ⟨areaIndex (3,5,6), false, (267311/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [9, 32, 193, 11, 17, 15, 180], ⟨areaIndex (5,6,9), true, (187281/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [9, 14, 194, 19, 173, 45], ⟨areaIndex (0,5,6), false, (76467/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [10, 15, 195, 20, 10], ⟨areaIndex (5,1,6), false, (423491/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [3, 182, 36, 198, 175, 9], ⟨areaIndex (0,3,7), false, (627803/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 183, 37, 199, 233, 41], ⟨areaIndex (0,5,7), true, (15533/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [5, 184, 38, 200, 202, 18], ⟨areaIndex (5,1,7), true, (158247/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (5,1,7), true, (158247/1000000)⟩, ⟨areaIndex (0,5,7), true, (15533/100000)⟩, ⟨areaIndex (0,3,7), false, (627803/1000000)⟩, ⟨areaIndex (5,1,6), false, (423491/1000000)⟩, ⟨areaIndex (0,5,6), false, (76467/200000)⟩, ⟨areaIndex (5,6,9), true, (187281/1000000)⟩, ⟨areaIndex (3,5,6), false, (267311/500000)⟩, ⟨areaIndex (0,2,6), true, (32313/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [6, 185, 39, 201, 23, 5], ⟨areaIndex (5,7,9), true, (51191/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [7, 186, 40, 202, 66, 187, 11], ⟨areaIndex (1,7,9), true, (69573/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,7, false⟩, [166, 12, 198, 201, 38, 37, 189], ⟨areaIndex (4,6,7), true, (21169/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [166, 3, 38, 195, 233, 46, 11], ⟨areaIndex (0,6,7), true, (59479/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [166, 3, 191, 196, 32, 231, 31], ⟨areaIndex (0,7,8), true, (80243/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [167, 4, 192, 197, 43, 24, 15], ⟨areaIndex (1,6,7), true, (75237/500000)⟩⟩, ⟨.polynomial 57, [13, 49, 219], ⟨areaIndex (0,2,5), true, (421191/1000000)⟩⟩, ⟨.polynomial 59, [44, 8, 199], ⟨areaIndex (0,4,5), true, (399259/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,4,5), true, (399259/1000000)⟩, ⟨areaIndex (0,2,5), true, (421191/1000000)⟩, ⟨areaIndex (1,6,7), true, (75237/500000)⟩, ⟨areaIndex (0,7,8), true, (80243/200000)⟩, ⟨areaIndex (0,6,7), true, (59479/500000)⟩, ⟨areaIndex (4,6,7), true, (21169/200000)⟩, ⟨areaIndex (1,7,9), true, (69573/500000)⟩, ⟨areaIndex (5,7,9), true, (51191/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [238, 230, 19], ⟨areaIndex (0,4,8), true, (96553/250000)⟩⟩, ⟨.polynomial 63, [42, 217, 3], ⟨areaIndex (2,1,7), true, (68913/200000)⟩⟩, ⟨.polynomial 87, [27, 209, 48], ⟨areaIndex (3,4,1), true, (426757/1000000)⟩⟩, ⟨.polynomial 65, [212, 42, 10], ⟨areaIndex (3,5,9), true, (203691/500000)⟩⟩, ⟨.polynomial 66, [211, 208, 22], ⟨areaIndex (3,1,9), true, (41009/125000)⟩⟩, ⟨.polynomial 0, [205, 48, 13], ⟨areaIndex (4,5,1), true, (78119/200000)⟩⟩, ⟨.polynomial 67, [206, 11, 199], ⟨areaIndex (4,5,6), true, (58369/200000)⟩⟩, ⟨.polynomial 1, [255, 65, 253, 250, 195], ⟨areaIndex (0,3,1), true, (108109/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,1), true, (108109/1000000)⟩, ⟨areaIndex (4,5,6), true, (58369/200000)⟩, ⟨areaIndex (4,5,1), true, (78119/200000)⟩, ⟨areaIndex (3,1,9), true, (41009/125000)⟩, ⟨areaIndex (3,5,9), true, (203691/500000)⟩, ⟨areaIndex (3,4,1), true, (426757/1000000)⟩, ⟨areaIndex (2,1,7), true, (68913/200000)⟩, ⟨areaIndex (0,4,8), true, (96553/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 69, [254, 243, 36, 66, 196], ⟨areaIndex (0,1,8), true, (28111/250000)⟩⟩, ⟨.polynomial 70, [9, 25, 247, 67, 21], ⟨areaIndex (0,4,1), true, (125423/1000000)⟩⟩, ⟨.polynomial 6, [258, 72, 253, 236, 191], ⟨areaIndex (0,3,8), true, (50137/500000)⟩⟩, ⟨.polynomial 8, [35, 73, 237, 222, 192], ⟨areaIndex (3,1,8), true, (26689/250000)⟩⟩, ⟨.polynomial 71, [72, 0, 224, 223, 35], ⟨areaIndex (3,5,8), true, (1579/12500)⟩⟩, ⟨.polynomial 13, [256, 207, 71, 9, 35], ⟨areaIndex (0,5,9), true, (124707/1000000)⟩⟩, ⟨.polynomial 88, [23, 1, 249, 223, 200], ⟨areaIndex (5,7,8), true, (48011/500000)⟩⟩, ⟨.polynomial 72, [226, 214, 2, 9, 184], ⟨areaIndex (3,4,5), true, (67841/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,5), true, (67841/500000)⟩, ⟨areaIndex (5,7,8), true, (48011/500000)⟩, ⟨areaIndex (0,5,9), true, (124707/1000000)⟩, ⟨areaIndex (3,5,8), true, (1579/12500)⟩, ⟨areaIndex (3,1,8), true, (26689/250000)⟩, ⟨areaIndex (0,3,8), true, (50137/500000)⟩, ⟨areaIndex (0,4,1), true, (125423/1000000)⟩, ⟨areaIndex (0,1,8), true, (28111/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 89, [225, 29, 12, 209, 30], ⟨areaIndex (5,7,9), true, (25861/250000)⟩⟩, ⟨.polynomial 18, [9, 211, 249, 228, 189], ⟨areaIndex (0,5,1), true, (10811/100000)⟩⟩, ⟨.polynomial 90, [69, 225, 34, 50, 29], ⟨areaIndex (0,3,6), true, (61541/500000)⟩⟩, ⟨.polynomial 74, [3, 35, 13, 0, 230, 257, 42], ⟨areaIndex (0,5,6), true, (202343/1000000)⟩⟩, ⟨.polynomial 75, [214, 1, 15, 0, 16, 36, 42], ⟨areaIndex (0,6,9), true, (66901/500000)⟩⟩, ⟨.polynomial 76, [215, 10, 16, 256, 17, 12, 43], ⟨areaIndex (0,8,9), true, (64963/200000)⟩⟩, ⟨.polynomial 91, [22, 248, 21, 56, 133, 134, 205], ⟨areaIndex (2,3,4), true, (38391/250000)⟩⟩, ⟨.polynomial 22, [13, 55, 39, 7, 261, 234, 209], ⟨areaIndex (4,1,6), true, (17377/125000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,1,6), true, (17377/125000)⟩, ⟨areaIndex (2,3,4), true, (38391/250000)⟩, ⟨areaIndex (0,8,9), true, (64963/200000)⟩, ⟨areaIndex (0,6,9), true, (66901/500000)⟩, ⟨areaIndex (0,5,6), true, (202343/1000000)⟩, ⟨areaIndex (0,3,6), true, (61541/500000)⟩, ⟨areaIndex (0,5,1), true, (10811/100000)⟩, ⟨areaIndex (5,7,9), true, (25861/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 78, [247, 233, 67, 58, 22, 8, 46], ⟨areaIndex (2,4,7), true, (41277/250000)⟩⟩, ⟨.polynomial 24, [25, 232, 18, 17, 263, 236, 48], ⟨areaIndex (0,5,6), true, (107401/500000)⟩⟩, ⟨.polynomial 25, [59, 233, 19, 50, 247, 23, 48], ⟨areaIndex (2,4,6), true, (126729/1000000)⟩⟩, ⟨.polynomial 79, [27, 48, 226, 8, 26, 59, 210], ⟨areaIndex (3,4,6), true, (53447/250000)⟩⟩, ⟨.polynomial 26, [62, 71, 237, 251, 248, 25, 199], ⟨areaIndex (2,3,7), true, (59373/250000)⟩⟩, ⟨.polynomial 27, [61, 72, 222, 26, 238, 5, 200], ⟨areaIndex (3,6,7), true, (177167/1000000)⟩⟩, ⟨.polynomial 29, [224, 2, 25, 23, 26, 6, 52], ⟨areaIndex (4,6,9), true, (197843/1000000)⟩⟩, ⟨.polynomial 30, [266, 226, 9, 231, 17, 48, 199], ⟨areaIndex (0,4,7), true, (19397/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,4,7), true, (19397/125000)⟩, ⟨areaIndex (4,6,9), true, (197843/1000000)⟩, ⟨areaIndex (3,6,7), true, (177167/1000000)⟩, ⟨areaIndex (2,3,7), true, (59373/250000)⟩, ⟨areaIndex (3,4,6), true, (53447/250000)⟩, ⟨areaIndex (2,4,6), true, (126729/1000000)⟩, ⟨areaIndex (0,5,6), true, (107401/500000)⟩, ⟨areaIndex (2,4,7), true, (41277/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 31, [243, 49, 20, 232, 19, 75, 201], ⟨areaIndex (3,4,7), true, (33243/250000)⟩⟩, ⟨.polynomial 32, [244, 228, 227, 0, 28, 233, 206], ⟨areaIndex (4,1,7), true, (142657/1000000)⟩⟩, ⟨.polynomial 80, [282, 61, 68, 50, 35, 241, 220], ⟨areaIndex (2,1,6), true, (22459/200000)⟩⟩, ⟨.polynomial 81, [22, 14, 270, 239, 24, 48, 221], ⟨areaIndex (6,8,9), true, (22869/200000)⟩⟩, ⟨.polynomial 37, [20, 42, 247, 231, 33, 19, 207], ⟨areaIndex (3,7,9), true, (221631/1000000)⟩⟩, ⟨.polynomial 92, [149, 38, 223], ⟨areaIndex (2,3,5), false, (44019/62500)⟩⟩, ⟨.polynomial 38, [53, 276, 11], ⟨areaIndex (0,2,4), true, (348981/1000000)⟩⟩, ⟨.polynomial 41, [20, 43, 9], ⟨areaIndex (0,3,7), true, (419207/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,7), true, (419207/1000000)⟩, ⟨areaIndex (0,2,4), true, (348981/1000000)⟩, ⟨areaIndex (2,3,5), false, (44019/62500)⟩, ⟨areaIndex (3,7,9), true, (221631/1000000)⟩, ⟨areaIndex (6,8,9), true, (22869/200000)⟩, ⟨areaIndex (2,1,6), true, (22459/200000)⟩, ⟨areaIndex (4,1,7), true, (142657/1000000)⟩, ⟨areaIndex (3,4,7), true, (33243/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 82, [270, 19, 4], ⟨areaIndex (0,8,9), true, (341147/1000000)⟩⟩, ⟨.polynomial 43, [12, 261, 250], ⟨areaIndex (2,3,5), true, (105873/250000)⟩⟩, ⟨.polynomial 44, [17, 262, 242], ⟨areaIndex (2,4,5), true, (87777/250000)⟩⟩, ⟨.polynomial 93, [15, 250, 19], ⟨areaIndex (3,4,1), true, (111451/250000)⟩⟩, ⟨.polynomial 45, [253, 14, 237], ⟨areaIndex (3,5,6), true, (363167/1000000)⟩⟩, ⟨.polynomial 46, [254, 8, 28], ⟨areaIndex (3,5,9), true, (16723/40000)⟩⟩, ⟨.polynomial 47, [246, 12, 54], ⟨areaIndex (4,5,1), true, (24619/62500)⟩⟩, ⟨.polynomial 83, [247, 242, 30], ⟨areaIndex (4,5,9), true, (72361/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (4,5,9), true, (72361/250000)⟩, ⟨areaIndex (4,5,1), true, (24619/62500)⟩, ⟨areaIndex (3,5,9), true, (16723/40000)⟩, ⟨areaIndex (3,5,6), true, (363167/1000000)⟩, ⟨areaIndex (3,4,1), true, (111451/250000)⟩, ⟨areaIndex (2,4,5), true, (87777/250000)⟩, ⟨areaIndex (2,3,5), true, (105873/250000)⟩, ⟨areaIndex (0,8,9), true, (341147/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 94, [41, 62], ⟨areaIndex (3,4,5), true, (69663/500000)⟩⟩, ⟨.polynomial 50, [26], ⟨areaIndex (2,3,1), true, (38391/250000)⟩⟩, ⟨.polynomial 52, [3], ⟨areaIndex (3,4,1), false, (37881/62500)⟩⟩, ⟨.polynomial 52, [7], ⟨areaIndex (4,5,1), false, (138549/250000)⟩⟩, ⟨.polynomial 53, [3], ⟨areaIndex (3,5,1), false, (430337/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [241, 274, 27, 68, 42, 279, 40], ⟨areaIndex (3,6,8), true, (100221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [240, 9, 28, 35, 53, 266, 253], ⟨areaIndex (4,6,8), true, (214489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [241, 10, 29, 36, 287, 50, 249], ⟨areaIndex (1,6,9), true, (9413/62500)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (1,6,9), true, (9413/62500)⟩, ⟨areaIndex (4,6,8), true, (214489/1000000)⟩, ⟨areaIndex (3,6,8), true, (100221/1000000)⟩, ⟨areaIndex (3,5,1), false, (430337/500000)⟩, ⟨areaIndex (4,5,1), false, (138549/250000)⟩, ⟨areaIndex (3,4,1), false, (37881/62500)⟩, ⟨areaIndex (2,3,1), true, (38391/250000)⟩, ⟨areaIndex (3,4,5), true, (69663/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [242, 265, 65, 16, 55, 268, 255], ⟨areaIndex (4,7,8), true, (124111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [67, 27, 61, 38, 39, 268, 65], ⟨areaIndex (5,1,6), true, (45791/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [241, 43, 61, 67, 306, 16, 284], ⟨areaIndex (2,3,7), true, (122141/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [237, 28, 274, 32, 305, 49, 291], ⟨areaIndex (0,1,6), true, (2411/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 36, 267, 32, 308, 21, 306], ⟨areaIndex (0,2,6), true, (132277/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [10, 37, 268, 33, 10], ⟨areaIndex (3,4,6), false, (1169/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 38, 269, 34, 13, 9], ⟨areaIndex (3,5,6), false, (509827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 39, 270, 35, 176, 11], ⟨areaIndex (4,5,6), false, (412233/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,5,6), false, (412233/1000000)⟩, ⟨areaIndex (3,5,6), false, (509827/1000000)⟩, ⟨areaIndex (3,4,6), false, (1169/3125)⟩, ⟨areaIndex (0,2,6), true, (132277/1000000)⟩, ⟨areaIndex (0,1,6), true, (2411/25000)⟩, ⟨areaIndex (2,3,7), true, (122141/500000)⟩, ⟨areaIndex (5,1,6), true, (45791/200000)⟩, ⟨areaIndex (4,7,8), true, (124111/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [13, 40, 271, 36, 18, 16, 258], ⟨areaIndex (5,6,9), true, (98851/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [12, 7, 272, 20, 251, 47], ⟨areaIndex (0,5,6), false, (14653/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [13, 8, 273, 21, 13], ⟨areaIndex (5,1,6), false, (404507/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 260, 37, 276, 310, 41], ⟨areaIndex (0,5,7), true, (82889/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [5, 261, 38, 277, 5], ⟨areaIndex (3,6,7), false, (323827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [6, 262, 39, 278, 25, 17, 45], ⟨areaIndex (4,1,7), false, (24533/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 263, 40, 279, 281, 12], ⟨areaIndex (5,1,7), true, (4209/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [8, 264, 41, 280, 25, 6], ⟨areaIndex (5,7,9), true, (56163/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (5,7,9), true, (56163/500000)⟩, ⟨areaIndex (5,1,7), true, (4209/25000)⟩, ⟨areaIndex (4,1,7), false, (24533/100000)⟩, ⟨areaIndex (3,6,7), false, (323827/1000000)⟩, ⟨areaIndex (0,5,7), true, (82889/500000)⟩, ⟨areaIndex (5,1,6), false, (404507/1000000)⟩, ⟨areaIndex (0,5,6), false, (14653/40000)⟩, ⟨areaIndex (5,6,9), true, (98851/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [9, 265, 42, 281, 67, 266, 16], ⟨areaIndex (1,7,9), true, (146389/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,7, false⟩, [245, 17, 277, 280, 40, 39, 268], ⟨areaIndex (4,6,7), true, (108417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 3, 40, 274, 312, 48, 14], ⟨areaIndex (0,6,7), true, (12493/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [245, 3, 270, 275, 51, 17, 19], ⟨areaIndex (1,6,7), true, (158631/1000000)⟩⟩, ⟨.polynomial 57, [15, 50, 297], ⟨areaIndex (0,2,5), true, (440079/1000000)⟩⟩, ⟨.polynomial 95, [58, 51, 32], ⟨areaIndex (0,3,5), true, (701051/1000000)⟩⟩, ⟨.polynomial 59, [46, 10, 278], ⟨areaIndex (0,4,5), true, (206977/500000)⟩⟩, ⟨.polynomial 60, [317, 309, 24], ⟨areaIndex (0,4,8), true, (400489/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,4,8), true, (400489/1000000)⟩, ⟨areaIndex (0,4,5), true, (206977/500000)⟩, ⟨areaIndex (0,3,5), true, (701051/1000000)⟩, ⟨areaIndex (0,2,5), true, (440079/1000000)⟩, ⟨areaIndex (1,6,7), true, (158631/1000000)⟩, ⟨areaIndex (0,6,7), true, (12493/100000)⟩, ⟨areaIndex (4,6,7), true, (108417/1000000)⟩, ⟨areaIndex (1,7,9), true, (146389/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 61, [21, 300, 289], ⟨areaIndex (2,3,5), true, (215141/500000)⟩⟩, ⟨.polynomial 63, [46, 297, 5], ⟨areaIndex (2,1,7), true, (181963/500000)⟩⟩, ⟨.polynomial 65, [291, 45, 10], ⟨areaIndex (3,5,9), true, (426957/1000000)⟩⟩, ⟨.polynomial 96, [290, 53, 7], ⟨areaIndex (3,1,7), true, (214399/500000)⟩⟩, ⟨.polynomial 66, [291, 288, 28], ⟨areaIndex (3,1,9), true, (10519/31250)⟩⟩, ⟨.polynomial 0, [285, 51, 14], ⟨areaIndex (4,5,1), true, (404017/1000000)⟩⟩, ⟨.polynomial 67, [286, 12, 279], ⟨areaIndex (4,5,6), true, (294417/1000000)⟩⟩, ⟨.polynomial 1, [335, 69, 333, 9, 275], ⟨areaIndex (0,3,1), true, (5453/50000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,3,1), true, (5453/50000)⟩, ⟨areaIndex (4,5,6), true, (294417/1000000)⟩, ⟨areaIndex (4,5,1), true, (404017/1000000)⟩, ⟨areaIndex (3,1,9), true, (10519/31250)⟩, ⟨areaIndex (3,1,7), true, (214399/500000)⟩, ⟨areaIndex (3,5,9), true, (426957/1000000)⟩, ⟨areaIndex (2,1,7), true, (181963/500000)⟩, ⟨areaIndex (2,3,5), true, (215141/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 70, [9, 28, 326, 70, 22], ⟨areaIndex (0,4,1), true, (5457/40000)⟩⟩, ⟨.polynomial 6, [337, 76, 11, 315, 51], ⟨areaIndex (0,3,8), true, (437/4000)⟩⟩, ⟨.polynomial 8, [40, 77, 316, 301, 52], ⟨areaIndex (3,1,8), true, (119181/1000000)⟩⟩, ⟨.polynomial 71, [42, 0, 303, 302, 40], ⟨areaIndex (3,5,8), true, (33471/250000)⟩⟩, ⟨.polynomial 97, [14, 285, 66, 301, 29], ⟨areaIndex (0,5,7), true, (33413/200000)⟩⟩, ⟨.polynomial 72, [304, 292, 1, 7, 262], ⟨areaIndex (3,4,5), true, (141343/1000000)⟩⟩, ⟨.polynomial 18, [6, 288, 326, 305, 266], ⟨areaIndex (0,5,1), true, (54119/500000)⟩⟩, ⟨.polynomial 90, [69, 302, 35, 50, 28], ⟨areaIndex (0,3,6), true, (4249/31250)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,3,6), true, (4249/31250)⟩, ⟨areaIndex (0,5,1), true, (54119/500000)⟩, ⟨areaIndex (3,4,5), true, (141343/1000000)⟩, ⟨areaIndex (0,5,7), true, (33413/200000)⟩, ⟨areaIndex (3,5,8), true, (33471/250000)⟩, ⟨areaIndex (3,1,8), true, (119181/1000000)⟩, ⟨areaIndex (0,3,8), true, (437/4000)⟩, ⟨areaIndex (0,4,1), true, (5457/40000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 98, [305, 20, 12, 289, 27], ⟨areaIndex (5,1,7), true, (168703/1000000)⟩⟩, ⟨.polynomial 99, [297, 24, 292, 0, 27], ⟨areaIndex (5,7,9), true, (23889/200000)⟩⟩, ⟨.polynomial 74, [4, 38, 12, 2, 309, 336, 47], ⟨areaIndex (0,5,6), true, (54903/250000)⟩⟩, ⟨.polynomial 75, [293, 3, 14, 0, 16, 39, 46], ⟨areaIndex (0,6,9), true, (148423/1000000)⟩⟩, ⟨.polynomial 91, [21, 326, 20, 19, 211, 212, 283], ⟨areaIndex (2,3,4), true, (16979/100000)⟩⟩, ⟨.polynomial 22, [12, 56, 41, 7, 339, 312, 287], ⟨areaIndex (4,1,6), true, (72857/500000)⟩⟩, ⟨.polynomial 78, [325, 311, 68, 21, 20, 8, 49], ⟨areaIndex (2,4,7), true, (35389/200000)⟩⟩, ⟨.polynomial 24, [24, 310, 16, 15, 341, 314, 52], ⟨areaIndex (0,5,6), true, (111491/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,5,6), true, (111491/500000)⟩, ⟨areaIndex (2,4,7), true, (35389/200000)⟩, ⟨areaIndex (4,1,6), true, (72857/500000)⟩, ⟨areaIndex (2,3,4), true, (16979/100000)⟩, ⟨areaIndex (0,6,9), true, (148423/1000000)⟩, ⟨areaIndex (0,5,6), true, (54903/250000)⟩, ⟨areaIndex (5,7,9), true, (23889/200000)⟩, ⟨areaIndex (5,1,7), true, (168703/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 25, [61, 311, 17, 54, 325, 60, 51], ⟨areaIndex (2,4,6), true, (1733/12500)⟩⟩, ⟨.polynomial 79, [26, 51, 304, 9, 25, 60, 288], ⟨areaIndex (3,4,6), true, (113849/500000)⟩⟩, ⟨.polynomial 27, [61, 72, 299, 62, 315, 4, 54], ⟨areaIndex (3,6,7), true, (96373/500000)⟩⟩, ⟨.polynomial 29, [301, 1, 22, 20, 24, 5, 54], ⟨areaIndex (4,6,9), true, (106017/500000)⟩⟩, ⟨.polynomial 100, [13, 303, 302, 76, 340, 308, 38], ⟨areaIndex (0,5,9), true, (135109/1000000)⟩⟩, ⟨.polynomial 30, [344, 304, 68, 309, 0, 52, 277], ⟨areaIndex (0,4,7), true, (79833/500000)⟩⟩, ⟨.polynomial 31, [321, 53, 19, 310, 18, 76, 279], ⟨areaIndex (3,4,7), true, (69291/500000)⟩⟩, ⟨.polynomial 32, [322, 306, 305, 0, 26, 311, 41], ⟨areaIndex (3,5,9), true, (443217/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,5,9), true, (443217/1000000)⟩, ⟨areaIndex (3,4,7), true, (69291/500000)⟩, ⟨areaIndex (0,4,7), true, (79833/500000)⟩, ⟨areaIndex (0,5,9), true, (135109/1000000)⟩, ⟨areaIndex (4,6,9), true, (106017/500000)⟩, ⟨areaIndex (3,6,7), true, (96373/500000)⟩, ⟨areaIndex (3,4,6), true, (113849/500000)⟩, ⟨areaIndex (2,4,6), true, (1733/12500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 32, [323, 307, 306, 1, 27, 312, 285], ⟨areaIndex (4,1,7), true, (36101/250000)⟩⟩, ⟨.polynomial 35, [69, 306, 11, 322, 320, 313, 51], ⟨areaIndex (5,1,7), true, (170177/1000000)⟩⟩, ⟨.polynomial 37, [20, 41, 325, 309, 70, 16, 62], ⟨areaIndex (3,7,9), true, (249879/1000000)⟩⟩, ⟨.polynomial 92, [227, 38, 301], ⟨areaIndex (2,3,5), false, (85677/125000)⟩⟩, ⟨.polynomial 39, [20, 354, 10], ⟨areaIndex (0,3,4), true, (228333/500000)⟩⟩, ⟨.polynomial 101, [21, 13, 72], ⟨areaIndex (0,3,5), true, (722117/1000000)⟩⟩, ⟨.polynomial 41, [22, 43, 11], ⟨areaIndex (0,3,7), true, (113411/250000)⟩⟩, ⟨.polynomial 102, [23, 19, 323], ⟨areaIndex (0,3,9), true, (377391/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,3,9), true, (377391/1000000)⟩, ⟨areaIndex (0,3,7), true, (113411/250000)⟩, ⟨areaIndex (0,3,5), true, (722117/1000000)⟩, ⟨areaIndex (0,3,4), true, (228333/500000)⟩, ⟨areaIndex (2,3,5), false, (85677/125000)⟩, ⟨areaIndex (3,7,9), true, (249879/1000000)⟩, ⟨areaIndex (5,1,7), true, (170177/1000000)⟩, ⟨areaIndex (4,1,7), true, (36101/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 44, [17, 340, 320], ⟨areaIndex (2,4,5), true, (72589/200000)⟩⟩, ⟨.polynomial 93, [15, 328, 19], ⟨areaIndex (3,4,1), true, (116603/250000)⟩⟩, ⟨.polynomial 103, [69, 10, 232], ⟨areaIndex (3,1,9), false, (666457/1000000)⟩⟩, ⟨.polynomial 45, [332, 16, 316], ⟨areaIndex (3,5,6), true, (189373/500000)⟩⟩, ⟨.polynomial 46, [333, 9, 26], ⟨areaIndex (3,5,9), true, (115581/250000)⟩⟩, ⟨.polynomial 104, [332, 18, 49], ⟨areaIndex (3,1,7), true, (444377/1000000)⟩⟩, ⟨.polynomial 47, [326, 13, 12], ⟨areaIndex (4,5,1), true, (407581/1000000)⟩⟩, ⟨.polynomial 83, [327, 322, 29], ⟨areaIndex (4,5,9), true, (61089/200000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (4,5,9), true, (61089/200000)⟩, ⟨areaIndex (4,5,1), true, (407581/1000000)⟩, ⟨areaIndex (3,1,7), true, (444377/1000000)⟩, ⟨areaIndex (3,5,9), true, (115581/250000)⟩, ⟨areaIndex (3,5,6), true, (189373/500000)⟩, ⟨areaIndex (3,1,9), false, (666457/1000000)⟩, ⟨areaIndex (3,4,1), true, (116603/250000)⟩, ⟨areaIndex (2,4,5), true, (72589/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 85, [1, 64], ⟨areaIndex (5,1,6), true, (12167/50000)⟩⟩, ⟨.polynomial 94, [42, 66], ⟨areaIndex (3,4,5), true, (147689/1000000)⟩⟩, ⟨.polynomial 50, [29], ⟨areaIndex (2,3,1), true, (16979/100000)⟩⟩, ⟨.polynomial 52, [4], ⟨areaIndex (3,4,1), false, (592419/1000000)⟩⟩, ⟨.polynomial 52, [10], ⟨areaIndex (4,5,1), false, (133397/250000)⟩⟩, ⟨.polynomial 53, [3], ⟨areaIndex (3,5,1), false, (852311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [322, 355, 30, 73, 44, 360, 42], ⟨areaIndex (3,6,8), true, (103027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [321, 11, 31, 39, 321], ⟨areaIndex (0,3,6), false, (274767/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,3,6), false, (274767/1000000)⟩, ⟨areaIndex (3,6,8), true, (103027/1000000)⟩, ⟨areaIndex (3,5,1), false, (852311/1000000)⟩, ⟨areaIndex (4,5,1), false, (133397/250000)⟩, ⟨areaIndex (3,4,1), false, (592419/1000000)⟩, ⟨areaIndex (2,3,1), true, (16979/100000)⟩, ⟨areaIndex (3,4,5), true, (147689/1000000)⟩, ⟨areaIndex (5,1,6), true, (12167/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [322, 12, 32, 40, 56, 348, 335], ⟨areaIndex (4,6,8), true, (22587/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [323, 13, 33, 41, 369, 52, 331], ⟨areaIndex (1,6,9), true, (77487/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [324, 347, 45, 19, 58, 350, 337], ⟨areaIndex (4,7,8), true, (201/1600)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [317, 31, 354, 34, 385, 50, 371], ⟨areaIndex (0,1,6), true, (97607/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [8, 38, 347, 34, 10, 6], ⟨areaIndex (3,5,6), false, (48569/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [9, 39, 348, 35, 16, 13, 335], ⟨areaIndex (5,6,9), true, (21719/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [8, 13, 349, 18, 328, 47], ⟨areaIndex (0,5,6), false, (68653/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [9, 14, 350, 19, 9], ⟨areaIndex (5,1,6), false, (76113/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (5,1,6), false, (76113/200000)⟩, ⟨areaIndex (0,5,6), false, (68653/200000)⟩, ⟨areaIndex (5,6,9), true, (21719/100000)⟩, ⟨areaIndex (3,5,6), false, (48569/100000)⟩, ⟨areaIndex (0,1,6), true, (97607/1000000)⟩, ⟨areaIndex (4,7,8), true, (201/1600)⟩, ⟨areaIndex (1,6,9), true, (77487/500000)⟩, ⟨areaIndex (4,6,8), true, (22587/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [3, 337, 37, 353, 330, 8], ⟨areaIndex (0,3,7), false, (118689/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 338, 38, 354, 27, 41], ⟨areaIndex (0,5,7), true, (180967/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [5, 339, 39, 355, 5], ⟨areaIndex (3,6,7), false, (29969/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [6, 340, 40, 356, 25, 14, 45], ⟨areaIndex (4,1,7), false, (42407/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 341, 41, 357, 359, 19], ⟨areaIndex (5,1,7), true, (89741/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [8, 342, 42, 358, 24, 7], ⟨areaIndex (5,7,9), true, (130113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [9, 343, 43, 359, 65, 344, 12], ⟨areaIndex (1,7,9), true, (18939/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,7, false⟩, [28, 13, 355, 358, 40, 38, 346], ⟨areaIndex (4,6,7), true, (27693/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (4,6,7), true, (27693/250000)⟩, ⟨areaIndex (1,7,9), true, (18939/125000)⟩, ⟨areaIndex (5,7,9), true, (130113/1000000)⟩, ⟨areaIndex (5,1,7), true, (89741/500000)⟩, ⟨areaIndex (4,1,7), false, (42407/200000)⟩, ⟨areaIndex (3,6,7), false, (29969/100000)⟩, ⟨areaIndex (0,5,7), true, (180967/1000000)⟩, ⟨areaIndex (0,3,7), false, (118689/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [322, 2, 347, 352, 35, 34, 32], ⟨areaIndex (0,3,7), true, (232709/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [323, 3, 348, 353, 51, 24, 15], ⟨areaIndex (1,6,7), true, (41591/250000)⟩⟩, ⟨.polynomial 105, [1, 8, 363], ⟨areaIndex (0,3,5), true, (147877/200000)⟩⟩, ⟨.polynomial 59, [45, 9, 355], ⟨areaIndex (0,4,5), true, (433633/1000000)⟩⟩, ⟨.polynomial 60, [394, 386, 19], ⟨areaIndex (0,4,8), true, (41187/100000)⟩⟩, ⟨.polynomial 106, [366, 31, 8], ⟨areaIndex (3,5,1), true, (716859/1000000)⟩⟩, ⟨.polynomial 96, [365, 51, 4], ⟨areaIndex (3,1,7), true, (45211/100000)⟩⟩, ⟨.polynomial 66, [366, 363, 21], ⟨areaIndex (3,1,9), true, (170487/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,1,9), true, (170487/500000)⟩, ⟨areaIndex (3,1,7), true, (45211/100000)⟩, ⟨areaIndex (3,5,1), true, (716859/1000000)⟩, ⟨areaIndex (0,4,8), true, (41187/100000)⟩, ⟨areaIndex (0,4,5), true, (433633/1000000)⟩, ⟨areaIndex (0,3,5), true, (147877/200000)⟩, ⟨areaIndex (1,6,7), true, (41591/250000)⟩, ⟨areaIndex (0,3,7), true, (232709/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 0, [360, 47, 11], ⟨areaIndex (4,5,1), true, (208443/500000)⟩⟩, ⟨.polynomial 67, [361, 9, 354], ⟨areaIndex (4,5,6), true, (74193/250000)⟩⟩, ⟨.polynomial 1, [410, 67, 408, 7, 350], ⟨areaIndex (0,3,1), true, (28561/250000)⟩⟩, ⟨.polynomial 70, [7, 23, 401, 68, 20], ⟨areaIndex (0,4,1), true, (152627/1000000)⟩⟩, ⟨.polynomial 8, [33, 72, 390, 6, 48], ⟨areaIndex (3,1,8), true, (130431/1000000)⟩⟩, ⟨.polynomial 71, [35, 0, 377, 7, 33], ⟨areaIndex (3,5,8), true, (145051/1000000)⟩⟩, ⟨.polynomial 72, [8, 365, 0, 5, 335], ⟨areaIndex (3,4,5), true, (6059/40000)⟩⟩, ⟨.polynomial 18, [4, 361, 399, 9, 44], ⟨areaIndex (0,5,1), true, (4639/40000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,5,1), true, (4639/40000)⟩, ⟨areaIndex (3,4,5), true, (6059/40000)⟩, ⟨areaIndex (3,5,8), true, (145051/1000000)⟩, ⟨areaIndex (3,1,8), true, (130431/1000000)⟩, ⟨areaIndex (0,4,1), true, (152627/1000000)⟩, ⟨areaIndex (0,3,1), true, (28561/250000)⟩, ⟨areaIndex (4,5,6), true, (74193/250000)⟩, ⟨areaIndex (4,5,1), true, (208443/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 19, [46, 362, 8, 7, 34], ⟨areaIndex (4,1,9), true, (217671/1000000)⟩⟩, ⟨.polynomial 90, [65, 376, 29, 45, 25], ⟨areaIndex (0,3,6), true, (151631/1000000)⟩⟩, ⟨.polynomial 98, [379, 16, 11, 363, 23], ⟨areaIndex (5,1,7), true, (7677/40000)⟩⟩, ⟨.polynomial 99, [371, 20, 366, 0, 23], ⟨areaIndex (5,7,9), true, (150633/1000000)⟩⟩, ⟨.polynomial 74, [5, 32, 11, 2, 14, 410, 40], ⟨areaIndex (0,5,6), true, (122097/500000)⟩⟩, ⟨.polynomial 107, [60, 3, 14, 411, 62, 33, 41], ⟨areaIndex (0,6,7), true, (130767/1000000)⟩⟩, ⟨.polynomial 22, [10, 50, 34, 7, 412, 16, 360], ⟨areaIndex (4,1,6), true, (79441/500000)⟩⟩, ⟨.polynomial 108, [0, 384, 21, 8, 62, 51, 41], ⟨areaIndex (4,6,7), true, (3471/31250)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (4,6,7), true, (3471/31250)⟩, ⟨areaIndex (4,1,6), true, (79441/500000)⟩, ⟨areaIndex (0,6,7), true, (130767/1000000)⟩, ⟨areaIndex (0,5,6), true, (122097/500000)⟩, ⟨areaIndex (5,7,9), true, (150633/1000000)⟩, ⟨areaIndex (5,1,7), true, (7677/40000)⟩, ⟨areaIndex (0,3,6), true, (151631/1000000)⟩, ⟨areaIndex (4,1,9), true, (217671/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 23, [25, 9, 371, 18, 7, 385, 349], ⟨areaIndex (4,1,7), true, (1459/10000)⟩⟩, ⟨.polynomial 23, [26, 10, 372, 19, 8, 386, 29], ⟨areaIndex (3,5,9), true, (518129/1000000)⟩⟩, ⟨.polynomial 25, [57, 385, 16, 47, 399, 56, 44], ⟨areaIndex (2,4,6), true, (29923/200000)⟩⟩, ⟨.polynomial 79, [23, 44, 378, 9, 22, 55, 362], ⟨areaIndex (3,4,6), true, (122517/500000)⟩⟩, ⟨.polynomial 27, [56, 3, 373, 58, 389, 5, 47], ⟨areaIndex (3,6,7), true, (3321/15625)⟩⟩, ⟨.polynomial 29, [375, 1, 21, 19, 3, 6, 47], ⟨areaIndex (4,6,9), true, (242049/1000000)⟩⟩, ⟨.polynomial 31, [24, 43, 17, 382, 16, 5, 351], ⟨areaIndex (3,4,7), true, (1837/12500)⟩⟩, ⟨.polynomial 32, [25, 378, 377, 0, 23, 383, 356], ⟨areaIndex (4,1,7), true, (148801/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (4,1,7), true, (148801/1000000)⟩, ⟨areaIndex (3,4,7), true, (1837/12500)⟩, ⟨areaIndex (4,6,9), true, (242049/1000000)⟩, ⟨areaIndex (3,6,7), true, (3321/15625)⟩, ⟨areaIndex (3,4,6), true, (122517/500000)⟩, ⟨areaIndex (2,4,6), true, (29923/200000)⟩, ⟨areaIndex (3,5,9), true, (518129/1000000)⟩, ⟨areaIndex (4,1,7), true, (1459/10000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 37, [17, 33, 26, 379, 62, 12, 51], ⟨areaIndex (3,7,9), true, (149811/500000)⟩⟩, ⟨.polynomial 39, [15, 423, 5], ⟨areaIndex (0,3,4), true, (97933/200000)⟩⟩, ⟨.polynomial 101, [372, 16, 13], ⟨areaIndex (3,5,6), false, (48067/100000)⟩⟩, ⟨.polynomial 93, [7, 394, 12], ⟨areaIndex (3,4,1), true, (124229/250000)⟩⟩, ⟨.polynomial 109, [397, 29, 17], ⟨areaIndex (3,5,1), true, (147407/200000)⟩⟩, ⟨.polynomial 45, [398, 8, 382], ⟨areaIndex (3,5,6), true, (24909/62500)⟩⟩, ⟨.polynomial 46, [399, 5, 18], ⟨areaIndex (3,5,9), true, (108651/200000)⟩⟩, ⟨.polynomial 47, [391, 7, 20], ⟨areaIndex (4,5,1), true, (216863/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (4,5,1), true, (216863/500000)⟩, ⟨areaIndex (3,5,9), true, (108651/200000)⟩, ⟨areaIndex (3,5,6), true, (24909/62500)⟩, ⟨areaIndex (3,5,1), true, (147407/200000)⟩, ⟨areaIndex (3,4,1), true, (124229/250000)⟩, ⟨areaIndex (3,5,6), false, (48067/100000)⟩, ⟨areaIndex (0,3,4), true, (97933/200000)⟩, ⟨areaIndex (3,7,9), true, (149811/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 110, [392, 16, 385], ⟨areaIndex (4,5,6), true, (18567/62500)⟩⟩, ⟨.polynomial 83, [393, 388, 21], ⟨areaIndex (4,5,9), true, (336633/1000000)⟩⟩, ⟨.polynomial 94, [1, 7], ⟨areaIndex (3,4,5), true, (9843/62500)⟩⟩, ⟨.polynomial 52, [3], ⟨areaIndex (3,4,1), false, (283137/500000)⟩⟩, ⟨.polynomial 52, [8], ⟨areaIndex (4,5,1), false, (125771/250000)⟩⟩, ⟨.polynomial 53, [2], ⟨areaIndex (3,5,1), false, (52657/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [384, 8, 25, 28, 12, 3], ⟨areaIndex (3,4,6), true, (31237/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [54, 18, 25, 29, 431, 39, 48], ⟨areaIndex (1,6,9), true, (5081/31250)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (1,6,9), true, (5081/31250)⟩, ⟨areaIndex (3,4,6), true, (31237/125000)⟩, ⟨areaIndex (3,5,1), false, (52657/62500)⟩, ⟨areaIndex (4,5,1), false, (125771/250000)⟩, ⟨areaIndex (3,4,1), false, (283137/500000)⟩, ⟨areaIndex (3,4,5), true, (9843/62500)⟩, ⟨areaIndex (4,5,9), true, (336633/1000000)⟩, ⟨areaIndex (4,5,6), true, (18567/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [378, 18, 415, 21, 446, 36, 432], ⟨areaIndex (0,1,6), true, (49663/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [5, 26, 408, 2, 5], ⟨areaIndex (3,4,6), false, (39299/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [6, 27, 409, 3, 7, 4], ⟨areaIndex (3,5,6), false, (220947/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [7, 28, 410, 4, 14, 11], ⟨areaIndex (5,1,6), true, (34753/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [8, 29, 411, 5, 13, 10, 398], ⟨areaIndex (5,6,9), true, (129671/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [7, 1, 412, 15, 391, 37], ⟨areaIndex (0,5,6), false, (310263/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [8, 2, 413, 16, 8], ⟨areaIndex (5,1,6), false, (43871/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [4, 400, 26, 416, 37, 1], ⟨areaIndex (0,6,7), false, (147757/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,6,7), false, (147757/1000000)⟩, ⟨areaIndex (5,1,6), false, (43871/125000)⟩, ⟨areaIndex (0,5,6), false, (310263/1000000)⟩, ⟨areaIndex (5,6,9), true, (129671/500000)⟩, ⟨areaIndex (5,1,6), true, (34753/125000)⟩, ⟨areaIndex (3,5,6), false, (220947/500000)⟩, ⟨areaIndex (3,4,6), false, (39299/125000)⟩, ⟨areaIndex (0,1,6), true, (49663/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [5, 401, 27, 417, 13, 15], ⟨areaIndex (4,5,7), true, (19133/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 402, 28, 418, 20, 5], ⟨areaIndex (5,1,7), true, (106813/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [7, 403, 29, 419, 19, 5], ⟨areaIndex (5,7,9), true, (10557/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,6, true⟩, [8, 404, 30, 420, 418, 4], ⟨areaIndex (1,6,7), false, (45917/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [15, 2, 28, 3, 19, 37], ⟨areaIndex (4,6,7), true, (118079/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [383, 2, 408, 4, 38, 9, 13], ⟨areaIndex (1,6,7), true, (182637/1000000)⟩⟩, ⟨.polynomial 96, [421, 33, 0], ⟨areaIndex (3,1,7), true, (488181/1000000)⟩⟩, ⟨.polynomial 67, [6, 2, 408], ⟨areaIndex (4,5,6), true, (38343/125000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (4,5,6), true, (38343/125000)⟩, ⟨areaIndex (3,1,7), true, (488181/1000000)⟩, ⟨areaIndex (1,6,7), true, (182637/1000000)⟩, ⟨areaIndex (4,6,7), true, (118079/1000000)⟩, ⟨areaIndex (1,6,7), false, (45917/250000)⟩, ⟨areaIndex (5,7,9), true, (10557/62500)⟩, ⟨areaIndex (5,1,7), true, (106813/500000)⟩, ⟨areaIndex (4,5,7), true, (19133/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 111, [0, 32, 7, 41, 19], ⟨areaIndex (4,6,7), true, (6047/50000)⟩⟩, ⟨.polynomial 112, [21, 5, 424, 33, 2], ⟨areaIndex (4,1,6), false, (92351/500000)⟩⟩, ⟨.polynomial 113, [48, 2, 456, 28, 12], ⟨areaIndex (3,4,6), true, (269373/1000000)⟩⟩, ⟨.polynomial 113, [13, 17, 457, 29, 3], ⟨areaIndex (0,3,6), false, (197167/1000000)⟩⟩, ⟨.polynomial 114, [458, 427, 19, 1, 2], ⟨areaIndex (0,3,6), true, (38337/200000)⟩⟩, ⟨.polynomial 114, [1, 3, 459, 428, 20], ⟨areaIndex (3,4,6), false, (139783/500000)⟩⟩, ⟨.polynomial 115, [1, 5, 460, 41, 0], ⟨areaIndex (0,6,7), true, (153627/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,6,7), true, (153627/1000000)⟩, ⟨areaIndex (3,4,6), false, (139783/500000)⟩, ⟨areaIndex (0,3,6), true, (38337/200000)⟩, ⟨areaIndex (0,3,6), false, (197167/1000000)⟩, ⟨areaIndex (3,4,6), true, (269373/1000000)⟩, ⟨areaIndex (4,1,6), false, (92351/500000)⟩, ⟨areaIndex (4,6,7), true, (6047/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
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
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 0) (u := 15) (low := (153627/1000000)) (high := (147757/1000000))
    hstate48 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpppmp
