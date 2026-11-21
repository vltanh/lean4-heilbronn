module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmpp

/-! The scalar contradiction of the AB/EF route Rpmmppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmppmpp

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

def facts : List SFact := [Bracket.fact (9,8,6) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,0) false, Bracket.fact (7,3,9) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,9) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) true, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf15 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,9) false
    exact h
  let tb16 := (Bracket.fact (7,8,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb17 := (Bracket.fact (7,8,1) false) :: tb16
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
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,8,6) false) := by
    apply Bracket.fact_intro (9,8,6) false
    change sarea (W 9) (W 8) (W 6) < 0
    by_contra! hn
    have hc := p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide)
    have hp : 0 < Bracket.eval W (9,8,6) := lt_of_le_of_ne hn hc.symm
    exact p.not_two_in_cap (p.interior 2).2.1 (p.interior 3).2.2.2 3
      ⟨Bracket.read_sound (b := (8,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,9,6)) (sg := true) ht19 (by decide), hp⟩ ⟨Bracket.read_sound (b := (8,4,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,9,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,8,7)) (sg := true) ht19 (by decide)⟩
  let tb20 := (Bracket.fact (9,8,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨458, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (344559557927/605000000000)⟩, ⟨37, false, (48400/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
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
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (344559557927/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((344559557927/605000000000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,4,5,8,9⟩
def clause : Clause := [[(-1,[345, 389]), (-1,[348, 359]), (1,[349, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(1,[347, 579]), (-1,[357, 479]), (-1,[379, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.supportPent (4,6,0,1,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.supportPent (4,6,0,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.supportPent (5,6,2,3,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.supportPent (5,6,2,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,7,9) 6
def clause : Clause := [[(1,[379]), (-1,[367]), (-1,[679]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [[(1,[345, 579]), (-1,[357, 459]), (-1,[359, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(-1,[58, 479]), (1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (4,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,3,5,7,9⟩
def clause : Clause := [[(-1,[345, 479]), (1,[347, 459]), (-1,[349, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 9 2 3 1 7
def clause : Clause := [[(-1,[123, 679]), (1,[137, 269]), (-1,[127, 369]), (-1,[237, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,6,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,6,0,1,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,3,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C14.terms (by
      have h := p.upper_area.1
      norm_num [C14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C15.terms (by
      have h := p.upper_area.2
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C16.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C17.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C18.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,8,3,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    signed_clause hs C55.terms (by simpa [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 30, 26], ⟨579, false, (295373/1000000)⟩⟩, ⟨.polynomial 1, [44, 34, 42, 39, 8], ⟨358, true, (24731/200000)⟩⟩, ⟨.polynomial 2, [74, 32, 70, 41, 11], ⟨57, true, (22731/200000)⟩⟩, ⟨.polynomial 3, [43, 33, 42, 35, 12], ⟨157, true, (22731/200000)⟩⟩, ⟨.polynomial 4, [43, 30, 38, 34, 3], ⟨347, true, (58563/500000)⟩⟩, ⟨.polynomial 5, [48, 67, 37, 75, 45, 72, 13], ⟨56, true, (104239/1000000)⟩⟩, ⟨.polynomial 6, [49, 53, 38, 59, 48, 55, 12], ⟨246, true, (104239/1000000)⟩⟩, ⟨.polynomial 7, [73, 4, 37], ⟨45, true, (59931/200000)⟩⟩]
def state0 : List Endpoint := [⟨45, true, (59931/200000)⟩, ⟨246, true, (104239/1000000)⟩, ⟨56, true, (104239/1000000)⟩, ⟨347, true, (58563/500000)⟩, ⟨157, true, (22731/200000)⟩, ⟨57, true, (22731/200000)⟩, ⟨358, true, (24731/200000)⟩, ⟨579, false, (295373/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 47, 38], ⟨345, true, (151563/500000)⟩⟩, ⟨.polynomial 9, [39, 37, 5], ⟨145, true, (59931/200000)⟩⟩, ⟨.polynomial 10, [41, 13], ⟨146, true, (122023/1000000)⟩⟩, ⟨.polynomial 11, [42, 12], ⟨469, true, (36929/250000)⟩⟩, ⟨.polynomial 12, [43, 21], ⟨356, true, (122023/1000000)⟩⟩, ⟨.polynomial 13, [44, 15], ⟨568, true, (36929/250000)⟩⟩, ⟨.polynomial 14, [4], ⟨134, false, (140069/200000)⟩⟩, ⟨.polynomial 15, [6], ⟨135, false, (348437/500000)⟩⟩]
def state1 : List Endpoint := [⟨135, false, (348437/500000)⟩, ⟨134, false, (140069/200000)⟩, ⟨568, true, (36929/250000)⟩, ⟨356, true, (122023/1000000)⟩, ⟨469, true, (36929/250000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨145, true, (59931/200000)⟩, ⟨345, true, (151563/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 17, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 18, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [39, 12, 86, 94, 82, 67, 48], ⟨569, true, (143139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [40, 13, 87, 95, 81, 66, 48], ⟨167, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [40, 70, 15, 96, 94, 76, 12], ⟨346, true, (14639/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [41, 71, 16, 97, 91, 74, 61], ⟨367, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [41, 1, 90, 93, 87, 63, 13], ⟨156, true, (152619/1000000)⟩⟩]
def state2 : List Endpoint := [⟨156, true, (152619/1000000)⟩, ⟨367, true, (118069/1000000)⟩, ⟨346, true, (14639/100000)⟩, ⟨167, true, (118069/1000000)⟩, ⟨569, true, (143139/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [40, 1, 83, 94, 89, 65, 51], ⟨468, true, (24317/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [39, 55, 22, 91, 45, 44], ⟨27, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [37, 2, 73, 75, 81, 17, 68], ⟨346, true, (38251/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [37, 7, 71, 76, 78, 25, 60], ⟨368, true, (59879/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [37, 58, 67, 23, 46, 45], ⟨37, false, (72887/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [38, 59, 68, 24, 101, 21], ⟨57, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [39, 60, 69, 25, 83, 23, 79], ⟨267, true, (18963/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [40, 61, 70, 26, 16, 15], ⟨137, false, (7331/12500)⟩⟩]
def state3 : List Endpoint := [⟨137, false, (7331/12500)⟩, ⟨267, true, (18963/200000)⟩, ⟨57, true, (1828/15625)⟩, ⟨37, false, (72887/100000)⟩, ⟨368, true, (59879/500000)⟩, ⟨346, true, (38251/250000)⟩, ⟨27, false, (597/1000)⟩, ⟨468, true, (24317/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [41, 62, 71, 27, 72, 22], ⟨157, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [18, 22, 70, 6, 71, 62, 58], ⟨569, true, (75053/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [19, 23, 71, 7, 68, 60, 56], ⟨679, true, (125407/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [42, 23, 70, 8, 89, 85, 80], ⟨126, true, (64861/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [41, 2, 71, 23, 45, 37], ⟨456, false, (489227/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [5, 16, 14, 74, 114, 113, 111], ⟨26, true, (61247/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [42, 59, 73, 10, 33, 65, 64], ⟨467, true, (96251/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [42, 6, 67, 69, 30, 81], ⟨347, true, (117553/1000000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (117553/1000000)⟩, ⟨467, true, (96251/1000000)⟩, ⟨26, true, (61247/500000)⟩, ⟨456, false, (489227/1000000)⟩, ⟨126, true, (64861/500000)⟩, ⟨679, true, (125407/1000000)⟩, ⟨569, true, (75053/500000)⟩, ⟨157, true, (1828/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨347, true, (117553/1000000)⟩, ⟨467, true, (96251/1000000)⟩, ⟨26, true, (61247/500000)⟩, ⟨456, false, (489227/1000000)⟩, ⟨126, true, (64861/500000)⟩, ⟨679, true, (125407/1000000)⟩, ⟨569, true, (75053/500000)⟩, ⟨157, true, (1828/15625)⟩, ⟨267, true, (18963/200000)⟩, ⟨57, true, (1828/15625)⟩, ⟨37, false, (72887/100000)⟩, ⟨368, true, (59879/500000)⟩, ⟨346, true, (38251/250000)⟩, ⟨27, false, (597/1000)⟩, ⟨468, true, (24317/200000)⟩, ⟨367, true, (118069/1000000)⟩, ⟨167, true, (118069/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (348437/500000)⟩, ⟨134, false, (140069/200000)⟩, ⟨568, true, (36929/250000)⟩, ⟨356, true, (122023/1000000)⟩, ⟨469, true, (36929/250000)⟩, ⟨56, true, (104239/1000000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (344559557927/605000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 34, 39, 40, 41, 43, 44, 45, 47, 49, 50, 52, 53, 54, 55, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 75, 76, 77, 79, 80, 81, 82, 84, 85, 89, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 106, 107, 110, 111, 112, 116, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [28, 42, 45, 49, 73, 25, 66], ⟨67, true, (95171/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,9, false⟩, [29, 43, 46, 50, 36, 35], ⟨279, false, (683297/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,9, false⟩, [30, 44, 47, 51, 34, 33], ⟨379, false, (660493/1000000)⟩⟩, ⟨.polynomial 19, [77, 2, 18], ⟨37, true, (957/3125)⟩⟩, ⟨.polynomial 20, [76, 13, 53], ⟨45, true, (18937/62500)⟩⟩, ⟨.polynomial 21, [78, 72, 19], ⟨48, true, (61517/200000)⟩⟩, ⟨.polynomial 22, [31, 73, 28], ⟨58, true, (68991/200000)⟩⟩, ⟨.polynomial 23, [66, 64, 13], ⟨259, true, (168053/500000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (168053/500000)⟩, ⟨58, true, (68991/200000)⟩, ⟨48, true, (61517/200000)⟩, ⟨45, true, (18937/62500)⟩, ⟨37, true, (957/3125)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨67, true, (95171/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 24, [12, 16, 24], ⟨127, true, (171303/500000)⟩⟩, ⟨.polynomial 25, [9, 62, 58], ⟨345, true, (303553/1000000)⟩⟩, ⟨.polynomial 26, [22, 60, 34], ⟨349, true, (9843/25000)⟩⟩, ⟨.polynomial 27, [34, 61, 17], ⟨359, true, (365129/1000000)⟩⟩, ⟨.polynomial 28, [27, 62, 17], ⟨379, true, (84119/250000)⟩⟩, ⟨.polynomial 29, [24, 63, 54], ⟨389, true, (152879/500000)⟩⟩, ⟨.polynomial 30, [63, 61, 21], ⟨145, true, (18937/62500)⟩⟩, ⟨.polynomial 31, [64, 16, 58], ⟨456, true, (282251/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (282251/1000000)⟩, ⟨145, true, (18937/62500)⟩, ⟨389, true, (152879/500000)⟩, ⟨379, true, (84119/250000)⟩, ⟨359, true, (365129/1000000)⟩, ⟨349, true, (9843/25000)⟩, ⟨345, true, (303553/1000000)⟩, ⟨127, true, (171303/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [80, 70, 79, 6, 37], ⟨235, true, (24167/250000)⟩⟩, ⟨.polynomial 2, [93, 66, 12, 70, 50], ⟨57, true, (117531/1000000)⟩⟩, ⟨.polynomial 33, [94, 62, 89, 6, 38], ⟨59, true, (105367/1000000)⟩⟩, ⟨.polynomial 3, [73, 68, 72, 4, 52], ⟨157, true, (117531/1000000)⟩⟩, ⟨.polynomial 34, [73, 68, 8, 69, 53], ⟨579, true, (4163/40000)⟩⟩, ⟨.polynomial 35, [96, 6, 92, 77, 41], ⟨14, true, (3883/40000)⟩⟩, ⟨.polynomial 36, [78, 66, 73, 7, 42], ⟨149, true, (3883/40000)⟩⟩, ⟨.polynomial 4, [76, 68, 10, 72, 49], ⟨347, true, (135223/1000000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (135223/1000000)⟩, ⟨149, true, (3883/40000)⟩, ⟨14, true, (3883/40000)⟩, ⟨579, true, (4163/40000)⟩, ⟨157, true, (117531/1000000)⟩, ⟨59, true, (105367/1000000)⟩, ⟨57, true, (117531/1000000)⟩, ⟨235, true, (24167/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 5, [14, 94, 9, 98, 78, 97, 45], ⟨56, true, (136903/1000000)⟩⟩, ⟨.polynomial 6, [15, 29, 10, 87, 81, 84, 45], ⟨246, true, (153581/1000000)⟩⟩, ⟨.polynomial 37, [19, 71, 91, 75, 7, 72, 53], ⟨47, true, (47903/500000)⟩⟩, ⟨.polynomial 38, [29, 100, 1], ⟨24, true, (14763/40000)⟩⟩, ⟨.polynomial 7, [1, 10, 77], ⟨45, true, (306337/1000000)⟩⟩, ⟨.polynomial 8, [5, 82, 78], ⟨345, true, (321223/1000000)⟩⟩, ⟨.polynomial 9, [79, 77, 10], ⟨145, true, (303531/1000000)⟩⟩, ⟨.polynomial 39, [80, 76, 10], ⟨459, true, (11603/40000)⟩⟩]
def state8 : List Endpoint := [⟨459, true, (11603/40000)⟩, ⟨145, true, (303531/1000000)⟩, ⟨345, true, (321223/1000000)⟩, ⟨45, true, (306337/1000000)⟩, ⟨24, true, (14763/40000)⟩, ⟨47, true, (47903/500000)⟩, ⟨246, true, (153581/1000000)⟩, ⟨56, true, (136903/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 40, [50], ⟨58, true, (99/200)⟩⟩, ⟨.polynomial 41, [51], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 42, [26, 73], ⟨59, true, (54703/500000)⟩⟩, ⟨.polynomial 10, [19, 64], ⟨146, true, (30861/250000)⟩⟩, ⟨.polynomial 11, [20, 64], ⟨469, true, (149437/1000000)⟩⟩, ⟨.polynomial 12, [21, 70], ⟨356, true, (30861/250000)⟩⟩, ⟨.polynomial 43, [8, 41], ⟨346, true, (33521/200000)⟩⟩, ⟨.polynomial 13, [23, 57], ⟨568, true, (4271/20000)⟩⟩]
def state9 : List Endpoint := [⟨568, true, (4271/20000)⟩, ⟨346, true, (33521/200000)⟩, ⟨356, true, (30861/250000)⟩, ⟨469, true, (149437/1000000)⟩, ⟨146, true, (30861/250000)⟩, ⟨59, true, (54703/500000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨568, true, (4271/20000)⟩, ⟨346, true, (33521/200000)⟩, ⟨356, true, (30861/250000)⟩, ⟨469, true, (149437/1000000)⟩, ⟨146, true, (30861/250000)⟩, ⟨59, true, (54703/500000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨459, true, (11603/40000)⟩, ⟨145, true, (303531/1000000)⟩, ⟨345, true, (321223/1000000)⟩, ⟨45, true, (306337/1000000)⟩, ⟨24, true, (14763/40000)⟩, ⟨47, true, (47903/500000)⟩, ⟨246, true, (153581/1000000)⟩, ⟨56, true, (136903/1000000)⟩, ⟨347, true, (135223/1000000)⟩, ⟨149, true, (3883/40000)⟩, ⟨14, true, (3883/40000)⟩, ⟨57, true, (117531/1000000)⟩, ⟨235, true, (24167/250000)⟩, ⟨389, true, (152879/500000)⟩, ⟨379, true, (84119/250000)⟩, ⟨359, true, (365129/1000000)⟩, ⟨349, true, (9843/25000)⟩, ⟨127, true, (171303/500000)⟩, ⟨259, true, (168053/500000)⟩, ⟨48, true, (61517/200000)⟩, ⟨37, true, (957/3125)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨67, true, (95171/1000000)⟩, ⟨26, true, (61247/500000)⟩, ⟨126, true, (64861/500000)⟩, ⟨37, false, (72887/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (344559557927/605000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 26, 27, 28, 29, 31, 32, 34, 36, 37, 38, 39, 42, 44, 50, 53, 57, 58, 59, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 116, 117, 118] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 14, [9], ⟨134, false, (696469/1000000)⟩⟩, ⟨.polynomial 15, [11], ⟨135, false, (678777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [54, 16, 82, 34, 7, 28, 10], ⟨569, true, (86017/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [55, 17, 83, 35, 81, 28, 61], ⟨167, true, (63321/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [56, 18, 84, 36, 81, 72, 21], ⟨169, true, (93723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [56, 74, 20, 37, 33, 76, 68], ⟨367, true, (121741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [40, 0, 37, 87, 33, 71, 63], ⟨468, true, (128841/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [56, 66, 26, 20, 92, 80, 27], ⟨237, true, (93509/1000000)⟩⟩]
def state10 : List Endpoint := [⟨237, true, (93509/1000000)⟩, ⟨468, true, (128841/1000000)⟩, ⟨367, true, (121741/1000000)⟩, ⟨169, true, (93723/1000000)⟩, ⟨167, true, (63321/500000)⟩, ⟨569, true, (86017/500000)⟩, ⟨135, false, (678777/1000000)⟩, ⟨134, false, (696469/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [57, 67, 27, 21, 85, 25, 63], ⟨179, true, (46847/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 9, 85, 24, 94, 29, 79], ⟨236, true, (93389/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [56, 7, 77, 79, 2, 73, 32], ⟨367, true, (123187/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [57, 8, 78, 80, 81, 17, 32], ⟨368, true, (33123/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [57, 71, 75, 28, 95, 23], ⟨57, true, (14759/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [58, 72, 76, 29, 3, 27, 82], ⟨267, true, (102851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [59, 73, 77, 30, 13, 12], ⟨137, false, (579781/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [60, 74, 78, 31, 79, 24], ⟨157, true, (58809/500000)⟩⟩]
def state11 : List Endpoint := [⟨157, true, (58809/500000)⟩, ⟨137, false, (579781/1000000)⟩, ⟨267, true, (102851/1000000)⟩, ⟨57, true, (14759/125000)⟩, ⟨368, true, (33123/250000)⟩, ⟨367, true, (123187/1000000)⟩, ⟨236, true, (93389/1000000)⟩, ⟨179, true, (46847/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [61, 75, 79, 32, 39, 24], ⟨579, true, (21173/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 21, 79, 18, 102, 29, 101], ⟨26, true, (16233/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [17, 22, 80, 19, 40, 74, 9], ⟨679, true, (136321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [63, 22, 79, 20, 101, 37, 96], ⟨16, true, (93451/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [63, 17, 80, 22, 65, 60], ⟨456, false, (489049/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [63, 74, 81, 9, 37, 78, 77], ⟨467, true, (9869/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [1, 76, 0, 81, 95, 42, 12], ⟨237, true, (46907/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [63, 6, 79, 82, 41, 102, 100], ⟨17, true, (11737/125000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (11737/125000)⟩, ⟨237, true, (46907/500000)⟩, ⟨467, true, (9869/100000)⟩, ⟨456, false, (489049/1000000)⟩, ⟨16, true, (93451/1000000)⟩, ⟨679, true, (136321/1000000)⟩, ⟨26, true, (16233/125000)⟩, ⟨579, true, (21173/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [64, 7, 80, 83, 104, 39, 99], ⟨67, true, (101481/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [65, 8, 81, 84, 35, 49], ⟨347, true, (221/1600)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [66, 9, 82, 85, 91, 32, 47], ⟨378, true, (19347/125000)⟩⟩, ⟨.polynomial 44, [108, 107, 28], ⟨34, true, (70721/200000)⟩⟩, ⟨.polynomial 20, [41, 15, 87], ⟨45, true, (153439/500000)⟩⟩, ⟨.polynomial 21, [109, 105, 22], ⟨48, true, (314841/1000000)⟩⟩, ⟨.polynomial 24, [63, 16, 26], ⟨127, true, (71843/200000)⟩⟩, ⟨.polynomial 25, [5, 94, 90], ⟨345, true, (2593/8000)⟩⟩]
def state13 : List Endpoint := [⟨345, true, (2593/8000)⟩, ⟨127, true, (71843/200000)⟩, ⟨48, true, (314841/1000000)⟩, ⟨45, true, (153439/500000)⟩, ⟨34, true, (70721/200000)⟩, ⟨378, true, (19347/125000)⟩, ⟨347, true, (221/1600)⟩, ⟨67, true, (101481/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨345, true, (2593/8000)⟩, ⟨127, true, (71843/200000)⟩, ⟨48, true, (314841/1000000)⟩, ⟨45, true, (153439/500000)⟩, ⟨34, true, (70721/200000)⟩, ⟨378, true, (19347/125000)⟩, ⟨67, true, (101481/1000000)⟩, ⟨17, true, (11737/125000)⟩, ⟨237, true, (46907/500000)⟩, ⟨467, true, (9869/100000)⟩, ⟨16, true, (93451/1000000)⟩, ⟨679, true, (136321/1000000)⟩, ⟨26, true, (16233/125000)⟩, ⟨579, true, (21173/200000)⟩, ⟨157, true, (58809/500000)⟩, ⟨137, false, (579781/1000000)⟩, ⟨267, true, (102851/1000000)⟩, ⟨368, true, (33123/250000)⟩, ⟨367, true, (123187/1000000)⟩, ⟨236, true, (93389/1000000)⟩, ⟨169, true, (93723/1000000)⟩, ⟨569, true, (86017/500000)⟩, ⟨135, false, (678777/1000000)⟩, ⟨134, false, (696469/1000000)⟩, ⟨346, true, (33521/200000)⟩, ⟨356, true, (30861/250000)⟩, ⟨469, true, (149437/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨126, true, (64861/500000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (344559557927/605000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 27, 29, 30, 31, 33, 34, 35, 38, 39, 61, 62, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 105, 106, 108, 109, 111, 112, 113, 114, 115, 116, 117] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [24, 57, 26], ⟨349, true, (205021/500000)⟩⟩, ⟨.polynomial 27, [26, 58, 22], ⟨359, true, (194239/500000)⟩⟩, ⟨.polynomial 28, [20, 59, 13], ⟨379, true, (88127/250000)⟩⟩, ⟨.polynomial 29, [20, 60, 53], ⟨389, true, (79623/250000)⟩⟩, ⟨.polynomial 30, [60, 59, 18], ⟨145, true, (151809/500000)⟩⟩, ⟨.polynomial 31, [61, 14, 56], ⟨456, true, (28469/100000)⟩⟩, ⟨.polynomial 0, [62, 59, 19], ⟨459, true, (58373/200000)⟩⟩, ⟨.polynomial 45, [85, 34, 83, 73, 54], ⟨235, true, (25491/250000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (25491/250000)⟩, ⟨459, true, (58373/200000)⟩, ⟨456, true, (28469/100000)⟩, ⟨145, true, (151809/500000)⟩, ⟨389, true, (79623/250000)⟩, ⟨379, true, (88127/250000)⟩, ⟨359, true, (194239/500000)⟩, ⟨349, true, (205021/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 46, [8, 61, 7, 64, 45], ⟨347, true, (141839/1000000)⟩⟩, ⟨.polynomial 2, [85, 65, 12, 69, 51], ⟨57, true, (118159/1000000)⟩⟩, ⟨.polynomial 33, [86, 62, 82, 8, 32], ⟨59, true, (891/8000)⟩⟩, ⟨.polynomial 3, [72, 67, 71, 6, 53], ⟨157, true, (1838/15625)⟩⟩, ⟨.polynomial 34, [72, 5, 10, 68, 54], ⟨579, true, (54963/500000)⟩⟩, ⟨.polynomial 35, [88, 8, 85, 76, 35], ⟨14, true, (99749/1000000)⟩⟩, ⟨.polynomial 36, [77, 66, 72, 9, 36], ⟨149, true, (99749/1000000)⟩⟩, ⟨.polynomial 5, [15, 25, 10, 89, 76, 88, 38], ⟨56, true, (28141/200000)⟩⟩]
def state15 : List Endpoint := [⟨56, true, (28141/200000)⟩, ⟨149, true, (99749/1000000)⟩, ⟨14, true, (99749/1000000)⟩, ⟨579, true, (54963/500000)⟩, ⟨157, true, (1838/15625)⟩, ⟨59, true, (891/8000)⟩, ⟨57, true, (118159/1000000)⟩, ⟨347, true, (141839/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [16, 47, 11, 35, 79, 81, 38], ⟨246, true, (161867/1000000)⟩⟩, ⟨.polynomial 37, [45, 70, 86, 73, 6, 71, 53], ⟨47, true, (58153/500000)⟩⟩, ⟨.polynomial 47, [94, 38, 90, 75, 93, 39, 40], ⟨69, true, (47457/500000)⟩⟩, ⟨.polynomial 48, [86, 30, 20, 76, 27, 39, 34], ⟨269, true, (94651/1000000)⟩⟩, ⟨.polynomial 38, [32, 93, 3], ⟨24, true, (384731/1000000)⟩⟩, ⟨.polynomial 49, [86, 1, 42], ⟨259, true, (71937/200000)⟩⟩, ⟨.polynomial 8, [13, 82, 78], ⟨345, true, (327839/1000000)⟩⟩, ⟨.polynomial 9, [79, 78, 11], ⟨145, true, (18977/62500)⟩⟩]
def state16 : List Endpoint := [⟨145, true, (18977/62500)⟩, ⟨345, true, (327839/1000000)⟩, ⟨259, true, (71937/200000)⟩, ⟨24, true, (384731/1000000)⟩, ⟨269, true, (94651/1000000)⟩, ⟨69, true, (47457/500000)⟩, ⟨47, true, (58153/500000)⟩, ⟨246, true, (161867/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 39, [80, 77, 11], ⟨459, true, (147963/500000)⟩⟩, ⟨.polynomial 50, [27, 74], ⟨248, true, (25621/250000)⟩⟩, ⟨.polynomial 51, [38, 61], ⟨36, true, (49127/500000)⟩⟩, ⟨.polynomial 42, [5, 75], ⟨59, true, (58541/500000)⟩⟩, ⟨.polynomial 10, [22, 66], ⟨146, true, (124511/1000000)⟩⟩, ⟨.polynomial 11, [23, 66], ⟨469, true, (150729/1000000)⟩⟩, ⟨.polynomial 12, [24, 72], ⟨356, true, (124511/1000000)⟩⟩, ⟨.polynomial 13, [25, 65], ⟨568, true, (43079/200000)⟩⟩]
def state17 : List Endpoint := [⟨568, true, (43079/200000)⟩, ⟨356, true, (124511/1000000)⟩, ⟨469, true, (150729/1000000)⟩, ⟨146, true, (124511/1000000)⟩, ⟨59, true, (58541/500000)⟩, ⟨36, true, (49127/500000)⟩, ⟨248, true, (25621/250000)⟩, ⟨459, true, (147963/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 14, [8], ⟨134, false, (43523/62500)⟩⟩, ⟨.polynomial 15, [10], ⟨135, false, (672161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [83, 17, 107, 46, 6, 12, 9], ⟨569, true, (2293/12500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [84, 18, 108, 47, 42, 36, 90], ⟨167, true, (129091/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [85, 19, 109, 48, 107, 100, 21], ⟨169, true, (9427/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [85, 102, 21, 49, 41, 105, 14], ⟨346, true, (172323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [70, 54, 44, 50, 40, 12, 92], ⟨468, true, (13283/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [85, 95, 29, 21, 117, 107, 31], ⟨237, true, (9451/100000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (9451/100000)⟩, ⟨468, true, (13283/100000)⟩, ⟨346, true, (172323/1000000)⟩, ⟨169, true, (9427/100000)⟩, ⟨167, true, (129091/1000000)⟩, ⟨569, true, (2293/12500)⟩, ⟨135, false, (672161/1000000)⟩, ⟨134, false, (43523/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨237, true, (9451/100000)⟩, ⟨468, true, (13283/100000)⟩, ⟨346, true, (172323/1000000)⟩, ⟨169, true, (9427/100000)⟩, ⟨167, true, (129091/1000000)⟩, ⟨569, true, (2293/12500)⟩, ⟨135, false, (672161/1000000)⟩, ⟨134, false, (43523/62500)⟩, ⟨568, true, (43079/200000)⟩, ⟨356, true, (124511/1000000)⟩, ⟨469, true, (150729/1000000)⟩, ⟨146, true, (124511/1000000)⟩, ⟨36, true, (49127/500000)⟩, ⟨459, true, (147963/500000)⟩, ⟨145, true, (18977/62500)⟩, ⟨345, true, (327839/1000000)⟩, ⟨24, true, (384731/1000000)⟩, ⟨269, true, (94651/1000000)⟩, ⟨69, true, (47457/500000)⟩, ⟨47, true, (58153/500000)⟩, ⟨246, true, (161867/1000000)⟩, ⟨56, true, (28141/200000)⟩, ⟨149, true, (99749/1000000)⟩, ⟨14, true, (99749/1000000)⟩, ⟨57, true, (118159/1000000)⟩, ⟨347, true, (141839/1000000)⟩, ⟨235, true, (25491/250000)⟩, ⟨389, true, (79623/250000)⟩, ⟨379, true, (88127/250000)⟩, ⟨359, true, (194239/500000)⟩, ⟨349, true, (205021/500000)⟩, ⟨127, true, (71843/200000)⟩, ⟨378, true, (19347/125000)⟩, ⟨679, true, (136321/1000000)⟩, ⟨267, true, (102851/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 36, 37, 38, 39, 41, 45, 51, 56, 67, 69, 70, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 117, 118] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [50, 59, 24, 19, 73, 22, 55], ⟨179, true, (18831/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 9, 73, 22, 80, 27, 70], ⟨236, true, (93951/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [49, 7, 19, 70, 2, 65, 30], ⟨367, true, (125419/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [40, 36, 20, 37, 72, 35, 30], ⟨368, true, (67749/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [50, 63, 67, 29, 2, 24, 72], ⟨267, true, (2607/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [51, 64, 68, 30, 12, 11], ⟨137, false, (577887/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [52, 65, 69, 31, 70, 20], ⟨157, true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [53, 66, 70, 32, 36, 20], ⟨579, true, (110583/1000000)⟩⟩]
def state19 : List Endpoint := [⟨579, true, (110583/1000000)⟩, ⟨157, true, (23527/200000)⟩, ⟨137, false, (577887/1000000)⟩, ⟨267, true, (2607/25000)⟩, ⟨368, true, (67749/500000)⟩, ⟨367, true, (125419/1000000)⟩, ⟨236, true, (93951/1000000)⟩, ⟨179, true, (18831/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 19, 70, 10, 87, 24, 86], ⟨26, true, (3299/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [16, 20, 71, 11, 37, 65, 8], ⟨679, true, (27937/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [55, 20, 70, 12, 86, 33, 83], ⟨16, true, (93747/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [55, 16, 71, 20, 57, 52], ⟨456, false, (97783/200000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [48, 2, 72, 9, 82, 43, 79], ⟨126, true, (32621/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [56, 66, 73, 9, 38, 70, 69], ⟨467, true, (49791/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [2, 68, 0, 73, 85, 40, 12], ⟨237, true, (47503/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [3, 69, 1, 74, 37, 70, 18], ⟨179, true, (3781/40000)⟩⟩]
def state20 : List Endpoint := [⟨179, true, (3781/40000)⟩, ⟨237, true, (47503/500000)⟩, ⟨467, true, (49791/500000)⟩, ⟨126, true, (32621/250000)⟩, ⟨456, false, (97783/200000)⟩, ⟨16, true, (93747/1000000)⟩, ⟨679, true, (27937/200000)⟩, ⟨26, true, (3299/25000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [57, 8, 72, 75, 39, 90, 89], ⟨17, true, (1891/20000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [58, 9, 73, 76, 92, 38, 35], ⟨67, true, (51293/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [59, 10, 74, 77, 33, 48], ⟨347, true, (35639/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [60, 11, 75, 78, 84, 54, 46], ⟨378, true, (39309/250000)⟩⟩, ⟨.polynomial 44, [32, 95, 22], ⟨34, true, (363577/1000000)⟩⟩, ⟨.polynomial 21, [96, 93, 22], ⟨48, true, (31883/100000)⟩⟩, ⟨.polynomial 24, [9, 17, 26], ⟨127, true, (72771/200000)⟩⟩, ⟨.polynomial 25, [4, 86, 82], ⟨345, true, (82139/250000)⟩⟩]
def state21 : List Endpoint := [⟨345, true, (82139/250000)⟩, ⟨127, true, (72771/200000)⟩, ⟨48, true, (31883/100000)⟩, ⟨34, true, (363577/1000000)⟩, ⟨378, true, (39309/250000)⟩, ⟨347, true, (35639/250000)⟩, ⟨67, true, (51293/500000)⟩, ⟨17, true, (1891/20000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 26, [26, 84, 34], ⟨349, true, (104013/250000)⟩⟩, ⟨.polynomial 27, [34, 85, 30], ⟨359, true, (400951/1000000)⟩⟩, ⟨.polynomial 28, [23, 86, 16], ⟨379, true, (44763/125000)⟩⟩, ⟨.polynomial 29, [23, 87, 80], ⟨389, true, (160749/500000)⟩⟩, ⟨.polynomial 30, [87, 86, 21], ⟨145, true, (60727/200000)⟩⟩, ⟨.polynomial 31, [88, 15, 83], ⟨456, true, (142791/500000)⟩⟩, ⟨.polynomial 0, [89, 86, 22], ⟨459, true, (296583/1000000)⟩⟩, ⟨.polynomial 46, [7, 87, 6, 90, 72], ⟨347, true, (8991/62500)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (8991/62500)⟩, ⟨459, true, (296583/1000000)⟩, ⟨456, true, (142791/500000)⟩, ⟨145, true, (60727/200000)⟩, ⟨389, true, (160749/500000)⟩, ⟨379, true, (44763/125000)⟩, ⟨359, true, (400951/1000000)⟩, ⟨349, true, (104013/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨347, true, (8991/62500)⟩, ⟨459, true, (296583/1000000)⟩, ⟨456, true, (142791/500000)⟩, ⟨145, true, (60727/200000)⟩, ⟨389, true, (160749/500000)⟩, ⟨379, true, (44763/125000)⟩, ⟨359, true, (400951/1000000)⟩, ⟨349, true, (104013/250000)⟩, ⟨345, true, (82139/250000)⟩, ⟨127, true, (72771/200000)⟩, ⟨48, true, (31883/100000)⟩, ⟨34, true, (363577/1000000)⟩, ⟨378, true, (39309/250000)⟩, ⟨67, true, (51293/500000)⟩, ⟨17, true, (1891/20000)⟩, ⟨179, true, (3781/40000)⟩, ⟨237, true, (47503/500000)⟩, ⟨126, true, (32621/250000)⟩, ⟨16, true, (93747/1000000)⟩, ⟨679, true, (27937/200000)⟩, ⟨26, true, (3299/25000)⟩, ⟨137, false, (577887/1000000)⟩, ⟨267, true, (2607/25000)⟩, ⟨236, true, (93951/1000000)⟩, ⟨169, true, (9427/100000)⟩, ⟨569, true, (2293/12500)⟩, ⟨135, false, (672161/1000000)⟩, ⟨134, false, (43523/62500)⟩, ⟨36, true, (49127/500000)⟩, ⟨235, true, (25491/250000)⟩, ⟨358, true, (1/5)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 22, 23, 26, 27, 30, 35, 37, 38, 39, 44, 58, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 34, [56, 1, 6, 52, 41], ⟨579, true, (1761/15625)⟩⟩, ⟨.polynomial 35, [70, 4, 68, 60, 27], ⟨14, true, (100733/1000000)⟩⟩, ⟨.polynomial 36, [61, 50, 56, 5, 28], ⟨149, true, (100733/1000000)⟩⟩, ⟨.polynomial 5, [11, 21, 6, 31, 60, 71, 30], ⟨56, true, (143753/1000000)⟩⟩, ⟨.polynomial 6, [12, 21, 7, 27, 63, 65, 30], ⟨246, true, (10309/62500)⟩⟩, ⟨.polynomial 47, [75, 29, 72, 58, 74, 30, 31], ⟨69, true, (24443/250000)⟩⟩, ⟨.polynomial 48, [69, 25, 15, 59, 22, 30, 27], ⟨269, true, (96533/1000000)⟩⟩, ⟨.polynomial 38, [27, 75, 2], ⟨24, true, (24369/62500)⟩⟩]
def state23 : List Endpoint := [⟨24, true, (24369/62500)⟩, ⟨269, true, (96533/1000000)⟩, ⟨69, true, (24443/250000)⟩, ⟨246, true, (10309/62500)⟩, ⟨56, true, (143753/1000000)⟩, ⟨149, true, (100733/1000000)⟩, ⟨14, true, (100733/1000000)⟩, ⟨579, true, (1761/15625)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 49, [69, 1, 33], ⟨259, true, (372973/1000000)⟩⟩, ⟨.polynomial 8, [9, 65, 61], ⟨345, true, (5154/15625)⟩⟩, ⟨.polynomial 39, [62, 59, 9], ⟨459, true, (18669/62500)⟩⟩, ⟨.polynomial 50, [21, 56], ⟨248, true, (103783/1000000)⟩⟩, ⟨.polynomial 51, [32, 47], ⟨36, true, (312/3125)⟩⟩, ⟨.polynomial 42, [4, 57], ⟨59, true, (121407/1000000)⟩⟩, ⟨.polynomial 10, [16, 51], ⟨146, true, (124901/1000000)⟩⟩, ⟨.polynomial 11, [17, 51], ⟨469, true, (151201/1000000)⟩⟩]
def state24 : List Endpoint := [⟨469, true, (151201/1000000)⟩, ⟨146, true, (124901/1000000)⟩, ⟨59, true, (121407/1000000)⟩, ⟨36, true, (312/3125)⟩, ⟨248, true, (103783/1000000)⟩, ⟨459, true, (18669/62500)⟩, ⟨345, true, (5154/15625)⟩, ⟨259, true, (372973/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 12, [18, 57], ⟨356, true, (124901/1000000)⟩⟩, ⟨.polynomial 14, [20], ⟨134, false, (139273/200000)⟩⟩, ⟨.polynomial 15, [8], ⟨135, false, (10471/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [64, 14, 87, 39, 5, 10, 8], ⟨569, true, (189221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [65, 15, 88, 40, 34, 29, 71], ⟨167, true, (129877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [66, 16, 89, 41, 87, 81, 18], ⟨169, true, (47239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [66, 83, 18, 42, 33, 86, 12], ⟨346, true, (87383/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [56, 45, 36, 43, 33, 11, 73], ⟨468, true, (134299/1000000)⟩⟩]
def state25 : List Endpoint := [⟨468, true, (134299/1000000)⟩, ⟨346, true, (87383/500000)⟩, ⟨169, true, (47239/500000)⟩, ⟨167, true, (129877/1000000)⟩, ⟨569, true, (189221/1000000)⟩, ⟨135, false, (10471/15625)⟩, ⟨134, false, (139273/200000)⟩, ⟨356, true, (124901/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [66, 4, 17, 85, 40, 80, 29], ⟨367, true, (63123/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [57, 44, 18, 47, 87, 37, 29], ⟨368, true, (68473/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [67, 78, 82, 26, 49, 21, 87], ⟨267, true, (52389/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [68, 79, 83, 27, 9, 8], ⟨137, false, (36081/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [69, 80, 84, 28, 34, 17], ⟨579, true, (113047/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 14, 84, 6, 101, 21, 100], ⟨26, true, (132651/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [12, 15, 85, 7, 35, 79, 45], ⟨679, true, (35233/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [71, 15, 84, 8, 100, 29, 97], ⟨16, true, (2933/31250)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (2933/31250)⟩, ⟨679, true, (35233/250000)⟩, ⟨26, true, (132651/1000000)⟩, ⟨579, true, (113047/1000000)⟩, ⟨137, false, (36081/62500)⟩, ⟨267, true, (52389/500000)⟩, ⟨368, true, (68473/500000)⟩, ⟨367, true, (63123/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨16, true, (2933/31250)⟩, ⟨679, true, (35233/250000)⟩, ⟨26, true, (132651/1000000)⟩, ⟨579, true, (113047/1000000)⟩, ⟨137, false, (36081/62500)⟩, ⟨267, true, (52389/500000)⟩, ⟨368, true, (68473/500000)⟩, ⟨367, true, (63123/500000)⟩, ⟨468, true, (134299/1000000)⟩, ⟨346, true, (87383/500000)⟩, ⟨169, true, (47239/500000)⟩, ⟨167, true, (129877/1000000)⟩, ⟨569, true, (189221/1000000)⟩, ⟨135, false, (10471/15625)⟩, ⟨134, false, (139273/200000)⟩, ⟨356, true, (124901/1000000)⟩, ⟨469, true, (151201/1000000)⟩, ⟨36, true, (312/3125)⟩, ⟨345, true, (5154/15625)⟩, ⟨69, true, (24443/250000)⟩, ⟨56, true, (143753/1000000)⟩, ⟨149, true, (100733/1000000)⟩, ⟨14, true, (100733/1000000)⟩, ⟨347, true, (8991/62500)⟩, ⟨145, true, (60727/200000)⟩, ⟨389, true, (160749/500000)⟩, ⟨349, true, (104013/250000)⟩, ⟨127, true, (72771/200000)⟩, ⟨236, true, (93951/1000000)⟩, ⟨235, true, (25491/250000)⟩, ⟨358, true, (1/5)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 26, 28, 29, 30, 32, 35, 36, 39, 41, 55, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [39, 12, 53, 15, 41, 36], ⟨456, false, (488867/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [32, 2, 54, 8, 64, 28, 61], ⟨126, true, (131137/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [40, 48, 55, 8, 25, 52, 51], ⟨467, true, (49927/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [2, 50, 0, 55, 67, 32, 31], ⟨237, true, (95011/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [3, 51, 1, 56, 25, 52, 14], ⟨179, true, (2961/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [41, 8, 54, 57, 27, 72, 71], ⟨17, true, (2963/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [42, 9, 55, 58, 74, 26, 25], ⟨67, true, (103727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [43, 10, 56, 59, 25, 33], ⟨347, true, (144107/1000000)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (144107/1000000)⟩, ⟨67, true, (103727/1000000)⟩, ⟨17, true, (2963/31250)⟩, ⟨179, true, (2961/31250)⟩, ⟨237, true, (95011/1000000)⟩, ⟨467, true, (49927/500000)⟩, ⟨126, true, (131137/1000000)⟩, ⟨456, false, (488867/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [44, 11, 57, 60, 66, 38, 33], ⟨378, true, (157817/1000000)⟩⟩, ⟨.polynomial 52, [11, 2, 14], ⟨27, true, (85289/250000)⟩⟩, ⟨.polynomial 44, [27, 78, 19], ⟨34, true, (183803/500000)⟩⟩, ⟨.polynomial 21, [79, 76, 19], ⟨48, true, (320299/1000000)⟩⟩, ⟨.polynomial 24, [10, 17, 23], ⟨127, true, (11431/31250)⟩⟩, ⟨.polynomial 25, [5, 69, 65], ⟨345, true, (330107/1000000)⟩⟩, ⟨.polynomial 26, [23, 67, 30], ⟨349, true, (418967/1000000)⟩⟩, ⟨.polynomial 27, [30, 68, 27], ⟨359, true, (203561/500000)⟩⟩]
def state28 : List Endpoint := [⟨359, true, (203561/500000)⟩, ⟨349, true, (418967/1000000)⟩, ⟨345, true, (330107/1000000)⟩, ⟨127, true, (11431/31250)⟩, ⟨48, true, (320299/1000000)⟩, ⟨34, true, (183803/500000)⟩, ⟨27, true, (85289/250000)⟩, ⟨378, true, (157817/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [23, 69, 17], ⟨379, true, (180089/500000)⟩⟩, ⟨.polynomial 29, [23, 70, 63], ⟨389, true, (161473/500000)⟩⟩, ⟨.polynomial 31, [70, 15, 65], ⟨456, true, (142927/500000)⟩⟩, ⟨.polynomial 0, [71, 68, 22], ⟨459, true, (299047/1000000)⟩⟩, ⟨.polynomial 46, [6, 69, 5, 72, 56], ⟨347, true, (144719/1000000)⟩⟩, ⟨.polynomial 34, [77, 1, 5, 73, 62], ⟨579, true, (114099/1000000)⟩⟩, ⟨.polynomial 35, [91, 46, 89, 81, 35], ⟨14, true, (25259/250000)⟩⟩, ⟨.polynomial 36, [82, 71, 77, 47, 36], ⟨149, true, (25259/250000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (25259/250000)⟩, ⟨14, true, (25259/250000)⟩, ⟨579, true, (114099/1000000)⟩, ⟨347, true, (144719/1000000)⟩, ⟨459, true, (299047/1000000)⟩, ⟨456, true, (142927/500000)⟩, ⟨389, true, (161473/500000)⟩, ⟨379, true, (180089/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 5, [10, 24, 48, 41, 81, 92, 38], ⟨56, true, (72353/500000)⟩⟩, ⟨.polynomial 6, [11, 23, 49, 53, 84, 86, 38], ⟨246, true, (10379/62500)⟩⟩, ⟨.polynomial 47, [96, 36, 93, 79, 95, 38, 39], ⟨69, true, (99/1000)⟩⟩, ⟨.polynomial 48, [90, 28, 14, 80, 23, 37, 31], ⟨269, true, (4859/50000)⟩⟩, ⟨.polynomial 49, [89, 0, 40], ⟨259, true, (379401/1000000)⟩⟩, ⟨.polynomial 8, [8, 85, 81], ⟨345, true, (330719/1000000)⟩⟩, ⟨.polynomial 53, [43, 14, 64], ⟨139, false, (256011/500000)⟩⟩, ⟨.polynomial 39, [83, 80, 9], ⟨459, true, (300099/1000000)⟩⟩]
def state30 : List Endpoint := [⟨459, true, (300099/1000000)⟩, ⟨139, false, (256011/500000)⟩, ⟨345, true, (330719/1000000)⟩, ⟨259, true, (379401/1000000)⟩, ⟨269, true, (4859/50000)⟩, ⟨69, true, (99/1000)⟩, ⟨246, true, (10379/62500)⟩, ⟨56, true, (72353/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 50, [20, 77], ⟨248, true, (104261/1000000)⟩⟩, ⟨.polynomial 51, [35, 68], ⟨36, true, (100363/1000000)⟩⟩, ⟨.polynomial 42, [5, 78], ⟨59, true, (247/2000)⟩⟩, ⟨.polynomial 10, [16, 72], ⟨146, true, (6251/50000)⟩⟩, ⟨.polynomial 11, [17, 72], ⟨469, true, (30269/200000)⟩⟩, ⟨.polynomial 12, [18, 78], ⟨356, true, (6251/50000)⟩⟩, ⟨.polynomial 15, [8], ⟨135, false, (669281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [84, 13, 107, 41, 4, 10, 7], ⟨569, true, (191941/1000000)⟩⟩]
def state31 : List Endpoint := [⟨569, true, (191941/1000000)⟩, ⟨135, false, (669281/1000000)⟩, ⟨356, true, (6251/50000)⟩, ⟨469, true, (30269/200000)⟩, ⟨146, true, (6251/50000)⟩, ⟨59, true, (247/2000)⟩, ⟨36, true, (100363/1000000)⟩, ⟨248, true, (104261/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨569, true, (191941/1000000)⟩, ⟨135, false, (669281/1000000)⟩, ⟨356, true, (6251/50000)⟩, ⟨469, true, (30269/200000)⟩, ⟨146, true, (6251/50000)⟩, ⟨36, true, (100363/1000000)⟩, ⟨248, true, (104261/1000000)⟩, ⟨459, true, (300099/1000000)⟩, ⟨139, false, (256011/500000)⟩, ⟨345, true, (330719/1000000)⟩, ⟨269, true, (4859/50000)⟩, ⟨69, true, (99/1000)⟩, ⟨246, true, (10379/62500)⟩, ⟨56, true, (72353/500000)⟩, ⟨149, true, (25259/250000)⟩, ⟨14, true, (25259/250000)⟩, ⟨347, true, (144719/1000000)⟩, ⟨389, true, (161473/500000)⟩, ⟨379, true, (180089/500000)⟩, ⟨359, true, (203561/500000)⟩, ⟨349, true, (418967/1000000)⟩, ⟨127, true, (11431/31250)⟩, ⟨48, true, (320299/1000000)⟩, ⟨34, true, (183803/500000)⟩, ⟨27, true, (85289/250000)⟩, ⟨378, true, (157817/1000000)⟩, ⟨67, true, (103727/1000000)⟩, ⟨17, true, (2963/31250)⟩, ⟨179, true, (2961/31250)⟩, ⟨237, true, (95011/1000000)⟩, ⟨679, true, (35233/250000)⟩, ⟨26, true, (132651/1000000)⟩, ⟨267, true, (52389/500000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨236, true, (93951/1000000)⟩, ⟨235, true, (25491/250000)⟩, ⟨358, true, (1/5)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 41, 42, 45, 54, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [52, 12, 75, 31, 27, 21, 58], ⟨167, true, (32551/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [53, 13, 76, 32, 74, 68, 15], ⟨169, true, (5909/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [53, 70, 15, 33, 25, 73, 11], ⟨346, true, (175713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [43, 35, 29, 34, 25, 9, 60], ⟨468, true, (134849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [54, 7, 14, 16, 82, 19, 77], ⟨16, true, (9389/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [54, 5, 15, 73, 34, 68, 23], ⟨367, true, (126511/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [45, 36, 16, 38, 75, 31, 23], ⟨368, true, (68739/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [55, 66, 70, 23, 42, 19, 75], ⟨267, true, (104959/1000000)⟩⟩]
def state32 : List Endpoint := [⟨267, true, (104959/1000000)⟩, ⟨368, true, (68739/500000)⟩, ⟨367, true, (126511/1000000)⟩, ⟨16, true, (9389/100000)⟩, ⟨468, true, (134849/1000000)⟩, ⟨346, true, (175713/1000000)⟩, ⟨169, true, (5909/62500)⟩, ⟨167, true, (32551/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [56, 67, 71, 24, 41, 9], ⟨137, false, (7213/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [57, 68, 72, 25, 28, 16], ⟨579, true, (114269/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [43, 14, 72, 7, 28, 66, 38], ⟨679, true, (141409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [57, 11, 71, 13, 59, 54], ⟨456, false, (122213/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 11, 6, 74, 91, 90, 36], ⟨26, true, (66497/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [51, 2, 73, 7, 83, 34, 80], ⟨126, true, (13141/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [59, 67, 74, 7, 30, 71, 70], ⟨467, true, (9997/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [3, 69, 0, 74, 86, 51, 50], ⟨237, true, (47507/500000)⟩⟩]
def state33 : List Endpoint := [⟨237, true, (47507/500000)⟩, ⟨467, true, (9997/100000)⟩, ⟨126, true, (13141/100000)⟩, ⟨26, true, (66497/500000)⟩, ⟨456, false, (122213/250000)⟩, ⟨679, true, (141409/1000000)⟩, ⟨579, true, (114269/1000000)⟩, ⟨137, false, (7213/12500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [4, 70, 1, 75, 30, 71, 14], ⟨179, true, (47411/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [60, 7, 73, 76, 32, 91, 90], ⟨17, true, (94907/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [61, 8, 74, 77, 93, 31, 29], ⟨67, true, (26037/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [62, 9, 75, 78, 28, 39], ⟨347, true, (144837/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [63, 10, 76, 79, 85, 57, 37], ⟨378, true, (158097/1000000)⟩⟩, ⟨.polynomial 52, [8, 2, 13], ⟨27, true, (342101/1000000)⟩⟩, ⟨.polynomial 44, [27, 97, 19], ⟨34, true, (92269/250000)⟩⟩, ⟨.polynomial 21, [98, 95, 19], ⟨48, true, (320849/1000000)⟩⟩]
def state34 : List Endpoint := [⟨48, true, (320849/1000000)⟩, ⟨34, true, (92269/250000)⟩, ⟨27, true, (342101/1000000)⟩, ⟨378, true, (158097/1000000)⟩, ⟨347, true, (144837/1000000)⟩, ⟨67, true, (26037/250000)⟩, ⟨17, true, (94907/1000000)⟩, ⟨179, true, (47411/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 24, [10, 16, 23], ⟨127, true, (366573/1000000)⟩⟩, ⟨.polynomial 25, [5, 88, 84], ⟨345, true, (330837/1000000)⟩⟩, ⟨.polynomial 26, [23, 86, 29], ⟨349, true, (210029/500000)⟩⟩, ⟨.polynomial 27, [29, 87, 27], ⟨359, true, (409961/1000000)⟩⟩, ⟨.polynomial 28, [22, 88, 17], ⟨379, true, (9023/25000)⟩⟩, ⟨.polynomial 29, [22, 89, 82], ⟨389, true, (161739/500000)⟩⟩, ⟨.polynomial 31, [89, 15, 84], ⟨456, true, (28597/100000)⟩⟩, ⟨.polynomial 0, [90, 87, 21], ⟨459, true, (300269/1000000)⟩⟩]
def state35 : List Endpoint := [⟨459, true, (300269/1000000)⟩, ⟨456, true, (28597/100000)⟩, ⟨389, true, (161739/500000)⟩, ⟨379, true, (9023/25000)⟩, ⟨359, true, (409961/1000000)⟩, ⟨349, true, (210029/500000)⟩, ⟨345, true, (330837/1000000)⟩, ⟨127, true, (366573/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨459, true, (300269/1000000)⟩, ⟨456, true, (28597/100000)⟩, ⟨389, true, (161739/500000)⟩, ⟨379, true, (9023/25000)⟩, ⟨359, true, (409961/1000000)⟩, ⟨349, true, (210029/500000)⟩, ⟨345, true, (330837/1000000)⟩, ⟨127, true, (366573/1000000)⟩, ⟨48, true, (320849/1000000)⟩, ⟨34, true, (92269/250000)⟩, ⟨27, true, (342101/1000000)⟩, ⟨378, true, (158097/1000000)⟩, ⟨67, true, (26037/250000)⟩, ⟨17, true, (94907/1000000)⟩, ⟨179, true, (47411/500000)⟩, ⟨237, true, (47507/500000)⟩, ⟨126, true, (13141/100000)⟩, ⟨26, true, (66497/500000)⟩, ⟨679, true, (141409/1000000)⟩, ⟨137, false, (7213/12500)⟩, ⟨267, true, (104959/1000000)⟩, ⟨16, true, (9389/100000)⟩, ⟨169, true, (5909/62500)⟩, ⟨569, true, (191941/1000000)⟩, ⟨135, false, (669281/1000000)⟩, ⟨36, true, (100363/1000000)⟩, ⟨139, false, (256011/500000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨236, true, (93951/1000000)⟩, ⟨235, true, (25491/250000)⟩, ⟨358, true, (1/5)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 23, 24, 27, 30, 32, 33, 37, 40, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 46, [6, 49, 5, 52, 37], ⟨347, true, (145071/1000000)⟩⟩, ⟨.polynomial 34, [57, 1, 5, 53, 43], ⟨579, true, (22951/200000)⟩⟩, ⟨.polynomial 35, [71, 30, 69, 61, 26], ⟨14, true, (50583/500000)⟩⟩, ⟨.polynomial 54, [72, 51, 69, 60, 29], ⟨15, true, (4699/50000)⟩⟩, ⟨.polynomial 36, [63, 52, 58, 32, 28], ⟨149, true, (50583/500000)⟩⟩, ⟨.polynomial 5, [11, 26, 33, 30, 62, 73, 32], ⟨56, true, (18131/125000)⟩⟩, ⟨.polynomial 6, [12, 22, 34, 35, 65, 67, 30], ⟨246, true, (41639/250000)⟩⟩, ⟨.polynomial 47, [77, 29, 3, 60, 76, 30, 31], ⟨69, true, (24921/250000)⟩⟩]
def state36 : List Endpoint := [⟨69, true, (24921/250000)⟩, ⟨246, true, (41639/250000)⟩, ⟨56, true, (18131/125000)⟩, ⟨149, true, (50583/500000)⟩, ⟨15, true, (4699/50000)⟩, ⟨14, true, (50583/500000)⟩, ⟨579, true, (22951/200000)⟩, ⟨347, true, (145071/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 48, [71, 26, 15, 61, 23, 30, 27], ⟨269, true, (97437/1000000)⟩⟩, ⟨.polynomial 49, [70, 0, 32], ⟨259, true, (191189/500000)⟩⟩, ⟨.polynomial 8, [9, 66, 62], ⟨345, true, (331071/1000000)⟩⟩, ⟨.polynomial 53, [35, 15, 46], ⟨139, false, (3177/6250)⟩⟩, ⟨.polynomial 39, [64, 61, 10], ⟨459, true, (60151/200000)⟩⟩, ⟨.polynomial 50, [21, 58], ⟨248, true, (2611/25000)⟩⟩, ⟨.polynomial 51, [31, 50], ⟨36, true, (100623/1000000)⟩⟩, ⟨.polynomial 42, [5, 59], ⟨59, true, (124469/1000000)⟩⟩]
def state37 : List Endpoint := [⟨59, true, (124469/1000000)⟩, ⟨36, true, (100623/1000000)⟩, ⟨248, true, (2611/25000)⟩, ⟨459, true, (60151/200000)⟩, ⟨139, false, (3177/6250)⟩, ⟨345, true, (331071/1000000)⟩, ⟨259, true, (191189/500000)⟩, ⟨269, true, (97437/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 10, [17, 54], ⟨146, true, (125071/1000000)⟩⟩, ⟨.polynomial 11, [18, 54], ⟨469, true, (75703/500000)⟩⟩, ⟨.polynomial 12, [19, 60], ⟨356, true, (125071/1000000)⟩⟩, ⟨.polynomial 55, [15], ⟨13, true, (4699/50000)⟩⟩, ⟨.polynomial 15, [9], ⟨135, false, (668929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [66, 14, 89, 38, 5, 11, 8], ⟨569, true, (24151/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [67, 15, 90, 39, 35, 29, 73], ⟨167, true, (130333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [68, 16, 91, 40, 89, 83, 18], ⟨169, true, (94573/1000000)⟩⟩]
def state38 : List Endpoint := [⟨169, true, (94573/1000000)⟩, ⟨167, true, (130333/1000000)⟩, ⟨569, true, (24151/125000)⟩, ⟨135, false, (668929/1000000)⟩, ⟨13, true, (4699/50000)⟩, ⟨356, true, (125071/1000000)⟩, ⟨469, true, (75703/500000)⟩, ⟨146, true, (125071/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [68, 85, 18, 41, 33, 88, 13], ⟨346, true, (176097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [59, 45, 37, 42, 33, 11, 75], ⟨468, true, (67527/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [69, 4, 17, 87, 41, 82, 29], ⟨367, true, (126607/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [60, 45, 18, 47, 89, 38, 29], ⟨368, true, (27537/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [70, 80, 84, 27, 57, 21, 89], ⟨267, true, (52519/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [71, 81, 85, 28, 56, 8], ⟨137, false, (115387/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [72, 82, 86, 29, 34, 17], ⟨579, true, (57417/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [58, 14, 86, 6, 34, 80, 45], ⟨679, true, (7079/50000)⟩⟩]
def state39 : List Endpoint := [⟨679, true, (7079/50000)⟩, ⟨579, true, (57417/500000)⟩, ⟨137, false, (115387/200000)⟩, ⟨267, true, (52519/500000)⟩, ⟨368, true, (27537/200000)⟩, ⟨367, true, (126607/1000000)⟩, ⟨468, true, (67527/500000)⟩, ⟨346, true, (176097/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨679, true, (7079/50000)⟩, ⟨579, true, (57417/500000)⟩, ⟨137, false, (115387/200000)⟩, ⟨267, true, (52519/500000)⟩, ⟨368, true, (27537/200000)⟩, ⟨367, true, (126607/1000000)⟩, ⟨468, true, (67527/500000)⟩, ⟨346, true, (176097/1000000)⟩, ⟨169, true, (94573/1000000)⟩, ⟨167, true, (130333/1000000)⟩, ⟨569, true, (24151/125000)⟩, ⟨135, false, (668929/1000000)⟩, ⟨13, true, (4699/50000)⟩, ⟨356, true, (125071/1000000)⟩, ⟨469, true, (75703/500000)⟩, ⟨36, true, (100623/1000000)⟩, ⟨139, false, (3177/6250)⟩, ⟨345, true, (331071/1000000)⟩, ⟨69, true, (24921/250000)⟩, ⟨56, true, (18131/125000)⟩, ⟨149, true, (50583/500000)⟩, ⟨15, true, (4699/50000)⟩, ⟨14, true, (50583/500000)⟩, ⟨347, true, (145071/1000000)⟩, ⟨389, true, (161739/500000)⟩, ⟨349, true, (210029/500000)⟩, ⟨127, true, (366573/1000000)⟩, ⟨27, true, (342101/1000000)⟩, ⟨237, true, (47507/500000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨236, true, (93951/1000000)⟩, ⟨235, true, (25491/250000)⟩, ⟨358, true, (1/5)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 21, 24, 26, 27, 28, 29, 31, 34, 37, 39, 42, 47, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [43, 14, 55, 7, 12, 22, 68], ⟨16, true, (94081/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [43, 11, 56, 14, 45, 40], ⟨456, false, (97769/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 11, 7, 59, 74, 73, 29], ⟨26, true, (66577/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [37, 3, 58, 8, 68, 29, 65], ⟨126, true, (411/3125)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [45, 52, 59, 8, 27, 56, 55], ⟨467, true, (50009/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 54, 0, 59, 27, 26, 4], ⟨17, true, (47683/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [4, 55, 1, 60, 26, 56, 14], ⟨179, true, (23713/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [46, 8, 58, 61, 76, 26, 25], ⟨67, true, (52173/500000)⟩⟩]
def state40 : List Endpoint := [⟨67, true, (52173/500000)⟩, ⟨179, true, (23713/250000)⟩, ⟨17, true, (47683/500000)⟩, ⟨467, true, (50009/500000)⟩, ⟨126, true, (411/3125)⟩, ⟨26, true, (66577/500000)⟩, ⟨456, false, (97769/200000)⟩, ⟨16, true, (94081/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [47, 9, 59, 62, 25, 33], ⟨347, true, (36279/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [48, 10, 60, 63, 69, 42, 33], ⟨378, true, (158199/1000000)⟩⟩, ⟨.polynomial 52, [7, 2, 13], ⟨27, true, (171269/500000)⟩⟩, ⟨.polynomial 44, [26, 80, 18], ⟨34, true, (9243/25000)⟩⟩, ⟨.polynomial 21, [81, 79, 18], ⟨48, true, (160527/500000)⟩⟩, ⟨.polynomial 24, [9, 16, 22], ⟨127, true, (366891/1000000)⟩⟩, ⟨.polynomial 25, [5, 72, 68], ⟨345, true, (82779/250000)⟩⟩, ⟨.polynomial 26, [22, 70, 29], ⟨349, true, (420503/1000000)⟩⟩]
def state41 : List Endpoint := [⟨349, true, (420503/1000000)⟩, ⟨345, true, (82779/250000)⟩, ⟨127, true, (366891/1000000)⟩, ⟨48, true, (160527/500000)⟩, ⟨34, true, (9243/25000)⟩, ⟨27, true, (171269/500000)⟩, ⟨378, true, (158199/1000000)⟩, ⟨347, true, (36279/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 27, [29, 71, 26], ⟨359, true, (411279/1000000)⟩⟩, ⟨.polynomial 28, [22, 72, 17], ⟨379, true, (361187/1000000)⟩⟩, ⟨.polynomial 29, [22, 73, 66], ⟨389, true, (64737/200000)⟩⟩, ⟨.polynomial 31, [73, 14, 68], ⟨456, true, (143009/500000)⟩⟩, ⟨.polynomial 0, [74, 71, 21], ⟨459, true, (150417/500000)⟩⟩, ⟨.polynomial 46, [6, 72, 5, 75, 60], ⟨347, true, (14521/100000)⟩⟩, ⟨.polynomial 34, [80, 1, 5, 76, 66], ⟨579, true, (5753/50000)⟩⟩, ⟨.polynomial 35, [35, 53, 44, 84, 34], ⟨14, true, (51143/500000)⟩⟩]
def state42 : List Endpoint := [⟨14, true, (51143/500000)⟩, ⟨579, true, (5753/50000)⟩, ⟨347, true, (14521/100000)⟩, ⟨459, true, (150417/500000)⟩, ⟨456, true, (143009/500000)⟩, ⟨389, true, (64737/200000)⟩, ⟨379, true, (361187/1000000)⟩, ⟨359, true, (411279/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 54, [36, 74, 92, 83, 40], ⟨15, true, (94843/1000000)⟩⟩, ⟨.polynomial 36, [86, 75, 81, 55, 36], ⟨149, true, (101219/1000000)⟩⟩, ⟨.polynomial 5, [11, 25, 56, 41, 85, 95, 55], ⟨56, true, (14529/100000)⟩⟩, ⟨.polynomial 6, [12, 23, 57, 58, 88, 90, 38], ⟨246, true, (166753/1000000)⟩⟩, ⟨.polynomial 47, [98, 36, 3, 83, 40, 38, 39], ⟨69, true, (50167/500000)⟩⟩, ⟨.polynomial 48, [94, 29, 15, 84, 57, 37, 31], ⟨269, true, (48769/500000)⟩⟩, ⟨.polynomial 49, [93, 0, 40], ⟨259, true, (191873/500000)⟩⟩, ⟨.polynomial 8, [9, 89, 85], ⟨345, true, (33121/100000)⟩⟩]
def state43 : List Endpoint := [⟨345, true, (33121/100000)⟩, ⟨259, true, (191873/500000)⟩, ⟨269, true, (48769/500000)⟩, ⟨69, true, (50167/500000)⟩, ⟨246, true, (166753/1000000)⟩, ⟨56, true, (14529/100000)⟩, ⟨149, true, (101219/1000000)⟩, ⟨15, true, (94843/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨345, true, (33121/100000)⟩, ⟨259, true, (191873/500000)⟩, ⟨269, true, (48769/500000)⟩, ⟨69, true, (50167/500000)⟩, ⟨246, true, (166753/1000000)⟩, ⟨56, true, (14529/100000)⟩, ⟨149, true, (101219/1000000)⟩, ⟨15, true, (94843/1000000)⟩, ⟨14, true, (51143/500000)⟩, ⟨579, true, (5753/50000)⟩, ⟨347, true, (14521/100000)⟩, ⟨456, true, (143009/500000)⟩, ⟨389, true, (64737/200000)⟩, ⟨379, true, (361187/1000000)⟩, ⟨359, true, (411279/1000000)⟩, ⟨349, true, (420503/1000000)⟩, ⟨127, true, (366891/1000000)⟩, ⟨48, true, (160527/500000)⟩, ⟨34, true, (9243/25000)⟩, ⟨27, true, (171269/500000)⟩, ⟨378, true, (158199/1000000)⟩, ⟨67, true, (52173/500000)⟩, ⟨179, true, (23713/250000)⟩, ⟨17, true, (47683/500000)⟩, ⟨26, true, (66577/500000)⟩, ⟨679, true, (7079/50000)⟩, ⟨267, true, (52519/500000)⟩, ⟨135, false, (668929/1000000)⟩, ⟨237, true, (47507/500000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨236, true, (93951/1000000)⟩, ⟨235, true, (25491/250000)⟩, ⟨358, true, (1/5)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 29, 32, 35, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [27, 14, 37], ⟨139, false, (10133/20000)⟩⟩, ⟨.polynomial 39, [55, 52, 10], ⟨459, true, (15053/50000)⟩⟩, ⟨.polynomial 50, [19, 49], ⟨248, true, (104507/1000000)⟩⟩, ⟨.polynomial 51, [27, 41], ⟨36, true, (12593/125000)⟩⟩, ⟨.polynomial 42, [5, 50], ⟨59, true, (62457/500000)⟩⟩, ⟨.polynomial 10, [16, 45], ⟨146, true, (31273/250000)⟩⟩, ⟨.polynomial 11, [17, 45], ⟨469, true, (18929/125000)⟩⟩, ⟨.polynomial 12, [18, 51], ⟨356, true, (31273/250000)⟩⟩]
def state44 : List Endpoint := [⟨356, true, (31273/250000)⟩, ⟨469, true, (18929/125000)⟩, ⟨146, true, (31273/250000)⟩, ⟨59, true, (62457/500000)⟩, ⟨36, true, (12593/125000)⟩, ⟨248, true, (104507/1000000)⟩, ⟨459, true, (15053/50000)⟩, ⟨139, false, (10133/20000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 55, [15], ⟨13, true, (94843/1000000)⟩⟩, ⟨.polynomial 15, [9], ⟨135, false, (66879/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [57, 14, 79, 34, 5, 11, 8], ⟨569, true, (3028/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [58, 15, 80, 35, 34, 27, 64], ⟨167, true, (130487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [59, 16, 81, 36, 80, 74, 18], ⟨169, true, (47293/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [59, 76, 18, 37, 31, 79, 13], ⟨346, true, (88133/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [50, 40, 35, 38, 31, 11, 66], ⟨468, true, (27027/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [60, 4, 17, 78, 43, 73, 28], ⟨367, true, (126641/1000000)⟩⟩]
def state45 : List Endpoint := [⟨367, true, (126641/1000000)⟩, ⟨468, true, (27027/200000)⟩, ⟨346, true, (88133/500000)⟩, ⟨169, true, (47293/500000)⟩, ⟨167, true, (130487/1000000)⟩, ⟨569, true, (3028/15625)⟩, ⟨135, false, (66879/100000)⟩, ⟨13, true, (94843/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [51, 41, 18, 42, 80, 36, 28], ⟨368, true, (17221/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [61, 71, 75, 27, 8, 25, 24], ⟨17, true, (19209/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [62, 72, 76, 28, 49, 22, 81], ⟨267, true, (10507/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [63, 73, 77, 29, 48, 9], ⟨137, false, (576893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [64, 74, 78, 30, 34, 18], ⟨579, true, (14387/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [50, 15, 78, 7, 34, 72, 43], ⟨679, true, (35411/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [65, 15, 77, 8, 13, 30, 90], ⟨16, true, (94361/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [65, 12, 78, 15, 67, 62], ⟨456, false, (488843/1000000)⟩⟩]
def state46 : List Endpoint := [⟨456, false, (488843/1000000)⟩, ⟨16, true, (94361/1000000)⟩, ⟨679, true, (35411/250000)⟩, ⟨579, true, (14387/125000)⟩, ⟨137, false, (576893/1000000)⟩, ⟨267, true, (10507/100000)⟩, ⟨17, true, (19209/200000)⟩, ⟨368, true, (17221/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 12, 8, 81, 96, 95, 43], ⟨26, true, (133227/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [59, 3, 80, 9, 90, 41, 87], ⟨126, true, (32891/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [67, 74, 81, 9, 36, 78, 77], ⟨467, true, (100037/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [3, 76, 0, 81, 93, 59, 58], ⟨237, true, (19003/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [4, 77, 1, 82, 34, 78, 15], ⟨179, true, (18973/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [68, 8, 80, 83, 98, 34, 32], ⟨67, true, (104519/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [69, 9, 81, 84, 30, 45], ⟨347, true, (145229/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [70, 10, 82, 85, 91, 64, 43], ⟨378, true, (158239/1000000)⟩⟩]
def state47 : List Endpoint := [⟨378, true, (158239/1000000)⟩, ⟨347, true, (145229/1000000)⟩, ⟨67, true, (104519/1000000)⟩, ⟨179, true, (18973/200000)⟩, ⟨237, true, (19003/200000)⟩, ⟨467, true, (100037/1000000)⟩, ⟨126, true, (32891/250000)⟩, ⟨26, true, (133227/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨378, true, (158239/1000000)⟩, ⟨347, true, (145229/1000000)⟩, ⟨67, true, (104519/1000000)⟩, ⟨179, true, (18973/200000)⟩, ⟨237, true, (19003/200000)⟩, ⟨467, true, (100037/1000000)⟩, ⟨126, true, (32891/250000)⟩, ⟨26, true, (133227/1000000)⟩, ⟨16, true, (94361/1000000)⟩, ⟨679, true, (35411/250000)⟩, ⟨579, true, (14387/125000)⟩, ⟨137, false, (576893/1000000)⟩, ⟨267, true, (10507/100000)⟩, ⟨17, true, (19209/200000)⟩, ⟨368, true, (17221/125000)⟩, ⟨367, true, (126641/1000000)⟩, ⟨468, true, (27027/200000)⟩, ⟨346, true, (88133/500000)⟩, ⟨169, true, (47293/500000)⟩, ⟨167, true, (130487/1000000)⟩, ⟨569, true, (3028/15625)⟩, ⟨135, false, (66879/100000)⟩, ⟨13, true, (94843/1000000)⟩, ⟨356, true, (31273/250000)⟩, ⟨469, true, (18929/125000)⟩, ⟨36, true, (12593/125000)⟩, ⟨139, false, (10133/20000)⟩, ⟨15, true, (94843/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨236, true, (93951/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 31, 39, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 52, [7, 2, 12], ⟨27, true, (10713/31250)⟩⟩, ⟨.polynomial 44, [26, 68, 18], ⟨34, true, (37001/100000)⟩⟩, ⟨.polynomial 21, [69, 67, 18], ⟨48, true, (64227/200000)⟩⟩, ⟨.polynomial 24, [9, 15, 22], ⟨127, true, (367121/1000000)⟩⟩, ⟨.polynomial 25, [5, 60, 56], ⟨345, true, (331229/1000000)⟩⟩, ⟨.polynomial 26, [22, 58, 29], ⟨349, true, (210349/500000)⟩⟩, ⟨.polynomial 27, [29, 59, 26], ⟨359, true, (102971/250000)⟩⟩, ⟨.polynomial 28, [22, 60, 16], ⟨379, true, (72257/200000)⟩⟩]
def state48 : List Endpoint := [⟨379, true, (72257/200000)⟩, ⟨359, true, (102971/250000)⟩, ⟨349, true, (210349/500000)⟩, ⟨345, true, (331229/1000000)⟩, ⟨127, true, (367121/1000000)⟩, ⟨48, true, (64227/200000)⟩, ⟨34, true, (37001/100000)⟩, ⟨27, true, (10713/31250)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 29, [22, 61, 54], ⟨389, true, (40471/125000)⟩⟩, ⟨.polynomial 31, [61, 14, 56], ⟨456, true, (286037/1000000)⟩⟩, ⟨.polynomial 0, [62, 59, 20], ⟨459, true, (37637/125000)⟩⟩, ⟨.polynomial 46, [6, 60, 5, 63, 48], ⟨347, true, (14527/100000)⟩⟩, ⟨.polynomial 34, [68, 1, 5, 64, 54], ⟨579, true, (72/625)⟩⟩, ⟨.polynomial 35, [35, 42, 40, 72, 34], ⟨14, true, (103247/1000000)⟩⟩, ⟨.polynomial 54, [36, 62, 80, 71, 40], ⟨15, true, (47657/500000)⟩⟩, ⟨.polynomial 36, [74, 63, 69, 44, 36], ⟨149, true, (2531/25000)⟩⟩]
def state49 : List Endpoint := [⟨149, true, (2531/25000)⟩, ⟨15, true, (47657/500000)⟩, ⟨14, true, (103247/1000000)⟩, ⟨579, true, (72/625)⟩, ⟨347, true, (14527/100000)⟩, ⟨459, true, (37637/125000)⟩, ⟨456, true, (286037/1000000)⟩, ⟨389, true, (40471/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 5, [11, 24, 45, 41, 73, 83, 44], ⟨56, true, (145491/1000000)⟩⟩, ⟨.polynomial 6, [12, 23, 46, 47, 76, 78, 38], ⟨246, true, (166831/1000000)⟩⟩, ⟨.polynomial 47, [86, 36, 3, 71, 40, 38, 39], ⟨69, true, (100761/1000000)⟩⟩, ⟨.polynomial 48, [82, 28, 15, 72, 23, 37, 30], ⟨269, true, (19519/200000)⟩⟩, ⟨.polynomial 49, [81, 0, 40], ⟨259, true, (384387/1000000)⟩⟩, ⟨.polynomial 8, [9, 77, 73], ⟨345, true, (33127/100000)⟩⟩, ⟨.polynomial 53, [43, 15, 57], ⟨139, false, (252953/500000)⟩⟩, ⟨.polynomial 39, [75, 72, 10], ⟨459, true, (753/2500)⟩⟩]
def state50 : List Endpoint := [⟨459, true, (753/2500)⟩, ⟨139, false, (252953/500000)⟩, ⟨345, true, (33127/100000)⟩, ⟨259, true, (384387/1000000)⟩, ⟨269, true, (19519/200000)⟩, ⟨69, true, (100761/1000000)⟩, ⟨246, true, (166831/1000000)⟩, ⟨56, true, (145491/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 50, [21, 69], ⟨248, true, (104533/1000000)⟩⟩, ⟨.polynomial 51, [32, 61], ⟨36, true, (100799/1000000)⟩⟩, ⟨.polynomial 42, [5, 70], ⟨59, true, (125123/1000000)⟩⟩, ⟨.polynomial 10, [17, 65], ⟨146, true, (1251/10000)⟩⟩, ⟨.polynomial 11, [18, 65], ⟨469, true, (75721/500000)⟩⟩, ⟨.polynomial 12, [19, 71], ⟨356, true, (1251/10000)⟩⟩, ⟨.polynomial 55, [15], ⟨13, true, (47657/500000)⟩⟩, ⟨.polynomial 15, [9], ⟨135, false, (66873/100000)⟩⟩]
def state51 : List Endpoint := [⟨135, false, (66873/100000)⟩, ⟨13, true, (47657/500000)⟩, ⟨356, true, (1251/10000)⟩, ⟨469, true, (75721/500000)⟩, ⟨146, true, (1251/10000)⟩, ⟨59, true, (125123/1000000)⟩, ⟨36, true, (100799/1000000)⟩, ⟨248, true, (104533/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [77, 14, 99, 39, 5, 11, 8], ⟨569, true, (12129/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [78, 15, 100, 40, 46, 29, 84], ⟨167, true, (65341/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [79, 16, 101, 41, 100, 94, 18], ⟨169, true, (94591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [79, 96, 18, 42, 33, 99, 13], ⟨346, true, (176341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [70, 48, 38, 43, 33, 11, 86], ⟨468, true, (13517/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [80, 4, 17, 98, 41, 93, 29], ⟨367, true, (63327/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [71, 47, 18, 50, 100, 38, 29], ⟨368, true, (137803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [81, 91, 95, 27, 8, 25, 24], ⟨17, true, (19319/200000)⟩⟩]
def state52 : List Endpoint := [⟨17, true, (19319/200000)⟩, ⟨368, true, (137803/1000000)⟩, ⟨367, true, (63327/500000)⟩, ⟨468, true, (13517/100000)⟩, ⟨346, true, (176341/1000000)⟩, ⟨169, true, (94591/1000000)⟩, ⟨167, true, (65341/500000)⟩, ⟨569, true, (12129/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨17, true, (19319/200000)⟩, ⟨368, true, (137803/1000000)⟩, ⟨367, true, (63327/500000)⟩, ⟨468, true, (13517/100000)⟩, ⟨346, true, (176341/1000000)⟩, ⟨169, true, (94591/1000000)⟩, ⟨167, true, (65341/500000)⟩, ⟨569, true, (12129/62500)⟩, ⟨135, false, (66873/100000)⟩, ⟨13, true, (47657/500000)⟩, ⟨356, true, (1251/10000)⟩, ⟨469, true, (75721/500000)⟩, ⟨146, true, (1251/10000)⟩, ⟨36, true, (100799/1000000)⟩, ⟨459, true, (753/2500)⟩, ⟨139, false, (252953/500000)⟩, ⟨345, true, (33127/100000)⟩, ⟨69, true, (100761/1000000)⟩, ⟨246, true, (166831/1000000)⟩, ⟨56, true, (145491/1000000)⟩, ⟨149, true, (2531/25000)⟩, ⟨14, true, (103247/1000000)⟩, ⟨347, true, (14527/100000)⟩, ⟨379, true, (72257/200000)⟩, ⟨359, true, (102971/250000)⟩, ⟨349, true, (210349/500000)⟩, ⟨127, true, (367121/1000000)⟩, ⟨27, true, (10713/31250)⟩, ⟨179, true, (18973/200000)⟩, ⟨237, true, (19003/200000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨236, true, (93951/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨379, false, (660493/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 21, 22, 23, 24, 26, 28, 32, 33, 34, 36, 39, 43, 44, 68, 69, 70, 71, 72, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [41, 51, 55, 22, 32, 18, 60], ⟨267, true, (52541/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [42, 52, 56, 23, 31, 9], ⟨137, false, (923/1600)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [43, 53, 57, 24, 26, 16], ⟨579, true, (115217/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [33, 15, 57, 7, 26, 51, 31], ⟨679, true, (35417/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [44, 15, 56, 8, 13, 25, 69], ⟨16, true, (11819/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [44, 12, 57, 15, 46, 41], ⟨456, false, (244421/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 12, 8, 60, 75, 74, 33], ⟨26, true, (133273/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [41, 3, 59, 9, 69, 33, 66], ⟨126, true, (131597/1000000)⟩⟩]
def state53 : List Endpoint := [⟨126, true, (131597/1000000)⟩, ⟨26, true, (133273/1000000)⟩, ⟨456, false, (244421/500000)⟩, ⟨16, true, (11819/125000)⟩, ⟨679, true, (35417/250000)⟩, ⟨579, true, (115217/1000000)⟩, ⟨137, false, (923/1600)⟩, ⟨267, true, (52541/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [46, 53, 60, 9, 30, 57, 56], ⟨467, true, (20009/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [3, 55, 0, 60, 29, 56, 14], ⟨179, true, (9487/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [46, 7, 58, 61, 76, 29, 27], ⟨67, true, (327/3125)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [47, 8, 59, 62, 27, 36], ⟨347, true, (72639/500000)⟩⟩, ⟨.polynomial 52, [5, 1, 11], ⟨27, true, (68599/200000)⟩⟩, ⟨.polynomial 44, [26, 79, 17], ⟨34, true, (18507/50000)⟩⟩, ⟨.polynomial 21, [80, 78, 17], ⟨48, true, (32117/100000)⟩⟩, ⟨.polynomial 24, [7, 14, 21], ⟨127, true, (367361/1000000)⟩⟩]
def state54 : List Endpoint := [⟨127, true, (367361/1000000)⟩, ⟨48, true, (32117/100000)⟩, ⟨34, true, (18507/50000)⟩, ⟨27, true, (68599/200000)⟩, ⟨347, true, (72639/500000)⟩, ⟨67, true, (327/3125)⟩, ⟨179, true, (9487/100000)⟩, ⟨467, true, (20009/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 25, [4, 71, 67], ⟨345, true, (165639/500000)⟩⟩, ⟨.polynomial 26, [21, 69, 28], ⟨349, true, (420783/1000000)⟩⟩, ⟨.polynomial 27, [28, 70, 25], ⟨359, true, (103041/250000)⟩⟩, ⟨.polynomial 28, [21, 71, 15], ⟨379, true, (180661/500000)⟩⟩, ⟨.polynomial 31, [71, 11, 66], ⟨456, true, (57209/200000)⟩⟩, ⟨.polynomial 0, [72, 69, 18], ⟨459, true, (301217/1000000)⟩⟩, ⟨.polynomial 46, [5, 70, 4, 73, 58], ⟨347, true, (9081/62500)⟩⟩, ⟨.polynomial 34, [78, 1, 4, 74, 64], ⟨579, true, (1801/15625)⟩⟩]
def state55 : List Endpoint := [⟨579, true, (1801/15625)⟩, ⟨347, true, (9081/62500)⟩, ⟨459, true, (301217/1000000)⟩, ⟨456, true, (57209/200000)⟩, ⟨379, true, (180661/500000)⟩, ⟨359, true, (103041/250000)⟩, ⟨349, true, (420783/1000000)⟩, ⟨345, true, (165639/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨579, true, (1801/15625)⟩, ⟨347, true, (9081/62500)⟩, ⟨456, true, (57209/200000)⟩, ⟨379, true, (180661/500000)⟩, ⟨359, true, (103041/250000)⟩, ⟨345, true, (165639/500000)⟩, ⟨127, true, (367361/1000000)⟩, ⟨48, true, (32117/100000)⟩, ⟨34, true, (18507/50000)⟩, ⟨27, true, (68599/200000)⟩, ⟨67, true, (327/3125)⟩, ⟨179, true, (9487/100000)⟩, ⟨126, true, (131597/1000000)⟩, ⟨26, true, (133273/1000000)⟩, ⟨16, true, (11819/125000)⟩, ⟨679, true, (35417/250000)⟩, ⟨137, false, (923/1600)⟩, ⟨267, true, (52541/500000)⟩, ⟨17, true, (19319/200000)⟩, ⟨169, true, (94591/1000000)⟩, ⟨569, true, (12129/62500)⟩, ⟨135, false, (66873/100000)⟩, ⟨13, true, (47657/500000)⟩, ⟨36, true, (100799/1000000)⟩, ⟨139, false, (252953/500000)⟩, ⟨237, true, (19003/200000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨236, true, (93951/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨379, false, (660493/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 24, 29, 31, 32, 33, 37, 39, 53, 54, 55, 56, 57, 58, 59, 60, 61, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 54, [22, 38, 56, 47, 24], ⟨15, true, (95541/1000000)⟩⟩, ⟨.polynomial 36, [50, 39, 45, 28, 22], ⟨149, true, (81/800)⟩⟩, ⟨.polynomial 5, [7, 16, 29, 25, 49, 59, 28], ⟨56, true, (145613/1000000)⟩⟩, ⟨.polynomial 6, [8, 15, 30, 31, 52, 54, 24], ⟨246, true, (20859/125000)⟩⟩, ⟨.polynomial 47, [62, 23, 3, 47, 26, 24, 25], ⟨69, true, (5049/50000)⟩⟩, ⟨.polynomial 48, [58, 20, 11, 48, 30, 24, 21], ⟨269, true, (48821/500000)⟩⟩, ⟨.polynomial 49, [57, 0, 26], ⟨259, true, (192353/500000)⟩⟩, ⟨.polynomial 8, [8, 53, 49], ⟨345, true, (10353/31250)⟩⟩]
def state56 : List Endpoint := [⟨345, true, (10353/31250)⟩, ⟨259, true, (192353/500000)⟩, ⟨269, true, (48821/500000)⟩, ⟨69, true, (5049/50000)⟩, ⟨246, true, (20859/125000)⟩, ⟨56, true, (145613/1000000)⟩, ⟨149, true, (81/800)⟩, ⟨15, true, (95541/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 39, [50, 47, 8], ⟨459, true, (18829/62500)⟩⟩, ⟨.polynomial 50, [16, 46], ⟨248, true, (20909/200000)⟩⟩, ⟨.polynomial 42, [3, 46], ⟨59, true, (62613/500000)⟩⟩, ⟨.polynomial 10, [13, 44], ⟨146, true, (7819/62500)⟩⟩, ⟨.polynomial 12, [14, 46], ⟨356, true, (7819/62500)⟩⟩, ⟨.polynomial 15, [5], ⟨135, false, (20897/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [51, 10, 71, 27, 3, 7, 5], ⟨569, true, (194201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [52, 11, 72, 28, 33, 21, 56], ⟨167, true, (4089/31250)⟩⟩]
def state57 : List Endpoint := [⟨167, true, (4089/31250)⟩, ⟨569, true, (194201/1000000)⟩, ⟨135, false, (20897/31250)⟩, ⟨356, true, (7819/62500)⟩, ⟨146, true, (7819/62500)⟩, ⟨59, true, (62613/500000)⟩, ⟨248, true, (20909/200000)⟩, ⟨459, true, (18829/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [53, 12, 73, 29, 72, 66, 14], ⟨169, true, (94593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [53, 68, 14, 30, 25, 71, 9], ⟨346, true, (8819/50000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [49, 35, 28, 31, 25, 8, 58], ⟨468, true, (27037/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [54, 4, 13, 70, 44, 65, 22], ⟨367, true, (126659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [54, 62, 66, 21, 48, 16, 71], ⟨267, true, (105089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [55, 63, 67, 22, 47, 7], ⟨137, false, (576867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [56, 64, 68, 23, 26, 13], ⟨579, true, (14409/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [49, 11, 68, 5, 26, 62, 34], ⟨679, true, (70839/500000)⟩⟩]
def state58 : List Endpoint := [⟨679, true, (70839/500000)⟩, ⟨579, true, (14409/125000)⟩, ⟨137, false, (576867/1000000)⟩, ⟨267, true, (105089/1000000)⟩, ⟨367, true, (126659/1000000)⟩, ⟨468, true, (27037/200000)⟩, ⟨346, true, (8819/50000)⟩, ⟨169, true, (94593/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨679, true, (70839/500000)⟩, ⟨579, true, (14409/125000)⟩, ⟨137, false, (576867/1000000)⟩, ⟨267, true, (105089/1000000)⟩, ⟨367, true, (126659/1000000)⟩, ⟨468, true, (27037/200000)⟩, ⟨169, true, (94593/1000000)⟩, ⟨167, true, (4089/31250)⟩, ⟨569, true, (194201/1000000)⟩, ⟨356, true, (7819/62500)⟩, ⟨69, true, (5049/50000)⟩, ⟨56, true, (145613/1000000)⟩, ⟨127, true, (367361/1000000)⟩, ⟨27, true, (68599/200000)⟩, ⟨237, true, (19003/200000)⟩, ⟨358, true, (1/5)⟩, ⟨379, false, (660493/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨345, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 19, 21, 30, 33, 49, 53, 54, 55, 56, 58, 61, 62, 63, 64, 66, 67, 69, 70, 72, 74, 75, 76, 77, 79, 80, 81, 83, 84] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 7, 4, 26, 37, 36, 13], ⟨26, true, (133303/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [17, 1, 26, 5, 33, 13, 30], ⟨126, true, (131631/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [20, 3, 24, 26, 37, 13, 12], ⟨67, true, (52353/500000)⟩⟩, ⟨.polynomial 21, [38, 36, 8], ⟨48, true, (64237/200000)⟩⟩, ⟨.polynomial 24, [2, 7, 11], ⟨127, true, (22973/62500)⟩⟩, ⟨.polynomial 27, [14, 30, 13], ⟨359, true, (82461/200000)⟩⟩, ⟨.polynomial 0, [30, 28, 7], ⟨459, true, (37659/125000)⟩⟩, ⟨.polynomial 34, [34, 0, 1, 31, 26], ⟨579, true, (3603/31250)⟩⟩]
def state59 : List Endpoint := [⟨579, true, (3603/31250)⟩, ⟨459, true, (37659/125000)⟩, ⟨359, true, (82461/200000)⟩, ⟨127, true, (22973/62500)⟩, ⟨48, true, (64237/200000)⟩, ⟨67, true, (52353/500000)⟩, ⟨126, true, (131631/1000000)⟩, ⟨26, true, (133303/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 48, [40, 8, 3, 33, 22, 14, 10], ⟨269, true, (48839/500000)⟩⟩, ⟨.polynomial 49, [39, 0, 17], ⟨259, true, (384879/1000000)⟩⟩, ⟨.polynomial 39, [34, 32, 2], ⟨459, true, (18831/62500)⟩⟩, ⟨.polynomial 50, [7, 31], ⟨248, true, (104549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [29, 15, 9, 11, 8, 0, 35], ⟨468, true, (16899/125000)⟩⟩]
def state60 : List Endpoint := [⟨468, true, (16899/125000)⟩, ⟨248, true, (104549/1000000)⟩, ⟨459, true, (18831/62500)⟩, ⟨259, true, (384879/1000000)⟩, ⟨269, true, (48839/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-64237/200000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-384879/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-1/5),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-82461/200000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((43669/62500),[]), (1,[3, 12])]
def factor5 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-16899/125000),[])]
def factor6 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-48839/500000),[])]
def factor7 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2]),(-1,[4])]
def factor11 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor17 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor18 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (2,4,5,6) [7] false
end CoordinateRelation19
def factor19 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 7]), (-1,[1, 7]), (-1,[6])]
def factor20 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5]),(-1,[3])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation32
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (64237/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((64237/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (384879/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((384879/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (82461/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((82461/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (18831/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((18831/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (16899/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((16899/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (48839/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((48839/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation32.terms (by simpa [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((130197/1000000),(555561/1000000)), ((31459/250000),(234583/500000)), ((510591/1000000),(83701/100000)), ((425549/1000000),(700783/1000000)), ((510591/1000000),(83701/100000)), ((425549/1000000),(434627/500000)), ((6289/20000),(586947/1000000)), ((223141/1000000),(548503/1000000)), ((120681/200000),(220/251)), ((69947/125000),(220/251)), ((730503/1000000),1), ((130197/1000000),(390259/1000000)), ((31459/250000),(105401/250000)), ((24883/40000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(181479/250000)), ((116429/250000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(10786/15625)), ((43301/200000),(690307/1000000)), ((383893/1000000),(220/251)), ((258709/500000),(220/251)), ((314759/500000),1), ((31/251),(553367/1000000)), ((31/251),(436367/1000000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(55531/100000)⟩, ⟨1,4,true,(116429/250000)⟩, ⟨1,12,false,(15363/31250)⟩, ⟨2,10,true,(314759/500000)⟩, ⟨3,12,false,(46419/100000)⟩, ⟨4,3,false,(181479/250000)⟩, ⟨4,12,false,(436367/1000000)⟩, ⟨5,11,false,(553367/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((116429/250000),(845621/1000000)), ((23343/55000),(181479/250000)), ((116429/250000),(845621/1000000)), ((23343/55000),(220/251)), ((221183/1000000),(10786/15625)), ((43301/200000),(586359/1000000)), ((269393/500000),(220/251)), ((278451/500000),(220/251)), ((314759/500000),1), ((31/251),(137963/250000)), ((31/251),(436367/1000000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨6,6,true,(221183/1000000)⟩, ⟨7,8,true,(269393/500000)⟩, ⟨8,9,true,(278451/500000)⟩, ⟨9,7,false,(586359/1000000)⟩, ⟨10,2,true,(116429/250000)⟩, ⟨11,2,false,(845621/1000000)⟩, ⟨11,11,false,(137963/250000)⟩, ⟨12,4,false,(845621/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(560087/1000000)), ((6219/50000),(97509/200000)), ((116429/250000),(845621/1000000)), ((424841/1000000),(181479/250000)), ((116429/250000),(845621/1000000)), ((23343/55000),(217803/250000)), ((221183/1000000),(333747/500000)), ((43301/200000),(586359/1000000)), ((269393/500000),(220/251)), ((278451/500000),(220/251)), ((314759/500000),1), ((31/251),(137963/250000)), ((6219/50000),(436367/1000000)), ((611627/1000000),1)]
def cutGroup2 : List Cut := [⟨13,5,false,(217803/250000)⟩, ⟨14,12,true,(6219/50000)⟩, ⟨15,1,true,(6219/50000)⟩, ⟨16,6,false,(336719/500000)⟩, ⟨17,1,false,(97509/200000)⟩, ⟨17,3,true,(424841/1000000)⟩, ⟨18,0,false,(560087/1000000)⟩, ⟨19,6,false,(333747/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((8059/62500),(560087/1000000)), ((125291/1000000),(97509/200000)), ((116429/250000),(211043/250000)), ((424841/1000000),(181479/250000)), ((51017/100000),(845621/1000000)), ((23343/55000),(217803/250000)), ((221183/1000000),(333747/500000)), ((43301/200000),(586359/1000000)), ((269393/500000),(220/251)), ((278451/500000),(220/251)), ((344427/500000),1), ((129107/1000000),(404731/1000000)), ((125291/1000000),(436367/1000000)), ((611627/1000000),1)]
def cutGroup3 : List Cut := [⟨20,0,true,(8059/62500)⟩, ⟨21,1,true,(125291/1000000)⟩, ⟨0,11,false,(404731/1000000)⟩, ⟨22,12,true,(125291/1000000)⟩, ⟨23,11,true,(129107/1000000)⟩, ⟨1,4,true,(51017/100000)⟩, ⟨24,2,false,(211043/250000)⟩, ⟨24,10,true,(344427/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((8059/62500),(560087/1000000)), ((125291/1000000),(97509/200000)), ((116429/250000),(211043/250000)), ((424841/1000000),(177861/250000)), ((51017/100000),(845621/1000000)), ((23343/55000),(870893/1000000)), ((222969/1000000),(604507/1000000)), ((11099/50000),(586359/1000000)), ((269393/500000),(220/251)), ((278451/500000),(220/251)), ((344427/500000),1), ((129107/1000000),(404731/1000000)), ((125291/1000000),(426017/1000000)), ((619677/1000000),1)]
def cutGroup4 : List Cut := [⟨3,12,false,(108329/250000)⟩, ⟨4,3,false,(177861/250000)⟩, ⟨4,12,false,(426017/1000000)⟩, ⟨25,5,false,(870893/1000000)⟩, ⟨25,13,true,(619677/1000000)⟩, ⟨26,7,true,(11099/50000)⟩, ⟨27,6,false,(604507/1000000)⟩, ⟨6,6,true,(222969/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((129367/1000000),(560087/1000000)), ((125291/1000000),(97509/200000)), ((51017/100000),(211043/250000)), ((424841/1000000),(177861/250000)), ((51017/100000),(211043/250000)), ((424841/1000000),(870893/1000000)), ((36709/125000),(604507/1000000)), ((11099/50000),(69823/125000)), ((36467/62500),(220/251)), ((34917/62500),(220/251)), ((344427/500000),1), ((129107/1000000),(404731/1000000)), ((125291/1000000),(426017/1000000)), ((619677/1000000),1)]
def cutGroup5 : List Cut := [⟨7,8,true,(36467/62500)⟩, ⟨28,6,true,(36709/125000)⟩, ⟨8,9,true,(34917/62500)⟩, ⟨9,7,false,(69823/125000)⟩, ⟨29,5,true,(424841/1000000)⟩, ⟨10,2,true,(51017/100000)⟩, ⟨10,4,false,(211043/250000)⟩, ⟨30,0,true,(129367/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((129367/1000000),(560087/1000000)), ((125581/1000000),(1491/3125)), ((51017/100000),(210057/250000)), ((17017/40000),(177861/250000)), ((51017/100000),(210057/250000)), ((424841/1000000),(869919/1000000)), ((36709/125000),(604507/1000000)), ((11099/50000),(69823/125000)), ((36467/62500),(220/251)), ((34917/62500),(220/251)), ((344427/500000),1), ((129367/1000000),(404731/1000000)), ((125581/1000000),(426017/1000000)), ((619677/1000000),1)]
def cutGroup6 : List Cut := [⟨31,11,true,(129367/1000000)⟩, ⟨11,2,false,(210057/250000)⟩, ⟨12,4,false,(210057/250000)⟩, ⟨13,5,false,(869919/1000000)⟩, ⟨14,12,true,(125581/1000000)⟩, ⟨15,1,true,(125581/1000000)⟩, ⟨17,1,false,(1491/3125)⟩, ⟨17,3,true,(17017/40000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((65067/500000),(34829/62500)), ((7857/62500),(1491/3125)), ((51017/100000),(210057/250000)), ((17017/40000),(177861/250000)), ((510591/1000000),(210057/250000)), ((17017/40000),(869919/1000000)), ((36709/125000),(604507/1000000)), ((11099/50000),(69823/125000)), ((36467/62500),(220/251)), ((34917/62500),(220/251)), ((344427/500000),1), ((65079/500000),(390259/1000000)), ((7857/62500),(426017/1000000)), ((619677/1000000),1)]
def cutGroup7 : List Cut := [⟨18,0,false,(34829/62500)⟩, ⟨32,5,true,(17017/40000)⟩, ⟨20,0,true,(65067/500000)⟩, ⟨21,1,true,(7857/62500)⟩, ⟨0,11,false,(390259/1000000)⟩, ⟨22,12,true,(7857/62500)⟩, ⟨23,11,true,(65079/500000)⟩, ⟨1,4,true,(510591/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((65067/500000),(34829/62500)), ((7857/62500),(1491/3125)), ((51017/100000),(84001/100000)), ((17017/40000),(700783/1000000)), ((510591/1000000),(210057/250000)), ((17017/40000),(434921/500000)), ((36709/125000),(586947/1000000)), ((223141/1000000),(69823/125000)), ((36467/62500),(220/251)), ((34917/62500),(220/251)), ((730503/1000000),1), ((65079/500000),(390259/1000000)), ((7857/62500),(105401/250000)), ((24883/40000),1)]
def cutGroup8 : List Cut := [⟨24,2,false,(84001/100000)⟩, ⟨24,10,true,(730503/1000000)⟩, ⟨4,3,false,(700783/1000000)⟩, ⟨4,12,false,(105401/250000)⟩, ⟨25,5,false,(434921/500000)⟩, ⟨25,13,true,(24883/40000)⟩, ⟨26,7,true,(223141/1000000)⟩, ⟨27,6,false,(586947/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((130197/1000000),(34829/62500)), ((7857/62500),(1491/3125)), ((510591/1000000),(84001/100000)), ((17017/40000),(700783/1000000)), ((510591/1000000),(84001/100000)), ((17017/40000),(434921/500000)), ((6289/20000),(586947/1000000)), ((223141/1000000),(548503/1000000)), ((120681/200000),(220/251)), ((69947/125000),(220/251)), ((730503/1000000),1), ((130197/1000000),(390259/1000000)), ((7857/62500),(105401/250000)), ((24883/40000),1)]
def cutGroup9 : List Cut := [⟨7,8,true,(120681/200000)⟩, ⟨28,6,true,(6289/20000)⟩, ⟨8,9,true,(69947/125000)⟩, ⟨9,7,false,(548503/1000000)⟩, ⟨10,2,true,(510591/1000000)⟩, ⟨10,4,false,(84001/100000)⟩, ⟨30,0,true,(130197/1000000)⟩, ⟨31,11,true,(130197/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((130197/1000000),(555561/1000000)), ((31459/250000),(234583/500000)), ((510591/1000000),(83701/100000)), ((425549/1000000),(700783/1000000)), ((510591/1000000),(83701/100000)), ((17017/40000),(434627/500000)), ((6289/20000),(586947/1000000)), ((223141/1000000),(548503/1000000)), ((120681/200000),(220/251)), ((69947/125000),(220/251)), ((730503/1000000),1), ((130197/1000000),(390259/1000000)), ((31459/250000),(105401/250000)), ((24883/40000),1)]
def cutGroup10 : List Cut := [⟨11,2,false,(83701/100000)⟩, ⟨12,4,false,(83701/100000)⟩, ⟨13,5,false,(434627/500000)⟩, ⟨14,12,true,(31459/250000)⟩, ⟨15,1,true,(31459/250000)⟩, ⟨17,1,false,(234583/500000)⟩, ⟨17,3,true,(425549/1000000)⟩, ⟨18,0,false,(555561/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨32,5,true,(425549/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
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
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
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
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  exact coordinate_bounds p hbox hs hstate60


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,8,6) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,9) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-148899286887/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((5422111431/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-21515684556887/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((14898665729/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-273643815917/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((22513359351/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1597052028197/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-379962306177/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((19089/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((72110759/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((13153153289/500000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8218732599/250000000000))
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
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((826000881/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (2,7,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb14 := (Bracket.fact (7,0,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,0,3) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (7,0,4) true) :: tb15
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
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,8,6) false) := by
    apply Bracket.fact_intro (9,8,6) false
    change sarea (W 9) (W 8) (W 6) < 0
    by_contra! hn
    have hc := p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide)
    have hp : 0 < Bracket.eval W (9,8,6) := lt_of_le_of_ne hn hc.symm
    exact p.not_two_in_cap (p.interior 2).2.1 (p.interior 3).2.2.2 3
      ⟨Bracket.read_sound (b := (8,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,9,6)) (sg := true) ht19 (by decide), hp⟩ ⟨Bracket.read_sound (b := (8,4,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,9,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,8,7)) (sg := true) ht19 (by decide)⟩
  let tb20 := (Bracket.fact (9,8,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨458, false, (359888007523/1000000000000)⟩, ⟨456, false, (246437589961/500000000000)⟩, ⟨145, false, (574451/1000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨134, false, (783234223639/1000000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨129, false, (224463019231/500000000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨125, false, (98614483547/125000000000)⟩, ⟨249, false, (218541/250000)⟩, ⟨16, false, (433787288979/1000000000000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨35, false, (83701/100000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨29, false, (231486785143/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (340080881283/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (425549/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (425549/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (409065736299/1000000000000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (16144336689/50000000000)⟩, ⟨37, true, (148899286887/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨34, true, (35125134129/125000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (85022409309/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((85022409309/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (58766576403/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((58766576403/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (359888007523/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((359888007523/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (246437589961/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((246437589961/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (574451/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((574451/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (127912620309/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((127912620309/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (355587/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((355587/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (151807752633/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((151807752633/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (783234223639/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((783234223639/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (489409/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((489409/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (224463019231/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((224463019231/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (355587/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((355587/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (98614483547/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((98614483547/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (218541/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((218541/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (433787288979/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((433787288979/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (869803/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((869803/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (235579643259/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((235579643259/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (83701/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((83701/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (33855663311/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((33855663311/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (231486785143/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((231486785143/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (66845007191/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((66845007191/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (168381445121/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((168381445121/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (155923556213/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((155923556213/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (340080881283/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-340080881283/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (510591/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-510591/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (425549/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-425549/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (425549/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-425549/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (409065736299/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-409065736299/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (16144336689/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-16144336689/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (148899286887/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-148899286887/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (510591/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-510591/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (35125134129/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-35125134129/125000000000))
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
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,8,9⟩
def clause : Clause := [[(-1,[45, 89]), (-1,[48, 59]), (1,[49, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,8,9⟩
def clause : Clause := [[(-1,[345, 389]), (-1,[348, 359]), (1,[349, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(1,[347, 579]), (-1,[357, 479]), (-1,[379, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (1,[356, 24]), (-1,[256, 34]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 2 3 5 8
def clause : Clause := [[(-1,[235, 48]), (-1,[358, 24]), (1,[258, 34]), (-1,[238, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (1,[569, 24]), (-1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (1,[156, 34]), (-1,[136, 45]), (-1,[356, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(-1,[46, 258]), (1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [[(-1,[345, 269]), (-1,[459, 236]), (1,[359, 246]), (-1,[349, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 4 2 5 1 6
def clause : Clause := [[(1,[125, 346]), (-1,[156, 234]), (-1,[126, 345]), (-1,[256, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 6 0 5 8 9
def clause : Clause := [[(1,[58, 469]), (-1,[589, 46]), (-1,[89, 456]), (-1,[59, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(-1,[58, 479]), (1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (3,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (4,6,0,1,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (4,6,0,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (5,6,2,3,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (4,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (5,6,2,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (3,1,9,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (1,5,4,6,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,7,9) 6
def clause : Clause := [[(1,[379]), (-1,[367]), (-1,[679]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [[(1,[345, 579]), (-1,[357, 459]), (-1,[359, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(1,[247, 579]), (-1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 9 2 3 1 7
def clause : Clause := [[(-1,[123, 679]), (1,[137, 269]), (-1,[127, 369]), (-1,[237, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.supportPent (5,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [[(-1,[245, 479]), (1,[247, 459]), (-1,[249, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,3,5,7,9⟩
def clause : Clause := [[(-1,[345, 479]), (1,[347, 459]), (-1,[349, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.supportPent (0,6,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.supportPent (1,7,4,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (1,[146, 25]), (-1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(1,[136, 259]), (-1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(-1,[146, 359]), (-1,[169, 345]), (1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (1,[135, 269]), (-1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨1,0,2,7,9⟩
def clause : Clause := [[(-1,[12, 179]), (1,[17, 129]), (-1,[19, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.supportPent (0,1,9,6,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(-1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [[(-1,[24, 369]), (1,[249, 36]), (-1,[49, 236]), (-1,[29, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (1,[235, 346]), (-1,[236, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 2 7 0 3 6 9
def clause : Clause := [[(1,[36, 279]), (-1,[369, 27]), (-1,[69, 237]), (-1,[39, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(-1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 3 6 2 1 7 9
def clause : Clause := [[(-1,[127, 369]), (-1,[179, 236]), (1,[279, 136]), (-1,[129, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,3,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,1,9,7,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 5 4 6 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C79.terms (by simpa [C79.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,8,3,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,4,6,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C96.terms (by simpa [C96.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,6,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 45, 35], ⟨347, false, (303409/1000000)⟩⟩, ⟨.polynomial 1, [2, 36, 31], ⟨579, false, (284133/1000000)⟩⟩, ⟨.polynomial 2, [76, 66, 74, 71, 17], ⟨49, true, (667/5000)⟩⟩, ⟨.polynomial 3, [87, 47, 81, 62, 20], ⟨235, true, (5957/50000)⟩⟩, ⟨.polynomial 4, [54, 42, 52, 47, 11], ⟨358, true, (4273/31250)⟩⟩, ⟨.polynomial 5, [83, 40, 79, 50, 14], ⟨57, true, (158381/1000000)⟩⟩, ⟨.polynomial 6, [80, 34, 77, 39, 10], ⟨59, true, (97441/1000000)⟩⟩, ⟨.polynomial 7, [53, 42, 52, 44, 16], ⟨157, true, (75021/500000)⟩⟩]
def state0 : List Endpoint := [⟨157, true, (75021/500000)⟩, ⟨59, true, (97441/1000000)⟩, ⟨57, true, (158381/1000000)⟩, ⟨358, true, (4273/31250)⟩, ⟨235, true, (5957/50000)⟩, ⟨49, true, (667/5000)⟩, ⟨579, false, (284133/1000000)⟩, ⟨347, false, (303409/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 36, 41, 37, 12], ⟨589, true, (90113/500000)⟩⟩, ⟨.polynomial 9, [91, 41, 76, 66, 19], ⟨14, true, (107423/1000000)⟩⟩, ⟨.polynomial 10, [55, 40, 49, 45, 8], ⟨347, true, (121759/1000000)⟩⟩, ⟨.polynomial 10, [56, 41, 50, 46, 10], ⟨579, true, (14253/125000)⟩⟩, ⟨.polynomial 11, [8, 85, 68, 91, 73, 86, 35], ⟨356, true, (107811/1000000)⟩⟩, ⟨.polynomial 12, [9, 85, 8, 96, 72, 87, 32], ⟨258, true, (149779/1000000)⟩⟩, ⟨.polynomial 13, [70, 11, 65, 88, 68, 87, 37], ⟨569, true, (109639/1000000)⟩⟩, ⟨.polynomial 14, [61, 88, 57, 89, 2, 5, 34], ⟨156, true, (6579/50000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (6579/50000)⟩, ⟨569, true, (109639/1000000)⟩, ⟨258, true, (149779/1000000)⟩, ⟨356, true, (107811/1000000)⟩, ⟨579, true, (14253/125000)⟩, ⟨347, true, (121759/1000000)⟩, ⟨14, true, (107423/1000000)⟩, ⟨589, true, (90113/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [89, 2, 82, 74, 88, 72, 38], ⟨468, true, (97729/1000000)⟩⟩, ⟨.polynomial 16, [67, 68, 50, 78, 64, 73, 23], ⟨246, true, (54727/500000)⟩⟩, ⟨.polynomial 17, [2, 81, 71, 68, 74, 67, 30], ⟨346, true, (19713/200000)⟩⟩, ⟨.polynomial 18, [93, 61, 55, 96, 92, 65, 27], ⟨56, true, (132093/1000000)⟩⟩, ⟨.polynomial 19, [11, 93, 84, 56, 13, 3, 35], ⟨469, true, (11971/100000)⟩⟩, ⟨.polynomial 20, [91, 51, 85, 56, 14, 52, 21], ⟨47, true, (107401/1000000)⟩⟩, ⟨.polynomial 21, [68, 52, 50, 11, 63, 57, 28], ⟨147, true, (94853/1000000)⟩⟩, ⟨.polynomial 22, [1, 17, 58], ⟨45, true, (179391/500000)⟩⟩]
def state2 : List Endpoint := [⟨45, true, (179391/500000)⟩, ⟨147, true, (94853/1000000)⟩, ⟨47, true, (107401/1000000)⟩, ⟨469, true, (11971/100000)⟩, ⟨56, true, (132093/1000000)⟩, ⟨346, true, (19713/200000)⟩, ⟨246, true, (54727/500000)⟩, ⟨468, true, (97729/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [97, 90, 7], ⟨48, true, (283729/1000000)⟩⟩, ⟨.polynomial 24, [81, 76, 10], ⟨259, true, (295639/1000000)⟩⟩, ⟨.polynomial 25, [15, 71, 61], ⟨345, true, (307759/1000000)⟩⟩, ⟨.polynomial 26, [8, 67, 6], ⟨349, true, (12451/40000)⟩⟩, ⟨.polynomial 27, [15, 68, 13], ⟨359, true, (6209/20000)⟩⟩, ⟨.polynomial 28, [64, 6, 21], ⟨145, true, (67579/200000)⟩⟩, ⟨.polynomial 29, [65, 60, 18], ⟨459, true, (37503/125000)⟩⟩, ⟨.polynomial 30, [5, 53], ⟨59, true, (20199/200000)⟩⟩]
def state3 : List Endpoint := [⟨59, true, (20199/200000)⟩, ⟨459, true, (37503/125000)⟩, ⟨145, true, (67579/200000)⟩, ⟨359, true, (6209/20000)⟩, ⟨349, true, (12451/40000)⟩, ⟨345, true, (307759/1000000)⟩, ⟨259, true, (295639/1000000)⟩, ⟨48, true, (283729/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨59, true, (20199/200000)⟩, ⟨459, true, (37503/125000)⟩, ⟨145, true, (67579/200000)⟩, ⟨359, true, (6209/20000)⟩, ⟨349, true, (12451/40000)⟩, ⟨345, true, (307759/1000000)⟩, ⟨259, true, (295639/1000000)⟩, ⟨48, true, (283729/1000000)⟩, ⟨45, true, (179391/500000)⟩, ⟨147, true, (94853/1000000)⟩, ⟨56, true, (132093/1000000)⟩, ⟨246, true, (54727/500000)⟩, ⟨347, true, (121759/1000000)⟩, ⟨14, true, (107423/1000000)⟩, ⟨358, true, (4273/31250)⟩, ⟨235, true, (5957/50000)⟩, ⟨579, false, (284133/1000000)⟩, ⟨347, false, (303409/1000000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨458, false, (359888007523/1000000000000)⟩, ⟨456, false, (246437589961/500000000000)⟩, ⟨145, false, (574451/1000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨129, false, (224463019231/500000000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨16, false, (433787288979/1000000000000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨35, false, (83701/100000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨29, false, (231486785143/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (425549/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (425549/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (148899286887/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 21, 22, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 66, 67, 68, 70, 71, 72, 74, 77, 78, 80, 81, 83, 84, 87, 88, 89, 91, 92, 94, 95, 97, 98, 99, 100, 103, 105, 107, 108, 109, 110, 112, 113, 114, 116] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [76, 24], ⟨39, true, (31127/200000)⟩⟩, ⟨.polynomial 32, [50, 23], ⟨146, true, (122331/1000000)⟩⟩, ⟨.polynomial 33, [10, 21], ⟨49, true, (193899/1000000)⟩⟩, ⟨.polynomial 34, [52, 22], ⟨469, true, (75391/500000)⟩⟩, ⟨.polynomial 35, [53, 30], ⟨356, true, (36381/250000)⟩⟩, ⟨.polynomial 36, [10, 26], ⟨346, true, (79741/500000)⟩⟩, ⟨.polynomial 37, [55, 26], ⟨568, true, (11303/62500)⟩⟩, ⟨.polynomial 38, [64, 24], ⟨137, true, (37417/125000)⟩⟩]
def state4 : List Endpoint := [⟨137, true, (37417/125000)⟩, ⟨568, true, (11303/62500)⟩, ⟨346, true, (79741/500000)⟩, ⟨356, true, (36381/250000)⟩, ⟨469, true, (75391/500000)⟩, ⟨49, true, (193899/1000000)⟩, ⟨146, true, (122331/1000000)⟩, ⟨39, true, (31127/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [10], ⟨134, false, (132421/200000)⟩⟩, ⟨.polynomial 40, [14], ⟨135, false, (692241/1000000)⟩⟩, ⟨.polynomial 41, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 42, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 43, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 44, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [53, 25, 86, 92, 14, 20, 15], ⟨569, true, (9981/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [53, 76, 25, 93, 88, 79, 69], ⟨367, true, (60639/500000)⟩⟩]
def state5 : List Endpoint := [⟨367, true, (60639/500000)⟩, ⟨569, true, (9981/62500)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (692241/1000000)⟩, ⟨134, false, (132421/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [51, 10, 88, 90, 87, 71, 18], ⟨156, true, (18399/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [52, 11, 89, 91, 87, 9, 26], ⟨167, true, (60797/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 13, 28, 92, 25, 74, 65], ⟨468, true, (1577/12500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 12, 87, 29, 99, 34, 82], ⟨236, true, (47897/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [48, 5, 78, 81, 83, 34, 70], ⟨368, true, (61521/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [47, 69, 75, 33, 56, 55], ⟨37, false, (647573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [48, 70, 76, 34, 98, 30], ⟨57, true, (82601/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [49, 71, 77, 35, 3, 34, 84], ⟨267, true, (96657/1000000)⟩⟩]
def state6 : List Endpoint := [⟨267, true, (96657/1000000)⟩, ⟨57, true, (82601/500000)⟩, ⟨37, false, (647573/1000000)⟩, ⟨368, true, (61521/500000)⟩, ⟨236, true, (47897/500000)⟩, ⟨468, true, (1577/12500)⟩, ⟨167, true, (60797/500000)⟩, ⟨156, true, (18399/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [50, 72, 78, 36, 15, 14], ⟨137, false, (138743/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [51, 73, 79, 37, 80, 27], ⟨157, true, (161233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [52, 74, 80, 38, 29, 27], ⟨579, true, (23201/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [18, 25, 80, 21, 30, 28, 71], ⟨569, true, (32451/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [19, 26, 81, 22, 79, 73, 69], ⟨679, true, (25473/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [54, 25, 81, 23, 104, 42, 98], ⟨16, true, (94767/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [55, 26, 82, 24, 95, 92, 89], ⟨126, true, (26749/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [55, 3, 83, 26, 107, 30], ⟨36, true, (12327/125000)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (12327/125000)⟩, ⟨126, true, (26749/200000)⟩, ⟨16, true, (94767/1000000)⟩, ⟨679, true, (25473/200000)⟩, ⟨569, true, (32451/200000)⟩, ⟨579, true, (23201/200000)⟩, ⟨157, true, (161233/1000000)⟩, ⟨137, false, (138743/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [56, 4, 84, 27, 58, 51], ⟨456, false, (84293/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [57, 5, 85, 28, 23, 77], ⟨156, false, (441037/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [9, 16, 18, 87, 114, 113, 111], ⟨26, true, (124169/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [58, 75, 87, 14, 47, 81, 80], ⟨467, true, (97181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 79, 0, 84, 49, 107, 6], ⟨17, true, (24143/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [4, 80, 1, 85, 103, 52, 17], ⟨237, true, (99643/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [57, 11, 83, 86, 46, 35], ⟨47, true, (109329/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [58, 12, 84, 87, 111, 49, 106], ⟨67, true, (100733/1000000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (100733/1000000)⟩, ⟨47, true, (109329/1000000)⟩, ⟨237, true, (99643/1000000)⟩, ⟨17, true, (24143/250000)⟩, ⟨467, true, (97181/1000000)⟩, ⟨26, true, (124169/1000000)⟩, ⟨156, false, (441037/1000000)⟩, ⟨456, false, (84293/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨67, true, (100733/1000000)⟩, ⟨47, true, (109329/1000000)⟩, ⟨237, true, (99643/1000000)⟩, ⟨17, true, (24143/250000)⟩, ⟨467, true, (97181/1000000)⟩, ⟨26, true, (124169/1000000)⟩, ⟨156, false, (441037/1000000)⟩, ⟨456, false, (84293/200000)⟩, ⟨36, true, (12327/125000)⟩, ⟨126, true, (26749/200000)⟩, ⟨16, true, (94767/1000000)⟩, ⟨679, true, (25473/200000)⟩, ⟨569, true, (32451/200000)⟩, ⟨579, true, (23201/200000)⟩, ⟨157, true, (161233/1000000)⟩, ⟨137, false, (138743/250000)⟩, ⟨267, true, (96657/1000000)⟩, ⟨57, true, (82601/500000)⟩, ⟨37, false, (647573/1000000)⟩, ⟨368, true, (61521/500000)⟩, ⟨236, true, (47897/500000)⟩, ⟨468, true, (1577/12500)⟩, ⟨167, true, (60797/500000)⟩, ⟨156, true, (18399/100000)⟩, ⟨367, true, (60639/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (692241/1000000)⟩, ⟨134, false, (132421/200000)⟩, ⟨346, true, (79741/500000)⟩, ⟨356, true, (36381/250000)⟩, ⟨469, true, (75391/500000)⟩, ⟨39, true, (31127/200000)⟩, ⟨349, true, (12451/40000)⟩, ⟨345, true, (307759/1000000)⟩, ⟨147, true, (94853/1000000)⟩, ⟨358, true, (4273/31250)⟩, ⟨579, false, (284133/1000000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨145, false, (574451/1000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨129, false, (224463019231/500000000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨16, false, (433787288979/1000000000000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨29, false, (231486785143/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (425549/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (425549/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 34, 35, 36, 39, 44, 45, 49, 54, 56, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 115, 116, 119, 120] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,9, false⟩, [41, 13, 63, 65, 49, 48], ⟨279, false, (334499/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [42, 14, 64, 66, 37, 36], ⟨347, true, (24491/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,9, false⟩, [43, 15, 65, 67, 47, 46], ⟨379, false, (29971/50000)⟩⟩, ⟨.polynomial 45, [9, 53], ⟨15, false, (288083/500000)⟩⟩, ⟨.polynomial 46, [12, 4, 28], ⟨37, true, (320627/1000000)⟩⟩, ⟨.polynomial 47, [6, 22, 70], ⟨45, true, (367531/1000000)⟩⟩, ⟨.polynomial 48, [89, 86, 27], ⟨48, true, (1951/6250)⟩⟩, ⟨.polynomial 49, [82, 16, 30], ⟨125, true, (82147/200000)⟩⟩]
def state9 : List Endpoint := [⟨125, true, (82147/200000)⟩, ⟨48, true, (1951/6250)⟩, ⟨45, true, (367531/1000000)⟩, ⟨37, true, (320627/1000000)⟩, ⟨15, false, (288083/500000)⟩, ⟨379, false, (29971/50000)⟩, ⟨347, true, (24491/200000)⟩, ⟨279, false, (334499/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [17, 24, 30], ⟨127, true, (87999/250000)⟩⟩, ⟨.polynomial 51, [25, 81, 20], ⟨279, true, (158511/500000)⟩⟩, ⟨.polynomial 0, [8, 78, 75], ⟨345, true, (61691/200000)⟩⟩, ⟨.polynomial 52, [42, 77, 44], ⟨349, true, (6301/15625)⟩⟩, ⟨.polynomial 53, [44, 78, 24], ⟨359, true, (400779/1000000)⟩⟩, ⟨.polynomial 54, [37, 79, 24], ⟨379, true, (341643/1000000)⟩⟩, ⟨.polynomial 55, [33, 80, 73], ⟨389, true, (154521/500000)⟩⟩, ⟨.polynomial 56, [80, 52, 29], ⟨145, true, (174543/500000)⟩⟩]
def state10 : List Endpoint := [⟨145, true, (174543/500000)⟩, ⟨389, true, (154521/500000)⟩, ⟨379, true, (341643/1000000)⟩, ⟨359, true, (400779/1000000)⟩, ⟨349, true, (6301/15625)⟩, ⟨345, true, (61691/200000)⟩, ⟨279, true, (158511/500000)⟩, ⟨127, true, (87999/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [81, 20, 77], ⟨456, true, (283181/1000000)⟩⟩, ⟨.polynomial 1, [82, 80, 30], ⟨459, true, (60401/200000)⟩⟩, ⟨.polynomial 3, [105, 56, 103, 95, 71], ⟨235, true, (31943/250000)⟩⟩, ⟨.polynomial 5, [104, 84, 13, 87, 65], ⟨57, true, (33373/200000)⟩⟩, ⟨.polynomial 58, [105, 82, 102, 7, 49], ⟨59, true, (122439/1000000)⟩⟩, ⟨.polynomial 7, [90, 86, 89, 5, 67], ⟨157, true, (1021/6250)⟩⟩, ⟨.polynomial 59, [90, 4, 9, 87, 68], ⟨579, true, (66773/500000)⟩⟩, ⟨.polynomial 60, [109, 85, 104, 15, 70], ⟨15, true, (52177/500000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (52177/500000)⟩, ⟨579, true, (66773/500000)⟩, ⟨157, true, (1021/6250)⟩, ⟨59, true, (122439/1000000)⟩, ⟨57, true, (33373/200000)⟩, ⟨235, true, (31943/250000)⟩, ⟨459, true, (60401/200000)⟩, ⟨456, true, (283181/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [108, 8, 0, 95, 53], ⟨14, true, (111049/1000000)⟩⟩, ⟨.polynomial 62, [109, 87, 106, 94, 21], ⟨139, true, (48713/500000)⟩⟩, ⟨.polynomial 63, [97, 88, 0, 10, 55], ⟨149, true, (106301/1000000)⟩⟩, ⟨.polynomial 64, [101, 90, 17, 92, 66], ⟨247, true, (33551/250000)⟩⟩, ⟨.polynomial 10, [96, 91, 14, 93, 67], ⟨347, true, (142263/1000000)⟩⟩, ⟨.polynomial 65, [18, 39, 13, 37, 98, 112, 59], ⟨56, true, (167861/1000000)⟩⟩, ⟨.polynomial 66, [19, 39, 14, 50, 101, 105, 59], ⟨246, true, (165073/1000000)⟩⟩, ⟨.polynomial 67, [116, 94, 10, 2, 65, 96, 75], ⟨47, true, (55807/500000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (55807/500000)⟩, ⟨246, true, (165073/1000000)⟩, ⟨56, true, (167861/1000000)⟩, ⟨347, true, (142263/1000000)⟩, ⟨247, true, (33551/250000)⟩, ⟨149, true, (106301/1000000)⟩, ⟨139, true, (48713/500000)⟩, ⟨14, true, (111049/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨47, true, (55807/500000)⟩, ⟨246, true, (165073/1000000)⟩, ⟨56, true, (167861/1000000)⟩, ⟨347, true, (142263/1000000)⟩, ⟨247, true, (33551/250000)⟩, ⟨149, true, (106301/1000000)⟩, ⟨139, true, (48713/500000)⟩, ⟨14, true, (111049/1000000)⟩, ⟨15, true, (52177/500000)⟩, ⟨579, true, (66773/500000)⟩, ⟨157, true, (1021/6250)⟩, ⟨59, true, (122439/1000000)⟩, ⟨57, true, (33373/200000)⟩, ⟨235, true, (31943/250000)⟩, ⟨456, true, (283181/1000000)⟩, ⟨389, true, (154521/500000)⟩, ⟨379, true, (341643/1000000)⟩, ⟨359, true, (400779/1000000)⟩, ⟨349, true, (6301/15625)⟩, ⟨127, true, (87999/250000)⟩, ⟨125, true, (82147/200000)⟩, ⟨48, true, (1951/6250)⟩, ⟨37, true, (320627/1000000)⟩, ⟨15, false, (288083/500000)⟩, ⟨379, false, (29971/50000)⟩, ⟨279, false, (334499/500000)⟩, ⟨67, true, (100733/1000000)⟩, ⟨237, true, (99643/1000000)⟩, ⟨17, true, (24143/250000)⟩, ⟨26, true, (124169/1000000)⟩, ⟨456, false, (84293/200000)⟩, ⟨36, true, (12327/125000)⟩, ⟨679, true, (25473/200000)⟩, ⟨569, true, (32451/200000)⟩, ⟨137, false, (138743/250000)⟩, ⟨37, false, (647573/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (692241/1000000)⟩, ⟨134, false, (132421/200000)⟩, ⟨469, true, (75391/500000)⟩, ⟨39, true, (31127/200000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨145, false, (574451/1000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨129, false, (224463019231/500000000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨29, false, (231486785143/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (425549/1000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (425549/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 23, 24, 25, 27, 28, 29, 31, 32, 34, 35, 37, 39, 40, 43, 44, 47, 50, 57, 58, 59, 60, 61, 62, 65, 66, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [72, 66, 65, 3, 6, 68, 48], ⟨147, true, (98113/1000000)⟩⟩, ⟨.polynomial 68, [81, 11, 78, 72, 80, 69, 42], ⟨257, true, (95781/1000000)⟩⟩, ⟨.polynomial 69, [87, 65, 10, 71, 86, 35, 42], ⟨69, true, (104413/1000000)⟩⟩, ⟨.polynomial 70, [82, 35, 22, 72, 30, 66, 37], ⟨269, true, (97027/1000000)⟩⟩, ⟨.polynomial 71, [33, 6, 80], ⟨25, true, (38503/100000)⟩⟩, ⟨.polynomial 22, [5, 17, 73], ⟨45, true, (371479/1000000)⟩⟩, ⟨.polynomial 72, [87, 3, 68], ⟨89, true, (290413/1000000)⟩⟩, ⟨.polynomial 73, [11, 5, 75], ⟨245, true, (64597/200000)⟩⟩]
def state13 : List Endpoint := [⟨245, true, (64597/200000)⟩, ⟨89, true, (290413/1000000)⟩, ⟨45, true, (371479/1000000)⟩, ⟨25, true, (38503/100000)⟩, ⟨269, true, (97027/1000000)⟩, ⟨69, true, (104413/1000000)⟩, ⟨257, true, (95781/1000000)⟩, ⟨147, true, (98113/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [9, 4, 50], ⟨249, true, (206441/500000)⟩⟩, ⟨.polynomial 24, [85, 5, 42], ⟨259, true, (176141/500000)⟩⟩, ⟨.polynomial 25, [13, 81, 78], ⟨345, true, (328263/1000000)⟩⟩, ⟨.polynomial 28, [79, 10, 21], ⟨145, true, (354473/1000000)⟩⟩, ⟨.polynomial 29, [80, 78, 21], ⟨459, true, (159773/500000)⟩⟩, ⟨.polynomial 75, [51], ⟨58, true, (99/200)⟩⟩, ⟨.polynomial 76, [52], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 77, [10, 67], ⟨29, true, (117363/1000000)⟩⟩]
def state14 : List Endpoint := [⟨29, true, (117363/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨459, true, (159773/500000)⟩, ⟨145, true, (354473/1000000)⟩, ⟨345, true, (328263/1000000)⟩, ⟨259, true, (176141/500000)⟩, ⟨249, true, (206441/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [4, 46], ⟨156, true, (208433/1000000)⟩⟩, ⟨.polynomial 32, [31, 63], ⟨146, true, (31041/250000)⟩⟩, ⟨.polynomial 33, [12, 63], ⟨49, true, (200761/1000000)⟩⟩, ⟨.polynomial 34, [33, 64], ⟨469, true, (153041/1000000)⟩⟩, ⟨.polynomial 35, [34, 70], ⟨356, true, (29541/200000)⟩⟩, ⟨.polynomial 36, [10, 51], ⟨346, true, (96511/500000)⟩⟩, ⟨.polynomial 37, [36, 60], ⟨568, true, (107127/500000)⟩⟩, ⟨.polynomial 79, [31], ⟨13, true, (52177/500000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (52177/500000)⟩, ⟨568, true, (107127/500000)⟩, ⟨346, true, (96511/500000)⟩, ⟨356, true, (29541/200000)⟩, ⟨469, true, (153041/1000000)⟩, ⟨49, true, (200761/1000000)⟩, ⟨146, true, (31041/250000)⟩, ⟨156, true, (208433/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 39, [12], ⟨134, false, (645527/1000000)⟩⟩, ⟨.polynomial 40, [14], ⟨135, false, (671737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [87, 27, 109, 55, 37, 16, 13], ⟨569, true, (12247/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [88, 28, 110, 56, 55, 46, 26], ⟨167, true, (26993/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [89, 29, 111, 57, 110, 103, 33], ⟨169, true, (2989/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, false⟩, [89, 105, 31, 58, 65, 52], ⟨16, false, (415071/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [90, 106, 32, 59, 52, 57, 101], ⟨367, true, (63043/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [66, 0, 57, 62, 52, 104, 98], ⟨468, true, (135671/1000000)⟩⟩]
def state16 : List Endpoint := [⟨468, true, (135671/1000000)⟩, ⟨367, true, (63043/500000)⟩, ⟨16, false, (415071/1000000)⟩, ⟨169, true, (2989/31250)⟩, ⟨167, true, (26993/200000)⟩, ⟨569, true, (12247/62500)⟩, ⟨135, false, (671737/1000000)⟩, ⟨134, false, (645527/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [87, 100, 44, 32, 93, 92], ⟨27, false, (71337/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [87, 10, 114, 35, 120, 46, 111], ⟨236, true, (96717/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [86, 7, 30, 110, 61, 105, 50], ⟨367, true, (25469/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,8, false⟩, [87, 8, 31, 111, 113, 20, 50], ⟨368, true, (135849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [86, 104, 107, 39, 121, 30], ⟨57, true, (33523/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [87, 105, 108, 40, 13, 44, 45], ⟨17, true, (52813/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [88, 106, 109, 41, 4, 39, 114], ⟨267, true, (53701/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [89, 107, 110, 42, 14, 13], ⟨137, false, (53911/100000)⟩⟩]
def state17 : List Endpoint := [⟨137, false, (53911/100000)⟩, ⟨267, true, (53701/500000)⟩, ⟨17, true, (52813/500000)⟩, ⟨57, true, (33523/200000)⟩, ⟨368, true, (135849/1000000)⟩, ⟨367, true, (25469/200000)⟩, ⟨236, true, (96717/1000000)⟩, ⟨27, false, (71337/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [90, 108, 111, 43, 112, 28], ⟨157, true, (164383/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [91, 109, 112, 44, 58, 28], ⟨579, true, (136879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [92, 110, 113, 45, 48, 47, 107], ⟨179, true, (6023/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [18, 25, 113, 21, 59, 109, 0], ⟨679, true, (17729/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [92, 17, 113, 23, 131, 39, 28], ⟨26, true, (17031/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [93, 18, 114, 24, 130, 88], ⟨36, true, (99093/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [94, 19, 115, 25, 125, 66, 121], ⟨126, true, (2691/20000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [95, 20, 116, 26, 97, 92], ⟨456, false, (210703/500000)⟩⟩]
def state18 : List Endpoint := [⟨456, false, (210703/500000)⟩, ⟨126, true, (2691/20000)⟩, ⟨36, true, (99093/1000000)⟩, ⟨26, true, (17031/125000)⟩, ⟨679, true, (17729/125000)⟩, ⟨179, true, (6023/62500)⟩, ⟨579, true, (136879/1000000)⟩, ⟨157, true, (164383/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨456, false, (210703/500000)⟩, ⟨126, true, (2691/20000)⟩, ⟨36, true, (99093/1000000)⟩, ⟨26, true, (17031/125000)⟩, ⟨679, true, (17729/125000)⟩, ⟨179, true, (6023/62500)⟩, ⟨579, true, (136879/1000000)⟩, ⟨157, true, (164383/1000000)⟩, ⟨137, false, (53911/100000)⟩, ⟨267, true, (53701/500000)⟩, ⟨17, true, (52813/500000)⟩, ⟨57, true, (33523/200000)⟩, ⟨368, true, (135849/1000000)⟩, ⟨367, true, (25469/200000)⟩, ⟨236, true, (96717/1000000)⟩, ⟨27, false, (71337/125000)⟩, ⟨468, true, (135671/1000000)⟩, ⟨16, false, (415071/1000000)⟩, ⟨169, true, (2989/31250)⟩, ⟨167, true, (26993/200000)⟩, ⟨569, true, (12247/62500)⟩, ⟨135, false, (671737/1000000)⟩, ⟨134, false, (645527/1000000)⟩, ⟨13, true, (52177/500000)⟩, ⟨346, true, (96511/500000)⟩, ⟨356, true, (29541/200000)⟩, ⟨469, true, (153041/1000000)⟩, ⟨49, true, (200761/1000000)⟩, ⟨156, true, (208433/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨345, true, (328263/1000000)⟩, ⟨249, true, (206441/500000)⟩, ⟨245, true, (64597/200000)⟩, ⟨89, true, (290413/1000000)⟩, ⟨45, true, (371479/1000000)⟩, ⟨269, true, (97027/1000000)⟩, ⟨69, true, (104413/1000000)⟩, ⟨257, true, (95781/1000000)⟩, ⟨147, true, (98113/1000000)⟩, ⟨246, true, (165073/1000000)⟩, ⟨56, true, (167861/1000000)⟩, ⟨347, true, (142263/1000000)⟩, ⟨59, true, (122439/1000000)⟩, ⟨235, true, (31943/250000)⟩, ⟨389, true, (154521/500000)⟩, ⟨349, true, (6301/15625)⟩, ⟨379, false, (29971/50000)⟩, ⟨279, false, (334499/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨129, false, (224463019231/500000000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨29, false, (231486785143/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (425549/1000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (425549/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 33, 34, 37, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51, 59, 61, 63, 66, 72, 73, 84, 85, 86, 87, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [56, 20, 76, 25, 21, 72], ⟨156, false, (85013/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 1,7, false⟩, [57, 21, 77, 26, 9, 8, 6], ⟨167, false, (315131/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,1, true⟩, [49, 6, 78, 15, 25, 12, 91], ⟨16, true, (19529/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [58, 73, 79, 15, 45, 77, 76], ⟨467, true, (100163/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [4, 75, 0, 79, 91, 48, 18], ⟨237, true, (20417/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [59, 11, 78, 80, 40, 32], ⟨47, true, (56599/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [60, 12, 79, 81, 96, 47, 43], ⟨67, true, (55033/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [61, 13, 80, 82, 40, 39], ⟨247, true, (72783/500000)⟩⟩]
def state19 : List Endpoint := [⟨247, true, (72783/500000)⟩, ⟨67, true, (55033/500000)⟩, ⟨47, true, (56599/500000)⟩, ⟨237, true, (20417/200000)⟩, ⟨467, true, (100163/1000000)⟩, ⟨16, true, (19529/200000)⟩, ⟨167, false, (315131/1000000)⟩, ⟨156, false, (85013/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [62, 14, 81, 83, 39, 54], ⟨347, true, (36177/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [63, 15, 82, 84, 89, 38, 54], ⟨378, true, (156903/1000000)⟩⟩, ⟨.polynomial 45, [9, 27], ⟨15, false, (109611/200000)⟩⟩, ⟨.polynomial 80, [14, 52, 94], ⟨25, true, (397109/1000000)⟩⟩, ⟨.polynomial 81, [14, 102, 36], ⟨34, true, (77023/200000)⟩⟩, ⟨.polynomial 47, [7, 24, 88], ⟨45, true, (373813/1000000)⟩⟩, ⟨.polynomial 48, [104, 102, 30], ⟨48, true, (321671/1000000)⟩⟩, ⟨.polynomial 82, [7, 53, 90], ⟨245, true, (334347/1000000)⟩⟩]
def state20 : List Endpoint := [⟨245, true, (334347/1000000)⟩, ⟨48, true, (321671/1000000)⟩, ⟨45, true, (373813/1000000)⟩, ⟨34, true, (77023/200000)⟩, ⟨25, true, (397109/1000000)⟩, ⟨15, false, (109611/200000)⟩, ⟨378, true, (156903/1000000)⟩, ⟨347, true, (36177/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 83, [56, 52, 42], ⟨249, true, (415141/1000000)⟩⟩, ⟨.polynomial 49, [100, 18, 45], ⟨125, true, (435983/1000000)⟩⟩, ⟨.polynomial 50, [19, 27, 37], ⟨127, true, (376917/1000000)⟩⟩, ⟨.polynomial 0, [10, 97, 94], ⟨345, true, (82677/250000)⟩⟩, ⟨.polynomial 52, [44, 96, 46], ⟨349, true, (439063/1000000)⟩⟩, ⟨.polynomial 53, [46, 97, 41], ⟨359, true, (436657/1000000)⟩⟩, ⟨.polynomial 54, [35, 98, 26], ⟨379, true, (362177/1000000)⟩⟩, ⟨.polynomial 55, [35, 99, 93], ⟨389, true, (321849/1000000)⟩⟩]
def state21 : List Endpoint := [⟨389, true, (321849/1000000)⟩, ⟨379, true, (362177/1000000)⟩, ⟨359, true, (436657/1000000)⟩, ⟨349, true, (439063/1000000)⟩, ⟨345, true, (82677/250000)⟩, ⟨127, true, (376917/1000000)⟩, ⟨125, true, (435983/1000000)⟩, ⟨249, true, (415141/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [99, 63, 31], ⟨145, true, (44437/125000)⟩⟩, ⟨.polynomial 57, [100, 21, 96], ⟨456, true, (286163/1000000)⟩⟩, ⟨.polynomial 1, [101, 99, 32], ⟨459, true, (322879/1000000)⟩⟩, ⟨.polynomial 84, [15, 116, 119, 70, 93], ⟨15, true, (26091/250000)⟩⟩, ⟨.polynomial 85, [121, 108, 15, 113, 92], ⟨234, true, (23593/250000)⟩⟩, ⟨.polynomial 3, [122, 58, 120, 114, 93], ⟨235, true, (7013/50000)⟩⟩, ⟨.polynomial 86, [14, 103, 13, 105, 84], ⟨247, true, (148261/1000000)⟩⟩, ⟨.polynomial 87, [11, 104, 10, 106, 85], ⟨347, true, (152273/1000000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (152273/1000000)⟩, ⟨247, true, (148261/1000000)⟩, ⟨235, true, (7013/50000)⟩, ⟨234, true, (23593/250000)⟩, ⟨15, true, (26091/250000)⟩, ⟨459, true, (322879/1000000)⟩, ⟨456, true, (286163/1000000)⟩, ⟨145, true, (44437/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨347, true, (152273/1000000)⟩, ⟨247, true, (148261/1000000)⟩, ⟨235, true, (7013/50000)⟩, ⟨234, true, (23593/250000)⟩, ⟨15, true, (26091/250000)⟩, ⟨459, true, (322879/1000000)⟩, ⟨456, true, (286163/1000000)⟩, ⟨145, true, (44437/125000)⟩, ⟨389, true, (321849/1000000)⟩, ⟨379, true, (362177/1000000)⟩, ⟨359, true, (436657/1000000)⟩, ⟨345, true, (82677/250000)⟩, ⟨127, true, (376917/1000000)⟩, ⟨125, true, (435983/1000000)⟩, ⟨48, true, (321671/1000000)⟩, ⟨45, true, (373813/1000000)⟩, ⟨15, false, (109611/200000)⟩, ⟨378, true, (156903/1000000)⟩, ⟨67, true, (55033/500000)⟩, ⟨237, true, (20417/200000)⟩, ⟨16, true, (19529/200000)⟩, ⟨167, false, (315131/1000000)⟩, ⟨456, false, (210703/500000)⟩, ⟨126, true, (2691/20000)⟩, ⟨36, true, (99093/1000000)⟩, ⟨26, true, (17031/125000)⟩, ⟨679, true, (17729/125000)⟩, ⟨137, false, (53911/100000)⟩, ⟨267, true, (53701/500000)⟩, ⟨17, true, (52813/500000)⟩, ⟨236, true, (96717/1000000)⟩, ⟨27, false, (71337/125000)⟩, ⟨16, false, (415071/1000000)⟩, ⟨169, true, (2989/31250)⟩, ⟨569, true, (12247/62500)⟩, ⟨135, false, (671737/1000000)⟩, ⟨134, false, (645527/1000000)⟩, ⟨13, true, (52177/500000)⟩, ⟨346, true, (96511/500000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨89, true, (290413/1000000)⟩, ⟨379, false, (29971/50000)⟩, ⟨279, false, (334499/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨129, false, (224463019231/500000000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨29, false, (231486785143/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (425549/1000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (425549/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 21, 22, 25, 27, 29, 30, 32, 33, 34, 35, 36, 40, 41, 42, 46, 47, 49, 50, 52, 53, 54, 55, 56, 61, 62, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 5, [85, 70, 15, 73, 53], ⟨57, true, (84029/500000)⟩⟩, ⟨.polynomial 58, [86, 68, 5, 11, 36], ⟨59, true, (13853/100000)⟩⟩, ⟨.polynomial 7, [76, 72, 75, 9, 55], ⟨157, true, (82289/500000)⟩⟩, ⟨.polynomial 59, [76, 8, 13, 73, 56], ⟨579, true, (14433/100000)⟩⟩, ⟨.polynomial 60, [90, 71, 87, 17, 58], ⟨15, true, (6849/62500)⟩⟩, ⟨.polynomial 61, [42, 12, 0, 81, 40], ⟨14, true, (15581/125000)⟩⟩, ⟨.polynomial 62, [43, 73, 89, 80, 22], ⟨139, true, (2087/20000)⟩⟩, ⟨.polynomial 63, [83, 74, 0, 14, 42], ⟨149, true, (5707/50000)⟩⟩]
def state23 : List Endpoint := [⟨149, true, (5707/50000)⟩, ⟨139, true, (2087/20000)⟩, ⟨14, true, (15581/125000)⟩, ⟨15, true, (6849/62500)⟩, ⟨579, true, (14433/100000)⟩, ⟨157, true, (82289/500000)⟩, ⟨59, true, (13853/100000)⟩, ⟨57, true, (84029/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [19, 28, 15, 32, 82, 92, 44], ⟨56, true, (35631/200000)⟩⟩, ⟨.polynomial 66, [20, 32, 16, 39, 85, 87, 44], ⟨246, true, (176341/1000000)⟩⟩, ⟨.polynomial 88, [23, 94, 5, 0, 96, 16, 73], ⟨146, true, (32101/250000)⟩⟩, ⟨.polynomial 89, [78, 49, 4, 17, 21, 0, 46], ⟨469, true, (38661/250000)⟩⟩, ⟨.polynomial 20, [52, 80, 53, 82, 10, 81, 60], ⟨47, true, (126329/1000000)⟩⟩, ⟨.polynomial 21, [87, 81, 80, 13, 6, 83, 64], ⟨147, true, (12541/125000)⟩⟩, ⟨.polynomial 68, [17, 11, 93, 87, 95, 84, 50], ⟨257, true, (49383/500000)⟩⟩, ⟨.polynomial 69, [100, 48, 10, 86, 52, 49, 50], ⟨69, true, (23663/200000)⟩⟩]
def state24 : List Endpoint := [⟨69, true, (23663/200000)⟩, ⟨257, true, (49383/500000)⟩, ⟨147, true, (12541/125000)⟩, ⟨47, true, (126329/1000000)⟩, ⟨469, true, (38661/250000)⟩, ⟨146, true, (32101/250000)⟩, ⟨246, true, (176341/1000000)⟩, ⟨56, true, (35631/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 70, [97, 42, 28, 87, 35, 49, 43], ⟨269, true, (107599/1000000)⟩⟩, ⟨.polynomial 71, [42, 8, 95], ⟨25, true, (407403/1000000)⟩⟩, ⟨.polynomial 22, [5, 17, 88], ⟨45, true, (387387/1000000)⟩⟩, ⟨.polynomial 72, [101, 3, 84], ⟨89, true, (60863/200000)⟩⟩, ⟨.polynomial 73, [21, 5, 90], ⟨245, true, (340027/1000000)⟩⟩, ⟨.polynomial 74, [11, 4, 9], ⟨249, true, (54823/125000)⟩⟩, ⟨.polynomial 24, [100, 5, 56], ⟨259, true, (396551/1000000)⟩⟩, ⟨.polynomial 90, [51, 6, 49], ⟨279, true, (356833/1000000)⟩⟩]
def state25 : List Endpoint := [⟨279, true, (356833/1000000)⟩, ⟨259, true, (396551/1000000)⟩, ⟨249, true, (54823/125000)⟩, ⟨245, true, (340027/1000000)⟩, ⟨89, true, (60863/200000)⟩, ⟨45, true, (387387/1000000)⟩, ⟨25, true, (407403/1000000)⟩, ⟨269, true, (107599/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 25, [24, 97, 94], ⟨345, true, (338273/1000000)⟩⟩, ⟨.polynomial 26, [63, 96, 13], ⟨349, true, (220333/500000)⟩⟩, ⟨.polynomial 91, [61, 36, 71], ⟨139, false, (6051/12500)⟩⟩, ⟨.polynomial 28, [97, 13, 24], ⟨145, true, (178953/500000)⟩⟩, ⟨.polynomial 29, [98, 96, 24], ⟨459, true, (33033/100000)⟩⟩, ⟨.polynomial 92, [43, 93], ⟨248, true, (125557/1000000)⟩⟩, ⟨.polynomial 93, [55, 77], ⟨36, true, (25771/250000)⟩⟩, ⟨.polynomial 77, [13, 86], ⟨29, true, (62091/500000)⟩⟩]
def state26 : List Endpoint := [⟨29, true, (62091/500000)⟩, ⟨36, true, (25771/250000)⟩, ⟨248, true, (125557/1000000)⟩, ⟨459, true, (33033/100000)⟩, ⟨145, true, (178953/500000)⟩, ⟨139, false, (6051/12500)⟩, ⟨349, true, (220333/500000)⟩, ⟨345, true, (338273/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 94, [8, 63], ⟨79, true, (19721/125000)⟩⟩, ⟨.polynomial 34, [39, 82], ⟨469, true, (154653/1000000)⟩⟩, ⟨.polynomial 95, [55, 66], ⟨17, false, (530291/1000000)⟩⟩, ⟨.polynomial 35, [41, 88], ⟨356, true, (7463/50000)⟩⟩, ⟨.polynomial 36, [11, 58], ⟨346, true, (198927/1000000)⟩⟩, ⟨.polynomial 37, [43, 83], ⟨568, true, (21651/100000)⟩⟩, ⟨.polynomial 96, [41], ⟨123, true, (23593/250000)⟩⟩, ⟨.polynomial 79, [34], ⟨13, true, (6849/62500)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (6849/62500)⟩, ⟨123, true, (23593/250000)⟩, ⟨568, true, (21651/100000)⟩, ⟨346, true, (198927/1000000)⟩, ⟨356, true, (7463/50000)⟩, ⟨17, false, (530291/1000000)⟩, ⟨469, true, (154653/1000000)⟩, ⟨79, true, (19721/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 39, [12], ⟨134, false, (321047/500000)⟩⟩, ⟨.polynomial 40, [16], ⟨135, false, (661727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [106, 32, 126, 67, 37, 55, 14], ⟨156, true, (17/80)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [107, 33, 127, 68, 41, 20, 14], ⟨569, true, (218903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [108, 34, 128, 69, 73, 56, 30], ⟨167, true, (35767/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [109, 35, 129, 70, 12, 21, 113], ⟨679, true, (37663/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 0,1, false⟩, [77, 74, 64, 71, 90, 11], ⟨16, false, (376243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [78, 75, 65, 72, 61, 17, 116], ⟨468, true, (142313/1000000)⟩⟩]
def state28 : List Endpoint := [⟨468, true, (142313/1000000)⟩, ⟨16, false, (376243/1000000)⟩, ⟨679, true, (37663/250000)⟩, ⟨167, true, (35767/250000)⟩, ⟨569, true, (218903/1000000)⟩, ⟨156, true, (17/80)⟩, ⟨135, false, (661727/1000000)⟩, ⟨134, false, (321047/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨468, true, (142313/1000000)⟩, ⟨16, false, (376243/1000000)⟩, ⟨679, true, (37663/250000)⟩, ⟨167, true, (35767/250000)⟩, ⟨569, true, (218903/1000000)⟩, ⟨156, true, (17/80)⟩, ⟨135, false, (661727/1000000)⟩, ⟨134, false, (321047/500000)⟩, ⟨13, true, (6849/62500)⟩, ⟨123, true, (23593/250000)⟩, ⟨568, true, (21651/100000)⟩, ⟨346, true, (198927/1000000)⟩, ⟨356, true, (7463/50000)⟩, ⟨469, true, (154653/1000000)⟩, ⟨29, true, (62091/500000)⟩, ⟨36, true, (25771/250000)⟩, ⟨459, true, (33033/100000)⟩, ⟨145, true, (178953/500000)⟩, ⟨139, false, (6051/12500)⟩, ⟨349, true, (220333/500000)⟩, ⟨345, true, (338273/1000000)⟩, ⟨249, true, (54823/125000)⟩, ⟨245, true, (340027/1000000)⟩, ⟨89, true, (60863/200000)⟩, ⟨45, true, (387387/1000000)⟩, ⟨25, true, (407403/1000000)⟩, ⟨269, true, (107599/1000000)⟩, ⟨69, true, (23663/200000)⟩, ⟨257, true, (49383/500000)⟩, ⟨147, true, (12541/125000)⟩, ⟨47, true, (126329/1000000)⟩, ⟨146, true, (32101/250000)⟩, ⟨246, true, (176341/1000000)⟩, ⟨56, true, (35631/200000)⟩, ⟨149, true, (5707/50000)⟩, ⟨139, true, (2087/20000)⟩, ⟨14, true, (15581/125000)⟩, ⟨15, true, (6849/62500)⟩, ⟨59, true, (13853/100000)⟩, ⟨57, true, (84029/500000)⟩, ⟨347, true, (152273/1000000)⟩, ⟨235, true, (7013/50000)⟩, ⟨234, true, (23593/250000)⟩, ⟨389, true, (321849/1000000)⟩, ⟨379, true, (362177/1000000)⟩, ⟨359, true, (436657/1000000)⟩, ⟨125, true, (435983/1000000)⟩, ⟨378, true, (156903/1000000)⟩, ⟨237, true, (20417/200000)⟩, ⟨267, true, (53701/500000)⟩, ⟨358, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨379, false, (29971/50000)⟩, ⟨279, false, (334499/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨129, false, (224463019231/500000000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨29, false, (231486785143/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (425549/1000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 46, 47, 48, 50, 51, 56, 57, 58, 61, 65, 67, 76, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 130, 131, 132, 133, 134, 135] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [70, 11, 92, 15, 91, 35, 34], ⟨169, true, (97777/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [69, 81, 40, 31, 75, 74], ⟨27, false, (57061/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [69, 12, 92, 35, 97, 43, 91], ⟨236, true, (98053/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [68, 7, 29, 91, 51, 86, 47], ⟨367, true, (32749/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [57, 6, 30, 53, 93, 51, 47], ⟨368, true, (140017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [68, 85, 88, 45, 98, 29], ⟨57, true, (85319/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [69, 86, 89, 46, 14, 42, 43], ⟨17, true, (56223/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [70, 87, 90, 47, 4, 39, 95], ⟨267, true, (109797/1000000)⟩⟩]
def state29 : List Endpoint := [⟨267, true, (109797/1000000)⟩, ⟨17, true, (56223/500000)⟩, ⟨57, true, (85319/500000)⟩, ⟨368, true, (140017/1000000)⟩, ⟨367, true, (32749/250000)⟩, ⟨236, true, (98053/1000000)⟩, ⟨27, false, (57061/100000)⟩, ⟨169, true, (97777/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [71, 88, 91, 48, 15, 14], ⟨137, false, (133063/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [72, 89, 92, 49, 93, 26], ⟨157, true, (41259/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [73, 90, 93, 50, 55, 26], ⟨579, true, (72873/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [74, 91, 94, 51, 46, 45, 88], ⟨179, true, (99173/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [73, 16, 93, 24, 107, 37, 26], ⟨26, true, (70329/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [74, 17, 94, 25, 21, 50, 104], ⟨16, true, (100273/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [75, 18, 95, 26, 23, 60, 101], ⟨126, true, (69137/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [76, 19, 96, 27, 78, 74], ⟨456, false, (105341/250000)⟩⟩]
def state30 : List Endpoint := [⟨456, false, (105341/250000)⟩, ⟨126, true, (69137/500000)⟩, ⟨16, true, (100273/1000000)⟩, ⟨26, true, (70329/500000)⟩, ⟨179, true, (99173/1000000)⟩, ⟨579, true, (72873/500000)⟩, ⟨157, true, (41259/250000)⟩, ⟨137, false, (133063/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [77, 20, 97, 28, 22, 93], ⟨156, false, (416793/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,7, false⟩, [8, 20, 13, 99, 8], ⟨167, false, (9633/31250)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [78, 93, 99, 13, 58, 97, 96], ⟨467, true, (50809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [3, 95, 0, 99, 61, 60, 16], ⟨237, true, (17/160)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [79, 9, 98, 100, 112, 53, 47], ⟨67, true, (28713/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [80, 10, 99, 101, 43, 42], ⟨247, true, (77011/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [81, 11, 100, 102, 42, 41], ⟨347, true, (154087/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [82, 12, 101, 103, 108, 73, 66], ⟨378, true, (39859/250000)⟩⟩]
def state31 : List Endpoint := [⟨378, true, (39859/250000)⟩, ⟨347, true, (154087/1000000)⟩, ⟨247, true, (77011/500000)⟩, ⟨67, true, (28713/250000)⟩, ⟨237, true, (17/160)⟩, ⟨467, true, (50809/500000)⟩, ⟨167, false, (9633/31250)⟩, ⟨156, false, (416793/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 45, [7, 25], ⟨15, false, (130807/250000)⟩⟩, ⟨.polynomial 80, [12, 58, 113], ⟨25, true, (411813/1000000)⟩⟩, ⟨.polynomial 97, [13, 5, 18], ⟨27, true, (365307/1000000)⟩⟩, ⟨.polynomial 81, [42, 119, 38], ⟨34, true, (395011/1000000)⟩⟩, ⟨.polynomial 47, [58, 22, 108], ⟨45, true, (389967/1000000)⟩⟩, ⟨.polynomial 48, [121, 119, 29], ⟨48, true, (328313/1000000)⟩⟩, ⟨.polynomial 82, [8, 58, 110], ⟨245, true, (86447/250000)⟩⟩, ⟨.polynomial 98, [63, 16, 62], ⟨124, true, (443019/1000000)⟩⟩]
def state32 : List Endpoint := [⟨124, true, (443019/1000000)⟩, ⟨245, true, (86447/250000)⟩, ⟨48, true, (328313/1000000)⟩, ⟨45, true, (389967/1000000)⟩, ⟨34, true, (395011/1000000)⟩, ⟨27, true, (365307/1000000)⟩, ⟨25, true, (411813/1000000)⟩, ⟨15, false, (130807/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨124, true, (443019/1000000)⟩, ⟨245, true, (86447/250000)⟩, ⟨48, true, (328313/1000000)⟩, ⟨45, true, (389967/1000000)⟩, ⟨34, true, (395011/1000000)⟩, ⟨27, true, (365307/1000000)⟩, ⟨25, true, (411813/1000000)⟩, ⟨15, false, (130807/250000)⟩, ⟨378, true, (39859/250000)⟩, ⟨347, true, (154087/1000000)⟩, ⟨67, true, (28713/250000)⟩, ⟨237, true, (17/160)⟩, ⟨467, true, (50809/500000)⟩, ⟨167, false, (9633/31250)⟩, ⟨456, false, (105341/250000)⟩, ⟨126, true, (69137/500000)⟩, ⟨16, true, (100273/1000000)⟩, ⟨26, true, (70329/500000)⟩, ⟨179, true, (99173/1000000)⟩, ⟨579, true, (72873/500000)⟩, ⟨157, true, (41259/250000)⟩, ⟨137, false, (133063/250000)⟩, ⟨267, true, (109797/1000000)⟩, ⟨17, true, (56223/500000)⟩, ⟨368, true, (140017/1000000)⟩, ⟨367, true, (32749/250000)⟩, ⟨236, true, (98053/1000000)⟩, ⟨27, false, (57061/100000)⟩, ⟨169, true, (97777/1000000)⟩, ⟨16, false, (376243/1000000)⟩, ⟨679, true, (37663/250000)⟩, ⟨167, true, (35767/250000)⟩, ⟨569, true, (218903/1000000)⟩, ⟨156, true, (17/80)⟩, ⟨135, false, (661727/1000000)⟩, ⟨134, false, (321047/500000)⟩, ⟨13, true, (6849/62500)⟩, ⟨123, true, (23593/250000)⟩, ⟨346, true, (198927/1000000)⟩, ⟨356, true, (7463/50000)⟩, ⟨469, true, (154653/1000000)⟩, ⟨36, true, (25771/250000)⟩, ⟨139, false, (6051/12500)⟩, ⟨89, true, (60863/200000)⟩, ⟨269, true, (107599/1000000)⟩, ⟨147, true, (12541/125000)⟩, ⟨246, true, (176341/1000000)⟩, ⟨59, true, (13853/100000)⟩, ⟨235, true, (7013/50000)⟩, ⟨58, true, (99/200)⟩, ⟨379, false, (29971/50000)⟩, ⟨279, false, (334499/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨129, false, (224463019231/500000000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨29, false, (231486785143/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (425549/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 47, 50, 55, 58, 61, 64, 70, 73, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 83, [46, 44, 40], ⟨249, true, (438593/1000000)⟩⟩, ⟨.polynomial 49, [86, 16, 34], ⟨125, true, (221887/500000)⟩⟩, ⟨.polynomial 50, [17, 24, 33], ⟨127, true, (391139/1000000)⟩⟩, ⟨.polynomial 0, [12, 84, 81], ⟨345, true, (340087/1000000)⟩⟩, ⟨.polynomial 52, [42, 83, 44], ⟨349, true, (22329/50000)⟩⟩, ⟨.polynomial 53, [44, 84, 37], ⟨359, true, (461163/1000000)⟩⟩, ⟨.polynomial 54, [31, 85, 36], ⟨379, true, (46831/125000)⟩⟩, ⟨.polynomial 55, [31, 86, 80], ⟨389, true, (326017/1000000)⟩⟩]
def state33 : List Endpoint := [⟨389, true, (326017/1000000)⟩, ⟨379, true, (46831/125000)⟩, ⟨359, true, (461163/1000000)⟩, ⟨349, true, (22329/50000)⟩, ⟨345, true, (340087/1000000)⟩, ⟨127, true, (391139/1000000)⟩, ⟨125, true, (221887/500000)⟩, ⟨249, true, (438593/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 56, [86, 53, 28], ⟨145, true, (89591/250000)⟩⟩, ⟨.polynomial 57, [87, 21, 83], ⟨456, true, (143809/500000)⟩⟩, ⟨.polynomial 1, [88, 86, 29], ⟨459, true, (165873/500000)⟩⟩, ⟨.polynomial 84, [17, 99, 102, 58, 80], ⟨15, true, (2211/20000)⟩⟩, ⟨.polynomial 85, [104, 95, 16, 98, 79], ⟨234, true, (48163/500000)⟩⟩, ⟨.polynomial 4, [9, 5, 96, 7, 73], ⟨358, true, (8103/40000)⟩⟩, ⟨.polynomial 86, [15, 90, 13, 92, 71], ⟨247, true, (155163/1000000)⟩⟩, ⟨.polynomial 87, [11, 91, 10, 93, 72], ⟨347, true, (31123/200000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (31123/200000)⟩, ⟨247, true, (155163/1000000)⟩, ⟨358, true, (8103/40000)⟩, ⟨234, true, (48163/500000)⟩, ⟨15, true, (2211/20000)⟩, ⟨459, true, (165873/500000)⟩, ⟨456, true, (143809/500000)⟩, ⟨145, true, (89591/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 5, [106, 94, 19, 97, 77], ⟨57, true, (21391/125000)⟩⟩, ⟨.polynomial 58, [107, 92, 5, 11, 51], ⟨59, true, (74401/500000)⟩⟩, ⟨.polynomial 7, [100, 96, 99, 9, 79], ⟨157, true, (165123/1000000)⟩⟩, ⟨.polynomial 59, [100, 8, 13, 97, 80], ⟨579, true, (9417/62500)⟩⟩, ⟨.polynomial 60, [111, 95, 108, 18, 82], ⟨15, true, (55599/500000)⟩⟩, ⟨.polynomial 60, [112, 96, 109, 19, 28], ⟨129, true, (95407/1000000)⟩⟩, ⟨.polynomial 61, [58, 13, 1, 106, 56], ⟨14, true, (16357/125000)⟩⟩, ⟨.polynomial 62, [59, 98, 111, 105, 65], ⟨15, true, (59573/500000)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (59573/500000)⟩, ⟨14, true, (16357/125000)⟩, ⟨129, true, (95407/1000000)⟩, ⟨15, true, (55599/500000)⟩, ⟨579, true, (9417/62500)⟩, ⟨157, true, (165123/1000000)⟩, ⟨59, true, (74401/500000)⟩, ⟨57, true, (21391/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 62, [60, 99, 112, 106, 31], ⟨139, true, (110231/1000000)⟩⟩, ⟨.polynomial 63, [109, 100, 0, 16, 59], ⟨149, true, (119503/1000000)⟩⟩, ⟨.polynomial 65, [22, 42, 17, 67, 108, 115, 61], ⟨56, true, (46149/250000)⟩⟩, ⟨.polynomial 66, [23, 42, 18, 53, 111, 112, 61], ⟨246, true, (183973/1000000)⟩⟩, ⟨.polynomial 88, [26, 117, 4, 0, 119, 18, 99], ⟨146, true, (66767/500000)⟩⟩, ⟨.polynomial 89, [104, 67, 4, 19, 23, 0, 63], ⟨469, true, (16893/100000)⟩⟩, ⟨.polynomial 20, [79, 106, 73, 108, 12, 107, 86], ⟨47, true, (64817/500000)⟩⟩, ⟨.polynomial 21, [113, 107, 106, 15, 6, 109, 90], ⟨147, true, (50767/500000)⟩⟩]
def state36 : List Endpoint := [⟨147, true, (50767/500000)⟩, ⟨47, true, (64817/500000)⟩, ⟨469, true, (16893/100000)⟩, ⟨146, true, (66767/500000)⟩, ⟨246, true, (183973/1000000)⟩, ⟨56, true, (46149/250000)⟩, ⟨149, true, (119503/1000000)⟩, ⟨139, true, (110231/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨147, true, (50767/500000)⟩, ⟨47, true, (64817/500000)⟩, ⟨469, true, (16893/100000)⟩, ⟨146, true, (66767/500000)⟩, ⟨246, true, (183973/1000000)⟩, ⟨56, true, (46149/250000)⟩, ⟨149, true, (119503/1000000)⟩, ⟨139, true, (110231/1000000)⟩, ⟨15, true, (59573/500000)⟩, ⟨14, true, (16357/125000)⟩, ⟨129, true, (95407/1000000)⟩, ⟨579, true, (9417/62500)⟩, ⟨157, true, (165123/1000000)⟩, ⟨59, true, (74401/500000)⟩, ⟨57, true, (21391/125000)⟩, ⟨347, true, (31123/200000)⟩, ⟨247, true, (155163/1000000)⟩, ⟨358, true, (8103/40000)⟩, ⟨234, true, (48163/500000)⟩, ⟨456, true, (143809/500000)⟩, ⟨389, true, (326017/1000000)⟩, ⟨379, true, (46831/125000)⟩, ⟨359, true, (461163/1000000)⟩, ⟨127, true, (391139/1000000)⟩, ⟨125, true, (221887/500000)⟩, ⟨124, true, (443019/1000000)⟩, ⟨48, true, (328313/1000000)⟩, ⟨27, true, (365307/1000000)⟩, ⟨378, true, (39859/250000)⟩, ⟨67, true, (28713/250000)⟩, ⟨237, true, (17/160)⟩, ⟨167, false, (9633/31250)⟩, ⟨456, false, (105341/250000)⟩, ⟨26, true, (70329/500000)⟩, ⟨179, true, (99173/1000000)⟩, ⟨137, false, (133063/250000)⟩, ⟨267, true, (109797/1000000)⟩, ⟨17, true, (56223/500000)⟩, ⟨236, true, (98053/1000000)⟩, ⟨27, false, (57061/100000)⟩, ⟨169, true, (97777/1000000)⟩, ⟨16, false, (376243/1000000)⟩, ⟨679, true, (37663/250000)⟩, ⟨569, true, (218903/1000000)⟩, ⟨135, false, (661727/1000000)⟩, ⟨134, false, (321047/500000)⟩, ⟨13, true, (6849/62500)⟩, ⟨123, true, (23593/250000)⟩, ⟨346, true, (198927/1000000)⟩, ⟨235, true, (7013/50000)⟩, ⟨379, false, (29971/50000)⟩, ⟨279, false, (334499/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 26, 29, 30, 32, 34, 37, 40, 42, 43, 45, 46, 49, 50, 53, 54, 55, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 70, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 68, [18, 12, 25, 79, 47, 76, 45], ⟨257, true, (51303/500000)⟩⟩, ⟨.polynomial 69, [88, 41, 9, 78, 47, 44, 45], ⟨69, true, (128441/1000000)⟩⟩, ⟨.polynomial 70, [49, 44, 25, 79, 32, 42, 37], ⟨269, true, (114573/1000000)⟩⟩, ⟨.polynomial 99, [90, 37, 11, 24, 49, 14, 47], ⟨79, true, (16893/100000)⟩⟩, ⟨.polynomial 71, [37, 9, 86], ⟨25, true, (209127/500000)⟩⟩, ⟨.polynomial 22, [6, 19, 81], ⟨45, true, (196881/500000)⟩⟩, ⟨.polynomial 72, [90, 4, 77], ⟨89, true, (314441/1000000)⟩⟩, ⟨.polynomial 73, [23, 6, 83], ⟨245, true, (350769/1000000)⟩⟩]
def state37 : List Endpoint := [⟨245, true, (350769/1000000)⟩, ⟨89, true, (314441/1000000)⟩, ⟨45, true, (196881/500000)⟩, ⟨25, true, (209127/500000)⟩, ⟨79, true, (16893/100000)⟩, ⟨269, true, (114573/1000000)⟩, ⟨69, true, (128441/1000000)⟩, ⟨257, true, (51303/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 74, [12, 5, 10], ⟨249, true, (116869/250000)⟩⟩, ⟨.polynomial 24, [91, 6, 52], ⟨259, true, (106619/250000)⟩⟩, ⟨.polynomial 90, [46, 7, 52], ⟨279, true, (187511/500000)⟩⟩, ⟨.polynomial 25, [26, 90, 87], ⟨345, true, (68323/200000)⟩⟩, ⟨.polynomial 26, [60, 89, 14], ⟨349, true, (460857/1000000)⟩⟩, ⟨.polynomial 91, [57, 35, 66], ⟨139, false, (112391/250000)⟩⟩, ⟨.polynomial 28, [90, 14, 26], ⟨145, true, (359657/1000000)⟩⟩, ⟨.polynomial 29, [91, 89, 26], ⟨459, true, (10521/31250)⟩⟩]
def state38 : List Endpoint := [⟨459, true, (10521/31250)⟩, ⟨145, true, (359657/1000000)⟩, ⟨139, false, (112391/250000)⟩, ⟨349, true, (460857/1000000)⟩, ⟨345, true, (68323/200000)⟩, ⟨279, true, (187511/500000)⟩, ⟨259, true, (106619/250000)⟩, ⟨249, true, (116869/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 92, [42, 86], ⟨248, true, (128149/1000000)⟩⟩, ⟨.polynomial 93, [50, 72], ⟨36, true, (106421/1000000)⟩⟩, ⟨.polynomial 77, [13, 80], ⟨29, true, (12749/100000)⟩⟩, ⟨.polynomial 95, [50, 60], ⟨17, false, (487581/1000000)⟩⟩, ⟨.polynomial 35, [39, 81], ⟨356, true, (150019/1000000)⟩⟩, ⟨.polynomial 36, [9, 53], ⟨346, true, (200907/1000000)⟩⟩, ⟨.polynomial 37, [41, 76], ⟨568, true, (217611/1000000)⟩⟩, ⟨.polynomial 96, [41], ⟨123, true, (48163/500000)⟩⟩]
def state39 : List Endpoint := [⟨123, true, (48163/500000)⟩, ⟨568, true, (217611/1000000)⟩, ⟨346, true, (200907/1000000)⟩, ⟨356, true, (150019/1000000)⟩, ⟨17, false, (487581/1000000)⟩, ⟨29, true, (12749/100000)⟩, ⟨36, true, (106421/1000000)⟩, ⟨248, true, (128149/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 79, [32], ⟨13, true, (59573/500000)⟩⟩, ⟨.polynomial 39, [10], ⟨134, false, (640343/1000000)⟩⟩, ⟨.polynomial 40, [14], ⟨135, false, (131677/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [97, 31, 113, 60, 35, 51, 12], ⟨156, true, (6931/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [98, 32, 114, 61, 41, 18, 12], ⟨569, true, (9303/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [99, 33, 115, 62, 66, 52, 29], ⟨167, true, (4623/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [100, 34, 116, 63, 26, 19, 104], ⟨679, true, (3149/20000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 0,1, false⟩, [70, 67, 60, 64, 83, 11], ⟨16, false, (17287/50000)⟩⟩]
def state40 : List Endpoint := [⟨16, false, (17287/50000)⟩, ⟨679, true, (3149/20000)⟩, ⟨167, true, (4623/31250)⟩, ⟨569, true, (9303/40000)⟩, ⟨156, true, (6931/31250)⟩, ⟨135, false, (131677/200000)⟩, ⟨134, false, (640343/1000000)⟩, ⟨13, true, (59573/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [71, 68, 61, 65, 58, 15, 107], ⟨468, true, (145353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [100, 11, 119, 15, 118, 40, 39], ⟨169, true, (24883/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [99, 110, 48, 35, 104, 103], ⟨27, false, (142597/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [97, 6, 32, 117, 65, 114, 56], ⟨367, true, (33541/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [87, 5, 33, 72, 119, 64, 56], ⟨368, true, (7131/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [98, 113, 116, 52, 124, 31], ⟨57, true, (171849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [99, 114, 117, 53, 13, 47, 46], ⟨17, true, (121371/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [100, 115, 118, 54, 77, 43, 121], ⟨267, true, (111247/1000000)⟩⟩]
def state41 : List Endpoint := [⟨267, true, (111247/1000000)⟩, ⟨17, true, (121371/1000000)⟩, ⟨57, true, (171849/1000000)⟩, ⟨368, true, (7131/50000)⟩, ⟨367, true, (33541/250000)⟩, ⟨27, false, (142597/250000)⟩, ⟨169, true, (24883/250000)⟩, ⟨468, true, (145353/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨267, true, (111247/1000000)⟩, ⟨17, true, (121371/1000000)⟩, ⟨57, true, (171849/1000000)⟩, ⟨368, true, (7131/50000)⟩, ⟨367, true, (33541/250000)⟩, ⟨27, false, (142597/250000)⟩, ⟨169, true, (24883/250000)⟩, ⟨468, true, (145353/1000000)⟩, ⟨16, false, (17287/50000)⟩, ⟨679, true, (3149/20000)⟩, ⟨167, true, (4623/31250)⟩, ⟨569, true, (9303/40000)⟩, ⟨156, true, (6931/31250)⟩, ⟨135, false, (131677/200000)⟩, ⟨134, false, (640343/1000000)⟩, ⟨13, true, (59573/500000)⟩, ⟨123, true, (48163/500000)⟩, ⟨568, true, (217611/1000000)⟩, ⟨346, true, (200907/1000000)⟩, ⟨356, true, (150019/1000000)⟩, ⟨29, true, (12749/100000)⟩, ⟨36, true, (106421/1000000)⟩, ⟨459, true, (10521/31250)⟩, ⟨145, true, (359657/1000000)⟩, ⟨139, false, (112391/250000)⟩, ⟨349, true, (460857/1000000)⟩, ⟨345, true, (68323/200000)⟩, ⟨249, true, (116869/250000)⟩, ⟨245, true, (350769/1000000)⟩, ⟨89, true, (314441/1000000)⟩, ⟨69, true, (128441/1000000)⟩, ⟨257, true, (51303/500000)⟩, ⟨147, true, (50767/500000)⟩, ⟨47, true, (64817/500000)⟩, ⟨469, true, (16893/100000)⟩, ⟨146, true, (66767/500000)⟩, ⟨246, true, (183973/1000000)⟩, ⟨56, true, (46149/250000)⟩, ⟨149, true, (119503/1000000)⟩, ⟨139, true, (110231/1000000)⟩, ⟨15, true, (59573/500000)⟩, ⟨129, true, (95407/1000000)⟩, ⟨347, true, (31123/200000)⟩, ⟨358, true, (8103/40000)⟩, ⟨234, true, (48163/500000)⟩, ⟨389, true, (326017/1000000)⟩, ⟨359, true, (461163/1000000)⟩, ⟨127, true, (391139/1000000)⟩, ⟨27, true, (365307/1000000)⟩, ⟨236, true, (98053/1000000)⟩, ⟨235, true, (7013/50000)⟩, ⟨379, false, (29971/50000)⟩, ⟨279, false, (334499/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 31, 32, 33, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 55, 57, 58, 60, 62, 63, 67, 78, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [62, 77, 80, 42, 14, 13], ⟨137, false, (529847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [63, 78, 81, 43, 82, 24], ⟨157, true, (20671/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [64, 79, 82, 44, 48, 24], ⟨579, true, (18951/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [65, 80, 83, 45, 42, 41, 77], ⟨179, true, (10131/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [64, 15, 82, 23, 19, 44, 90], ⟨16, true, (104969/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [65, 16, 83, 24, 67, 63], ⟨456, false, (421343/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [66, 17, 84, 25, 19, 80], ⟨156, false, (413787/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,2, false⟩, [58, 16, 85, 11, 97, 55, 27], ⟨26, true, (17871/125000)⟩⟩]
def state42 : List Endpoint := [⟨26, true, (17871/125000)⟩, ⟨156, false, (413787/1000000)⟩, ⟨456, false, (421343/1000000)⟩, ⟨16, true, (104969/1000000)⟩, ⟨179, true, (10131/100000)⟩, ⟨579, true, (18951/125000)⟩, ⟨157, true, (20671/125000)⟩, ⟨137, false, (529847/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [59, 17, 86, 12, 24, 55, 49], ⟨126, true, (141531/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [68, 81, 87, 12, 51, 85, 84], ⟨467, true, (12763/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [4, 83, 0, 87, 54, 60, 59], ⟨237, true, (107353/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [69, 8, 86, 88, 98, 48, 41], ⟨67, true, (11813/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [70, 9, 87, 89, 40, 39], ⟨247, true, (80931/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [71, 10, 88, 90, 39, 38], ⟨347, true, (79371/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [72, 11, 89, 91, 96, 57, 59], ⟨378, true, (16077/100000)⟩⟩, ⟨.polynomial 45, [8, 23], ⟨15, false, (254459/500000)⟩⟩]
def state43 : List Endpoint := [⟨15, false, (254459/500000)⟩, ⟨378, true, (16077/100000)⟩, ⟨347, true, (79371/500000)⟩, ⟨247, true, (80931/500000)⟩, ⟨67, true, (11813/100000)⟩, ⟨237, true, (107353/1000000)⟩, ⟨467, true, (12763/125000)⟩, ⟨126, true, (141531/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 97, [8, 4, 16], ⟨27, true, (74469/200000)⟩⟩, ⟨.polynomial 81, [38, 104, 35], ⟨34, true, (50041/125000)⟩⟩, ⟨.polynomial 47, [51, 20, 95], ⟨45, true, (394483/1000000)⟩⟩, ⟨.polynomial 48, [106, 104, 26], ⟨48, true, (331353/1000000)⟩⟩, ⟨.polynomial 100, [57, 105, 37], ⟨58, true, (495207/1000000)⟩⟩, ⟨.polynomial 82, [8, 52, 98], ⟨245, true, (89367/250000)⟩⟩, ⟨.polynomial 98, [58, 13, 57], ⟨124, true, (229519/500000)⟩⟩, ⟨.polynomial 49, [106, 14, 35], ⟨125, true, (456323/1000000)⟩⟩]
def state44 : List Endpoint := [⟨125, true, (456323/1000000)⟩, ⟨124, true, (229519/500000)⟩, ⟨245, true, (89367/250000)⟩, ⟨58, true, (495207/1000000)⟩, ⟨48, true, (331353/1000000)⟩, ⟨45, true, (394483/1000000)⟩, ⟨34, true, (50041/125000)⟩, ⟨27, true, (74469/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 50, [15, 24, 34], ⟨127, true, (200357/500000)⟩⟩, ⟨.polynomial 0, [11, 105, 102], ⟨345, true, (172371/500000)⟩⟩, ⟨.polynomial 101, [44, 105, 61], ⟨134, true, (427441/1000000)⟩⟩, ⟨.polynomial 52, [45, 105, 61], ⟨349, true, (462837/1000000)⟩⟩, ⟨.polynomial 53, [47, 106, 39], ⟨359, true, (237797/500000)⟩⟩, ⟨.polynomial 54, [33, 107, 38], ⟨379, true, (192307/500000)⟩⟩, ⟨.polynomial 55, [33, 108, 102], ⟨389, true, (16431/50000)⟩⟩, ⟨.polynomial 56, [108, 63, 29], ⟨145, true, (179951/500000)⟩⟩]
def state45 : List Endpoint := [⟨145, true, (179951/500000)⟩, ⟨389, true, (16431/50000)⟩, ⟨379, true, (192307/500000)⟩, ⟨359, true, (237797/500000)⟩, ⟨349, true, (462837/1000000)⟩, ⟨134, true, (427441/1000000)⟩, ⟨345, true, (172371/500000)⟩, ⟨127, true, (200357/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨145, true, (179951/500000)⟩, ⟨389, true, (16431/50000)⟩, ⟨379, true, (192307/500000)⟩, ⟨359, true, (237797/500000)⟩, ⟨349, true, (462837/1000000)⟩, ⟨134, true, (427441/1000000)⟩, ⟨345, true, (172371/500000)⟩, ⟨127, true, (200357/500000)⟩, ⟨125, true, (456323/1000000)⟩, ⟨124, true, (229519/500000)⟩, ⟨245, true, (89367/250000)⟩, ⟨58, true, (495207/1000000)⟩, ⟨48, true, (331353/1000000)⟩, ⟨45, true, (394483/1000000)⟩, ⟨34, true, (50041/125000)⟩, ⟨27, true, (74469/200000)⟩, ⟨15, false, (254459/500000)⟩, ⟨378, true, (16077/100000)⟩, ⟨67, true, (11813/100000)⟩, ⟨237, true, (107353/1000000)⟩, ⟨467, true, (12763/125000)⟩, ⟨126, true, (141531/1000000)⟩, ⟨26, true, (17871/125000)⟩, ⟨456, false, (421343/1000000)⟩, ⟨16, true, (104969/1000000)⟩, ⟨179, true, (10131/100000)⟩, ⟨579, true, (18951/125000)⟩, ⟨137, false, (529847/1000000)⟩, ⟨267, true, (111247/1000000)⟩, ⟨17, true, (121371/1000000)⟩, ⟨367, true, (33541/250000)⟩, ⟨27, false, (142597/250000)⟩, ⟨169, true, (24883/250000)⟩, ⟨16, false, (17287/50000)⟩, ⟨679, true, (3149/20000)⟩, ⟨569, true, (9303/40000)⟩, ⟨135, false, (131677/200000)⟩, ⟨134, false, (640343/1000000)⟩, ⟨13, true, (59573/500000)⟩, ⟨123, true, (48163/500000)⟩, ⟨346, true, (200907/1000000)⟩, ⟨356, true, (150019/1000000)⟩, ⟨36, true, (106421/1000000)⟩, ⟨139, false, (112391/250000)⟩, ⟨249, true, (116869/250000)⟩, ⟨89, true, (314441/1000000)⟩, ⟨15, true, (59573/500000)⟩, ⟨358, true, (8103/40000)⟩, ⟨236, true, (98053/1000000)⟩, ⟨279, false, (334499/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 36, 37, 38, 40, 41, 43, 45, 46, 47, 48, 50, 51, 53, 56, 59, 61, 72, 75, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 57, [74, 20, 70], ⟨456, true, (36013/125000)⟩⟩, ⟨.polynomial 1, [75, 73, 27], ⟨459, true, (42201/125000)⟩⟩, ⟨.polynomial 85, [88, 80, 16, 82, 66], ⟨234, true, (779/8000)⟩⟩, ⟨.polynomial 3, [89, 50, 87, 83, 67], ⟨235, true, (4399/31250)⟩⟩, ⟨.polynomial 4, [10, 5, 82, 7, 62], ⟨358, true, (51881/250000)⟩⟩, ⟨.polynomial 86, [15, 77, 49, 79, 60], ⟨247, true, (163187/1000000)⟩⟩, ⟨.polynomial 87, [12, 78, 10, 80, 61], ⟨347, true, (19969/125000)⟩⟩, ⟨.polynomial 5, [91, 81, 20, 83, 66], ⟨57, true, (85993/500000)⟩⟩]
def state46 : List Endpoint := [⟨57, true, (85993/500000)⟩, ⟨347, true, (19969/125000)⟩, ⟨247, true, (163187/1000000)⟩, ⟨358, true, (51881/250000)⟩, ⟨235, true, (4399/31250)⟩, ⟨234, true, (779/8000)⟩, ⟨459, true, (42201/125000)⟩, ⟨456, true, (36013/125000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 58, [92, 79, 54, 11, 44], ⟨59, true, (15819/100000)⟩⟩, ⟨.polynomial 7, [86, 83, 85, 9, 68], ⟨157, true, (33083/200000)⟩⟩, ⟨.polynomial 59, [86, 8, 13, 84, 69], ⟨579, true, (4829/31250)⟩⟩, ⟨.polynomial 60, [96, 82, 93, 19, 27], ⟨129, true, (100383/1000000)⟩⟩, ⟨.polynomial 61, [50, 12, 58, 17, 48], ⟨14, true, (142483/1000000)⟩⟩, ⟨.polynomial 62, [51, 84, 95, 90, 56], ⟨15, true, (130271/1000000)⟩⟩, ⟨.polynomial 62, [52, 85, 96, 91, 30], ⟨139, true, (57539/500000)⟩⟩, ⟨.polynomial 63, [20, 86, 0, 15, 51], ⟨149, true, (30821/250000)⟩⟩]
def state47 : List Endpoint := [⟨149, true, (30821/250000)⟩, ⟨139, true, (57539/500000)⟩, ⟨15, true, (130271/1000000)⟩, ⟨14, true, (142483/1000000)⟩, ⟨129, true, (100383/1000000)⟩, ⟨579, true, (4829/31250)⟩, ⟨157, true, (33083/200000)⟩, ⟨59, true, (15819/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 65, [22, 40, 16, 58, 93, 99, 53], ⟨56, true, (190481/1000000)⟩⟩, ⟨.polynomial 102, [4, 96, 41, 27, 100, 25, 84], ⟨146, true, (69197/500000)⟩⟩, ⟨.polynomial 103, [50, 14, 93, 26, 3, 97, 78], ⟨136, true, (94423/1000000)⟩⟩, ⟨.polynomial 66, [25, 40, 19, 67, 24, 98, 55], ⟨246, true, (94043/500000)⟩⟩, ⟨.polynomial 104, [2, 23, 52, 26, 4, 61, 56], ⟨469, true, (180179/1000000)⟩⟩, ⟨.polynomial 88, [29, 104, 7, 1, 106, 20, 88], ⟨146, true, (4349/31250)⟩⟩, ⟨.polynomial 20, [33, 94, 67, 96, 13, 95, 76], ⟨47, true, (132331/1000000)⟩⟩, ⟨.polynomial 21, [100, 95, 94, 16, 8, 97, 80], ⟨147, true, (102709/1000000)⟩⟩]
def state48 : List Endpoint := [⟨147, true, (102709/1000000)⟩, ⟨47, true, (132331/1000000)⟩, ⟨146, true, (4349/31250)⟩, ⟨469, true, (180179/1000000)⟩, ⟨246, true, (94043/500000)⟩, ⟨136, true, (94423/1000000)⟩, ⟨146, true, (69197/500000)⟩, ⟨56, true, (190481/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 68, [21, 14, 33, 100, 63, 98, 61], ⟨257, true, (26453/250000)⟩⟩, ⟨.polynomial 69, [109, 57, 11, 100, 63, 60, 61], ⟨69, true, (68839/500000)⟩⟩, ⟨.polynomial 105, [22, 58, 34, 101, 65, 61, 62], ⟨269, true, (23953/200000)⟩⟩, ⟨.polynomial 99, [111, 52, 13, 29, 65, 16, 63], ⟨79, true, (182633/1000000)⟩⟩, ⟨.polynomial 71, [50, 11, 107], ⟨25, true, (426449/1000000)⟩⟩, ⟨.polynomial 22, [6, 21, 103], ⟨45, true, (397317/1000000)⟩⟩, ⟨.polynomial 72, [111, 4, 99], ⟨89, true, (161839/500000)⟩⟩, ⟨.polynomial 73, [25, 6, 105], ⟨245, true, (361999/1000000)⟩⟩]
def state49 : List Endpoint := [⟨245, true, (361999/1000000)⟩, ⟨89, true, (161839/500000)⟩, ⟨45, true, (397317/1000000)⟩, ⟨25, true, (426449/1000000)⟩, ⟨79, true, (182633/1000000)⟩, ⟨269, true, (23953/200000)⟩, ⟨69, true, (68839/500000)⟩, ⟨257, true, (26453/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 74, [12, 5, 11], ⟨249, true, (48803/100000)⟩⟩, ⟨.polynomial 24, [112, 6, 68], ⟨259, true, (22267/50000)⟩⟩, ⟨.polynomial 90, [62, 7, 68], ⟨279, true, (194231/500000)⟩⟩, ⟨.polynomial 25, [28, 111, 109], ⟨345, true, (43219/125000)⟩⟩, ⟨.polynomial 26, [76, 111, 15], ⟨349, true, (237043/500000)⟩⟩, ⟨.polynomial 91, [73, 40, 88], ⟨139, false, (431791/1000000)⟩⟩, ⟨.polynomial 106, [19, 65, 68], ⟨167, false, (15063/50000)⟩⟩, ⟨.polynomial 28, [113, 15, 29], ⟨145, true, (90281/250000)⟩⟩]
def state50 : List Endpoint := [⟨145, true, (90281/250000)⟩, ⟨167, false, (15063/50000)⟩, ⟨139, false, (431791/1000000)⟩, ⟨349, true, (237043/500000)⟩, ⟨345, true, (43219/125000)⟩, ⟨279, true, (194231/500000)⟩, ⟨259, true, (22267/50000)⟩, ⟨249, true, (48803/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨145, true, (90281/250000)⟩, ⟨167, false, (15063/50000)⟩, ⟨139, false, (431791/1000000)⟩, ⟨349, true, (237043/500000)⟩, ⟨345, true, (43219/125000)⟩, ⟨279, true, (194231/500000)⟩, ⟨259, true, (22267/50000)⟩, ⟨249, true, (48803/100000)⟩, ⟨245, true, (361999/1000000)⟩, ⟨89, true, (161839/500000)⟩, ⟨45, true, (397317/1000000)⟩, ⟨25, true, (426449/1000000)⟩, ⟨79, true, (182633/1000000)⟩, ⟨269, true, (23953/200000)⟩, ⟨69, true, (68839/500000)⟩, ⟨257, true, (26453/250000)⟩, ⟨147, true, (102709/1000000)⟩, ⟨47, true, (132331/1000000)⟩, ⟨146, true, (4349/31250)⟩, ⟨469, true, (180179/1000000)⟩, ⟨246, true, (94043/500000)⟩, ⟨136, true, (94423/1000000)⟩, ⟨56, true, (190481/1000000)⟩, ⟨149, true, (30821/250000)⟩, ⟨139, true, (57539/500000)⟩, ⟨15, true, (130271/1000000)⟩, ⟨14, true, (142483/1000000)⟩, ⟨129, true, (100383/1000000)⟩, ⟨579, true, (4829/31250)⟩, ⟨59, true, (15819/100000)⟩, ⟨57, true, (85993/500000)⟩, ⟨347, true, (19969/125000)⟩, ⟨358, true, (51881/250000)⟩, ⟨235, true, (4399/31250)⟩, ⟨234, true, (779/8000)⟩, ⟨456, true, (36013/125000)⟩, ⟨389, true, (16431/50000)⟩, ⟨379, true, (192307/500000)⟩, ⟨359, true, (237797/500000)⟩, ⟨127, true, (200357/500000)⟩, ⟨125, true, (456323/1000000)⟩, ⟨48, true, (331353/1000000)⟩, ⟨27, true, (74469/200000)⟩, ⟨378, true, (16077/100000)⟩, ⟨67, true, (11813/100000)⟩, ⟨237, true, (107353/1000000)⟩, ⟨26, true, (17871/125000)⟩, ⟨456, false, (421343/1000000)⟩, ⟨267, true, (111247/1000000)⟩, ⟨17, true, (121371/1000000)⟩, ⟨27, false, (142597/250000)⟩, ⟨16, false, (17287/50000)⟩, ⟨279, false, (334499/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 37, 39, 41, 42, 43, 47, 48, 52, 55, 57, 58, 59, 62, 63, 68, 69, 71, 73, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 29, [77, 75, 28], ⟨459, true, (21283/62500)⟩⟩, ⟨.polynomial 92, [42, 72], ⟨248, true, (16167/125000)⟩⟩, ⟨.polynomial 93, [48, 58], ⟨36, true, (108169/1000000)⟩⟩, ⟨.polynomial 77, [14, 66], ⟨29, true, (32497/250000)⟩⟩, ⟨.polynomial 95, [5, 55], ⟨17, false, (455053/1000000)⟩⟩, ⟨.polynomial 35, [40, 67], ⟨356, true, (150273/1000000)⟩⟩, ⟨.polynomial 36, [10, 53], ⟨346, true, (203347/1000000)⟩⟩, ⟨.polynomial 37, [42, 62], ⟨568, true, (108989/500000)⟩⟩]
def state51 : List Endpoint := [⟨568, true, (108989/500000)⟩, ⟨346, true, (203347/1000000)⟩, ⟨356, true, (150273/1000000)⟩, ⟨17, false, (455053/1000000)⟩, ⟨29, true, (32497/250000)⟩, ⟨36, true, (108169/1000000)⟩, ⟨248, true, (16167/125000)⟩, ⟨459, true, (21283/62500)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 96, [42], ⟨123, true, (779/8000)⟩⟩, ⟨.polynomial 79, [34], ⟨13, true, (130271/1000000)⟩⟩, ⟨.polynomial 39, [10], ⟨134, false, (159719/250000)⟩⟩, ⟨.polynomial 40, [15], ⟨135, false, (81781/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [83, 32, 98, 58, 37, 52, 12], ⟨156, true, (231807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [84, 33, 99, 59, 42, 19, 12], ⟨569, true, (60701/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [85, 34, 100, 60, 63, 53, 30], ⟨167, true, (38193/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [86, 35, 101, 61, 100, 42, 38], ⟨169, true, (50521/500000)⟩⟩]
def state52 : List Endpoint := [⟨169, true, (50521/500000)⟩, ⟨167, true, (38193/250000)⟩, ⟨569, true, (60701/250000)⟩, ⟨156, true, (231807/1000000)⟩, ⟨135, false, (81781/125000)⟩, ⟨134, false, (159719/250000)⟩, ⟨13, true, (130271/1000000)⟩, ⟨123, true, (779/8000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [87, 36, 102, 62, 28, 21, 91], ⟨679, true, (164087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 0,1, false⟩, [67, 65, 61, 63, 70, 12], ⟨16, false, (323627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [68, 66, 62, 64, 59, 16, 94], ⟨468, true, (147013/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [85, 96, 49, 36, 90, 89], ⟨27, false, (285163/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [85, 12, 104, 42, 109, 53, 103], ⟨236, true, (98107/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [84, 7, 34, 103, 66, 100, 58], ⟨367, true, (68017/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [74, 5, 35, 70, 105, 65, 58], ⟨368, true, (144313/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [85, 100, 102, 54, 110, 33], ⟨57, true, (6901/40000)⟩⟩]
def state53 : List Endpoint := [⟨57, true, (6901/40000)⟩, ⟨368, true, (144313/1000000)⟩, ⟨367, true, (68017/500000)⟩, ⟨236, true, (98107/1000000)⟩, ⟨27, false, (285163/500000)⟩, ⟨468, true, (147013/1000000)⟩, ⟨16, false, (323627/1000000)⟩, ⟨679, true, (164087/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [86, 101, 103, 55, 14, 50, 49], ⟨17, true, (132591/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [87, 102, 104, 56, 4, 45, 107], ⟨267, true, (112039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [88, 103, 105, 57, 15, 14], ⟨137, false, (131751/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,9, false⟩, [89, 104, 106, 58, 88, 87], ⟨379, false, (599179/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [90, 105, 107, 59, 108, 28], ⟨157, true, (165647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [91, 106, 108, 60, 67, 28], ⟨579, true, (155083/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [92, 107, 109, 61, 54, 53, 104], ⟨179, true, (2059/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [19, 18, 52, 25, 19], ⟨156, false, (25597/62500)⟩⟩]
def state54 : List Endpoint := [⟨156, false, (25597/62500)⟩, ⟨179, true, (2059/20000)⟩, ⟨579, true, (155083/1000000)⟩, ⟨157, true, (165647/1000000)⟩, ⟨379, false, (599179/1000000)⟩, ⟨137, false, (131751/250000)⟩, ⟨267, true, (112039/1000000)⟩, ⟨17, true, (132591/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [92, 18, 110, 26, 22, 57, 117], ⟨16, true, (55299/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [93, 19, 111, 27, 95, 91], ⟨456, false, (52667/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [7, 19, 12, 55, 23, 50], ⟨146, false, (42637/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,2, false⟩, [7, 18, 113, 13, 124, 77, 31], ⟨26, true, (28951/200000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [8, 19, 114, 14, 27, 75, 63], ⟨126, true, (145139/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [96, 109, 115, 14, 68, 113, 112], ⟨467, true, (51353/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [4, 111, 0, 115, 72, 71, 17], ⟨237, true, (54057/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [97, 9, 114, 116, 125, 61, 53], ⟨67, true, (121121/1000000)⟩⟩]
def state55 : List Endpoint := [⟨67, true, (121121/1000000)⟩, ⟨237, true, (54057/500000)⟩, ⟨467, true, (51353/500000)⟩, ⟨126, true, (145139/1000000)⟩, ⟨26, true, (28951/200000)⟩, ⟨146, false, (42637/125000)⟩, ⟨456, false, (52667/125000)⟩, ⟨16, true, (55299/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨67, true, (121121/1000000)⟩, ⟨237, true, (54057/500000)⟩, ⟨467, true, (51353/500000)⟩, ⟨126, true, (145139/1000000)⟩, ⟨26, true, (28951/200000)⟩, ⟨146, false, (42637/125000)⟩, ⟨456, false, (52667/125000)⟩, ⟨16, true, (55299/500000)⟩, ⟨156, false, (25597/62500)⟩, ⟨179, true, (2059/20000)⟩, ⟨579, true, (155083/1000000)⟩, ⟨157, true, (165647/1000000)⟩, ⟨137, false, (131751/250000)⟩, ⟨267, true, (112039/1000000)⟩, ⟨17, true, (132591/1000000)⟩, ⟨57, true, (6901/40000)⟩, ⟨368, true, (144313/1000000)⟩, ⟨367, true, (68017/500000)⟩, ⟨236, true, (98107/1000000)⟩, ⟨27, false, (285163/500000)⟩, ⟨468, true, (147013/1000000)⟩, ⟨16, false, (323627/1000000)⟩, ⟨679, true, (164087/1000000)⟩, ⟨169, true, (50521/500000)⟩, ⟨167, true, (38193/250000)⟩, ⟨569, true, (60701/250000)⟩, ⟨156, true, (231807/1000000)⟩, ⟨135, false, (81781/125000)⟩, ⟨134, false, (159719/250000)⟩, ⟨13, true, (130271/1000000)⟩, ⟨123, true, (779/8000)⟩, ⟨568, true, (108989/500000)⟩, ⟨346, true, (203347/1000000)⟩, ⟨356, true, (150273/1000000)⟩, ⟨36, true, (108169/1000000)⟩, ⟨139, false, (431791/1000000)⟩, ⟨349, true, (237043/500000)⟩, ⟨345, true, (43219/125000)⟩, ⟨249, true, (48803/100000)⟩, ⟨245, true, (361999/1000000)⟩, ⟨89, true, (161839/500000)⟩, ⟨257, true, (26453/250000)⟩, ⟨147, true, (102709/1000000)⟩, ⟨47, true, (132331/1000000)⟩, ⟨146, true, (4349/31250)⟩, ⟨469, true, (180179/1000000)⟩, ⟨246, true, (94043/500000)⟩, ⟨136, true, (94423/1000000)⟩, ⟨56, true, (190481/1000000)⟩, ⟨15, true, (130271/1000000)⟩, ⟨358, true, (51881/250000)⟩, ⟨389, true, (16431/50000)⟩, ⟨279, false, (334499/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 42, 43, 44, 47, 48, 49, 55, 56, 57, 58, 59, 60, 61, 62, 65, 72, 76, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [58, 10, 75, 77, 39, 38], ⟨247, true, (168149/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [59, 11, 76, 78, 38, 37], ⟨347, true, (162177/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [60, 12, 77, 79, 83, 52, 53], ⟨378, true, (20283/125000)⟩⟩, ⟨.polynomial 45, [11, 24], ⟨15, false, (49641/100000)⟩⟩, ⟨.polynomial 97, [8, 4, 17], ⟨27, true, (75583/200000)⟩⟩, ⟨.polynomial 81, [39, 91, 37], ⟨34, true, (101129/250000)⟩⟩, ⟨.polynomial 47, [49, 21, 83], ⟨45, true, (12433/31250)⟩⟩, ⟨.polynomial 48, [93, 91, 27], ⟨48, true, (333013/1000000)⟩⟩]
def state56 : List Endpoint := [⟨48, true, (333013/1000000)⟩, ⟨45, true, (12433/31250)⟩, ⟨34, true, (101129/250000)⟩, ⟨27, true, (75583/200000)⟩, ⟨15, false, (49641/100000)⟩, ⟨378, true, (20283/125000)⟩, ⟨347, true, (162177/1000000)⟩, ⟨247, true, (168149/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 100, [56, 92, 39], ⟨58, true, (501459/1000000)⟩⟩, ⟨.polynomial 82, [8, 50, 86], ⟨245, true, (366961/1000000)⟩⟩, ⟨.polynomial 98, [56, 13, 54], ⟨124, true, (472393/1000000)⟩⟩, ⟨.polynomial 49, [93, 14, 37], ⟨125, true, (234973/500000)⟩⟩, ⟨.polynomial 50, [15, 25, 36], ⟨127, true, (8199/20000)⟩⟩, ⟨.polynomial 0, [11, 92, 90], ⟨345, true, (348177/1000000)⟩⟩, ⟨.polynomial 101, [46, 61, 58], ⟨134, true, (218469/500000)⟩⟩, ⟨.polynomial 52, [47, 93, 60], ⟨349, true, (238263/500000)⟩⟩]
def state57 : List Endpoint := [⟨349, true, (238263/500000)⟩, ⟨134, true, (218469/500000)⟩, ⟨345, true, (348177/1000000)⟩, ⟨127, true, (8199/20000)⟩, ⟨125, true, (234973/500000)⟩, ⟨124, true, (472393/1000000)⟩, ⟨245, true, (366961/1000000)⟩, ⟨58, true, (501459/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 53, [49, 94, 41], ⟨359, true, (486077/1000000)⟩⟩, ⟨.polynomial 54, [34, 95, 39], ⟨379, true, (393121/1000000)⟩⟩, ⟨.polynomial 55, [34, 96, 90], ⟨389, true, (330313/1000000)⟩⟩, ⟨.polynomial 56, [96, 61, 30], ⟨145, true, (90339/250000)⟩⟩, ⟨.polynomial 57, [97, 22, 93], ⟨456, true, (144353/500000)⟩⟩, ⟨.polynomial 1, [98, 96, 31], ⟨459, true, (341083/1000000)⟩⟩, ⟨.polynomial 85, [111, 103, 16, 105, 89], ⟨234, true, (49101/500000)⟩⟩, ⟨.polynomial 3, [112, 73, 110, 106, 90], ⟨235, true, (28349/200000)⟩⟩]
def state58 : List Endpoint := [⟨235, true, (28349/200000)⟩, ⟨234, true, (49101/500000)⟩, ⟨459, true, (341083/1000000)⟩, ⟨456, true, (144353/500000)⟩, ⟨145, true, (90339/250000)⟩, ⟨389, true, (330313/1000000)⟩, ⟨379, true, (393121/1000000)⟩, ⟨359, true, (486077/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 4, [10, 5, 105, 7, 85], ⟨358, true, (3298/15625)⟩⟩, ⟨.polynomial 86, [15, 100, 63, 102, 83], ⟨247, true, (169131/1000000)⟩⟩, ⟨.polynomial 87, [12, 101, 10, 103, 84], ⟨347, true, (163139/1000000)⟩⟩, ⟨.polynomial 5, [114, 104, 20, 106, 89], ⟨57, true, (172627/1000000)⟩⟩, ⟨.polynomial 58, [115, 102, 77, 11, 55], ⟨59, true, (42341/250000)⟩⟩, ⟨.polynomial 7, [109, 106, 108, 9, 91], ⟨157, true, (165691/1000000)⟩⟩, ⟨.polynomial 59, [109, 8, 13, 107, 92], ⟨579, true, (157181/1000000)⟩⟩, ⟨.polynomial 60, [119, 105, 116, 19, 27], ⟨129, true, (21093/200000)⟩⟩]
def state59 : List Endpoint := [⟨129, true, (21093/200000)⟩, ⟨579, true, (157181/1000000)⟩, ⟨157, true, (165691/1000000)⟩, ⟨59, true, (42341/250000)⟩, ⟨57, true, (172627/1000000)⟩, ⟨347, true, (163139/1000000)⟩, ⟨247, true, (169131/1000000)⟩, ⟨358, true, (3298/15625)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 61, [61, 12, 81, 17, 59], ⟨14, true, (19869/125000)⟩⟩, ⟨.polynomial 62, [62, 107, 118, 113, 68], ⟨15, true, (13803/100000)⟩⟩, ⟨.polynomial 62, [63, 108, 119, 114, 30], ⟨139, true, (60031/500000)⟩⟩, ⟨.polynomial 63, [20, 109, 0, 15, 62], ⟨149, true, (64211/500000)⟩⟩, ⟨.polynomial 65, [22, 43, 16, 70, 116, 122, 64], ⟨56, true, (195781/1000000)⟩⟩, ⟨.polynomial 102, [4, 119, 44, 27, 123, 25, 107], ⟨146, true, (29419/200000)⟩⟩, ⟨.polynomial 103, [61, 14, 116, 26, 3, 120, 101], ⟨136, true, (97293/1000000)⟩⟩, ⟨.polynomial 66, [25, 42, 19, 57, 24, 121, 66], ⟨246, true, (3024/15625)⟩⟩]
def state60 : List Endpoint := [⟨246, true, (3024/15625)⟩, ⟨136, true, (97293/1000000)⟩, ⟨146, true, (29419/200000)⟩, ⟨56, true, (195781/1000000)⟩, ⟨149, true, (64211/500000)⟩, ⟨139, true, (60031/500000)⟩, ⟨15, true, (13803/100000)⟩, ⟨14, true, (19869/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨246, true, (3024/15625)⟩, ⟨136, true, (97293/1000000)⟩, ⟨146, true, (29419/200000)⟩, ⟨56, true, (195781/1000000)⟩, ⟨149, true, (64211/500000)⟩, ⟨139, true, (60031/500000)⟩, ⟨15, true, (13803/100000)⟩, ⟨14, true, (19869/125000)⟩, ⟨129, true, (21093/200000)⟩, ⟨579, true, (157181/1000000)⟩, ⟨157, true, (165691/1000000)⟩, ⟨59, true, (42341/250000)⟩, ⟨57, true, (172627/1000000)⟩, ⟨347, true, (163139/1000000)⟩, ⟨247, true, (169131/1000000)⟩, ⟨358, true, (3298/15625)⟩, ⟨235, true, (28349/200000)⟩, ⟨234, true, (49101/500000)⟩, ⟨456, true, (144353/500000)⟩, ⟨389, true, (330313/1000000)⟩, ⟨379, true, (393121/1000000)⟩, ⟨359, true, (486077/1000000)⟩, ⟨345, true, (348177/1000000)⟩, ⟨127, true, (8199/20000)⟩, ⟨125, true, (234973/500000)⟩, ⟨124, true, (472393/1000000)⟩, ⟨58, true, (501459/1000000)⟩, ⟨48, true, (333013/1000000)⟩, ⟨27, true, (75583/200000)⟩, ⟨378, true, (20283/125000)⟩, ⟨67, true, (121121/1000000)⟩, ⟨237, true, (54057/500000)⟩, ⟨26, true, (28951/200000)⟩, ⟨146, false, (42637/125000)⟩, ⟨456, false, (52667/125000)⟩, ⟨179, true, (2059/20000)⟩, ⟨137, false, (131751/250000)⟩, ⟨267, true, (112039/1000000)⟩, ⟨17, true, (132591/1000000)⟩, ⟨367, true, (68017/500000)⟩, ⟨27, false, (285163/500000)⟩, ⟨16, false, (323627/1000000)⟩, ⟨679, true, (164087/1000000)⟩, ⟨169, true, (50521/500000)⟩, ⟨569, true, (60701/250000)⟩, ⟨135, false, (81781/125000)⟩, ⟨134, false, (159719/250000)⟩, ⟨13, true, (130271/1000000)⟩, ⟨123, true, (779/8000)⟩, ⟨346, true, (203347/1000000)⟩, ⟨356, true, (150273/1000000)⟩, ⟨89, true, (161839/500000)⟩, ⟨279, false, (334499/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨34, false, (33855663311/50000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 26, 27, 28, 29, 31, 32, 35, 37, 40, 41, 44, 45, 46, 49, 52, 53, 54, 57, 59, 61, 62, 63, 65, 67, 68, 69, 70, 72, 73, 80, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 104, [2, 21, 43, 22, 4, 50, 45], ⟨469, true, (96277/500000)⟩⟩, ⟨.polynomial 107, [89, 0, 9, 87, 86, 1, 34], ⟨29, true, (67011/500000)⟩⟩, ⟨.polynomial 20, [28, 77, 53, 79, 13, 78, 59], ⟨47, true, (16997/125000)⟩⟩, ⟨.polynomial 21, [83, 78, 77, 16, 8, 80, 63], ⟨147, true, (103803/1000000)⟩⟩, ⟨.polynomial 68, [21, 14, 29, 83, 52, 81, 50], ⟨257, true, (13551/125000)⟩⟩, ⟨.polynomial 69, [92, 48, 11, 83, 52, 49, 50], ⟨69, true, (73411/500000)⟩⟩, ⟨.polynomial 105, [22, 49, 30, 84, 54, 50, 51], ⟨269, true, (12483/100000)⟩⟩, ⟨.polynomial 99, [94, 42, 13, 27, 54, 16, 52], ⟨79, true, (9729/50000)⟩⟩]
def state61 : List Endpoint := [⟨79, true, (9729/50000)⟩, ⟨269, true, (12483/100000)⟩, ⟨69, true, (73411/500000)⟩, ⟨257, true, (13551/125000)⟩, ⟨147, true, (103803/1000000)⟩, ⟨47, true, (16997/125000)⟩, ⟨29, true, (67011/500000)⟩, ⟨469, true, (96277/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 22, [5, 20, 85], ⟨45, true, (401603/1000000)⟩⟩, ⟨.polynomial 72, [93, 3, 81], ⟨89, true, (166411/500000)⟩⟩, ⟨.polynomial 73, [24, 5, 87], ⟨245, true, (370539/1000000)⟩⟩, ⟨.polynomial 74, [11, 4, 10], ⟨249, true, (12773/25000)⟩⟩, ⟨.polynomial 24, [94, 5, 56], ⟨259, true, (230317/500000)⟩⟩, ⟨.polynomial 90, [50, 6, 55], ⟨279, true, (100239/250000)⟩⟩, ⟨.polynomial 25, [27, 93, 91], ⟨345, true, (349139/1000000)⟩⟩, ⟨.polynomial 26, [64, 93, 14], ⟨349, true, (488901/1000000)⟩⟩]
def state62 : List Endpoint := [⟨349, true, (488901/1000000)⟩, ⟨345, true, (349139/1000000)⟩, ⟨279, true, (100239/250000)⟩, ⟨259, true, (230317/500000)⟩, ⟨249, true, (12773/25000)⟩, ⟨245, true, (370539/1000000)⟩, ⟨89, true, (166411/500000)⟩, ⟨45, true, (401603/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 91, [61, 37, 70], ⟨139, false, (417171/1000000)⟩⟩, ⟨.polynomial 106, [18, 53, 56], ⟨167, false, (293677/1000000)⟩⟩, ⟨.polynomial 28, [95, 14, 28], ⟨145, true, (181247/500000)⟩⟩, ⟨.polynomial 29, [96, 94, 28], ⟨459, true, (343181/1000000)⟩⟩, ⟨.polynomial 92, [47, 91], ⟨248, true, (2031/15625)⟩⟩, ⟨.polynomial 93, [53, 77], ⟨36, true, (109521/1000000)⟩⟩, ⟨.polynomial 95, [4, 63], ⟨17, false, (429573/1000000)⟩⟩, ⟨.polynomial 35, [41, 85], ⟨356, true, (150587/1000000)⟩⟩]
def state63 : List Endpoint := [⟨356, true, (150587/1000000)⟩, ⟨17, false, (429573/1000000)⟩, ⟨36, true, (109521/1000000)⟩, ⟨248, true, (2031/15625)⟩, ⟨459, true, (343181/1000000)⟩, ⟨145, true, (181247/500000)⟩, ⟨167, false, (293677/1000000)⟩, ⟨139, false, (417171/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 36, [9, 58], ⟨346, true, (205341/1000000)⟩⟩, ⟨.polynomial 37, [43, 80], ⟨568, true, (109217/500000)⟩⟩, ⟨.polynomial 96, [43], ⟨123, true, (49101/500000)⟩⟩, ⟨.polynomial 79, [33], ⟨13, true, (13803/100000)⟩⟩, ⟨.polynomial 39, [9], ⟨134, false, (318753/500000)⟩⟩, ⟨.polynomial 40, [14], ⟨135, false, (650861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,3, true⟩, [101, 30, 116, 62, 119, 98], ⟨36, false, (352169/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [102, 31, 117, 63, 37, 55, 12], ⟨156, true, (239619/1000000)⟩⟩]
def state64 : List Endpoint := [⟨156, true, (239619/1000000)⟩, ⟨36, false, (352169/1000000)⟩, ⟨135, false, (650861/1000000)⟩, ⟨134, false, (318753/500000)⟩, ⟨13, true, (13803/100000)⟩, ⟨123, true, (49101/500000)⟩, ⟨568, true, (109217/500000)⟩, ⟨346, true, (205341/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [103, 32, 118, 64, 43, 19, 12], ⟨569, true, (253137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [104, 33, 119, 65, 71, 56, 29], ⟨167, true, (79193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [105, 34, 120, 66, 119, 42, 38], ⟨169, true, (103079/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [106, 35, 121, 67, 27, 21, 110], ⟨679, true, (4261/25000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 0,1, false⟩, [76, 73, 66, 68, 89, 13], ⟨16, false, (76709/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [77, 74, 67, 69, 64, 16, 113], ⟨468, true, (37001/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [104, 115, 50, 35, 109, 108], ⟨27, false, (14257/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [104, 13, 123, 42, 128, 55, 122], ⟨236, true, (98211/1000000)⟩⟩]
def state65 : List Endpoint := [⟨236, true, (98211/1000000)⟩, ⟨27, false, (14257/25000)⟩, ⟨468, true, (37001/250000)⟩, ⟨16, false, (76709/250000)⟩, ⟨679, true, (4261/25000)⟩, ⟨169, true, (103079/1000000)⟩, ⟨167, true, (79193/500000)⟩, ⟨569, true, (253137/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨236, true, (98211/1000000)⟩, ⟨27, false, (14257/25000)⟩, ⟨468, true, (37001/250000)⟩, ⟨16, false, (76709/250000)⟩, ⟨679, true, (4261/25000)⟩, ⟨169, true, (103079/1000000)⟩, ⟨167, true, (79193/500000)⟩, ⟨569, true, (253137/1000000)⟩, ⟨156, true, (239619/1000000)⟩, ⟨36, false, (352169/1000000)⟩, ⟨135, false, (650861/1000000)⟩, ⟨134, false, (318753/500000)⟩, ⟨13, true, (13803/100000)⟩, ⟨123, true, (49101/500000)⟩, ⟨568, true, (109217/500000)⟩, ⟨346, true, (205341/1000000)⟩, ⟨356, true, (150587/1000000)⟩, ⟨17, false, (429573/1000000)⟩, ⟨36, true, (109521/1000000)⟩, ⟨459, true, (343181/1000000)⟩, ⟨145, true, (181247/500000)⟩, ⟨139, false, (417171/1000000)⟩, ⟨349, true, (488901/1000000)⟩, ⟨345, true, (349139/1000000)⟩, ⟨249, true, (12773/25000)⟩, ⟨245, true, (370539/1000000)⟩, ⟨89, true, (166411/500000)⟩, ⟨45, true, (401603/1000000)⟩, ⟨269, true, (12483/100000)⟩, ⟨69, true, (73411/500000)⟩, ⟨257, true, (13551/125000)⟩, ⟨147, true, (103803/1000000)⟩, ⟨47, true, (16997/125000)⟩, ⟨29, true, (67011/500000)⟩, ⟨469, true, (96277/500000)⟩, ⟨246, true, (3024/15625)⟩, ⟨136, true, (97293/1000000)⟩, ⟨146, true, (29419/200000)⟩, ⟨56, true, (195781/1000000)⟩, ⟨149, true, (64211/500000)⟩, ⟨139, true, (60031/500000)⟩, ⟨15, true, (13803/100000)⟩, ⟨14, true, (19869/125000)⟩, ⟨129, true, (21093/200000)⟩, ⟨347, true, (163139/1000000)⟩, ⟨358, true, (3298/15625)⟩, ⟨235, true, (28349/200000)⟩, ⟨234, true, (49101/500000)⟩, ⟨389, true, (330313/1000000)⟩, ⟨379, true, (393121/1000000)⟩, ⟨359, true, (486077/1000000)⟩, ⟨125, true, (234973/500000)⟩, ⟨27, true, (75583/200000)⟩, ⟨378, true, (20283/125000)⟩, ⟨237, true, (54057/500000)⟩, ⟨267, true, (112039/1000000)⟩, ⟨279, false, (334499/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 53, 55, 56, 57, 59, 60, 61, 64, 68, 69, 71, 77, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [66, 7, 28, 84, 54, 81, 49], ⟨367, true, (68813/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [57, 5, 29, 56, 86, 54, 49], ⟨368, true, (145667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [67, 81, 83, 46, 91, 29], ⟨57, true, (173339/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [68, 82, 84, 47, 15, 45, 44], ⟨17, true, (28401/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [69, 83, 85, 48, 4, 39, 88], ⟨267, true, (56547/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [70, 84, 86, 49, 16, 15], ⟨137, false, (131161/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,9, false⟩, [71, 85, 87, 50, 70, 69], ⟨379, false, (9357/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [72, 86, 88, 51, 89, 27], ⟨157, true, (41477/250000)⟩⟩]
def state66 : List Endpoint := [⟨157, true, (41477/250000)⟩, ⟨379, false, (9357/15625)⟩, ⟨137, false, (131161/250000)⟩, ⟨267, true, (56547/500000)⟩, ⟨17, true, (28401/200000)⟩, ⟨57, true, (173339/1000000)⟩, ⟨368, true, (145667/1000000)⟩, ⟨367, true, (68813/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [73, 87, 89, 52, 58, 27], ⟨579, true, (157579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [74, 88, 90, 53, 49, 48, 85], ⟨179, true, (104873/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [20, 18, 46, 26, 20], ⟨156, false, (402981/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [74, 18, 91, 27, 23, 52, 98], ⟨16, true, (28729/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [75, 19, 92, 28, 25, 63, 55], ⟨126, true, (2318/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [76, 20, 93, 29, 78, 74], ⟨456, false, (26333/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [8, 20, 13, 50, 25, 45], ⟨146, false, (166401/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,2, false⟩, [8, 19, 95, 14, 106, 67, 48], ⟨26, true, (73337/500000)⟩⟩]
def state67 : List Endpoint := [⟨26, true, (73337/500000)⟩, ⟨146, false, (166401/500000)⟩, ⟨456, false, (26333/62500)⟩, ⟨126, true, (2318/15625)⟩, ⟨16, true, (28729/250000)⟩, ⟨156, false, (402981/1000000)⟩, ⟨179, true, (104873/1000000)⟩, ⟨579, true, (157579/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [78, 90, 96, 14, 60, 94, 93], ⟨467, true, (103199/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [3, 92, 0, 96, 64, 63, 17], ⟨237, true, (108869/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [79, 9, 95, 97, 106, 56, 47], ⟨67, true, (61989/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [80, 10, 96, 98, 44, 43], ⟨247, true, (174367/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [81, 11, 97, 99, 43, 42], ⟨347, true, (82889/500000)⟩⟩, ⟨.polynomial 45, [10, 24], ⟨15, false, (483129/1000000)⟩⟩, ⟨.polynomial 97, [6, 3, 17], ⟨27, true, (191873/500000)⟩⟩, ⟨.polynomial 81, [41, 111, 38], ⟨34, true, (203931/500000)⟩⟩]
def state68 : List Endpoint := [⟨34, true, (203931/500000)⟩, ⟨27, true, (191873/500000)⟩, ⟨15, false, (483129/1000000)⟩, ⟨347, true, (82889/500000)⟩, ⟨247, true, (174367/1000000)⟩, ⟨67, true, (61989/500000)⟩, ⟨237, true, (108869/1000000)⟩, ⟨467, true, (103199/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 47, [56, 21, 103], ⟨45, true, (80463/200000)⟩⟩, ⟨.polynomial 48, [113, 111, 27], ⟨48, true, (83501/250000)⟩⟩, ⟨.polynomial 100, [64, 112, 40], ⟨58, true, (101443/200000)⟩⟩, ⟨.polynomial 82, [7, 57, 106], ⟨245, true, (15031/40000)⟩⟩, ⟨.polynomial 98, [63, 15, 65], ⟨124, true, (488983/1000000)⟩⟩, ⟨.polynomial 49, [113, 16, 37], ⟨125, true, (480971/1000000)⟩⟩, ⟨.polynomial 50, [17, 25, 36], ⟨127, true, (52479/125000)⟩⟩, ⟨.polynomial 0, [10, 112, 110], ⟨345, true, (175889/500000)⟩⟩]
def state69 : List Endpoint := [⟨345, true, (175889/500000)⟩, ⟨127, true, (52479/125000)⟩, ⟨125, true, (480971/1000000)⟩, ⟨124, true, (488983/1000000)⟩, ⟨245, true, (15031/40000)⟩, ⟨58, true, (101443/200000)⟩, ⟨48, true, (83501/250000)⟩, ⟨45, true, (80463/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨345, true, (175889/500000)⟩, ⟨127, true, (52479/125000)⟩, ⟨125, true, (480971/1000000)⟩, ⟨124, true, (488983/1000000)⟩, ⟨245, true, (15031/40000)⟩, ⟨58, true, (101443/200000)⟩, ⟨48, true, (83501/250000)⟩, ⟨45, true, (80463/200000)⟩, ⟨34, true, (203931/500000)⟩, ⟨27, true, (191873/500000)⟩, ⟨15, false, (483129/1000000)⟩, ⟨67, true, (61989/500000)⟩, ⟨237, true, (108869/1000000)⟩, ⟨467, true, (103199/1000000)⟩, ⟨26, true, (73337/500000)⟩, ⟨146, false, (166401/500000)⟩, ⟨456, false, (26333/62500)⟩, ⟨126, true, (2318/15625)⟩, ⟨16, true, (28729/250000)⟩, ⟨179, true, (104873/1000000)⟩, ⟨579, true, (157579/1000000)⟩, ⟨157, true, (41477/250000)⟩, ⟨137, false, (131161/250000)⟩, ⟨267, true, (56547/500000)⟩, ⟨17, true, (28401/200000)⟩, ⟨368, true, (145667/1000000)⟩, ⟨367, true, (68813/500000)⟩, ⟨236, true, (98211/1000000)⟩, ⟨27, false, (14257/25000)⟩, ⟨16, false, (76709/250000)⟩, ⟨679, true, (4261/25000)⟩, ⟨169, true, (103079/1000000)⟩, ⟨569, true, (253137/1000000)⟩, ⟨36, false, (352169/1000000)⟩, ⟨135, false, (650861/1000000)⟩, ⟨134, false, (318753/500000)⟩, ⟨13, true, (13803/100000)⟩, ⟨123, true, (49101/500000)⟩, ⟨346, true, (205341/1000000)⟩, ⟨356, true, (150587/1000000)⟩, ⟨17, false, (429573/1000000)⟩, ⟨36, true, (109521/1000000)⟩, ⟨139, false, (417171/1000000)⟩, ⟨249, true, (12773/25000)⟩, ⟨89, true, (166411/500000)⟩, ⟨147, true, (103803/1000000)⟩, ⟨469, true, (96277/500000)⟩, ⟨136, true, (97293/1000000)⟩, ⟨146, true, (29419/200000)⟩, ⟨15, true, (13803/100000)⟩, ⟨358, true, (3298/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨589, false, (85022409309/125000000000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 39, 41, 42, 43, 44, 45, 47, 48, 49, 50, 53, 56, 58, 63, 66, 68, 69, 73, 77, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 101, [38, 47, 48], ⟨134, true, (449729/1000000)⟩⟩, ⟨.polynomial 52, [39, 75, 47], ⟨349, true, (98179/200000)⟩⟩, ⟨.polynomial 53, [41, 76, 34], ⟨359, true, (124181/250000)⟩⟩, ⟨.polynomial 54, [29, 77, 33], ⟨379, true, (200533/500000)⟩⟩, ⟨.polynomial 55, [29, 78, 72], ⟨389, true, (331667/1000000)⟩⟩, ⟨.polynomial 56, [78, 50, 26], ⟨145, true, (362711/1000000)⟩⟩, ⟨.polynomial 57, [79, 19, 75], ⟨456, true, (289199/1000000)⟩⟩, ⟨.polynomial 1, [80, 78, 27], ⟨459, true, (343579/1000000)⟩⟩]
def state70 : List Endpoint := [⟨459, true, (343579/1000000)⟩, ⟨456, true, (289199/1000000)⟩, ⟨145, true, (362711/1000000)⟩, ⟨389, true, (331667/1000000)⟩, ⟨379, true, (200533/500000)⟩, ⟨359, true, (124181/250000)⟩, ⟨349, true, (98179/200000)⟩, ⟨134, true, (449729/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 85, [93, 85, 16, 87, 72], ⟨234, true, (49431/500000)⟩⟩, ⟨.polynomial 3, [94, 59, 92, 88, 73], ⟨235, true, (28489/200000)⟩⟩, ⟨.polynomial 4, [10, 5, 87, 7, 68], ⟨358, true, (53643/250000)⟩⟩, ⟨.polynomial 86, [15, 82, 54, 84, 66], ⟨247, true, (87701/500000)⟩⟩, ⟨.polynomial 87, [12, 83, 10, 85, 67], ⟨347, true, (83347/500000)⟩⟩, ⟨.polynomial 5, [96, 86, 20, 88, 72], ⟨57, true, (6939/40000)⟩⟩, ⟨.polynomial 58, [97, 84, 63, 11, 48], ⟨59, true, (89149/500000)⟩⟩, ⟨.polynomial 7, [91, 88, 90, 9, 74], ⟨157, true, (165949/1000000)⟩⟩]
def state71 : List Endpoint := [⟨157, true, (165949/1000000)⟩, ⟨59, true, (89149/500000)⟩, ⟨57, true, (6939/40000)⟩, ⟨347, true, (83347/500000)⟩, ⟨247, true, (87701/500000)⟩, ⟨358, true, (53643/250000)⟩, ⟨235, true, (28489/200000)⟩, ⟨234, true, (49431/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 59, [91, 8, 13, 89, 75], ⟨579, true, (79839/500000)⟩⟩, ⟨.polynomial 108, [101, 36, 98, 18, 57], ⟨129, true, (22719/200000)⟩⟩, ⟨.polynomial 61, [54, 12, 67, 17, 52], ⟨14, true, (21537/125000)⟩⟩, ⟨.polynomial 62, [55, 89, 100, 95, 61], ⟨15, true, (144597/1000000)⟩⟩, ⟨.polynomial 62, [56, 90, 101, 96, 30], ⟨139, true, (15607/125000)⟩⟩, ⟨.polynomial 63, [20, 91, 0, 15, 55], ⟨149, true, (1673/12500)⟩⟩, ⟨.polynomial 65, [22, 40, 16, 63, 98, 104, 57], ⟨56, true, (12513/62500)⟩⟩, ⟨.polynomial 102, [4, 101, 41, 27, 105, 25, 89], ⟨146, true, (38579/250000)⟩⟩]
def state72 : List Endpoint := [⟨146, true, (38579/250000)⟩, ⟨56, true, (12513/62500)⟩, ⟨149, true, (1673/12500)⟩, ⟨139, true, (15607/125000)⟩, ⟨15, true, (144597/1000000)⟩, ⟨14, true, (21537/125000)⟩, ⟨129, true, (22719/200000)⟩, ⟨579, true, (79839/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 103, [55, 14, 98, 26, 3, 102, 84], ⟨136, true, (9987/100000)⟩⟩, ⟨.polynomial 66, [25, 42, 19, 52, 24, 103, 59], ⟨246, true, (199173/1000000)⟩⟩, ⟨.polynomial 104, [2, 23, 57, 26, 4, 65, 60], ⟨469, true, (204449/1000000)⟩⟩, ⟨.polynomial 107, [111, 0, 9, 109, 108, 1, 42], ⟨29, true, (144533/1000000)⟩⟩, ⟨.polynomial 20, [33, 99, 72, 101, 13, 100, 82], ⟨47, true, (27847/200000)⟩⟩, ⟨.polynomial 21, [105, 100, 99, 16, 8, 102, 86], ⟨147, true, (20979/200000)⟩⟩, ⟨.polynomial 68, [21, 14, 33, 105, 67, 103, 65], ⟨257, true, (111393/1000000)⟩⟩, ⟨.polynomial 69, [114, 62, 11, 105, 67, 63, 65], ⟨69, true, (19401/125000)⟩⟩]
def state73 : List Endpoint := [⟨69, true, (19401/125000)⟩, ⟨257, true, (111393/1000000)⟩, ⟨147, true, (20979/200000)⟩, ⟨47, true, (27847/200000)⟩, ⟨29, true, (144533/1000000)⟩, ⟨469, true, (204449/1000000)⟩, ⟨246, true, (199173/1000000)⟩, ⟨136, true, (9987/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨69, true, (19401/125000)⟩, ⟨257, true, (111393/1000000)⟩, ⟨147, true, (20979/200000)⟩, ⟨47, true, (27847/200000)⟩, ⟨29, true, (144533/1000000)⟩, ⟨469, true, (204449/1000000)⟩, ⟨246, true, (199173/1000000)⟩, ⟨136, true, (9987/100000)⟩, ⟨146, true, (38579/250000)⟩, ⟨56, true, (12513/62500)⟩, ⟨149, true, (1673/12500)⟩, ⟨139, true, (15607/125000)⟩, ⟨15, true, (144597/1000000)⟩, ⟨14, true, (21537/125000)⟩, ⟨129, true, (22719/200000)⟩, ⟨579, true, (79839/500000)⟩, ⟨157, true, (165949/1000000)⟩, ⟨59, true, (89149/500000)⟩, ⟨57, true, (6939/40000)⟩, ⟨347, true, (83347/500000)⟩, ⟨247, true, (87701/500000)⟩, ⟨358, true, (53643/250000)⟩, ⟨235, true, (28489/200000)⟩, ⟨234, true, (49431/500000)⟩, ⟨456, true, (289199/1000000)⟩, ⟨389, true, (331667/1000000)⟩, ⟨379, true, (200533/500000)⟩, ⟨359, true, (124181/250000)⟩, ⟨127, true, (52479/125000)⟩, ⟨125, true, (480971/1000000)⟩, ⟨48, true, (83501/250000)⟩, ⟨27, true, (191873/500000)⟩, ⟨67, true, (61989/500000)⟩, ⟨237, true, (108869/1000000)⟩, ⟨26, true, (73337/500000)⟩, ⟨456, false, (26333/62500)⟩, ⟨126, true, (2318/15625)⟩, ⟨179, true, (104873/1000000)⟩, ⟨137, false, (131161/250000)⟩, ⟨267, true, (56547/500000)⟩, ⟨17, true, (28401/200000)⟩, ⟨367, true, (68813/500000)⟩, ⟨27, false, (14257/25000)⟩, ⟨16, false, (76709/250000)⟩, ⟨679, true, (4261/25000)⟩, ⟨169, true, (103079/1000000)⟩, ⟨569, true, (253137/1000000)⟩, ⟨36, false, (352169/1000000)⟩, ⟨135, false, (650861/1000000)⟩, ⟨13, true, (13803/100000)⟩, ⟨123, true, (49101/500000)⟩, ⟨346, true, (205341/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 33, 34, 38, 41, 43, 44, 46, 48, 49, 51, 54, 55, 56, 58, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 105, [22, 45, 29, 74, 50, 46, 48], ⟨269, true, (129477/1000000)⟩⟩, ⟨.polynomial 99, [84, 38, 13, 27, 50, 16, 49], ⟨79, true, (51309/250000)⟩⟩, ⟨.polynomial 22, [5, 20, 75], ⟨45, true, (40571/100000)⟩⟩, ⟨.polynomial 73, [23, 4, 76], ⟨245, true, (75959/200000)⟩⟩, ⟨.polynomial 109, [10, 40, 12], ⟨124, true, (501841/1000000)⟩⟩, ⟨.polynomial 74, [11, 4, 10], ⟨249, true, (533099/1000000)⟩⟩, ⟨.polynomial 24, [84, 5, 52], ⟨259, true, (237807/500000)⟩⟩, ⟨.polynomial 90, [46, 6, 51], ⟨279, true, (413011/1000000)⟩⟩]
def state74 : List Endpoint := [⟨279, true, (413011/1000000)⟩, ⟨259, true, (237807/500000)⟩, ⟨249, true, (533099/1000000)⟩, ⟨124, true, (501841/1000000)⟩, ⟨245, true, (75959/200000)⟩, ⟨45, true, (40571/100000)⟩, ⟨79, true, (51309/250000)⟩, ⟨269, true, (129477/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 25, [27, 83, 81], ⟨345, true, (176347/500000)⟩⟩, ⟨.polynomial 110, [60, 16, 17], ⟨134, true, (459527/1000000)⟩⟩, ⟨.polynomial 26, [61, 84, 15], ⟨349, true, (50279/100000)⟩⟩, ⟨.polynomial 91, [59, 38, 64], ⟨139, false, (403137/1000000)⟩⟩, ⟨.polynomial 106, [19, 50, 53], ⟨167, false, (71787/250000)⟩⟩, ⟨.polynomial 28, [86, 15, 29], ⟨145, true, (90961/250000)⟩⟩, ⟨.polynomial 29, [87, 85, 29], ⟨459, true, (172839/500000)⟩⟩, ⟨.polynomial 92, [45, 82], ⟨248, true, (130371/1000000)⟩⟩]
def state75 : List Endpoint := [⟨248, true, (130371/1000000)⟩, ⟨459, true, (172839/500000)⟩, ⟨145, true, (90961/250000)⟩, ⟨167, false, (71787/250000)⟩, ⟨139, false, (403137/1000000)⟩, ⟨349, true, (50279/100000)⟩, ⟨134, true, (459527/1000000)⟩, ⟨345, true, (176347/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 111, [59, 63], ⟨13, false, (467917/1000000)⟩⟩, ⟨.polynomial 95, [4, 60], ⟨17, false, (16407/40000)⟩⟩, ⟨.polynomial 35, [42, 77], ⟨356, true, (37711/250000)⟩⟩, ⟨.polynomial 36, [10, 54], ⟨346, true, (41487/200000)⟩⟩, ⟨.polynomial 37, [44, 74], ⟨568, true, (218807/1000000)⟩⟩, ⟨.polynomial 96, [44], ⟨123, true, (49431/500000)⟩⟩, ⟨.polynomial 79, [34], ⟨13, true, (144597/1000000)⟩⟩, ⟨.polynomial 79, [6], ⟨15, false, (467917/1000000)⟩⟩]
def state76 : List Endpoint := [⟨15, false, (467917/1000000)⟩, ⟨13, true, (144597/1000000)⟩, ⟨123, true, (49431/500000)⟩, ⟨568, true, (218807/1000000)⟩, ⟨346, true, (41487/200000)⟩, ⟨356, true, (37711/250000)⟩, ⟨17, false, (16407/40000)⟩, ⟨13, false, (467917/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 39, [10], ⟨134, false, (159039/250000)⟩⟩, ⟨.polynomial 39, [15], ⟨145, false, (540473/1000000)⟩⟩, ⟨.polynomial 40, [17], ⟨135, false, (323653/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [94, 33, 109, 61, 39, 56, 13], ⟨156, true, (123157/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [95, 34, 110, 62, 45, 21, 13], ⟨569, true, (261993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [96, 35, 111, 63, 69, 57, 31], ⟨167, true, (81853/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [97, 36, 112, 64, 111, 44, 40], ⟨169, true, (4227/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [98, 37, 113, 65, 29, 23, 102], ⟨679, true, (176559/1000000)⟩⟩]
def state77 : List Endpoint := [⟨679, true, (176559/1000000)⟩, ⟨169, true, (4227/40000)⟩, ⟨167, true, (81853/500000)⟩, ⟨569, true, (261993/1000000)⟩, ⟨156, true, (123157/500000)⟩, ⟨135, false, (323653/500000)⟩, ⟨145, false, (540473/1000000)⟩, ⟨134, false, (159039/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 0,1, false⟩, [74, 71, 64, 66, 84, 14], ⟨16, false, (293793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [75, 72, 65, 67, 63, 17, 105], ⟨468, true, (74459/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [97, 107, 52, 37, 101, 100], ⟨27, false, (285109/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [97, 14, 115, 44, 120, 57, 114], ⟨236, true, (49143/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [97, 41, 35, 42, 115, 113, 61], ⟨368, true, (73689/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [97, 8, 36, 115, 70, 112, 63], ⟨367, true, (139131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [97, 111, 113, 57, 121, 35], ⟨57, true, (4353/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [98, 112, 114, 58, 16, 52, 51], ⟨17, true, (7493/50000)⟩⟩]
def state78 : List Endpoint := [⟨17, true, (7493/50000)⟩, ⟨57, true, (4353/25000)⟩, ⟨367, true, (139131/1000000)⟩, ⟨368, true, (73689/500000)⟩, ⟨236, true, (49143/500000)⟩, ⟨27, false, (285109/500000)⟩, ⟨468, true, (74459/500000)⟩, ⟨16, false, (293793/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨17, true, (7493/50000)⟩, ⟨57, true, (4353/25000)⟩, ⟨367, true, (139131/1000000)⟩, ⟨368, true, (73689/500000)⟩, ⟨236, true, (49143/500000)⟩, ⟨27, false, (285109/500000)⟩, ⟨468, true, (74459/500000)⟩, ⟨16, false, (293793/1000000)⟩, ⟨679, true, (176559/1000000)⟩, ⟨169, true, (4227/40000)⟩, ⟨167, true, (81853/500000)⟩, ⟨569, true, (261993/1000000)⟩, ⟨156, true, (123157/500000)⟩, ⟨135, false, (323653/500000)⟩, ⟨145, false, (540473/1000000)⟩, ⟨134, false, (159039/250000)⟩, ⟨15, false, (467917/1000000)⟩, ⟨13, true, (144597/1000000)⟩, ⟨123, true, (49431/500000)⟩, ⟨346, true, (41487/200000)⟩, ⟨356, true, (37711/250000)⟩, ⟨17, false, (16407/40000)⟩, ⟨459, true, (172839/500000)⟩, ⟨145, true, (90961/250000)⟩, ⟨139, false, (403137/1000000)⟩, ⟨349, true, (50279/100000)⟩, ⟨345, true, (176347/500000)⟩, ⟨249, true, (533099/1000000)⟩, ⟨124, true, (501841/1000000)⟩, ⟨245, true, (75959/200000)⟩, ⟨69, true, (19401/125000)⟩, ⟨257, true, (111393/1000000)⟩, ⟨147, true, (20979/200000)⟩, ⟨47, true, (27847/200000)⟩, ⟨29, true, (144533/1000000)⟩, ⟨469, true, (204449/1000000)⟩, ⟨246, true, (199173/1000000)⟩, ⟨136, true, (9987/100000)⟩, ⟨146, true, (38579/250000)⟩, ⟨56, true, (12513/62500)⟩, ⟨149, true, (1673/12500)⟩, ⟨139, true, (15607/125000)⟩, ⟨15, true, (144597/1000000)⟩, ⟨129, true, (22719/200000)⟩, ⟨347, true, (83347/500000)⟩, ⟨358, true, (53643/250000)⟩, ⟨235, true, (28489/200000)⟩, ⟨234, true, (49431/500000)⟩, ⟨359, true, (124181/250000)⟩, ⟨27, true, (191873/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 28, 29, 31, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 59, 61, 62, 63, 67, 71, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [57, 71, 73, 44, 4, 36, 76], ⟨267, true, (5709/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [58, 72, 74, 45, 16, 14], ⟨137, false, (522183/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,9, false⟩, [59, 73, 75, 46, 58, 57], ⟨379, false, (1197/2000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [60, 74, 76, 47, 77, 26], ⟨157, true, (41541/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [61, 75, 77, 48, 52, 26], ⟨579, true, (160077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [62, 76, 78, 49, 46, 45, 73], ⟨179, true, (53407/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [62, 41, 78, 25, 24, 34, 49], ⟨126, true, (76131/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [20, 19, 44, 27, 88, 24], ⟨36, true, (14059/125000)⟩⟩]
def state79 : List Endpoint := [⟨36, true, (14059/125000)⟩, ⟨126, true, (76131/500000)⟩, ⟨179, true, (53407/500000)⟩, ⟨579, true, (160077/1000000)⟩, ⟨157, true, (41541/250000)⟩, ⟨379, false, (1197/2000)⟩, ⟨137, false, (522183/1000000)⟩, ⟨267, true, (5709/50000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [63, 19, 80, 28, 25, 50, 87], ⟨16, true, (23751/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [64, 20, 81, 29, 66, 62], ⟨456, false, (421321/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [8, 20, 12, 47, 25, 42], ⟨146, false, (324929/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,2, false⟩, [8, 19, 83, 13, 94, 60, 45], ⟨26, true, (75079/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [66, 78, 84, 15, 56, 82, 81], ⟨467, true, (20743/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, false⟩, [27, 9, 45, 84, 69, 68, 54], ⟨379, false, (597657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [4, 81, 1, 85, 61, 60, 18], ⟨237, true, (109283/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [68, 10, 84, 86, 95, 54, 45], ⟨67, true, (126513/1000000)⟩⟩]
def state80 : List Endpoint := [⟨67, true, (126513/1000000)⟩, ⟨237, true, (109283/1000000)⟩, ⟨379, false, (597657/1000000)⟩, ⟨467, true, (20743/200000)⟩, ⟨26, true, (75079/500000)⟩, ⟨146, false, (324929/1000000)⟩, ⟨456, false, (421321/1000000)⟩, ⟨16, true, (23751/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [69, 11, 85, 87, 45, 43], ⟨247, true, (36117/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [70, 12, 86, 88, 43, 42], ⟨347, true, (42307/250000)⟩⟩, ⟨.polynomial 97, [6, 2, 17], ⟨27, true, (390851/1000000)⟩⟩, ⟨.polynomial 81, [11, 99, 38], ⟨34, true, (412907/1000000)⟩⟩, ⟨.polynomial 47, [53, 21, 91], ⟨45, true, (81271/200000)⟩⟩, ⟨.polynomial 48, [101, 99, 27], ⟨48, true, (167459/500000)⟩⟩, ⟨.polynomial 82, [5, 53, 93], ⟨245, true, (192489/500000)⟩⟩, ⟨.polynomial 98, [59, 16, 61], ⟨124, true, (505751/1000000)⟩⟩]
def state81 : List Endpoint := [⟨124, true, (505751/1000000)⟩, ⟨245, true, (192489/500000)⟩, ⟨48, true, (167459/500000)⟩, ⟨45, true, (81271/200000)⟩, ⟨34, true, (412907/1000000)⟩, ⟨27, true, (390851/1000000)⟩, ⟨347, true, (42307/250000)⟩, ⟨247, true, (36117/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 49, [100, 17, 36], ⟨125, true, (61447/125000)⟩⟩, ⟨.polynomial 50, [18, 24, 35], ⟨127, true, (107537/250000)⟩⟩, ⟨.polynomial 0, [8, 99, 97], ⟨345, true, (88807/250000)⟩⟩, ⟨.polynomial 101, [46, 64, 65], ⟨134, true, (461621/1000000)⟩⟩, ⟨.polynomial 52, [47, 100, 63], ⟨349, true, (126221/250000)⟩⟩, ⟨.polynomial 53, [49, 101, 40], ⟨359, true, (505837/1000000)⟩⟩, ⟨.polynomial 54, [32, 102, 38], ⟨379, true, (40869/100000)⟩⟩, ⟨.polynomial 55, [34, 103, 97], ⟨389, true, (166689/500000)⟩⟩]
def state82 : List Endpoint := [⟨389, true, (166689/500000)⟩, ⟨379, true, (40869/100000)⟩, ⟨359, true, (505837/1000000)⟩, ⟨349, true, (126221/250000)⟩, ⟨134, true, (461621/1000000)⟩, ⟨345, true, (88807/250000)⟩, ⟨127, true, (107537/250000)⟩, ⟨125, true, (61447/125000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨389, true, (166689/500000)⟩, ⟨379, true, (40869/100000)⟩, ⟨359, true, (505837/1000000)⟩, ⟨349, true, (126221/250000)⟩, ⟨134, true, (461621/1000000)⟩, ⟨345, true, (88807/250000)⟩, ⟨127, true, (107537/250000)⟩, ⟨125, true, (61447/125000)⟩, ⟨124, true, (505751/1000000)⟩, ⟨245, true, (192489/500000)⟩, ⟨48, true, (167459/500000)⟩, ⟨45, true, (81271/200000)⟩, ⟨34, true, (412907/1000000)⟩, ⟨27, true, (390851/1000000)⟩, ⟨67, true, (126513/1000000)⟩, ⟨237, true, (109283/1000000)⟩, ⟨379, false, (597657/1000000)⟩, ⟨467, true, (20743/200000)⟩, ⟨26, true, (75079/500000)⟩, ⟨146, false, (324929/1000000)⟩, ⟨456, false, (421321/1000000)⟩, ⟨16, true, (23751/200000)⟩, ⟨126, true, (76131/500000)⟩, ⟨179, true, (53407/500000)⟩, ⟨579, true, (160077/1000000)⟩, ⟨157, true, (41541/250000)⟩, ⟨137, false, (522183/1000000)⟩, ⟨267, true, (5709/50000)⟩, ⟨17, true, (7493/50000)⟩, ⟨367, true, (139131/1000000)⟩, ⟨236, true, (49143/500000)⟩, ⟨27, false, (285109/500000)⟩, ⟨16, false, (293793/1000000)⟩, ⟨679, true, (176559/1000000)⟩, ⟨169, true, (4227/40000)⟩, ⟨569, true, (261993/1000000)⟩, ⟨135, false, (323653/500000)⟩, ⟨134, false, (159039/250000)⟩, ⟨15, false, (467917/1000000)⟩, ⟨13, true, (144597/1000000)⟩, ⟨123, true, (49431/500000)⟩, ⟨346, true, (41487/200000)⟩, ⟨356, true, (37711/250000)⟩, ⟨17, false, (16407/40000)⟩, ⟨139, false, (403137/1000000)⟩, ⟨249, true, (533099/1000000)⟩, ⟨147, true, (20979/200000)⟩, ⟨15, true, (144597/1000000)⟩, ⟨358, true, (53643/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 34, 36, 37, 39, 40, 41, 43, 45, 47, 48, 49, 50, 51, 52, 53, 56, 59, 64, 74, 77, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 56, [70, 46, 25], ⟨145, true, (364059/1000000)⟩⟩, ⟨.polynomial 57, [71, 18, 67], ⟨456, true, (57943/200000)⟩⟩, ⟨.polynomial 1, [72, 70, 26], ⟨459, true, (346077/1000000)⟩⟩, ⟨.polynomial 85, [85, 77, 15, 79, 64], ⟨234, true, (49929/500000)⟩⟩, ⟨.polynomial 3, [86, 52, 84, 80, 65], ⟨235, true, (4473/31250)⟩⟩, ⟨.polynomial 4, [10, 5, 79, 7, 60], ⟨358, true, (54499/250000)⟩⟩, ⟨.polynomial 86, [15, 74, 51, 76, 58], ⟨247, true, (18161/100000)⟩⟩, ⟨.polynomial 87, [12, 75, 10, 77, 59], ⟨347, true, (5317/31250)⟩⟩]
def state83 : List Endpoint := [⟨347, true, (5317/31250)⟩, ⟨247, true, (18161/100000)⟩, ⟨358, true, (54499/250000)⟩, ⟨235, true, (4473/31250)⟩, ⟨234, true, (49929/500000)⟩, ⟨459, true, (346077/1000000)⟩, ⟨456, true, (57943/200000)⟩, ⟨145, true, (364059/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 5, [88, 78, 19, 80, 64], ⟨57, true, (87121/500000)⟩⟩, ⟨.polynomial 58, [89, 76, 56, 11, 45], ⟨59, true, (186353/1000000)⟩⟩, ⟨.polynomial 7, [83, 80, 82, 9, 66], ⟨157, true, (33241/200000)⟩⟩, ⟨.polynomial 59, [83, 8, 13, 81, 67], ⟨579, true, (32377/200000)⟩⟩, ⟨.polynomial 108, [93, 35, 90, 18, 55], ⟨129, true, (60873/500000)⟩⟩, ⟨.polynomial 61, [52, 12, 60, 17, 49], ⟨14, true, (92221/500000)⟩⟩, ⟨.polynomial 62, [53, 81, 92, 87, 58], ⟨15, true, (30229/200000)⟩⟩, ⟨.polynomial 62, [54, 82, 93, 88, 53], ⟨139, true, (6511/50000)⟩⟩]
def state84 : List Endpoint := [⟨139, true, (6511/50000)⟩, ⟨15, true, (30229/200000)⟩, ⟨14, true, (92221/500000)⟩, ⟨129, true, (60873/500000)⟩, ⟨579, true, (32377/200000)⟩, ⟨157, true, (33241/200000)⟩, ⟨59, true, (186353/1000000)⟩, ⟨57, true, (87121/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 63, [20, 83, 0, 15, 52], ⟨149, true, (3489/25000)⟩⟩, ⟨.polynomial 102, [3, 92, 38, 26, 96, 24, 80], ⟨146, true, (80611/500000)⟩⟩, ⟨.polynomial 103, [52, 13, 89, 25, 2, 93, 75], ⟨136, true, (5129/50000)⟩⟩, ⟨.polynomial 66, [24, 41, 18, 49, 23, 94, 55], ⟨246, true, (102579/500000)⟩⟩, ⟨.polynomial 104, [2, 22, 54, 25, 3, 62, 56], ⟨469, true, (216501/1000000)⟩⟩, ⟨.polynomial 18, [32, 2, 19, 60, 100, 94, 58], ⟨56, true, (206019/1000000)⟩⟩, ⟨.polynomial 112, [29, 93, 89, 52, 9, 64, 79], ⟨136, true, (102959/1000000)⟩⟩, ⟨.polynomial 107, [104, 2, 10, 102, 101, 3, 42], ⟨29, true, (155531/1000000)⟩⟩]
def state85 : List Endpoint := [⟨29, true, (155531/1000000)⟩, ⟨136, true, (102959/1000000)⟩, ⟨56, true, (206019/1000000)⟩, ⟨469, true, (216501/1000000)⟩, ⟨246, true, (102579/500000)⟩, ⟨136, true, (5129/50000)⟩, ⟨146, true, (80611/500000)⟩, ⟨149, true, (3489/25000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 113, [104, 70, 9, 16, 63, 94, 60], ⟨47, true, (143243/1000000)⟩⟩, ⟨.polynomial 21, [98, 93, 92, 17, 9, 95, 79], ⟨147, true, (1657/15625)⟩⟩, ⟨.polynomial 68, [22, 15, 34, 98, 66, 96, 63], ⟨257, true, (57239/500000)⟩⟩, ⟨.polynomial 69, [107, 61, 12, 98, 66, 62, 63], ⟨69, true, (32719/200000)⟩⟩, ⟨.polynomial 105, [23, 62, 35, 99, 68, 63, 64], ⟨269, true, (134007/1000000)⟩⟩, ⟨.polynomial 99, [109, 52, 14, 30, 68, 17, 65], ⟨79, true, (43169/200000)⟩⟩, ⟨.polynomial 22, [5, 21, 100], ⟨45, true, (82097/200000)⟩⟩, ⟨.polynomial 73, [24, 4, 101], ⟨245, true, (12159/31250)⟩⟩]
def state86 : List Endpoint := [⟨245, true, (12159/31250)⟩, ⟨45, true, (82097/200000)⟩, ⟨79, true, (43169/200000)⟩, ⟨269, true, (134007/1000000)⟩, ⟨69, true, (32719/200000)⟩, ⟨257, true, (57239/500000)⟩, ⟨147, true, (1657/15625)⟩, ⟨47, true, (143243/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 109, [12, 54, 14], ⟨124, true, (259321/500000)⟩⟩, ⟨.polynomial 74, [13, 4, 12], ⟨249, true, (277833/500000)⟩⟩, ⟨.polynomial 24, [109, 5, 69], ⟨259, true, (489/1000)⟩⟩, ⟨.polynomial 90, [62, 6, 68], ⟨279, true, (212373/500000)⟩⟩, ⟨.polynomial 25, [28, 108, 106], ⟨345, true, (22259/62500)⟩⟩, ⟨.polynomial 110, [78, 14, 19], ⟨134, true, (7369/15625)⟩⟩, ⟨.polynomial 26, [79, 109, 17], ⟨349, true, (64617/125000)⟩⟩, ⟨.polynomial 91, [75, 41, 89], ⟨139, false, (390469/1000000)⟩⟩]
def state87 : List Endpoint := [⟨139, false, (390469/1000000)⟩, ⟨349, true, (64617/125000)⟩, ⟨134, true, (7369/15625)⟩, ⟨345, true, (22259/62500)⟩, ⟨279, true, (212373/500000)⟩, ⟨259, true, (489/1000)⟩, ⟨249, true, (277833/500000)⟩, ⟨124, true, (259321/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨139, false, (390469/1000000)⟩, ⟨349, true, (64617/125000)⟩, ⟨134, true, (7369/15625)⟩, ⟨345, true, (22259/62500)⟩, ⟨279, true, (212373/500000)⟩, ⟨259, true, (489/1000)⟩, ⟨249, true, (277833/500000)⟩, ⟨124, true, (259321/500000)⟩, ⟨245, true, (12159/31250)⟩, ⟨45, true, (82097/200000)⟩, ⟨79, true, (43169/200000)⟩, ⟨269, true, (134007/1000000)⟩, ⟨69, true, (32719/200000)⟩, ⟨257, true, (57239/500000)⟩, ⟨147, true, (1657/15625)⟩, ⟨47, true, (143243/1000000)⟩, ⟨29, true, (155531/1000000)⟩, ⟨136, true, (102959/1000000)⟩, ⟨56, true, (206019/1000000)⟩, ⟨469, true, (216501/1000000)⟩, ⟨246, true, (102579/500000)⟩, ⟨146, true, (80611/500000)⟩, ⟨149, true, (3489/25000)⟩, ⟨139, true, (6511/50000)⟩, ⟨15, true, (30229/200000)⟩, ⟨14, true, (92221/500000)⟩, ⟨129, true, (60873/500000)⟩, ⟨579, true, (32377/200000)⟩, ⟨157, true, (33241/200000)⟩, ⟨59, true, (186353/1000000)⟩, ⟨57, true, (87121/500000)⟩, ⟨347, true, (5317/31250)⟩, ⟨358, true, (54499/250000)⟩, ⟨235, true, (4473/31250)⟩, ⟨234, true, (49929/500000)⟩, ⟨456, true, (57943/200000)⟩, ⟨389, true, (166689/500000)⟩, ⟨379, true, (40869/100000)⟩, ⟨359, true, (505837/1000000)⟩, ⟨127, true, (107537/250000)⟩, ⟨125, true, (61447/125000)⟩, ⟨48, true, (167459/500000)⟩, ⟨27, true, (390851/1000000)⟩, ⟨67, true, (126513/1000000)⟩, ⟨237, true, (109283/1000000)⟩, ⟨379, false, (597657/1000000)⟩, ⟨26, true, (75079/500000)⟩, ⟨456, false, (421321/1000000)⟩, ⟨137, false, (522183/1000000)⟩, ⟨267, true, (5709/50000)⟩, ⟨17, true, (7493/50000)⟩, ⟨367, true, (139131/1000000)⟩, ⟨27, false, (285109/500000)⟩, ⟨16, false, (293793/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 40, 41, 42, 46, 47, 50, 53, 54, 55, 56, 58, 60, 66, 67, 68, 69, 71, 72, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 106, [17, 48, 51], ⟨167, false, (280093/1000000)⟩⟩, ⟨.polynomial 28, [76, 15, 29], ⟨145, true, (365253/1000000)⟩⟩, ⟨.polynomial 29, [77, 75, 29], ⟨459, true, (69577/200000)⟩⟩, ⟨.polynomial 92, [44, 72], ⟨248, true, (130727/1000000)⟩⟩, ⟨.polynomial 95, [3, 57], ⟨17, false, (392941/1000000)⟩⟩, ⟨.polynomial 35, [40, 66], ⟨356, true, (151113/1000000)⟩⟩, ⟨.polynomial 36, [9, 53], ⟨346, true, (104733/500000)⟩⟩, ⟨.polynomial 37, [42, 63], ⟨568, true, (219197/1000000)⟩⟩]
def state88 : List Endpoint := [⟨568, true, (219197/1000000)⟩, ⟨346, true, (104733/500000)⟩, ⟨356, true, (151113/1000000)⟩, ⟨17, false, (392941/1000000)⟩, ⟨248, true, (130727/1000000)⟩, ⟨459, true, (69577/200000)⟩, ⟨145, true, (365253/1000000)⟩, ⟨167, false, (280093/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 96, [42], ⟨123, true, (49929/500000)⟩⟩, ⟨.polynomial 79, [33], ⟨13, true, (30229/200000)⟩⟩, ⟨.polynomial 39, [8], ⟨134, false, (634747/1000000)⟩⟩, ⟨.polynomial 39, [13], ⟨145, false, (8256/15625)⟩⟩, ⟨.polynomial 40, [15], ⟨135, false, (40241/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [82, 33, 97, 59, 37, 53, 11], ⟨156, true, (126727/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [83, 34, 98, 60, 43, 19, 11], ⟨569, true, (27037/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [84, 35, 99, 61, 65, 54, 29], ⟨167, true, (84393/500000)⟩⟩]
def state89 : List Endpoint := [⟨167, true, (84393/500000)⟩, ⟨569, true, (27037/100000)⟩, ⟨156, true, (126727/500000)⟩, ⟨135, false, (40241/62500)⟩, ⟨145, false, (8256/15625)⟩, ⟨134, false, (634747/1000000)⟩, ⟨13, true, (30229/200000)⟩, ⟨123, true, (49929/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [85, 36, 100, 62, 99, 42, 38], ⟨169, true, (21699/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [86, 37, 101, 63, 27, 21, 90], ⟨679, true, (1463/8000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 0,1, false⟩, [70, 67, 61, 64, 72, 13], ⟨16, false, (282323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [71, 68, 62, 65, 60, 15, 93], ⟨468, true, (149811/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [85, 95, 50, 35, 89, 88], ⟨27, false, (570163/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [85, 13, 103, 39, 108, 54, 102], ⟨236, true, (2459/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [85, 41, 33, 42, 103, 101, 58], ⟨368, true, (74707/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [85, 8, 34, 103, 67, 100, 60], ⟨367, true, (140473/1000000)⟩⟩]
def state90 : List Endpoint := [⟨367, true, (140473/1000000)⟩, ⟨368, true, (74707/500000)⟩, ⟨236, true, (2459/25000)⟩, ⟨27, false, (570163/1000000)⟩, ⟨468, true, (149811/1000000)⟩, ⟨16, false, (282323/1000000)⟩, ⟨679, true, (1463/8000)⟩, ⟨169, true, (21699/200000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [85, 99, 101, 55, 109, 33], ⟨57, true, (175027/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [86, 100, 102, 56, 15, 50, 49], ⟨17, true, (4921/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [87, 101, 103, 57, 4, 46, 106], ⟨267, true, (115331/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [88, 102, 104, 58, 16, 14], ⟨137, false, (519777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [89, 103, 105, 59, 106, 26], ⟨157, true, (5201/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [90, 104, 106, 60, 67, 26], ⟨579, true, (40557/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [91, 105, 107, 61, 53, 52, 102], ⟨179, true, (2723/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [91, 50, 107, 24, 22, 38, 57], ⟨126, true, (157209/1000000)⟩⟩]
def state91 : List Endpoint := [⟨126, true, (157209/1000000)⟩, ⟨179, true, (2723/25000)⟩, ⟨579, true, (40557/250000)⟩, ⟨157, true, (5201/31250)⟩, ⟨137, false, (519777/1000000)⟩, ⟨267, true, (115331/1000000)⟩, ⟨17, true, (4921/31250)⟩, ⟨57, true, (175027/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨126, true, (157209/1000000)⟩, ⟨179, true, (2723/25000)⟩, ⟨579, true, (40557/250000)⟩, ⟨157, true, (5201/31250)⟩, ⟨137, false, (519777/1000000)⟩, ⟨267, true, (115331/1000000)⟩, ⟨17, true, (4921/31250)⟩, ⟨57, true, (175027/1000000)⟩, ⟨367, true, (140473/1000000)⟩, ⟨368, true, (74707/500000)⟩, ⟨236, true, (2459/25000)⟩, ⟨27, false, (570163/1000000)⟩, ⟨468, true, (149811/1000000)⟩, ⟨16, false, (282323/1000000)⟩, ⟨679, true, (1463/8000)⟩, ⟨169, true, (21699/200000)⟩, ⟨167, true, (84393/500000)⟩, ⟨569, true, (27037/100000)⟩, ⟨156, true, (126727/500000)⟩, ⟨135, false, (40241/62500)⟩, ⟨145, false, (8256/15625)⟩, ⟨134, false, (634747/1000000)⟩, ⟨13, true, (30229/200000)⟩, ⟨123, true, (49929/500000)⟩, ⟨346, true, (104733/500000)⟩, ⟨356, true, (151113/1000000)⟩, ⟨17, false, (392941/1000000)⟩, ⟨248, true, (130727/1000000)⟩, ⟨139, false, (390469/1000000)⟩, ⟨349, true, (64617/125000)⟩, ⟨345, true, (22259/62500)⟩, ⟨249, true, (277833/500000)⟩, ⟨245, true, (12159/31250)⟩, ⟨69, true, (32719/200000)⟩, ⟨257, true, (57239/500000)⟩, ⟨147, true, (1657/15625)⟩, ⟨47, true, (143243/1000000)⟩, ⟨29, true, (155531/1000000)⟩, ⟨136, true, (102959/1000000)⟩, ⟨56, true, (206019/1000000)⟩, ⟨469, true, (216501/1000000)⟩, ⟨246, true, (102579/500000)⟩, ⟨146, true, (80611/500000)⟩, ⟨139, true, (6511/50000)⟩, ⟨15, true, (30229/200000)⟩, ⟨347, true, (5317/31250)⟩, ⟨358, true, (54499/250000)⟩, ⟨235, true, (4473/31250)⟩, ⟨234, true, (49929/500000)⟩, ⟨27, true, (390851/1000000)⟩, ⟨379, false, (597657/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 32, 33, 35, 38, 40, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 63, 64, 65, 66, 74, 77, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [55, 17, 72, 25, 22, 44, 79], ⟨16, true, (30677/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [56, 18, 73, 26, 58, 54], ⟨456, false, (210657/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [6, 18, 10, 40, 23, 37], ⟨146, false, (19779/62500)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,2, false⟩, [53, 17, 75, 11, 86, 52, 40], ⟨26, true, (30809/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [58, 70, 76, 13, 49, 74, 73], ⟨467, true, (104217/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, false⟩, [25, 8, 40, 76, 61, 60, 48], ⟨379, false, (148229/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [4, 73, 1, 77, 54, 53, 16], ⟨237, true, (54883/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [60, 9, 76, 78, 87, 46, 40], ⟨67, true, (129321/1000000)⟩⟩]
def state92 : List Endpoint := [⟨67, true, (129321/1000000)⟩, ⟨237, true, (54883/500000)⟩, ⟨379, false, (148229/250000)⟩, ⟨467, true, (104217/1000000)⟩, ⟨26, true, (30809/200000)⟩, ⟨146, false, (19779/62500)⟩, ⟨456, false, (210657/500000)⟩, ⟨16, true, (30677/250000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [61, 10, 77, 79, 40, 39], ⟨247, true, (186887/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [62, 11, 78, 80, 39, 38], ⟨347, true, (172709/1000000)⟩⟩, ⟨.polynomial 114, [6, 90, 51], ⟨24, true, (452203/1000000)⟩⟩, ⟨.polynomial 97, [7, 3, 16], ⟨27, true, (398697/1000000)⟩⟩, ⟨.polynomial 47, [48, 19, 83], ⟨45, true, (41127/100000)⟩⟩, ⟨.polynomial 48, [93, 91, 25], ⟨48, true, (335811/1000000)⟩⟩, ⟨.polynomial 82, [5, 48, 85], ⟨245, true, (78873/200000)⟩⟩, ⟨.polynomial 98, [56, 15, 57], ⟨124, true, (523589/1000000)⟩⟩]
def state93 : List Endpoint := [⟨124, true, (523589/1000000)⟩, ⟨245, true, (78873/200000)⟩, ⟨48, true, (335811/1000000)⟩, ⟨45, true, (41127/100000)⟩, ⟨27, true, (398697/1000000)⟩, ⟨24, true, (452203/1000000)⟩, ⟨347, true, (172709/1000000)⟩, ⟨247, true, (186887/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 49, [92, 16, 34], ⟨125, true, (503663/1000000)⟩⟩, ⟨.polynomial 50, [17, 22, 33], ⟨127, true, (220663/500000)⟩⟩, ⟨.polynomial 0, [8, 91, 89], ⟨345, true, (358709/1000000)⟩⟩, ⟨.polynomial 101, [43, 57, 61], ⟨134, true, (473647/1000000)⟩⟩, ⟨.polynomial 52, [44, 92, 60], ⟨349, true, (518967/1000000)⟩⟩, ⟨.polynomial 53, [46, 93, 38], ⟨359, true, (514483/1000000)⟩⟩, ⟨.polynomial 115, [60, 30, 38], ⟨137, true, (206109/500000)⟩⟩, ⟨.polynomial 54, [31, 95, 37], ⟨379, true, (104087/250000)⟩⟩]
def state94 : List Endpoint := [⟨379, true, (104087/250000)⟩, ⟨137, true, (206109/500000)⟩, ⟨359, true, (514483/1000000)⟩, ⟨349, true, (518967/1000000)⟩, ⟨134, true, (473647/1000000)⟩, ⟨345, true, (358709/1000000)⟩, ⟨127, true, (220663/500000)⟩, ⟨125, true, (503663/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 55, [33, 96, 90], ⟨389, true, (167707/500000)⟩⟩, ⟨.polynomial 56, [96, 60, 28], ⟨145, true, (9137/25000)⟩⟩, ⟨.polynomial 57, [97, 21, 93], ⟨456, true, (290217/1000000)⟩⟩, ⟨.polynomial 1, [98, 96, 29], ⟨459, true, (87057/250000)⟩⟩, ⟨.polynomial 116, [111, 55, 17, 105, 91], ⟨234, true, (101377/1000000)⟩⟩, ⟨.polynomial 3, [112, 75, 110, 106, 91], ⟨235, true, (35953/250000)⟩⟩, ⟨.polynomial 4, [11, 5, 105, 8, 86], ⟨358, true, (221547/1000000)⟩⟩, ⟨.polynomial 86, [16, 100, 62, 102, 84], ⟨247, true, (187931/1000000)⟩⟩]
def state95 : List Endpoint := [⟨247, true, (187931/1000000)⟩, ⟨358, true, (221547/1000000)⟩, ⟨235, true, (35953/250000)⟩, ⟨234, true, (101377/1000000)⟩, ⟨459, true, (87057/250000)⟩, ⟨456, true, (290217/1000000)⟩, ⟨145, true, (9137/25000)⟩, ⟨389, true, (167707/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 87, [13, 101, 11, 103, 85], ⟨347, true, (86809/500000)⟩⟩, ⟨.polynomial 5, [114, 104, 20, 106, 90], ⟨57, true, (21897/125000)⟩⟩, ⟨.polynomial 58, [115, 102, 78, 12, 53], ⟨59, true, (7781/40000)⟩⟩, ⟨.polynomial 7, [109, 106, 108, 9, 92], ⟨157, true, (6659/40000)⟩⟩, ⟨.polynomial 59, [109, 8, 14, 107, 93], ⟨579, true, (5123/31250)⟩⟩, ⟨.polynomial 108, [119, 38, 116, 19, 63], ⟨129, true, (13023/100000)⟩⟩, ⟨.polynomial 61, [60, 12, 82, 18, 57], ⟨14, true, (24623/125000)⟩⟩, ⟨.polynomial 62, [61, 107, 118, 113, 67], ⟨15, true, (157609/1000000)⟩⟩]
def state96 : List Endpoint := [⟨15, true, (157609/1000000)⟩, ⟨14, true, (24623/125000)⟩, ⟨129, true, (13023/100000)⟩, ⟨579, true, (5123/31250)⟩, ⟨157, true, (6659/40000)⟩, ⟨59, true, (7781/40000)⟩, ⟨57, true, (21897/125000)⟩, ⟨347, true, (86809/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨15, true, (157609/1000000)⟩, ⟨14, true, (24623/125000)⟩, ⟨129, true, (13023/100000)⟩, ⟨579, true, (5123/31250)⟩, ⟨157, true, (6659/40000)⟩, ⟨59, true, (7781/40000)⟩, ⟨57, true, (21897/125000)⟩, ⟨347, true, (86809/500000)⟩, ⟨247, true, (187931/1000000)⟩, ⟨358, true, (221547/1000000)⟩, ⟨235, true, (35953/250000)⟩, ⟨234, true, (101377/1000000)⟩, ⟨456, true, (290217/1000000)⟩, ⟨145, true, (9137/25000)⟩, ⟨389, true, (167707/500000)⟩, ⟨379, true, (104087/250000)⟩, ⟨137, true, (206109/500000)⟩, ⟨359, true, (514483/1000000)⟩, ⟨134, true, (473647/1000000)⟩, ⟨345, true, (358709/1000000)⟩, ⟨127, true, (220663/500000)⟩, ⟨125, true, (503663/1000000)⟩, ⟨124, true, (523589/1000000)⟩, ⟨245, true, (78873/200000)⟩, ⟨48, true, (335811/1000000)⟩, ⟨45, true, (41127/100000)⟩, ⟨27, true, (398697/1000000)⟩, ⟨24, true, (452203/1000000)⟩, ⟨67, true, (129321/1000000)⟩, ⟨237, true, (54883/500000)⟩, ⟨379, false, (148229/250000)⟩, ⟨26, true, (30809/200000)⟩, ⟨146, false, (19779/62500)⟩, ⟨456, false, (210657/500000)⟩, ⟨16, true, (30677/250000)⟩, ⟨126, true, (157209/1000000)⟩, ⟨179, true, (2723/25000)⟩, ⟨137, false, (519777/1000000)⟩, ⟨267, true, (115331/1000000)⟩, ⟨17, true, (4921/31250)⟩, ⟨367, true, (140473/1000000)⟩, ⟨236, true, (2459/25000)⟩, ⟨27, false, (570163/1000000)⟩, ⟨16, false, (282323/1000000)⟩, ⟨679, true, (1463/8000)⟩, ⟨169, true, (21699/200000)⟩, ⟨569, true, (27037/100000)⟩, ⟨156, true, (126727/500000)⟩, ⟨135, false, (40241/62500)⟩, ⟨134, false, (634747/1000000)⟩, ⟨13, true, (30229/200000)⟩, ⟨123, true, (49929/500000)⟩, ⟨346, true, (104733/500000)⟩, ⟨356, true, (151113/1000000)⟩, ⟨17, false, (392941/1000000)⟩, ⟨147, true, (1657/15625)⟩, ⟨29, true, (155531/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (510591/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 37, 38, 39, 40, 41, 44, 45, 46, 48, 50, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 75, 77, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 117, [50, 36, 85, 16, 54], ⟨139, true, (69729/500000)⟩⟩, ⟨.polynomial 63, [19, 75, 0, 14, 49], ⟨149, true, (18447/125000)⟩⟩, ⟨.polynomial 102, [3, 84, 36, 25, 88, 23, 72], ⟨146, true, (168593/1000000)⟩⟩, ⟨.polynomial 103, [48, 13, 81, 24, 2, 85, 67], ⟨136, true, (2651/25000)⟩⟩, ⟨.polynomial 66, [23, 39, 17, 45, 22, 86, 52], ⟨246, true, (211833/1000000)⟩⟩, ⟨.polynomial 118, [6, 22, 3, 92, 90, 24, 53], ⟨49, true, (163123/500000)⟩⟩, ⟨.polynomial 104, [3, 23, 51, 25, 4, 59, 54], ⟨469, true, (114899/500000)⟩⟩, ⟨.polynomial 18, [32, 3, 19, 57, 93, 87, 56], ⟨56, true, (212621/1000000)⟩⟩]
def state97 : List Endpoint := [⟨56, true, (212621/1000000)⟩, ⟨469, true, (114899/500000)⟩, ⟨49, true, (163123/500000)⟩, ⟨246, true, (211833/1000000)⟩, ⟨136, true, (2651/25000)⟩, ⟨146, true, (168593/1000000)⟩, ⟨149, true, (18447/125000)⟩, ⟨139, true, (69729/500000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 119, [35, 86, 2, 49, 64, 60, 73], ⟨36, true, (24417/200000)⟩⟩, ⟨.polynomial 112, [30, 87, 83, 50, 11, 62, 73], ⟨136, true, (53199/500000)⟩⟩, ⟨.polynomial 107, [98, 3, 12, 96, 95, 5, 42], ⟨29, true, (84027/500000)⟩⟩, ⟨.polynomial 113, [98, 66, 11, 18, 61, 88, 59], ⟨47, true, (148429/1000000)⟩⟩, ⟨.polynomial 21, [92, 87, 86, 19, 11, 89, 73], ⟨147, true, (10771/100000)⟩⟩, ⟨.polynomial 68, [24, 17, 35, 92, 64, 90, 62], ⟨257, true, (29483/250000)⟩⟩, ⟨.polynomial 69, [101, 59, 14, 92, 64, 60, 62], ⟨69, true, (172273/1000000)⟩⟩, ⟨.polynomial 105, [25, 60, 36, 93, 66, 61, 63], ⟨269, true, (34729/250000)⟩⟩]
def state98 : List Endpoint := [⟨269, true, (34729/250000)⟩, ⟨69, true, (172273/1000000)⟩, ⟨257, true, (29483/250000)⟩, ⟨147, true, (10771/100000)⟩, ⟨47, true, (148429/1000000)⟩, ⟨29, true, (84027/500000)⟩, ⟨136, true, (53199/500000)⟩, ⟨36, true, (24417/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 99, [103, 52, 16, 31, 66, 19, 64], ⟨79, true, (226777/1000000)⟩⟩, ⟨.polynomial 120, [8, 103, 69], ⟨34, true, (424551/1000000)⟩⟩, ⟨.polynomial 22, [6, 24, 95], ⟨45, true, (83321/200000)⟩⟩, ⟨.polynomial 73, [27, 5, 96], ⟨245, true, (398863/1000000)⟩⟩, ⟨.polynomial 109, [15, 55, 17], ⟨124, true, (107527/200000)⟩⟩, ⟨.polynomial 74, [16, 5, 14], ⟨249, true, (580547/1000000)⟩⟩, ⟨.polynomial 24, [104, 6, 68], ⟨259, true, (251143/500000)⟩⟩, ⟨.polynomial 90, [61, 7, 67], ⟨279, true, (218561/500000)⟩⟩]
def state99 : List Endpoint := [⟨279, true, (218561/500000)⟩, ⟨259, true, (251143/500000)⟩, ⟨249, true, (580547/1000000)⟩, ⟨124, true, (107527/200000)⟩, ⟨245, true, (398863/1000000)⟩, ⟨45, true, (83321/200000)⟩, ⟨34, true, (424551/1000000)⟩, ⟨79, true, (226777/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 25, [31, 103, 101], ⟨345, true, (179809/500000)⟩⟩, ⟨.polynomial 110, [77, 15, 22], ⟨134, true, (484457/1000000)⟩⟩, ⟨.polynomial 26, [78, 104, 19], ⟨349, true, (66533/125000)⟩⟩, ⟨.polynomial 121, [80, 17, 74], ⟨135, true, (102193/200000)⟩⟩, ⟨.polynomial 91, [76, 45, 85], ⟨139, false, (378373/1000000)⟩⟩, ⟨.polynomial 106, [19, 66, 69], ⟨167, false, (136453/500000)⟩⟩, ⟨.polynomial 28, [107, 17, 34], ⟨145, true, (73437/200000)⟩⟩, ⟨.polynomial 29, [108, 106, 34], ⟨459, true, (21871/62500)⟩⟩]
def state100 : List Endpoint := [⟨459, true, (21871/62500)⟩, ⟨145, true, (73437/200000)⟩, ⟨167, false, (136453/500000)⟩, ⟨139, false, (378373/1000000)⟩, ⟨135, true, (102193/200000)⟩, ⟨349, true, (66533/125000)⟩, ⟨134, true, (484457/1000000)⟩, ⟨345, true, (179809/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨459, true, (21871/62500)⟩, ⟨145, true, (73437/200000)⟩, ⟨167, false, (136453/500000)⟩, ⟨139, false, (378373/1000000)⟩, ⟨135, true, (102193/200000)⟩, ⟨349, true, (66533/125000)⟩, ⟨134, true, (484457/1000000)⟩, ⟨345, true, (179809/500000)⟩, ⟨279, true, (218561/500000)⟩, ⟨259, true, (251143/500000)⟩, ⟨249, true, (580547/1000000)⟩, ⟨124, true, (107527/200000)⟩, ⟨245, true, (398863/1000000)⟩, ⟨45, true, (83321/200000)⟩, ⟨34, true, (424551/1000000)⟩, ⟨79, true, (226777/1000000)⟩, ⟨269, true, (34729/250000)⟩, ⟨69, true, (172273/1000000)⟩, ⟨257, true, (29483/250000)⟩, ⟨147, true, (10771/100000)⟩, ⟨47, true, (148429/1000000)⟩, ⟨29, true, (84027/500000)⟩, ⟨136, true, (53199/500000)⟩, ⟨56, true, (212621/1000000)⟩, ⟨469, true, (114899/500000)⟩, ⟨246, true, (211833/1000000)⟩, ⟨146, true, (168593/1000000)⟩, ⟨149, true, (18447/125000)⟩, ⟨139, true, (69729/500000)⟩, ⟨15, true, (157609/1000000)⟩, ⟨129, true, (13023/100000)⟩, ⟨59, true, (7781/40000)⟩, ⟨57, true, (21897/125000)⟩, ⟨347, true, (86809/500000)⟩, ⟨358, true, (221547/1000000)⟩, ⟨235, true, (35953/250000)⟩, ⟨234, true, (101377/1000000)⟩, ⟨456, true, (290217/1000000)⟩, ⟨389, true, (167707/500000)⟩, ⟨379, true, (104087/250000)⟩, ⟨359, true, (514483/1000000)⟩, ⟨127, true, (220663/500000)⟩, ⟨125, true, (503663/1000000)⟩, ⟨48, true, (335811/1000000)⟩, ⟨27, true, (398697/1000000)⟩, ⟨67, true, (129321/1000000)⟩, ⟨237, true, (54883/500000)⟩, ⟨379, false, (148229/250000)⟩, ⟨26, true, (30809/200000)⟩, ⟨456, false, (210657/500000)⟩, ⟨267, true, (115331/1000000)⟩, ⟨17, true, (4921/31250)⟩, ⟨27, false, (570163/1000000)⟩, ⟨16, false, (282323/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨345, false, (489409/1000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 30, 31, 32, 34, 37, 38, 39, 41, 42, 43, 44, 46, 47, 49, 52, 53, 56, 58, 60, 61, 62, 63, 65, 70, 71, 74, 75, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 92, [43, 67], ⟨248, true, (32769/250000)⟩⟩, ⟨.polynomial 95, [3, 54], ⟨17, false, (37693/100000)⟩⟩, ⟨.polynomial 35, [39, 61], ⟨356, true, (1211/8000)⟩⟩, ⟨.polynomial 36, [10, 52], ⟨346, true, (26439/125000)⟩⟩, ⟨.polynomial 37, [41, 58], ⟨568, true, (219577/1000000)⟩⟩, ⟨.polynomial 96, [41], ⟨123, true, (101377/1000000)⟩⟩, ⟨.polynomial 79, [35], ⟨13, true, (157609/1000000)⟩⟩, ⟨.polynomial 39, [8], ⟨134, false, (126563/200000)⟩⟩]
def state101 : List Endpoint := [⟨134, false, (126563/200000)⟩, ⟨13, true, (157609/1000000)⟩, ⟨123, true, (101377/1000000)⟩, ⟨568, true, (219577/1000000)⟩, ⟨346, true, (26439/125000)⟩, ⟨356, true, (1211/8000)⟩, ⟨17, false, (37693/100000)⟩, ⟨248, true, (32769/250000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 39, [14], ⟨145, false, (515543/1000000)⟩⟩, ⟨.polynomial 40, [16], ⟨135, false, (320191/500000)⟩⟩, ⟨.polynomial 40, [14], ⟨345, false, (97807/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [78, 36, 92, 59, 40, 53, 12], ⟨156, true, (65243/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [79, 37, 93, 60, 43, 21, 12], ⟨569, true, (697/2500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [80, 38, 94, 61, 64, 54, 32], ⟨167, true, (174357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [81, 39, 95, 62, 94, 44, 41], ⟨169, true, (112031/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [82, 40, 96, 63, 30, 23, 86], ⟨679, true, (47437/250000)⟩⟩]
def state102 : List Endpoint := [⟨679, true, (47437/250000)⟩, ⟨169, true, (112031/1000000)⟩, ⟨167, true, (174357/1000000)⟩, ⟨569, true, (697/2500)⟩, ⟨156, true, (65243/250000)⟩, ⟨345, false, (97807/200000)⟩, ⟨135, false, (320191/500000)⟩, ⟨145, false, (515543/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [68, 66, 61, 64, 59, 15, 88], ⟨468, true, (150751/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [80, 90, 49, 37, 84, 83], ⟨27, false, (35631/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [80, 13, 97, 41, 102, 53, 96], ⟨236, true, (1538/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [80, 43, 35, 44, 97, 95, 57], ⟨368, true, (151743/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [80, 7, 36, 97, 66, 95, 59], ⟨367, true, (4433/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [10, 94, 96, 54, 103, 34], ⟨57, true, (7053/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [11, 95, 97, 55, 3, 47, 99], ⟨267, true, (116631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [12, 96, 98, 56, 15, 13], ⟨137, false, (258581/500000)⟩⟩]
def state103 : List Endpoint := [⟨137, false, (258581/500000)⟩, ⟨267, true, (116631/1000000)⟩, ⟨57, true, (7053/40000)⟩, ⟨367, true, (4433/31250)⟩, ⟨368, true, (151743/1000000)⟩, ⟨236, true, (1538/15625)⟩, ⟨27, false, (35631/62500)⟩, ⟨468, true, (150751/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [13, 97, 99, 57, 28, 25], ⟨157, true, (83499/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [14, 98, 100, 58, 65, 25], ⟨579, true, (82193/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [15, 99, 101, 59, 54, 53, 96], ⟨179, true, (112213/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [19, 53, 49, 23, 41, 20], ⟨36, true, (6203/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [86, 52, 102, 24, 22, 39, 58], ⟨126, true, (40717/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, true⟩, [19, 17, 51, 26, 18, 21], ⟨346, false, (351039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [87, 17, 104, 27, 23, 59, 110], ⟨16, true, (126777/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,1, false⟩, [7, 17, 10, 53, 7], ⟨136, false, (200949/1000000)⟩⟩]
def state104 : List Endpoint := [⟨136, false, (200949/1000000)⟩, ⟨16, true, (126777/1000000)⟩, ⟨346, false, (351039/1000000)⟩, ⟨126, true, (40717/250000)⟩, ⟨36, true, (6203/50000)⟩, ⟨179, true, (112213/1000000)⟩, ⟨579, true, (82193/500000)⟩, ⟨157, true, (83499/500000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨136, false, (200949/1000000)⟩, ⟨16, true, (126777/1000000)⟩, ⟨346, false, (351039/1000000)⟩, ⟨126, true, (40717/250000)⟩, ⟨36, true, (6203/50000)⟩, ⟨179, true, (112213/1000000)⟩, ⟨579, true, (82193/500000)⟩, ⟨157, true, (83499/500000)⟩, ⟨137, false, (258581/500000)⟩, ⟨267, true, (116631/1000000)⟩, ⟨57, true, (7053/40000)⟩, ⟨367, true, (4433/31250)⟩, ⟨368, true, (151743/1000000)⟩, ⟨236, true, (1538/15625)⟩, ⟨27, false, (35631/62500)⟩, ⟨468, true, (150751/1000000)⟩, ⟨679, true, (47437/250000)⟩, ⟨169, true, (112031/1000000)⟩, ⟨167, true, (174357/1000000)⟩, ⟨569, true, (697/2500)⟩, ⟨156, true, (65243/250000)⟩, ⟨345, false, (97807/200000)⟩, ⟨135, false, (320191/500000)⟩, ⟨145, false, (515543/1000000)⟩, ⟨134, false, (126563/200000)⟩, ⟨13, true, (157609/1000000)⟩, ⟨123, true, (101377/1000000)⟩, ⟨346, true, (26439/125000)⟩, ⟨356, true, (1211/8000)⟩, ⟨17, false, (37693/100000)⟩, ⟨248, true, (32769/250000)⟩, ⟨139, false, (378373/1000000)⟩, ⟨349, true, (66533/125000)⟩, ⟨345, true, (179809/500000)⟩, ⟨249, true, (580547/1000000)⟩, ⟨245, true, (398863/1000000)⟩, ⟨69, true, (172273/1000000)⟩, ⟨257, true, (29483/250000)⟩, ⟨147, true, (10771/100000)⟩, ⟨47, true, (148429/1000000)⟩, ⟨29, true, (84027/500000)⟩, ⟨136, true, (53199/500000)⟩, ⟨56, true, (212621/1000000)⟩, ⟨469, true, (114899/500000)⟩, ⟨246, true, (211833/1000000)⟩, ⟨146, true, (168593/1000000)⟩, ⟨139, true, (69729/500000)⟩, ⟨15, true, (157609/1000000)⟩, ⟨129, true, (13023/100000)⟩, ⟨347, true, (86809/500000)⟩, ⟨358, true, (221547/1000000)⟩, ⟨389, true, (167707/500000)⟩, ⟨27, true, (398697/1000000)⟩, ⟨379, false, (148229/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨389, false, (127912620309/200000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨249, false, (218541/250000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨38, false, (235579643259/500000000000)⟩, ⟨28, false, (66845007191/125000000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 35, 37, 39, 42, 44, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 65, 66, 70, 76, 79, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 0,2, false⟩, [53, 16, 72, 11, 82, 52, 40], ⟨26, true, (31781/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [57, 67, 73, 13, 50, 71, 70], ⟨467, true, (52361/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,9, false⟩, [25, 9, 40, 73, 62, 61, 50], ⟨279, false, (658927/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [58, 9, 72, 74, 82, 45, 39], ⟨67, true, (16543/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [59, 10, 73, 75, 39, 38], ⟨247, true, (193743/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [60, 11, 74, 76, 38, 37], ⟨347, true, (44107/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [61, 12, 75, 77, 80, 56, 57], ⟨378, true, (83191/500000)⟩⟩, ⟨.polynomial 114, [6, 86, 51], ⟨24, true, (231869/500000)⟩⟩]
def state105 : List Endpoint := [⟨24, true, (231869/500000)⟩, ⟨378, true, (83191/500000)⟩, ⟨347, true, (44107/250000)⟩, ⟨247, true, (193743/1000000)⟩, ⟨67, true, (16543/125000)⟩, ⟨279, false, (658927/1000000)⟩, ⟨467, true, (52361/500000)⟩, ⟨26, true, (31781/200000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 97, [7, 4, 17], ⟨27, true, (10197/25000)⟩⟩, ⟨.polynomial 81, [13, 88, 36], ⟨34, true, (107143/250000)⟩⟩, ⟨.polynomial 46, [14, 6, 21], ⟨37, true, (19913/50000)⟩⟩, ⟨.polynomial 47, [50, 21, 82], ⟨45, true, (208877/500000)⟩⟩, ⟨.polynomial 48, [91, 89, 27], ⟨48, true, (336751/1000000)⟩⟩, ⟨.polynomial 82, [8, 50, 84], ⟨245, true, (16187/40000)⟩⟩, ⟨.polynomial 49, [89, 17, 34], ⟨125, true, (12921/25000)⟩⟩, ⟨.polynomial 50, [18, 24, 33], ⟨127, true, (14183/31250)⟩⟩]
def state106 : List Endpoint := [⟨127, true, (14183/31250)⟩, ⟨125, true, (12921/25000)⟩, ⟨245, true, (16187/40000)⟩, ⟨48, true, (336751/1000000)⟩, ⟨45, true, (208877/500000)⟩, ⟨37, true, (19913/50000)⟩, ⟨34, true, (107143/250000)⟩, ⟨27, true, (10197/25000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 0, [10, 89, 87], ⟨345, true, (90607/250000)⟩⟩, ⟨.polynomial 101, [44, 58, 62], ⟨134, true, (486503/1000000)⟩⟩, ⟨.polynomial 52, [45, 90, 61], ⟨349, true, (53431/100000)⟩⟩, ⟨.polynomial 122, [47, 60, 39], ⟨135, true, (103749/200000)⟩⟩, ⟨.polynomial 53, [48, 92, 39], ⟨359, true, (20927/40000)⟩⟩, ⟨.polynomial 115, [62, 32, 39], ⟨137, true, (422611/1000000)⟩⟩, ⟨.polynomial 54, [33, 94, 38], ⟨379, true, (106151/250000)⟩⟩, ⟨.polynomial 55, [35, 95, 89], ⟨389, true, (337743/1000000)⟩⟩]
def state107 : List Endpoint := [⟨389, true, (337743/1000000)⟩, ⟨379, true, (106151/250000)⟩, ⟨137, true, (422611/1000000)⟩, ⟨359, true, (20927/40000)⟩, ⟨135, true, (103749/200000)⟩, ⟨349, true, (53431/100000)⟩, ⟨134, true, (486503/1000000)⟩, ⟨345, true, (90607/250000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 56, [95, 62, 31], ⟨145, true, (91927/250000)⟩⟩, ⟨.polynomial 57, [96, 23, 92], ⟨456, true, (145361/500000)⟩⟩, ⟨.polynomial 1, [97, 95, 32], ⟨459, true, (175193/500000)⟩⟩, ⟨.polynomial 116, [109, 57, 19, 103, 90], ⟨234, true, (103443/1000000)⟩⟩, ⟨.polynomial 123, [110, 21, 17, 104, 90], ⟨237, true, (27863/250000)⟩⟩, ⟨.polynomial 124, [109, 75, 54, 8, 51], ⟨39, true, (47991/200000)⟩⟩, ⟨.polynomial 125, [55, 41, 19, 71, 38], ⟨36, true, (125167/1000000)⟩⟩, ⟨.polynomial 126, [3, 59, 44, 14, 33], ⟨235, true, (18279/125000)⟩⟩]
def state108 : List Endpoint := [⟨235, true, (18279/125000)⟩, ⟨36, true, (125167/1000000)⟩, ⟨39, true, (47991/200000)⟩, ⟨237, true, (27863/250000)⟩, ⟨234, true, (103443/1000000)⟩, ⟨459, true, (175193/500000)⟩, ⟨456, true, (145361/500000)⟩, ⟨145, true, (91927/250000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨235, true, (18279/125000)⟩, ⟨36, true, (125167/1000000)⟩, ⟨39, true, (47991/200000)⟩, ⟨237, true, (27863/250000)⟩, ⟨459, true, (175193/500000)⟩, ⟨456, true, (145361/500000)⟩, ⟨145, true, (91927/250000)⟩, ⟨389, true, (337743/1000000)⟩, ⟨379, true, (106151/250000)⟩, ⟨137, true, (422611/1000000)⟩, ⟨359, true, (20927/40000)⟩, ⟨135, true, (103749/200000)⟩, ⟨349, true, (53431/100000)⟩, ⟨134, true, (486503/1000000)⟩, ⟨345, true, (90607/250000)⟩, ⟨127, true, (14183/31250)⟩, ⟨125, true, (12921/25000)⟩, ⟨245, true, (16187/40000)⟩, ⟨48, true, (336751/1000000)⟩, ⟨45, true, (208877/500000)⟩, ⟨34, true, (107143/250000)⟩, ⟨27, true, (10197/25000)⟩, ⟨67, true, (16543/125000)⟩, ⟨279, false, (658927/1000000)⟩, ⟨26, true, (31781/200000)⟩, ⟨136, false, (200949/1000000)⟩, ⟨16, true, (126777/1000000)⟩, ⟨126, true, (40717/250000)⟩, ⟨179, true, (112213/1000000)⟩, ⟨267, true, (116631/1000000)⟩, ⟨367, true, (4433/31250)⟩, ⟨236, true, (1538/15625)⟩, ⟨27, false, (35631/62500)⟩, ⟨169, true, (112031/1000000)⟩, ⟨569, true, (697/2500)⟩, ⟨156, true, (65243/250000)⟩, ⟨345, false, (97807/200000)⟩, ⟨135, false, (320191/500000)⟩, ⟨134, false, (126563/200000)⟩, ⟨13, true, (157609/1000000)⟩, ⟨123, true, (101377/1000000)⟩, ⟨17, false, (37693/100000)⟩, ⟨139, false, (378373/1000000)⟩, ⟨15, true, (157609/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨349, false, (151807752633/200000000000)⟩, ⟨259, false, (355587/500000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨25, false, (168381445121/250000000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (510591/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 28, 29, 31, 32, 33, 35, 37, 41, 43, 45, 46, 49, 51, 52, 53, 54, 56, 57, 58, 61, 63, 79, 86, 87, 89, 90, 91, 93, 96, 97, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 4, [14, 7, 58, 10, 47], ⟨358, true, (225367/1000000)⟩⟩, ⟨.polynomial 87, [15, 54, 13, 56, 46], ⟨347, true, (177389/1000000)⟩⟩, ⟨.polynomial 59, [59, 6, 12, 57, 38], ⟨579, true, (1329/8000)⟩⟩, ⟨.polynomial 108, [68, 31, 65, 18, 44], ⟨129, true, (69833/500000)⟩⟩, ⟨.polynomial 61, [43, 10, 47, 17, 41], ⟨14, true, (42047/200000)⟩⟩, ⟨.polynomial 62, [44, 57, 67, 16, 47], ⟨15, true, (1039/6250)⟩⟩, ⟨.polynomial 117, [45, 34, 68, 15, 47], ⟨139, true, (151191/1000000)⟩⟩, ⟨.polynomial 63, [20, 59, 0, 13, 44], ⟨149, true, (78733/500000)⟩⟩]
def state109 : List Endpoint := [⟨149, true, (78733/500000)⟩, ⟨139, true, (151191/1000000)⟩, ⟨15, true, (1039/6250)⟩, ⟨14, true, (42047/200000)⟩, ⟨129, true, (69833/500000)⟩, ⟨579, true, (1329/8000)⟩, ⟨347, true, (177389/1000000)⟩, ⟨358, true, (225367/1000000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 11, [8, 71, 67, 28, 39, 27, 59], ⟨356, true, (3791/25000)⟩⟩, ⟨.polynomial 65, [23, 35, 15, 10, 20, 72, 47], ⟨56, true, (110787/500000)⟩⟩, ⟨.polynomial 127, [62, 11, 3, 0, 20, 36, 47], ⟨69, true, (174063/1000000)⟩⟩, ⟨.polynomial 102, [6, 70, 37, 28, 74, 27, 61], ⟨146, true, (35313/200000)⟩⟩, ⟨.polynomial 66, [26, 39, 18, 43, 25, 71, 49], ⟨246, true, (54837/250000)⟩⟩, ⟨.polynomial 128, [69, 34, 2, 16, 15, 42, 36], ⟨36, true, (129481/1000000)⟩⟩, ⟨.polynomial 104, [2, 24, 47, 28, 6, 5, 51], ⟨469, true, (12247/50000)⟩⟩, ⟨.polynomial 129, [9, 71, 67, 1, 77, 6, 40], ⟨59, true, (647/3125)⟩⟩]
def state110 : List Endpoint := [⟨59, true, (647/3125)⟩, ⟨469, true, (12247/50000)⟩, ⟨36, true, (129481/1000000)⟩, ⟨246, true, (54837/250000)⟩, ⟨146, true, (35313/200000)⟩, ⟨69, true, (174063/1000000)⟩, ⟨56, true, (110787/500000)⟩, ⟨356, true, (3791/25000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 130, [31, 72, 44, 47, 12, 46, 39], ⟨136, true, (55443/500000)⟩⟩, ⟨.polynomial 131, [81, 9, 11, 29, 56, 21, 54], ⟨49, true, (350491/1000000)⟩⟩, ⟨.polynomial 69, [82, 51, 12, 74, 57, 52, 55], ⟨69, true, (45521/250000)⟩⟩, ⟨.polynomial 105, [19, 52, 35, 75, 59, 53, 56], ⟨269, true, (18097/125000)⟩⟩, ⟨.polynomial 132, [44, 83, 7], ⟨24, true, (471253/1000000)⟩⟩, ⟨.polynomial 74, [8, 1, 6], ⟨249, true, (76133/125000)⟩⟩, ⟨.polynomial 24, [81, 2, 56], ⟨259, true, (16143/31250)⟩⟩, ⟨.polynomial 25, [21, 80, 78], ⟨345, true, (363389/1000000)⟩⟩]
def state111 : List Endpoint := [⟨345, true, (363389/1000000)⟩, ⟨259, true, (16143/31250)⟩, ⟨249, true, (76133/125000)⟩, ⟨24, true, (471253/1000000)⟩, ⟨269, true, (18097/125000)⟩, ⟨69, true, (45521/250000)⟩, ⟨49, true, (350491/1000000)⟩, ⟨136, true, (55443/500000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨345, true, (363389/1000000)⟩, ⟨259, true, (16143/31250)⟩, ⟨249, true, (76133/125000)⟩, ⟨24, true, (471253/1000000)⟩, ⟨269, true, (18097/125000)⟩, ⟨69, true, (45521/250000)⟩, ⟨49, true, (350491/1000000)⟩, ⟨136, true, (55443/500000)⟩, ⟨59, true, (647/3125)⟩, ⟨246, true, (54837/250000)⟩, ⟨146, true, (35313/200000)⟩, ⟨56, true, (110787/500000)⟩, ⟨356, true, (3791/25000)⟩, ⟨15, true, (1039/6250)⟩, ⟨14, true, (42047/200000)⟩, ⟨579, true, (1329/8000)⟩, ⟨347, true, (177389/1000000)⟩, ⟨358, true, (225367/1000000)⟩, ⟨235, true, (18279/125000)⟩, ⟨237, true, (27863/250000)⟩, ⟨456, true, (145361/500000)⟩, ⟨379, true, (106151/250000)⟩, ⟨48, true, (336751/1000000)⟩, ⟨67, true, (16543/125000)⟩, ⟨26, true, (31781/200000)⟩, ⟨267, true, (116631/1000000)⟩, ⟨27, false, (35631/62500)⟩, ⟨569, true, (697/2500)⟩, ⟨156, true, (65243/250000)⟩, ⟨345, false, (97807/200000)⟩, ⟨458, false, (249/1000)⟩, ⟨459, false, (58766576403/125000000000)⟩, ⟨359, false, (355587/500000)⟩, ⟨259, false, (355587/500000)⟩, ⟨58, false, (869803/1000000)⟩, ⟨24, false, (155923556213/250000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 18, 19, 21, 22, 23, 24, 27, 29, 32, 42, 46, 48, 53, 56, 58, 59, 60, 68, 69, 70, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 121, [12, 7, 28], ⟨135, true, (261749/500000)⟩⟩, ⟨.polynomial 27, [13, 40, 28], ⟨359, true, (6543/12500)⟩⟩, ⟨.polynomial 29, [40, 38, 17], ⟨459, true, (2817/8000)⟩⟩, ⟨.polynomial 92, [25, 38], ⟨248, true, (131443/1000000)⟩⟩, ⟨.polynomial 35, [24, 33], ⟨356, true, (30349/200000)⟩⟩, ⟨.polynomial 37, [25, 35], ⟨568, true, (219959/1000000)⟩⟩, ⟨.polynomial 79, [19], ⟨13, true, (1039/6250)⟩⟩, ⟨.polynomial 40, [7], ⟨135, false, (636611/1000000)⟩⟩]
def state112 : List Endpoint := [⟨135, false, (636611/1000000)⟩, ⟨13, true, (1039/6250)⟩, ⟨568, true, (219959/1000000)⟩, ⟨356, true, (30349/200000)⟩, ⟨248, true, (131443/1000000)⟩, ⟨459, true, (2817/8000)⟩, ⟨359, true, (6543/12500)⟩, ⟨135, true, (261749/500000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 40, [7], ⟨345, false, (238251/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [44, 18, 55, 33, 17, 10, 6], ⟨569, true, (3627/12500)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [36, 35, 33, 34, 32, 6, 47], ⟨468, true, (151791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [45, 5, 55, 22, 59, 29, 54], ⟨236, true, (98691/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [45, 2, 16, 54, 31, 52, 33], ⟨367, true, (35973/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [4, 51, 53, 29, 1, 22, 55], ⟨267, true, (11877/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [5, 52, 54, 30, 12, 11], ⟨579, true, (85443/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [47, 5, 54, 10, 8, 28, 60], ⟨16, true, (132459/1000000)⟩⟩]
def state113 : List Endpoint := [⟨16, true, (132459/1000000)⟩, ⟨579, true, (85443/500000)⟩, ⟨267, true, (11877/100000)⟩, ⟨367, true, (35973/250000)⟩, ⟨236, true, (98691/1000000)⟩, ⟨468, true, (151791/1000000)⟩, ⟨569, true, (3627/12500)⟩, ⟨345, false, (238251/500000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [47, 1, 52, 54, 62, 27, 21], ⟨67, true, (17007/125000)⟩⟩]
def state114 : List Endpoint := [⟨67, true, (17007/125000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-471253/1000000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-1039/6250),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-336751/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-350491/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[0]), ((-42047/200000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-76133/125000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-16143/31250),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-225367/1000000),[])]
def factor13 : Polynomial := [((636611/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor14 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-6543/12500),[])]
def factor15 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((636611/1000000),[])]
def factor16 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((5183/8000),[]), (1,[3, 12])]
def factor17 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-98691/1000000),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-151791/1000000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-3627/12500),[])]
def factor20 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-132459/1000000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-85443/500000),[])]
def factor23 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-17007/125000),[])]
def factor24 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-11877/100000),[])]
def factor25 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-35973/250000),[])]
def factor26 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-54837/250000),[])]
def factor27 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-35313/200000),[])]
def factor28 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state114, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (471253/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((471253/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (1039/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((1039/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (336751/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((336751/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (350491/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((350491/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (42047/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((42047/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (76133/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((76133/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (16143/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((16143/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (225367/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((225367/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (363389/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((363389/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (6543/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((6543/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (636611/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((636611/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (2817/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((2817/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (98691/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((98691/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (151791/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((151791/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (3627/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((3627/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (132459/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((132459/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (85443/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((85443/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (17007/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((17007/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (11877/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((11877/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (35973/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((35973/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (54837/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((54837/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (35313/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((35313/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((268387/1000000),(131531/250000)), ((19347/125000),(667/1600)), ((510591/1000000),(298401/500000)), ((27141/62500),(265793/500000)), ((84777/125000),(153663/200000)), ((494061/1000000),(375899/500000)), ((97451/250000),(5017/10000)), ((291083/1000000),(87173/200000)), ((697389/1000000),(393807/500000)), ((154059/250000),(731929/1000000)), ((47367/62500),1), ((34079/250000),(158073/500000)), ((19347/125000),(32541/125000)), ((360297/500000),(489169/500000))]

def box0 : Box := [((268387/1000000),(555561/1000000)), ((19347/125000),(234583/500000)), ((510591/1000000),(83701/100000)), ((27141/62500),(700783/1000000)), ((510591/1000000),(83701/100000)), ((233499/500000),(434627/500000)), ((6289/20000),(586947/1000000)), ((223141/1000000),(548503/1000000)), ((120681/200000),(220/251)), ((69947/125000),(220/251)), ((730503/1000000),1), ((130197/1000000),(5688/15625)), ((31459/250000),(105401/250000)), ((2559/4000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(130769/1000000)⟩, ⟨1,0,true,(268387/1000000)⟩, ⟨2,1,true,(19347/125000)⟩, ⟨2,5,true,(466611/1000000)⟩, ⟨3,5,true,(233499/500000)⟩, ⟨4,3,true,(27141/62500)⟩, ⟨4,11,false,(5688/15625)⟩, ⟨5,13,true,(2559/4000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((268387/1000000),(555561/1000000)), ((19347/125000),(234583/500000)), ((510591/1000000),(835243/1000000)), ((27141/62500),(700783/1000000)), ((83919/125000),(83701/100000)), ((488973/1000000),(434627/500000)), ((6289/20000),(586947/1000000)), ((223141/1000000),(548503/1000000)), ((120681/200000),(220/251)), ((69947/125000),(220/251)), ((730503/1000000),1), ((34079/250000),(5688/15625)), ((19347/125000),(160217/500000)), ((360297/500000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(239311/500000)⟩, ⟨7,5,true,(488973/1000000)⟩, ⟨7,12,true,(19347/125000)⟩, ⟨8,11,true,(34079/250000)⟩, ⟨9,13,true,(360297/500000)⟩, ⟨10,4,true,(83919/125000)⟩, ⟨10,12,false,(160217/500000)⟩, ⟨11,2,false,(835243/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((268387/1000000),(555561/1000000)), ((19347/125000),(234583/500000)), ((510591/1000000),(298401/500000)), ((27141/62500),(700783/1000000)), ((84777/125000),(800789/1000000)), ((488973/1000000),(434627/500000)), ((6289/20000),(586947/1000000)), ((223141/1000000),(548503/1000000)), ((120681/200000),(220/251)), ((69947/125000),(220/251)), ((47367/62500),1), ((34079/250000),(5688/15625)), ((19347/125000),(277349/1000000)), ((360297/500000),1)]
def cutGroup2 : List Cut := [⟨11,10,true,(738499/1000000)⟩, ⟨12,2,false,(104219/125000)⟩, ⟨12,10,true,(47367/62500)⟩, ⟨13,2,false,(121989/200000)⟩, ⟨13,4,false,(800789/1000000)⟩, ⟨14,4,true,(84777/125000)⟩, ⟨14,12,false,(277349/1000000)⟩, ⟨15,2,false,(298401/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((268387/1000000),(555561/1000000)), ((19347/125000),(667/1600)), ((510591/1000000),(298401/500000)), ((27141/62500),(265793/500000)), ((84777/125000),(153663/200000)), ((488973/1000000),(375899/500000)), ((6289/20000),(586947/1000000)), ((223269/1000000),(548503/1000000)), ((120681/200000),(220/251)), ((69947/125000),(220/251)), ((47367/62500),1), ((34079/250000),(158073/500000)), ((19347/125000),(32541/125000)), ((360297/500000),(489169/500000))]
def cutGroup3 : List Cut := [⟨15,4,false,(153663/200000)⟩, ⟨15,5,false,(375899/500000)⟩, ⟨16,3,false,(265793/500000)⟩, ⟨16,12,false,(32541/125000)⟩, ⟨16,13,false,(489169/500000)⟩, ⟨17,1,false,(667/1600)⟩, ⟨17,7,true,(223269/1000000)⟩, ⟨18,11,false,(158073/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((268387/1000000),(131531/250000)), ((19347/125000),(667/1600)), ((510591/1000000),(298401/500000)), ((27141/62500),(265793/500000)), ((84777/125000),(153663/200000)), ((494061/1000000),(375899/500000)), ((6289/20000),(266159/500000)), ((223269/1000000),(2027/4000)), ((120681/200000),(393807/500000)), ((69947/125000),(731929/1000000)), ((47367/62500),1), ((34079/250000),(158073/500000)), ((19347/125000),(32541/125000)), ((360297/500000),(489169/500000))]
def cutGroup4 : List Cut := [⟨19,7,false,(520669/1000000)⟩, ⟨20,0,false,(131531/250000)⟩, ⟨20,5,true,(494061/1000000)⟩, ⟨21,8,false,(393807/500000)⟩, ⟨22,9,false,(731929/1000000)⟩, ⟨23,7,false,(2027/4000)⟩, ⟨24,6,false,(108073/200000)⟩, ⟨25,6,false,(266159/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨26,7,true,(282787/1000000)⟩, ⟨27,7,false,(126497/250000)⟩, ⟨28,7,true,(291083/1000000)⟩, ⟨29,6,false,(5017/10000)⟩, ⟨30,8,true,(697389/1000000)⟩, ⟨31,6,true,(97451/250000)⟩, ⟨32,9,true,(154059/250000)⟩, ⟨33,7,false,(87173/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state114, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state114, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor34.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor34 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  exact coordinate_false p hbox hs hstate114


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc  hEHP hEHQ hAPR hBFP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmppmpp
