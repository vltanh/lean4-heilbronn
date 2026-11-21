module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmpp

/-! The scalar contradiction of the AB/EF route BoundsRpmmppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRpmmppmmm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (4,6,9) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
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
  have hf16 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,9,2) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,3) true) :: tb17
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
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (4,8,9), false, (44601930313/63001000000)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,8), false, (1329069793/2761000000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,8,9), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (171962279149/302500000000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,7), false, (48400/63001)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (71975803/125500000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,8,9), true, (93/1000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((44601930313/63001000000))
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
    cap_seed hs (4,5,8) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1329069793/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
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
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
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
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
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
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 4 9 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (9,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.2
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 46, 75, 51, 12], ⟨areaIndex (0,2,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 1, [59, 50, 56, 55, 12], ⟨areaIndex (2,3,5), true, (29603/250000)⟩⟩, ⟨.polynomial 2, [58, 53, 57, 54, 9], ⟨areaIndex (2,3,4), true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [57, 47, 54, 53, 12], ⟨areaIndex (2,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [45, 38, 43, 40, 7], ⟨areaIndex (3,4,6), true, (11851/125000)⟩⟩, ⟨.polynomial 5, [2, 36, 56, 47, 18], ⟨areaIndex (3,4,9), true, (73633/250000)⟩⟩, ⟨.polynomial 6, [59, 31, 57, 36, 7], ⟨areaIndex (2,4,7), true, (180709/1000000)⟩⟩, ⟨.polynomial 7, [48, 32, 1, 37, 8], ⟨areaIndex (3,4,7), true, (29041/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,7), true, (29041/250000)⟩, ⟨areaIndex (2,4,7), true, (180709/1000000)⟩, ⟨areaIndex (3,4,9), true, (73633/250000)⟩, ⟨areaIndex (3,4,6), true, (11851/125000)⟩, ⟨areaIndex (2,4,6), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (103239/1000000)⟩, ⟨areaIndex (2,3,5), true, (29603/250000)⟩, ⟨areaIndex (0,2,9), true, (103239/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 40, 77, 45, 14], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩, ⟨.polynomial 9, [7, 40, 58, 51, 22], ⟨areaIndex (3,5,9), true, (32193/250000)⟩⟩, ⟨.polynomial 10, [48, 42, 47, 43, 16], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 11, [86, 40, 72, 64, 19], ⟨areaIndex (0,4,1), true, (115077/1000000)⟩⟩, ⟨.polynomial 12, [11, 41, 73, 63, 27], ⟨areaIndex (2,1,9), true, (55607/500000)⟩⟩, ⟨.polynomial 13, [63, 78, 57, 82, 62, 81, 33], ⟨areaIndex (5,6,9), true, (112813/1000000)⟩⟩, ⟨.polynomial 14, [43, 88, 1, 82, 65, 77, 26], ⟨areaIndex (0,6,9), true, (719/6250)⟩⟩, ⟨.polynomial 15, [57, 78, 48, 86, 53, 83, 20], ⟨areaIndex (0,5,6), true, (104239/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,6), true, (104239/1000000)⟩, ⟨areaIndex (0,6,9), true, (719/6250)⟩, ⟨areaIndex (5,6,9), true, (112813/1000000)⟩, ⟨areaIndex (2,1,9), true, (55607/500000)⟩, ⟨areaIndex (0,4,1), true, (115077/1000000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (3,5,9), true, (32193/250000)⟩, ⟨areaIndex (0,5,7), true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [83, 6, 41, 88, 81, 53, 22], ⟨areaIndex (0,7,9), true, (134461/1000000)⟩⟩, ⟨.polynomial 17, [47, 7, 42, 55, 46, 54, 23], ⟨areaIndex (1,7,9), true, (134461/1000000)⟩⟩, ⟨.polynomial 18, [49, 75, 67, 10, 69, 55, 31], ⟨areaIndex (3,7,9), true, (38261/250000)⟩⟩, ⟨.polynomial 19, [16, 42, 70, 56, 74, 51, 23], ⟨areaIndex (2,5,7), true, (477/4000)⟩⟩, ⟨.polynomial 20, [91, 88, 15], ⟨areaIndex (0,3,4), true, (35101/125000)⟩⟩, ⟨.polynomial 21, [92, 6, 55], ⟨areaIndex (0,3,9), true, (3763/12500)⟩⟩, ⟨.polynomial 22, [89, 13, 54], ⟨areaIndex (0,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 23, [90, 6, 48], ⟨areaIndex (0,4,9), true, (320461/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,9), true, (320461/1000000)⟩, ⟨areaIndex (0,4,5), true, (59931/200000)⟩, ⟨areaIndex (0,3,9), true, (3763/12500)⟩, ⟨areaIndex (0,3,4), true, (35101/125000)⟩, ⟨areaIndex (2,5,7), true, (477/4000)⟩, ⟨areaIndex (3,7,9), true, (38261/250000)⟩, ⟨areaIndex (1,7,9), true, (134461/1000000)⟩, ⟨areaIndex (0,7,9), true, (134461/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [17, 4, 56], ⟨areaIndex (2,4,5), true, (392959/1000000)⟩⟩, ⟨.polynomial 25, [18, 36, 50], ⟨areaIndex (2,7,9), false, (301393/500000)⟩⟩, ⟨.polynomial 26, [76, 70, 12], ⟨areaIndex (2,5,9), true, (298813/1000000)⟩⟩, ⟨.polynomial 27, [19, 64, 59], ⟨areaIndex (3,4,5), true, (75541/250000)⟩⟩, ⟨.polynomial 28, [20, 9, 53], ⟨areaIndex (3,4,9), true, (11319/31250)⟩⟩, ⟨.polynomial 29, [61, 59, 18], ⟨areaIndex (4,5,1), true, (59931/200000)⟩⟩, ⟨.polynomial 30, [60, 55, 12], ⟨areaIndex (4,1,9), true, (320461/1000000)⟩⟩, ⟨.polynomial 31, [4, 50], ⟨areaIndex (0,5,9), true, (97267/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,5,9), true, (97267/1000000)⟩, ⟨areaIndex (4,1,9), true, (320461/1000000)⟩, ⟨areaIndex (4,5,1), true, (59931/200000)⟩, ⟨areaIndex (3,4,9), true, (11319/31250)⟩, ⟨areaIndex (3,4,5), true, (75541/250000)⟩, ⟨areaIndex (2,5,9), true, (298813/1000000)⟩, ⟨areaIndex (2,7,9), false, (301393/500000)⟩, ⟨areaIndex (2,4,5), true, (392959/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [7, 34], ⟨areaIndex (2,5,8), true, (52013/250000)⟩⟩, ⟨.polynomial 33, [30], ⟨areaIndex (2,3,1), true, (103239/1000000)⟩⟩, ⟨.polynomial 34, [4], ⟨areaIndex (3,4,1), false, (140069/200000)⟩⟩, ⟨.polynomial 35, [7], ⟨areaIndex (3,5,1), false, (174459/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [56, 32, 104, 110, 98, 83, 66], ⟨areaIndex (1,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [56, 87, 21, 111, 16, 34, 9], ⟨areaIndex (3,4,6), true, (153983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [57, 88, 22, 112, 108, 95, 75], ⟨areaIndex (3,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [56, 1, 107, 110, 103, 77, 9], ⟨areaIndex (5,1,6), true, (152619/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,1,6), true, (152619/1000000)⟩, ⟨areaIndex (3,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,4,6), true, (153983/1000000)⟩, ⟨areaIndex (1,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,5,1), false, (174459/250000)⟩, ⟨areaIndex (3,4,1), false, (140069/200000)⟩, ⟨areaIndex (2,3,1), true, (103239/1000000)⟩, ⟨areaIndex (2,5,8), true, (52013/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [57, 2, 108, 111, 101, 75, 9], ⟨areaIndex (1,6,9), true, (34703/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [57, 2, 101, 112, 107, 81, 67], ⟨areaIndex (4,6,8), true, (24317/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [56, 63, 27, 101, 119, 98, 97], ⟨areaIndex (2,3,6), true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [54, 70, 87, 39, 118, 31, 104], ⟨areaIndex (0,1,6), true, (47671/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [55, 69, 87, 37, 64, 62], ⟨areaIndex (0,2,7), false, (148193/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [56, 70, 88, 38, 120, 33, 106], ⟨areaIndex (0,1,7), true, (100027/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, false⟩, [57, 71, 89, 39, 58, 54], ⟨areaIndex (2,1,7), false, (179997/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [57, 7, 95, 97, 44, 19, 88], ⟨areaIndex (3,4,6), true, (160867/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,6), true, (160867/1000000)⟩, ⟨areaIndex (2,1,7), false, (179997/250000)⟩, ⟨areaIndex (0,1,7), true, (100027/1000000)⟩, ⟨areaIndex (0,2,7), false, (148193/250000)⟩, ⟨areaIndex (0,1,6), true, (47671/500000)⟩, ⟨areaIndex (2,3,6), true, (22547/200000)⟩, ⟨areaIndex (4,6,8), true, (24317/200000)⟩, ⟨areaIndex (1,6,9), true, (34703/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [1, 11, 93, 96, 21, 72, 71], ⟨areaIndex (5,6,9), true, (507/4000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [23, 71, 93, 94, 42, 100], ⟨areaIndex (2,4,6), true, (134953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [56, 82, 87, 42, 122, 27], ⟨areaIndex (0,5,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [57, 83, 88, 43, 29, 27, 19], ⟨areaIndex (0,7,9), true, (83127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [58, 84, 89, 44, 9, 2, 102], ⟨areaIndex (2,6,7), true, (102967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [59, 85, 90, 45, 108, 104, 26], ⟨areaIndex (2,7,9), true, (87513/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [60, 86, 91, 46, 19, 18], ⟨areaIndex (3,1,7), false, (14667/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [61, 87, 92, 47, 93, 25], ⟨areaIndex (5,1,7), true, (1828/15625)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,1,7), true, (1828/15625)⟩, ⟨areaIndex (3,1,7), false, (14667/25000)⟩, ⟨areaIndex (2,7,9), true, (87513/250000)⟩, ⟨areaIndex (2,6,7), true, (102967/1000000)⟩, ⟨areaIndex (0,7,9), true, (83127/500000)⟩, ⟨areaIndex (0,5,7), true, (1828/15625)⟩, ⟨areaIndex (2,4,6), true, (134953/1000000)⟩, ⟨areaIndex (5,6,9), true, (507/4000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [62, 88, 93, 48, 91, 25, 80], ⟨areaIndex (1,7,9), true, (31961/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [63, 89, 94, 49, 91, 84, 8], ⟨areaIndex (6,7,9), true, (16233/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 21, 19, 94, 135, 133, 131], ⟨areaIndex (0,2,6), true, (30621/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [60, 2, 84, 89, 127, 15, 44], ⟨areaIndex (0,6,7), true, (96939/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [61, 3, 85, 90, 57, 26, 115], ⟨areaIndex (2,3,7), true, (131637/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, false⟩, [62, 4, 86, 91, 73, 69], ⟨areaIndex (2,1,7), false, (137021/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [63, 5, 87, 92, 73, 49], ⟨areaIndex (2,7,9), false, (115057/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [64, 6, 88, 93, 104, 34], ⟨areaIndex (3,4,7), true, (127099/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,7), true, (127099/1000000)⟩, ⟨areaIndex (2,7,9), false, (115057/200000)⟩, ⟨areaIndex (2,1,7), false, (137021/200000)⟩, ⟨areaIndex (2,3,7), true, (131637/1000000)⟩, ⟨areaIndex (0,6,7), true, (96939/1000000)⟩, ⟨areaIndex (0,2,6), true, (30621/250000)⟩, ⟨areaIndex (6,7,9), true, (16233/125000)⟩, ⟨areaIndex (1,7,9), true, (31961/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [5, 132, 14], ⟨areaIndex (0,2,4), true, (350437/1000000)⟩⟩, ⟨.polynomial 37, [6, 5, 12], ⟨areaIndex (0,2,7), true, (32239/100000)⟩⟩, ⟨.polynomial 38, [137, 134, 18], ⟨areaIndex (0,3,4), true, (346867/1000000)⟩⟩, ⟨.polynomial 39, [138, 7, 28], ⟨areaIndex (0,3,7), true, (38501/125000)⟩⟩, ⟨.polynomial 40, [135, 17, 100], ⟨areaIndex (0,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 41, [137, 128, 27], ⟨areaIndex (0,4,8), true, (61517/200000)⟩⟩, ⟨.polynomial 42, [137, 18, 95], ⟨areaIndex (0,4,9), true, (176127/500000)⟩⟩, ⟨.polynomial 43, [28, 115, 105], ⟨areaIndex (2,3,9), true, (59747/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,3,9), true, (59747/200000)⟩, ⟨areaIndex (0,4,9), true, (176127/500000)⟩, ⟨areaIndex (0,4,8), true, (61517/200000)⟩, ⟨areaIndex (0,4,5), true, (18937/62500)⟩, ⟨areaIndex (0,3,7), true, (38501/125000)⟩, ⟨areaIndex (0,3,4), true, (346867/1000000)⟩, ⟨areaIndex (0,2,7), true, (32239/100000)⟩, ⟨areaIndex (0,2,4), true, (350437/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [122, 116, 23], ⟨areaIndex (2,5,9), true, (1251/4000)⟩⟩, ⟨.polynomial 45, [121, 20, 36], ⟨areaIndex (2,1,7), true, (78509/250000)⟩⟩, ⟨.polynomial 46, [10, 111, 106], ⟨areaIndex (3,4,5), true, (313099/1000000)⟩⟩, ⟨.polynomial 47, [11, 56, 100], ⟨areaIndex (3,4,9), true, (373143/1000000)⟩⟩, ⟨.polynomial 48, [112, 37, 39], ⟨areaIndex (3,1,7), true, (164569/500000)⟩⟩, ⟨.polynomial 49, [113, 111, 36], ⟨areaIndex (3,1,9), true, (81203/250000)⟩⟩, ⟨.polynomial 50, [110, 108, 22], ⟨areaIndex (4,5,1), true, (18937/62500)⟩⟩, ⟨.polynomial 51, [109, 104, 22], ⟨areaIndex (4,1,9), true, (69161/200000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,1,9), true, (69161/200000)⟩, ⟨areaIndex (4,5,1), true, (18937/62500)⟩, ⟨areaIndex (3,1,9), true, (81203/250000)⟩, ⟨areaIndex (3,1,7), true, (164569/500000)⟩, ⟨areaIndex (3,4,9), true, (373143/1000000)⟩, ⟨areaIndex (3,4,5), true, (313099/1000000)⟩, ⟨areaIndex (2,1,7), true, (78509/250000)⟩, ⟨areaIndex (2,5,9), true, (1251/4000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [108, 105, 22], ⟨areaIndex (4,6,9), true, (39483/125000)⟩⟩, ⟨.polynomial 0, [16, 68, 156, 132, 93], ⟨areaIndex (0,2,9), true, (118101/1000000)⟩⟩, ⟨.polynomial 2, [138, 133, 10, 134, 89], ⟨areaIndex (2,3,4), true, (105333/1000000)⟩⟩, ⟨.polynomial 53, [76, 127, 134, 30, 20], ⟨areaIndex (2,4,6), true, (38357/250000)⟩⟩, ⟨.polynomial 7, [125, 109, 8, 114, 85], ⟨areaIndex (3,4,7), true, (64433/500000)⟩⟩, ⟨.polynomial 11, [160, 5, 146, 138, 93], ⟨areaIndex (0,4,1), true, (63003/500000)⟩⟩, ⟨.polynomial 12, [4, 6, 147, 137, 101], ⟨areaIndex (2,1,9), true, (62777/500000)⟩⟩, ⟨.polynomial 13, [137, 16, 131, 18, 14, 155, 107], ⟨areaIndex (5,6,9), true, (130469/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (5,6,9), true, (130469/1000000)⟩, ⟨areaIndex (2,1,9), true, (62777/500000)⟩, ⟨areaIndex (0,4,1), true, (63003/500000)⟩, ⟨areaIndex (3,4,7), true, (64433/500000)⟩, ⟨areaIndex (2,4,6), true, (38357/250000)⟩, ⟨areaIndex (2,3,4), true, (105333/1000000)⟩, ⟨areaIndex (0,2,9), true, (118101/1000000)⟩, ⟨areaIndex (4,6,9), true, (39483/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [13, 44, 9, 159, 126, 156, 53], ⟨areaIndex (0,5,6), true, (69609/500000)⟩⟩, ⟨.polynomial 54, [9, 160, 11, 157, 13, 45, 54], ⟨areaIndex (0,6,9), true, (2797/20000)⟩⟩, ⟨.polynomial 55, [158, 57, 149, 65, 20, 140, 109], ⟨areaIndex (4,6,8), true, (61231/500000)⟩⟩, ⟨.polynomial 18, [122, 30, 18, 6, 142, 128, 104], ⟨areaIndex (3,7,9), true, (169691/1000000)⟩⟩, ⟨.polynomial 56, [164, 117, 129, 21, 24, 123, 96], ⟨areaIndex (0,5,7), true, (24037/200000)⟩⟩, ⟨.polynomial 57, [131, 118, 16, 124, 130, 13, 97], ⟨areaIndex (5,1,7), true, (30453/250000)⟩⟩, ⟨.polynomial 58, [35, 162, 10], ⟨areaIndex (0,2,4), true, (23057/62500)⟩⟩, ⟨.polynomial 21, [166, 5, 129], ⟨areaIndex (0,3,9), true, (6517/20000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,3,9), true, (6517/20000)⟩, ⟨areaIndex (0,2,4), true, (23057/62500)⟩, ⟨areaIndex (5,1,7), true, (30453/250000)⟩, ⟨areaIndex (0,5,7), true, (24037/200000)⟩, ⟨areaIndex (3,7,9), true, (169691/1000000)⟩, ⟨areaIndex (4,6,8), true, (61231/500000)⟩, ⟨areaIndex (0,6,9), true, (2797/20000)⟩, ⟨areaIndex (0,5,6), true, (69609/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [163, 3, 128], ⟨areaIndex (0,4,5), true, (61237/200000)⟩⟩, ⟨.polynomial 59, [165, 156, 6], ⟨areaIndex (0,4,8), true, (154231/500000)⟩⟩, ⟨.polynomial 26, [148, 142, 10], ⟨areaIndex (2,5,9), true, (316469/1000000)⟩⟩, ⟨.polynomial 27, [14, 136, 131], ⟨areaIndex (3,4,5), true, (157433/500000)⟩⟩, ⟨.polynomial 28, [15, 8, 125], ⟨areaIndex (3,4,9), true, (391557/1000000)⟩⟩, ⟨.polynomial 29, [133, 131, 7], ⟨areaIndex (4,5,1), true, (76953/250000)⟩⟩, ⟨.polynomial 60, [4, 122], ⟨areaIndex (2,4,8), true, (12551/125000)⟩⟩, ⟨.polynomial 31, [4, 122], ⟨areaIndex (0,5,9), true, (51507/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,9), true, (51507/500000)⟩, ⟨areaIndex (2,4,8), true, (12551/125000)⟩, ⟨areaIndex (4,5,1), true, (76953/250000)⟩, ⟨areaIndex (3,4,9), true, (391557/1000000)⟩, ⟨areaIndex (3,4,5), true, (157433/500000)⟩, ⟨areaIndex (2,5,9), true, (316469/1000000)⟩, ⟨areaIndex (0,4,8), true, (154231/500000)⟩, ⟨areaIndex (0,4,5), true, (61237/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [38, 41], ⟨areaIndex (0,2,9), true, (141093/1000000)⟩⟩, ⟨.polynomial 62, [24, 106], ⟨areaIndex (4,1,6), true, (27629/200000)⟩⟩, ⟨.polynomial 63, [25, 106], ⟨areaIndex (6,8,9), true, (97273/1000000)⟩⟩, ⟨.polynomial 33, [24], ⟨areaIndex (2,3,1), true, (105333/1000000)⟩⟩, ⟨.polynomial 34, [6], ⟨areaIndex (3,4,1), false, (173047/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [129, 25, 177, 50, 63, 35, 139], ⟨areaIndex (1,6,7), true, (62177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [129, 160, 21, 51, 43, 27, 10], ⟨areaIndex (3,4,6), true, (87541/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [130, 161, 22, 52, 43, 50, 148], ⟨areaIndex (3,6,7), true, (64887/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,6,7), true, (64887/500000)⟩, ⟨areaIndex (3,4,6), true, (87541/500000)⟩, ⟨areaIndex (1,6,7), true, (62177/500000)⟩, ⟨areaIndex (3,4,1), false, (173047/250000)⟩, ⟨areaIndex (2,3,1), true, (105333/1000000)⟩, ⟨areaIndex (6,8,9), true, (97273/1000000)⟩, ⟨areaIndex (4,1,6), true, (27629/200000)⟩, ⟨areaIndex (0,2,9), true, (141093/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [67, 59, 52, 53, 14, 9, 138], ⟨areaIndex (4,6,8), true, (65819/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [130, 2, 181, 184, 174, 35, 33], ⟨areaIndex (1,6,9), true, (18337/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [128, 7, 24, 173, 191, 170, 42], ⟨areaIndex (2,3,6), true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [126, 34, 159, 31, 190, 29, 176], ⟨areaIndex (0,1,6), true, (48251/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [127, 141, 62, 109, 191, 30, 177], ⟨areaIndex (0,1,7), true, (106181/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [55, 7, 64, 165, 18, 141, 140], ⟨areaIndex (5,6,9), true, (66781/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [124, 150, 155, 33, 22, 47, 14], ⟨areaIndex (0,7,9), true, (179289/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [125, 151, 156, 34, 4, 35, 169], ⟨areaIndex (2,6,7), true, (10629/100000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,6,7), true, (10629/100000)⟩, ⟨areaIndex (0,7,9), true, (179289/1000000)⟩, ⟨areaIndex (5,6,9), true, (66781/500000)⟩, ⟨areaIndex (0,1,7), true, (106181/1000000)⟩, ⟨areaIndex (0,1,6), true, (48251/500000)⟩, ⟨areaIndex (2,3,6), true, (114829/1000000)⟩, ⟨areaIndex (1,6,9), true, (18337/125000)⟩, ⟨areaIndex (4,6,8), true, (65819/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [126, 152, 157, 35, 48, 171, 21], ⟨areaIndex (2,7,9), true, (36657/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [127, 153, 158, 36, 43, 41, 145], ⟨areaIndex (1,7,9), true, (85651/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [128, 154, 159, 37, 156, 41, 4], ⟨areaIndex (6,7,9), true, (13809/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 17, 159, 12, 200, 28, 198], ⟨areaIndex (0,2,6), true, (13007/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [125, 2, 149, 154, 192, 8, 34], ⟨areaIndex (0,6,7), true, (20227/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [126, 3, 150, 155, 42, 17, 53], ⟨areaIndex (2,3,7), true, (68291/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [127, 4, 151, 156, 137, 39], ⟨areaIndex (2,7,9), false, (71621/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [128, 5, 152, 157, 168, 26], ⟨areaIndex (3,4,7), true, (131841/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,4,7), true, (131841/1000000)⟩, ⟨areaIndex (2,7,9), false, (71621/125000)⟩, ⟨areaIndex (2,3,7), true, (68291/500000)⟩, ⟨areaIndex (0,6,7), true, (20227/200000)⟩, ⟨areaIndex (0,2,6), true, (13007/100000)⟩, ⟨areaIndex (6,7,9), true, (13809/100000)⟩, ⟨areaIndex (1,7,9), true, (85651/500000)⟩, ⟨areaIndex (2,7,9), true, (36657/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [4, 3, 8], ⟨areaIndex (0,2,7), true, (67499/200000)⟩⟩, ⟨.polynomial 38, [200, 197, 18], ⟨areaIndex (0,3,4), true, (180541/500000)⟩⟩, ⟨.polynomial 39, [201, 5, 18], ⟨areaIndex (0,3,7), true, (323909/1000000)⟩⟩, ⟨.polynomial 41, [199, 190, 18], ⟨areaIndex (0,4,8), true, (158819/500000)⟩⟩, ⟨.polynomial 42, [199, 13, 157], ⟨areaIndex (0,4,9), true, (365289/1000000)⟩⟩, ⟨.polynomial 43, [18, 177, 167], ⟨areaIndex (2,3,9), true, (300829/1000000)⟩⟩, ⟨.polynomial 44, [184, 178, 16], ⟨areaIndex (2,5,9), true, (159781/500000)⟩⟩, ⟨.polynomial 45, [183, 15, 25], ⟨areaIndex (2,1,7), true, (80911/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,1,7), true, (80911/250000)⟩, ⟨areaIndex (2,5,9), true, (159781/500000)⟩, ⟨areaIndex (2,3,9), true, (300829/1000000)⟩, ⟨areaIndex (0,4,9), true, (365289/1000000)⟩, ⟨areaIndex (0,4,8), true, (158819/500000)⟩, ⟨areaIndex (0,3,7), true, (323909/1000000)⟩, ⟨areaIndex (0,3,4), true, (180541/500000)⟩, ⟨areaIndex (0,2,7), true, (67499/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [8, 173, 168], ⟨areaIndex (3,4,5), true, (317841/1000000)⟩⟩, ⟨.polynomial 47, [9, 45, 162], ⟨areaIndex (3,4,9), true, (98633/250000)⟩⟩, ⟨.polynomial 48, [174, 26, 28], ⟨areaIndex (3,1,7), true, (43391/125000)⟩⟩, ⟨.polynomial 49, [175, 173, 25], ⟨areaIndex (3,1,9), true, (41587/125000)⟩⟩, ⟨.polynomial 51, [170, 165, 18], ⟨areaIndex (4,1,9), true, (178651/500000)⟩⟩, ⟨.polynomial 52, [169, 166, 18], ⟨areaIndex (4,6,9), true, (32409/100000)⟩⟩, ⟨.polynomial 2, [198, 193, 8, 39, 149], ⟨areaIndex (2,3,4), true, (54049/500000)⟩⟩, ⟨.polynomial 53, [136, 187, 194, 23, 16], ⟨areaIndex (2,4,6), true, (158073/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,4,6), true, (158073/1000000)⟩, ⟨areaIndex (2,3,4), true, (54049/500000)⟩, ⟨areaIndex (4,6,9), true, (32409/100000)⟩, ⟨areaIndex (4,1,9), true, (178651/500000)⟩, ⟨areaIndex (3,1,9), true, (41587/125000)⟩, ⟨areaIndex (3,1,7), true, (43391/125000)⟩, ⟨areaIndex (3,4,9), true, (98633/250000)⟩, ⟨areaIndex (3,4,5), true, (317841/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 7, [185, 169, 6, 174, 145], ⟨areaIndex (3,4,7), true, (66161/500000)⟩⟩, ⟨.polynomial 11, [220, 4, 206, 198, 153], ⟨areaIndex (0,4,1), true, (127887/1000000)⟩⟩, ⟨.polynomial 12, [41, 5, 207, 197, 161], ⟨areaIndex (2,1,9), true, (428/3125)⟩⟩, ⟨.polynomial 13, [197, 14, 191, 50, 12, 215, 167], ⟨areaIndex (5,6,9), true, (66787/500000)⟩⟩, ⟨.polynomial 15, [11, 32, 46, 219, 186, 216, 39], ⟨areaIndex (0,5,6), true, (35673/250000)⟩⟩, ⟨.polynomial 54, [8, 220, 9, 217, 11, 33, 40], ⟨areaIndex (0,6,9), true, (147709/1000000)⟩⟩, ⟨.polynomial 18, [181, 24, 15, 5, 201, 187, 163], ⟨areaIndex (3,7,9), true, (17323/100000)⟩⟩, ⟨.polynomial 57, [189, 176, 12, 182, 188, 10, 155], ⟨areaIndex (5,1,7), true, (125079/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (5,1,7), true, (125079/1000000)⟩, ⟨areaIndex (3,7,9), true, (17323/100000)⟩, ⟨areaIndex (0,6,9), true, (147709/1000000)⟩, ⟨areaIndex (0,5,6), true, (35673/250000)⟩, ⟨areaIndex (5,6,9), true, (66787/500000)⟩, ⟨areaIndex (2,1,9), true, (428/3125)⟩, ⟨areaIndex (0,4,1), true, (127887/1000000)⟩, ⟨areaIndex (3,4,7), true, (66161/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [202, 196, 4], ⟨areaIndex (2,5,9), true, (159787/500000)⟩⟩, ⟨.polynomial 27, [8, 190, 185], ⟨areaIndex (3,4,5), true, (159161/500000)⟩⟩, ⟨.polynomial 28, [9, 3, 179], ⟨areaIndex (3,4,9), true, (49819/125000)⟩⟩, ⟨.polynomial 29, [187, 185, 3], ⟨areaIndex (4,5,1), true, (311079/1000000)⟩⟩, ⟨.polynomial 60, [24, 176], ⟨areaIndex (2,4,8), true, (20679/200000)⟩⟩, ⟨.polynomial 61, [28, 30], ⟨areaIndex (0,2,9), true, (37117/250000)⟩⟩, ⟨.polynomial 63, [16, 158], ⟨areaIndex (6,8,9), true, (99807/1000000)⟩⟩, ⟨.polynomial 33, [16], ⟨areaIndex (2,3,1), true, (54049/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,3,1), true, (54049/500000)⟩, ⟨areaIndex (6,8,9), true, (99807/1000000)⟩, ⟨areaIndex (0,2,9), true, (37117/250000)⟩, ⟨areaIndex (2,4,8), true, (20679/200000)⟩, ⟨areaIndex (4,5,1), true, (311079/1000000)⟩, ⟨areaIndex (3,4,9), true, (49819/125000)⟩, ⟨areaIndex (3,4,5), true, (159161/500000)⟩, ⟨areaIndex (2,5,9), true, (159787/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [4], ⟨areaIndex (3,4,1), false, (688921/1000000)⟩⟩, ⟨.polynomial 35, [7], ⟨areaIndex (3,5,1), false, (340839/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [182, 18, 230, 38, 45, 26, 192], ⟨areaIndex (1,6,7), true, (63553/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [182, 213, 14, 39, 33, 20, 9], ⟨areaIndex (3,4,6), true, (2841/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [183, 214, 15, 40, 33, 38, 201], ⟨areaIndex (3,6,7), true, (26627/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [120, 45, 40, 41, 33, 8, 191], ⟨areaIndex (4,6,8), true, (135053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [183, 2, 234, 237, 227, 26, 25], ⟨areaIndex (1,6,9), true, (37211/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [181, 8, 17, 226, 244, 223, 33], ⟨areaIndex (2,3,6), true, (115051/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,3,6), true, (115051/1000000)⟩, ⟨areaIndex (1,6,9), true, (37211/250000)⟩, ⟨areaIndex (4,6,8), true, (135053/1000000)⟩, ⟨areaIndex (3,6,7), true, (26627/200000)⟩, ⟨areaIndex (3,4,6), true, (2841/15625)⟩, ⟨areaIndex (1,6,7), true, (63553/500000)⟩, ⟨areaIndex (3,5,1), false, (340839/500000)⟩, ⟨areaIndex (3,4,1), false, (688921/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [179, 26, 212, 24, 243, 22, 229], ⟨areaIndex (0,1,6), true, (96701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [180, 194, 48, 162, 244, 23, 230], ⟨areaIndex (0,1,7), true, (10759/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [108, 7, 50, 218, 17, 194, 193], ⟨areaIndex (5,6,9), true, (27007/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [177, 203, 208, 26, 3, 27, 221], ⟨areaIndex (2,6,7), true, (107077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [178, 204, 209, 27, 38, 223, 19], ⟨areaIndex (2,7,9), true, (73733/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [179, 205, 210, 28, 12, 11], ⟨areaIndex (3,1,7), false, (71993/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [180, 206, 211, 29, 34, 33, 198], ⟨areaIndex (1,7,9), true, (174433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [181, 207, 212, 30, 209, 33, 4], ⟨areaIndex (6,7,9), true, (70001/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (6,7,9), true, (70001/500000)⟩, ⟨areaIndex (1,7,9), true, (174433/1000000)⟩, ⟨areaIndex (3,1,7), false, (71993/125000)⟩, ⟨areaIndex (2,7,9), true, (73733/200000)⟩, ⟨areaIndex (2,6,7), true, (107077/1000000)⟩, ⟨areaIndex (5,6,9), true, (27007/200000)⟩, ⟨areaIndex (0,1,7), true, (10759/100000)⟩, ⟨areaIndex (0,1,6), true, (96701/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 13, 11, 212, 253, 251, 47], ⟨areaIndex (0,2,6), true, (132479/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [178, 2, 202, 207, 245, 8, 27], ⟨areaIndex (0,6,7), true, (102437/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [179, 3, 203, 208, 35, 18, 44], ⟨areaIndex (2,3,7), true, (69619/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [180, 4, 204, 209, 190, 32], ⟨areaIndex (2,7,9), false, (4569/8000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [181, 5, 205, 210, 221, 25], ⟨areaIndex (3,4,7), true, (132971/1000000)⟩⟩, ⟨.polynomial 37, [4, 3, 9], ⟨areaIndex (0,2,7), true, (341993/1000000)⟩⟩, ⟨.polynomial 39, [253, 4, 17], ⟨areaIndex (0,3,7), true, (82143/250000)⟩⟩, ⟨.polynomial 41, [251, 242, 17], ⟨areaIndex (0,4,8), true, (321053/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,8), true, (321053/1000000)⟩, ⟨areaIndex (0,3,7), true, (82143/250000)⟩, ⟨areaIndex (0,2,7), true, (341993/1000000)⟩, ⟨areaIndex (3,4,7), true, (132971/1000000)⟩, ⟨areaIndex (2,7,9), false, (4569/8000)⟩, ⟨areaIndex (2,3,7), true, (69619/500000)⟩, ⟨areaIndex (0,6,7), true, (102437/1000000)⟩, ⟨areaIndex (0,2,6), true, (132479/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [16, 228, 218], ⟨areaIndex (2,3,9), true, (301051/1000000)⟩⟩, ⟨.polynomial 44, [235, 229, 14], ⟨areaIndex (2,5,9), true, (64207/200000)⟩⟩, ⟨.polynomial 45, [234, 14, 23], ⟨areaIndex (2,1,7), true, (327183/1000000)⟩⟩, ⟨.polynomial 46, [6, 224, 219], ⟨areaIndex (3,4,5), true, (318971/1000000)⟩⟩, ⟨.polynomial 47, [7, 37, 213], ⟨areaIndex (3,4,9), true, (399201/1000000)⟩⟩, ⟨.polynomial 48, [225, 24, 26], ⟨areaIndex (3,1,7), true, (353241/1000000)⟩⟩, ⟨.polynomial 49, [226, 224, 23], ⟨areaIndex (3,1,9), true, (83711/250000)⟩⟩, ⟨.polynomial 51, [221, 216, 16], ⟨areaIndex (4,1,9), true, (360433/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,1,9), true, (360433/1000000)⟩, ⟨areaIndex (3,1,9), true, (83711/250000)⟩, ⟨areaIndex (3,1,7), true, (353241/1000000)⟩, ⟨areaIndex (3,4,9), true, (399201/1000000)⟩, ⟨areaIndex (3,4,5), true, (318971/1000000)⟩, ⟨areaIndex (2,1,7), true, (327183/1000000)⟩, ⟨areaIndex (2,5,9), true, (64207/200000)⟩, ⟨areaIndex (2,3,9), true, (301051/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 52, [220, 217, 16], ⟨areaIndex (4,6,9), true, (163001/500000)⟩⟩, ⟨.polynomial 2, [249, 244, 8, 36, 200], ⟨areaIndex (2,3,4), true, (109149/1000000)⟩⟩, ⟨.polynomial 53, [187, 238, 245, 22, 14], ⟨areaIndex (2,4,6), true, (7977/50000)⟩⟩, ⟨.polynomial 7, [236, 220, 6, 225, 196], ⟨areaIndex (3,4,7), true, (33269/250000)⟩⟩, ⟨.polynomial 11, [271, 4, 257, 249, 204], ⟨areaIndex (0,4,1), true, (128399/1000000)⟩⟩, ⟨.polynomial 12, [39, 5, 258, 248, 212], ⟨areaIndex (2,1,9), true, (140653/1000000)⟩⟩, ⟨.polynomial 15, [10, 29, 42, 269, 236, 266, 37], ⟨areaIndex (0,5,6), true, (7203/50000)⟩⟩, ⟨.polynomial 54, [7, 270, 8, 267, 10, 30, 38], ⟨areaIndex (0,6,9), true, (37473/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,6,9), true, (37473/250000)⟩, ⟨areaIndex (0,5,6), true, (7203/50000)⟩, ⟨areaIndex (2,1,9), true, (140653/1000000)⟩, ⟨areaIndex (0,4,1), true, (128399/1000000)⟩, ⟨areaIndex (3,4,7), true, (33269/250000)⟩, ⟨areaIndex (2,4,6), true, (7977/50000)⟩, ⟨areaIndex (2,3,4), true, (109149/1000000)⟩, ⟨areaIndex (4,6,9), true, (163001/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 18, [231, 21, 14, 4, 251, 237, 213], ⟨areaIndex (3,7,9), true, (87111/500000)⟩⟩, ⟨.polynomial 57, [239, 226, 11, 232, 238, 9, 205], ⟨areaIndex (5,1,7), true, (126103/1000000)⟩⟩, ⟨.polynomial 27, [6, 239, 234], ⟨areaIndex (3,4,5), true, (79769/250000)⟩⟩, ⟨.polynomial 28, [7, 2, 228], ⟨areaIndex (3,4,9), true, (200149/500000)⟩⟩, ⟨.polynomial 29, [236, 234, 2], ⟨areaIndex (4,5,1), true, (312103/1000000)⟩⟩, ⟨.polynomial 60, [21, 225], ⟨areaIndex (2,4,8), true, (52253/500000)⟩⟩, ⟨.polynomial 61, [24, 26], ⟨areaIndex (0,2,9), true, (151063/1000000)⟩⟩, ⟨.polynomial 63, [14, 207], ⟨areaIndex (6,8,9), true, (20079/200000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (6,8,9), true, (20079/200000)⟩, ⟨areaIndex (0,2,9), true, (151063/1000000)⟩, ⟨areaIndex (2,4,8), true, (52253/500000)⟩, ⟨areaIndex (4,5,1), true, (312103/1000000)⟩, ⟨areaIndex (3,4,9), true, (200149/500000)⟩, ⟨areaIndex (3,4,5), true, (79769/250000)⟩, ⟨areaIndex (5,1,7), true, (126103/1000000)⟩, ⟨areaIndex (3,7,9), true, (87111/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [14], ⟨areaIndex (2,3,1), true, (109149/1000000)⟩⟩, ⟨.polynomial 34, [4], ⟨areaIndex (3,4,1), false, (687897/1000000)⟩⟩, ⟨.polynomial 35, [7], ⟨areaIndex (3,5,1), false, (170231/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [231, 16, 279, 34, 41, 24, 241], ⟨areaIndex (1,6,7), true, (127937/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [232, 17, 280, 35, 273, 14, 20], ⟨areaIndex (1,6,9), true, (150769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [232, 263, 14, 36, 30, 34, 250], ⟨areaIndex (3,6,7), true, (33601/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [169, 42, 36, 37, 30, 8, 240], ⟨areaIndex (4,6,8), true, (136183/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [229, 7, 15, 274, 292, 271, 30], ⟨areaIndex (2,3,6), true, (4603/40000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,3,6), true, (4603/40000)⟩, ⟨areaIndex (4,6,8), true, (136183/1000000)⟩, ⟨areaIndex (3,6,7), true, (33601/250000)⟩, ⟨areaIndex (1,6,9), true, (150769/1000000)⟩, ⟨areaIndex (1,6,7), true, (127937/1000000)⟩, ⟨areaIndex (3,5,1), false, (170231/250000)⟩, ⟨areaIndex (3,4,1), false, (687897/1000000)⟩, ⟨areaIndex (2,3,1), true, (109149/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [227, 23, 260, 21, 291, 19, 277], ⟨areaIndex (0,1,6), true, (19351/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [228, 242, 44, 210, 292, 20, 278], ⟨areaIndex (0,1,7), true, (107889/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [156, 6, 46, 266, 32, 242, 241], ⟨areaIndex (5,6,9), true, (135583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [225, 251, 256, 23, 3, 24, 269], ⟨areaIndex (2,6,7), true, (53659/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [226, 252, 257, 24, 35, 271, 34], ⟨areaIndex (2,7,9), true, (184581/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [227, 253, 258, 25, 11, 10], ⟨areaIndex (3,1,7), false, (287569/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [228, 254, 259, 26, 31, 30, 246], ⟨areaIndex (1,7,9), true, (87643/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [229, 255, 260, 27, 257, 30, 4], ⟨areaIndex (6,7,9), true, (35123/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (6,7,9), true, (35123/250000)⟩, ⟨areaIndex (1,7,9), true, (87643/500000)⟩, ⟨areaIndex (3,1,7), false, (287569/500000)⟩, ⟨areaIndex (2,7,9), true, (184581/500000)⟩, ⟨areaIndex (2,6,7), true, (53659/500000)⟩, ⟨areaIndex (5,6,9), true, (135583/1000000)⟩, ⟨areaIndex (0,1,7), true, (107889/1000000)⟩, ⟨areaIndex (0,1,6), true, (19351/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 12, 10, 260, 301, 299, 42], ⟨areaIndex (0,2,6), true, (66631/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [226, 2, 250, 255, 293, 8, 25], ⟨areaIndex (0,6,7), true, (102799/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [227, 3, 251, 256, 32, 17, 41], ⟨areaIndex (2,3,7), true, (28031/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [228, 4, 252, 257, 238, 29], ⟨areaIndex (2,7,9), false, (17829/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [229, 5, 253, 258, 269, 24], ⟨areaIndex (3,4,7), true, (66627/500000)⟩⟩, ⟨.polynomial 37, [4, 3, 9], ⟨areaIndex (0,2,7), true, (343379/1000000)⟩⟩, ⟨.polynomial 39, [301, 4, 16], ⟨areaIndex (0,3,7), true, (330203/1000000)⟩⟩, ⟨.polynomial 41, [299, 290, 16], ⟨areaIndex (0,4,8), true, (322183/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,4,8), true, (322183/1000000)⟩, ⟨areaIndex (0,3,7), true, (330203/1000000)⟩, ⟨areaIndex (0,2,7), true, (343379/1000000)⟩, ⟨areaIndex (3,4,7), true, (66627/500000)⟩, ⟨areaIndex (2,7,9), false, (17829/31250)⟩, ⟨areaIndex (2,3,7), true, (28031/200000)⟩, ⟨areaIndex (0,6,7), true, (102799/1000000)⟩, ⟨areaIndex (0,2,6), true, (66631/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 43, [16, 276, 266], ⟨areaIndex (2,3,9), true, (12043/40000)⟩⟩, ⟨.polynomial 44, [283, 277, 14], ⟨areaIndex (2,5,9), true, (321583/1000000)⟩⟩, ⟨.polynomial 45, [282, 14, 22], ⟨areaIndex (2,1,7), true, (65651/200000)⟩⟩, ⟨.polynomial 46, [6, 272, 267], ⟨areaIndex (3,4,5), true, (159627/500000)⟩⟩, ⟨.polynomial 47, [7, 35, 261], ⟨areaIndex (3,4,9), true, (100119/250000)⟩⟩, ⟨.polynomial 48, [273, 23, 25], ⟨areaIndex (3,1,7), true, (355341/1000000)⟩⟩, ⟨.polynomial 49, [274, 272, 25], ⟨areaIndex (3,1,9), true, (336769/1000000)⟩⟩, ⟨.polynomial 51, [269, 264, 16], ⟨areaIndex (4,1,9), true, (180643/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,1,9), true, (180643/500000)⟩, ⟨areaIndex (3,1,9), true, (336769/1000000)⟩, ⟨areaIndex (3,1,7), true, (355341/1000000)⟩, ⟨areaIndex (3,4,9), true, (100119/250000)⟩, ⟨areaIndex (3,4,5), true, (159627/500000)⟩, ⟨areaIndex (2,1,7), true, (65651/200000)⟩, ⟨areaIndex (2,5,9), true, (321583/1000000)⟩, ⟨areaIndex (2,3,9), true, (12043/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 52, [268, 265, 16], ⟨areaIndex (4,6,9), true, (81623/250000)⟩⟩, ⟨.polynomial 2, [297, 292, 8, 35, 248], ⟨areaIndex (2,3,4), true, (54767/500000)⟩⟩, ⟨.polynomial 53, [235, 286, 293, 22, 14], ⟨areaIndex (2,4,6), true, (4/25)⟩⟩, ⟨.polynomial 7, [284, 268, 6, 273, 244], ⟨areaIndex (3,4,7), true, (66641/500000)⟩⟩, ⟨.polynomial 11, [319, 4, 305, 297, 252], ⟨areaIndex (0,4,1), true, (64269/500000)⟩⟩, ⟨.polynomial 12, [38, 5, 306, 296, 260], ⟨areaIndex (2,1,9), true, (141921/1000000)⟩⟩, ⟨.polynomial 15, [10, 29, 41, 317, 284, 314, 36], ⟨areaIndex (0,5,6), true, (144477/1000000)⟩⟩, ⟨.polynomial 54, [7, 318, 8, 315, 10, 30, 37], ⟨areaIndex (0,6,9), true, (150701/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,6,9), true, (150701/1000000)⟩, ⟨areaIndex (0,5,6), true, (144477/1000000)⟩, ⟨areaIndex (2,1,9), true, (141921/1000000)⟩, ⟨areaIndex (0,4,1), true, (64269/500000)⟩, ⟨areaIndex (3,4,7), true, (66641/500000)⟩, ⟨areaIndex (2,4,6), true, (4/25)⟩, ⟨areaIndex (2,3,4), true, (54767/500000)⟩, ⟨areaIndex (4,6,9), true, (81623/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 18, [279, 21, 14, 4, 299, 285, 261], ⟨areaIndex (3,7,9), true, (174547/1000000)⟩⟩, ⟨.polynomial 57, [287, 274, 11, 280, 286, 9, 253], ⟨areaIndex (5,1,7), true, (12643/100000)⟩⟩, ⟨.polynomial 27, [6, 287, 282], ⟨areaIndex (3,4,5), true, (159641/500000)⟩⟩, ⟨.polynomial 28, [7, 2, 276], ⟨areaIndex (3,4,9), true, (400829/1000000)⟩⟩, ⟨.polynomial 29, [284, 282, 2], ⟨areaIndex (4,5,1), true, (31243/100000)⟩⟩, ⟨.polynomial 60, [21, 273], ⟨areaIndex (2,4,8), true, (52437/500000)⟩⟩, ⟨.polynomial 61, [24, 26], ⟨areaIndex (0,2,9), true, (37969/250000)⟩⟩, ⟨.polynomial 63, [14, 255], ⟨areaIndex (6,8,9), true, (50273/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (6,8,9), true, (50273/500000)⟩, ⟨areaIndex (0,2,9), true, (37969/250000)⟩, ⟨areaIndex (2,4,8), true, (52437/500000)⟩, ⟨areaIndex (4,5,1), true, (31243/100000)⟩, ⟨areaIndex (3,4,9), true, (400829/1000000)⟩, ⟨areaIndex (3,4,5), true, (159641/500000)⟩, ⟨areaIndex (5,1,7), true, (12643/100000)⟩, ⟨areaIndex (3,7,9), true, (174547/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 33, [14], ⟨areaIndex (2,3,1), true, (54767/500000)⟩⟩, ⟨.polynomial 34, [4], ⟨areaIndex (3,4,1), false, (68757/100000)⟩⟩, ⟨.polynomial 35, [7], ⟨areaIndex (3,5,1), false, (340359/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [279, 16, 327, 34, 41, 24, 289], ⟨areaIndex (1,6,7), true, (801/6250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [280, 17, 328, 35, 321, 14, 20], ⟨areaIndex (1,6,9), true, (9463/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [280, 311, 14, 36, 30, 34, 298], ⟨areaIndex (3,6,7), true, (33711/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [217, 42, 36, 37, 30, 8, 288], ⟨areaIndex (4,6,8), true, (136551/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [277, 7, 15, 322, 340, 319, 30], ⟨areaIndex (2,3,6), true, (115077/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,3,6), true, (115077/1000000)⟩, ⟨areaIndex (4,6,8), true, (136551/1000000)⟩, ⟨areaIndex (3,6,7), true, (33711/250000)⟩, ⟨areaIndex (1,6,9), true, (9463/62500)⟩, ⟨areaIndex (1,6,7), true, (801/6250)⟩, ⟨areaIndex (3,5,1), false, (340359/500000)⟩, ⟨areaIndex (3,4,1), false, (68757/100000)⟩, ⟨areaIndex (2,3,1), true, (54767/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [275, 23, 308, 21, 339, 19, 325], ⟨areaIndex (0,1,6), true, (9677/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [276, 290, 44, 258, 340, 20, 326], ⟨areaIndex (0,1,7), true, (107967/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [204, 6, 46, 314, 32, 290, 289], ⟨areaIndex (5,6,9), true, (1697/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [273, 299, 304, 23, 3, 24, 317], ⟨areaIndex (2,6,7), true, (1678/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [274, 300, 305, 24, 35, 319, 34], ⟨areaIndex (2,7,9), true, (36931/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [275, 301, 306, 25, 11, 10], ⟨areaIndex (3,1,7), false, (574889/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [276, 302, 307, 26, 31, 30, 294], ⟨areaIndex (1,7,9), true, (35147/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [277, 303, 308, 27, 305, 30, 4], ⟨areaIndex (6,7,9), true, (35157/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (6,7,9), true, (35157/250000)⟩, ⟨areaIndex (1,7,9), true, (35147/200000)⟩, ⟨areaIndex (3,1,7), false, (574889/1000000)⟩, ⟨areaIndex (2,7,9), true, (36931/100000)⟩, ⟨areaIndex (2,6,7), true, (1678/15625)⟩, ⟨areaIndex (5,6,9), true, (1697/12500)⟩, ⟨areaIndex (0,1,7), true, (107967/1000000)⟩, ⟨areaIndex (0,1,6), true, (9677/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 12, 10, 308, 349, 347, 42], ⟨areaIndex (0,2,6), true, (133503/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [274, 2, 298, 303, 341, 8, 25], ⟨areaIndex (0,6,7), true, (25733/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [275, 3, 299, 304, 32, 17, 41], ⟨areaIndex (2,3,7), true, (70241/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [276, 4, 300, 305, 286, 29], ⟨areaIndex (2,7,9), false, (570323/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [277, 5, 301, 306, 317, 24], ⟨areaIndex (3,4,7), true, (133339/1000000)⟩⟩, ⟨.polynomial 37, [4, 3, 9], ⟨areaIndex (0,2,7), true, (343827/1000000)⟩⟩, ⟨.polynomial 39, [349, 4, 16], ⟨areaIndex (0,3,7), true, (41347/125000)⟩⟩, ⟨.polynomial 41, [347, 338, 16], ⟨areaIndex (0,4,8), true, (322551/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,4,8), true, (322551/1000000)⟩, ⟨areaIndex (0,3,7), true, (41347/125000)⟩, ⟨areaIndex (0,2,7), true, (343827/1000000)⟩, ⟨areaIndex (3,4,7), true, (133339/1000000)⟩, ⟨areaIndex (2,7,9), false, (570323/1000000)⟩, ⟨areaIndex (2,3,7), true, (70241/500000)⟩, ⟨areaIndex (0,6,7), true, (25733/250000)⟩, ⟨areaIndex (0,2,6), true, (133503/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 43, [16, 324, 314], ⟨areaIndex (2,3,9), true, (301077/1000000)⟩⟩, ⟨.polynomial 44, [331, 325, 14], ⟨areaIndex (2,5,9), true, (2011/6250)⟩⟩, ⟨.polynomial 45, [330, 14, 22], ⟨areaIndex (2,1,7), true, (41069/125000)⟩⟩, ⟨.polynomial 46, [6, 320, 315], ⟨areaIndex (3,4,5), true, (319339/1000000)⟩⟩, ⟨.polynomial 47, [7, 35, 309], ⟨areaIndex (3,4,9), true, (200443/500000)⟩⟩, ⟨.polynomial 48, [321, 23, 25], ⟨areaIndex (3,1,7), true, (89001/250000)⟩⟩, ⟨.polynomial 49, [322, 320, 25], ⟨areaIndex (3,1,9), true, (5272/15625)⟩⟩, ⟨.polynomial 51, [317, 312, 16], ⟨areaIndex (4,1,9), true, (72347/200000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,1,9), true, (72347/200000)⟩, ⟨areaIndex (3,1,9), true, (5272/15625)⟩, ⟨areaIndex (3,1,7), true, (89001/250000)⟩, ⟨areaIndex (3,4,9), true, (200443/500000)⟩, ⟨areaIndex (3,4,5), true, (319339/1000000)⟩, ⟨areaIndex (2,1,7), true, (41069/125000)⟩, ⟨areaIndex (2,5,9), true, (2011/6250)⟩, ⟨areaIndex (2,3,9), true, (301077/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 52, [316, 313, 16], ⟨areaIndex (4,6,9), true, (81657/250000)⟩⟩, ⟨.polynomial 2, [345, 340, 8, 35, 296], ⟨areaIndex (2,3,4), true, (5483/50000)⟩⟩, ⟨.polynomial 53, [283, 334, 341, 22, 14], ⟨areaIndex (2,4,6), true, (160147/1000000)⟩⟩, ⟨.polynomial 7, [332, 316, 6, 321, 292], ⟨areaIndex (3,4,7), true, (133349/1000000)⟩⟩, ⟨.polynomial 11, [367, 4, 353, 345, 300], ⟨areaIndex (0,4,1), true, (32153/250000)⟩⟩, ⟨.polynomial 12, [38, 5, 354, 344, 308], ⟨areaIndex (2,1,9), true, (8897/62500)⟩⟩, ⟨.polynomial 15, [10, 29, 41, 365, 332, 362, 36], ⟨areaIndex (0,5,6), true, (144609/1000000)⟩⟩, ⟨.polynomial 54, [7, 366, 8, 363, 10, 30, 37], ⟨areaIndex (0,6,9), true, (75493/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,6,9), true, (75493/500000)⟩, ⟨areaIndex (0,5,6), true, (144609/1000000)⟩, ⟨areaIndex (2,1,9), true, (8897/62500)⟩, ⟨areaIndex (0,4,1), true, (32153/250000)⟩, ⟨areaIndex (3,4,7), true, (133349/1000000)⟩, ⟨areaIndex (2,4,6), true, (160147/1000000)⟩, ⟨areaIndex (2,3,4), true, (5483/50000)⟩, ⟨areaIndex (4,6,9), true, (81657/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 18, [327, 21, 14, 4, 347, 333, 309], ⟨areaIndex (3,7,9), true, (2729/15625)⟩⟩, ⟨.polynomial 57, [335, 322, 11, 328, 334, 9, 301], ⟨areaIndex (5,1,7), true, (63277/500000)⟩⟩, ⟨.polynomial 27, [6, 335, 330], ⟨areaIndex (3,4,5), true, (319349/1000000)⟩⟩, ⟨.polynomial 28, [7, 2, 324], ⟨areaIndex (3,4,9), true, (80201/200000)⟩⟩, ⟨.polynomial 29, [332, 330, 2], ⟨areaIndex (4,5,1), true, (156277/500000)⟩⟩, ⟨.polynomial 60, [21, 321], ⟨areaIndex (2,4,8), true, (52497/500000)⟩⟩, ⟨.polynomial 61, [24, 26], ⟨areaIndex (0,2,9), true, (152143/1000000)⟩⟩, ⟨.polynomial 33, [13], ⟨areaIndex (2,3,1), true, (5483/50000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,3,1), true, (5483/50000)⟩, ⟨areaIndex (0,2,9), true, (152143/1000000)⟩, ⟨areaIndex (2,4,8), true, (52497/500000)⟩, ⟨areaIndex (4,5,1), true, (156277/500000)⟩, ⟨areaIndex (3,4,9), true, (80201/200000)⟩, ⟨areaIndex (3,4,5), true, (319349/1000000)⟩, ⟨areaIndex (5,1,7), true, (63277/500000)⟩, ⟨areaIndex (3,7,9), true, (2729/15625)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 34, [3], ⟨areaIndex (3,4,1), false, (343723/500000)⟩⟩, ⟨.polynomial 35, [6], ⟨areaIndex (3,5,1), false, (680651/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [326, 15, 374, 33, 40, 23, 336], ⟨areaIndex (1,6,7), true, (64111/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [327, 16, 375, 34, 368, 13, 19], ⟨areaIndex (1,6,9), true, (151647/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [327, 358, 13, 35, 29, 33, 345], ⟨areaIndex (3,6,7), true, (134999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [264, 41, 35, 36, 29, 7, 335], ⟨areaIndex (4,6,8), true, (13667/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [321, 21, 354, 19, 385, 17, 371], ⟨areaIndex (0,1,6), true, (48389/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [322, 336, 42, 304, 386, 18, 372], ⟨areaIndex (0,1,7), true, (21601/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,1,7), true, (21601/200000)⟩, ⟨areaIndex (0,1,6), true, (48389/500000)⟩, ⟨areaIndex (4,6,8), true, (13667/100000)⟩, ⟨areaIndex (3,6,7), true, (134999/1000000)⟩, ⟨areaIndex (1,6,9), true, (151647/1000000)⟩, ⟨areaIndex (1,6,7), true, (64111/500000)⟩, ⟨areaIndex (3,5,1), false, (680651/1000000)⟩, ⟨areaIndex (3,4,1), false, (343723/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [250, 5, 44, 360, 30, 336, 335], ⟨areaIndex (5,6,9), true, (135813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [319, 345, 350, 21, 49, 22, 363], ⟨areaIndex (2,6,7), true, (13427/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [320, 346, 351, 22, 33, 365, 32], ⟨areaIndex (2,7,9), true, (73871/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [321, 347, 352, 23, 10, 9], ⟨areaIndex (3,1,7), false, (287399/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [322, 348, 353, 24, 29, 28, 340], ⟨areaIndex (1,7,9), true, (175911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [323, 349, 354, 25, 351, 28, 4], ⟨areaIndex (6,7,9), true, (140667/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 11, 9, 354, 395, 393, 40], ⟨areaIndex (0,2,6), true, (66791/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [320, 2, 344, 349, 387, 8, 23], ⟨areaIndex (0,6,7), true, (102979/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,6,7), true, (102979/1000000)⟩, ⟨areaIndex (0,2,6), true, (66791/500000)⟩, ⟨areaIndex (6,7,9), true, (140667/1000000)⟩, ⟨areaIndex (1,7,9), true, (175911/1000000)⟩, ⟨areaIndex (3,1,7), false, (287399/500000)⟩, ⟨areaIndex (2,7,9), true, (73871/200000)⟩, ⟨areaIndex (2,6,7), true, (13427/125000)⟩, ⟨areaIndex (5,6,9), true, (135813/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [321, 3, 345, 350, 30, 16, 39], ⟨areaIndex (2,3,7), true, (35147/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [322, 4, 346, 351, 332, 27], ⟨areaIndex (2,7,9), false, (285127/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [323, 5, 347, 352, 363, 22], ⟨areaIndex (3,4,7), true, (16671/125000)⟩⟩, ⟨.polynomial 37, [4, 3, 9], ⟨areaIndex (0,2,7), true, (343977/1000000)⟩⟩, ⟨.polynomial 39, [395, 4, 15], ⟨areaIndex (0,3,7), true, (165489/500000)⟩⟩, ⟨.polynomial 41, [393, 384, 15], ⟨areaIndex (0,4,8), true, (32267/100000)⟩⟩, ⟨.polynomial 44, [376, 370, 13], ⟨areaIndex (2,5,9), true, (321813/1000000)⟩⟩, ⟨.polynomial 45, [375, 13, 20], ⟨areaIndex (2,1,7), true, (164319/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,1,7), true, (164319/500000)⟩, ⟨areaIndex (2,5,9), true, (321813/1000000)⟩, ⟨areaIndex (0,4,8), true, (32267/100000)⟩, ⟨areaIndex (0,3,7), true, (165489/500000)⟩, ⟨areaIndex (0,2,7), true, (343977/1000000)⟩, ⟨areaIndex (3,4,7), true, (16671/125000)⟩, ⟨areaIndex (2,7,9), false, (285127/500000)⟩, ⟨areaIndex (2,3,7), true, (35147/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 46, [5, 365, 360], ⟨areaIndex (3,4,5), true, (39921/125000)⟩⟩, ⟨.polynomial 47, [6, 32, 354], ⟨areaIndex (3,4,9), true, (6266/15625)⟩⟩, ⟨.polynomial 48, [366, 21, 23], ⟨areaIndex (3,1,7), true, (356221/1000000)⟩⟩, ⟨.polynomial 49, [367, 365, 23], ⟨areaIndex (3,1,9), true, (337647/1000000)⟩⟩, ⟨.polynomial 51, [362, 357, 15], ⟨areaIndex (4,1,9), true, (361911/1000000)⟩⟩, ⟨.polynomial 52, [361, 358, 15], ⟨areaIndex (4,6,9), true, (326667/1000000)⟩⟩, ⟨.polynomial 2, [390, 385, 53, 32, 341], ⟨areaIndex (2,3,4), true, (54851/500000)⟩⟩, ⟨.polynomial 53, [328, 379, 386, 21, 13], ⟨areaIndex (2,4,6), true, (40049/250000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,4,6), true, (40049/250000)⟩, ⟨areaIndex (2,3,4), true, (54851/500000)⟩, ⟨areaIndex (4,6,9), true, (326667/1000000)⟩, ⟨areaIndex (4,1,9), true, (361911/1000000)⟩, ⟨areaIndex (3,1,9), true, (337647/1000000)⟩, ⟨areaIndex (3,1,7), true, (356221/1000000)⟩, ⟨areaIndex (3,4,9), true, (6266/15625)⟩, ⟨areaIndex (3,4,5), true, (39921/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 7, [377, 361, 6, 366, 337], ⟨areaIndex (3,4,7), true, (133371/1000000)⟩⟩, ⟨.polynomial 11, [412, 4, 398, 390, 345], ⟨areaIndex (0,4,1), true, (128641/1000000)⟩⟩, ⟨.polynomial 12, [35, 5, 399, 389, 353], ⟨areaIndex (2,1,9), true, (142499/1000000)⟩⟩, ⟨.polynomial 15, [10, 28, 38, 410, 377, 407, 34], ⟨areaIndex (0,5,6), true, (7233/50000)⟩⟩, ⟨.polynomial 54, [7, 411, 8, 408, 10, 29, 35], ⟨areaIndex (0,6,9), true, (75547/500000)⟩⟩, ⟨.polynomial 18, [372, 20, 14, 4, 392, 378, 354], ⟨areaIndex (3,7,9), true, (174691/1000000)⟩⟩, ⟨.polynomial 57, [380, 367, 11, 373, 379, 9, 346], ⟨areaIndex (5,1,7), true, (126597/1000000)⟩⟩, ⟨.polynomial 27, [6, 380, 375], ⟨areaIndex (3,4,5), true, (319371/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,4,5), true, (319371/1000000)⟩, ⟨areaIndex (5,1,7), true, (126597/1000000)⟩, ⟨areaIndex (3,7,9), true, (174691/1000000)⟩, ⟨areaIndex (0,6,9), true, (75547/500000)⟩, ⟨areaIndex (0,5,6), true, (7233/50000)⟩, ⟨areaIndex (2,1,9), true, (142499/1000000)⟩, ⟨areaIndex (0,4,1), true, (128641/1000000)⟩, ⟨areaIndex (3,4,7), true, (133371/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 28, [7, 2, 369], ⟨areaIndex (3,4,9), true, (200531/500000)⟩⟩, ⟨.polynomial 29, [377, 375, 2], ⟨areaIndex (4,5,1), true, (312597/1000000)⟩⟩, ⟨.polynomial 60, [20, 366], ⟨areaIndex (2,4,8), true, (105033/1000000)⟩⟩, ⟨.polynomial 61, [23, 25], ⟨areaIndex (0,2,9), true, (19029/125000)⟩⟩, ⟨.polynomial 33, [13], ⟨areaIndex (2,3,1), true, (54851/500000)⟩⟩, ⟨.polynomial 34, [3], ⟨areaIndex (3,4,1), false, (687403/1000000)⟩⟩, ⟨.polynomial 35, [6], ⟨areaIndex (3,5,1), false, (680629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [371, 15, 419, 32, 39, 23, 381], ⟨areaIndex (1,6,7), true, (128243/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (1,6,7), true, (128243/1000000)⟩, ⟨areaIndex (3,5,1), false, (680629/1000000)⟩, ⟨areaIndex (3,4,1), false, (687403/1000000)⟩, ⟨areaIndex (2,3,1), true, (54851/500000)⟩, ⟨areaIndex (0,2,9), true, (19029/125000)⟩, ⟨areaIndex (2,4,8), true, (105033/1000000)⟩, ⟨areaIndex (4,5,1), true, (312597/1000000)⟩, ⟨areaIndex (3,4,9), true, (200531/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [372, 16, 420, 33, 413, 13, 19], ⟨areaIndex (1,6,9), true, (151731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [372, 403, 13, 34, 28, 32, 390], ⟨areaIndex (3,6,7), true, (33763/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [309, 40, 34, 35, 28, 7, 380], ⟨areaIndex (4,6,8), true, (34177/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [366, 21, 399, 19, 430, 17, 416], ⟨areaIndex (0,1,6), true, (96781/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [367, 381, 41, 349, 431, 18, 417], ⟨areaIndex (0,1,7), true, (108019/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [295, 5, 43, 405, 30, 381, 380], ⟨areaIndex (5,6,9), true, (13583/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [364, 390, 395, 21, 94, 22, 408], ⟨areaIndex (2,6,7), true, (3357/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [365, 391, 396, 22, 9, 8], ⟨areaIndex (3,1,7), false, (287383/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,1,7), false, (287383/500000)⟩, ⟨areaIndex (2,6,7), true, (3357/31250)⟩, ⟨areaIndex (5,6,9), true, (13583/100000)⟩, ⟨areaIndex (0,1,7), true, (108019/1000000)⟩, ⟨areaIndex (0,1,6), true, (96781/1000000)⟩, ⟨areaIndex (4,6,8), true, (34177/250000)⟩, ⟨areaIndex (3,6,7), true, (33763/250000)⟩, ⟨areaIndex (1,6,9), true, (151731/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [366, 392, 397, 23, 28, 27, 384], ⟨areaIndex (1,7,9), true, (87989/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [367, 393, 398, 24, 395, 27, 3], ⟨areaIndex (6,7,9), true, (140679/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 10, 8, 398, 439, 437, 38], ⟨areaIndex (0,2,6), true, (133609/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [364, 2, 388, 393, 431, 7, 22], ⟨areaIndex (0,6,7), true, (102997/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [365, 3, 389, 394, 29, 15, 83], ⟨areaIndex (2,3,7), true, (140623/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [366, 4, 390, 395, 376, 26], ⟨areaIndex (2,7,9), false, (57023/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [367, 5, 391, 396, 407, 21], ⟨areaIndex (3,4,7), true, (133377/1000000)⟩⟩, ⟨.polynomial 37, [4, 3, 8], ⟨areaIndex (0,2,7), true, (34403/100000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,2,7), true, (34403/100000)⟩, ⟨areaIndex (3,4,7), true, (133377/1000000)⟩, ⟨areaIndex (2,7,9), false, (57023/100000)⟩, ⟨areaIndex (2,3,7), true, (140623/1000000)⟩, ⟨areaIndex (0,6,7), true, (102997/1000000)⟩, ⟨areaIndex (0,2,6), true, (133609/1000000)⟩, ⟨areaIndex (6,7,9), true, (140679/1000000)⟩, ⟨areaIndex (1,7,9), true, (87989/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 39, [439, 4, 14], ⟨areaIndex (0,3,7), true, (331049/1000000)⟩⟩, ⟨.polynomial 41, [437, 428, 14], ⟨areaIndex (0,4,8), true, (80677/250000)⟩⟩, ⟨.polynomial 44, [420, 414, 12], ⟨areaIndex (2,5,9), true, (32183/100000)⟩⟩, ⟨.polynomial 45, [419, 12, 19], ⟨areaIndex (2,1,7), true, (328667/1000000)⟩⟩, ⟨.polynomial 46, [5, 409, 404], ⟨areaIndex (3,4,5), true, (319377/1000000)⟩⟩, ⟨.polynomial 47, [6, 31, 398], ⟨areaIndex (3,4,9), true, (100267/250000)⟩⟩, ⟨.polynomial 48, [410, 20, 22], ⟨areaIndex (3,1,7), true, (71259/200000)⟩⟩, ⟨.polynomial 49, [411, 409, 22], ⟨areaIndex (3,1,9), true, (337731/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,1,9), true, (337731/1000000)⟩, ⟨areaIndex (3,1,7), true, (71259/200000)⟩, ⟨areaIndex (3,4,9), true, (100267/250000)⟩, ⟨areaIndex (3,4,5), true, (319377/1000000)⟩, ⟨areaIndex (2,1,7), true, (328667/1000000)⟩, ⟨areaIndex (2,5,9), true, (32183/100000)⟩, ⟨areaIndex (0,4,8), true, (80677/250000)⟩, ⟨areaIndex (0,3,7), true, (331049/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [406, 401, 15], ⟨areaIndex (4,1,9), true, (180989/500000)⟩⟩, ⟨.polynomial 52, [405, 402, 15], ⟨areaIndex (4,6,9), true, (326679/1000000)⟩⟩, ⟨.polynomial 53, [371, 422, 429, 19, 12], ⟨areaIndex (2,4,6), true, (40053/250000)⟩⟩, ⟨.polynomial 7, [420, 404, 5, 409, 380], ⟨areaIndex (3,4,7), true, (66689/500000)⟩⟩, ⟨.polynomial 11, [455, 3, 441, 433, 388], ⟨areaIndex (0,4,1), true, (128651/1000000)⟩⟩, ⟨.polynomial 12, [33, 4, 442, 432, 396], ⟨areaIndex (2,1,9), true, (2851/20000)⟩⟩, ⟨.polynomial 15, [9, 26, 36, 453, 420, 450, 32], ⟨areaIndex (0,5,6), true, (144677/1000000)⟩⟩, ⟨.polynomial 54, [6, 454, 7, 451, 9, 27, 33], ⟨areaIndex (0,6,9), true, (37783/250000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,6,9), true, (37783/250000)⟩, ⟨areaIndex (0,5,6), true, (144677/1000000)⟩, ⟨areaIndex (2,1,9), true, (2851/20000)⟩, ⟨areaIndex (0,4,1), true, (128651/1000000)⟩, ⟨areaIndex (3,4,7), true, (66689/500000)⟩, ⟨areaIndex (2,4,6), true, (40053/250000)⟩, ⟨areaIndex (4,6,9), true, (326679/1000000)⟩, ⟨areaIndex (4,1,9), true, (180989/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 18, [415, 19, 13, 4, 435, 421, 397], ⟨areaIndex (3,7,9), true, (87351/500000)⟩⟩, ⟨.polynomial 57, [423, 410, 10, 416, 422, 8, 389], ⟨areaIndex (5,1,7), true, (126613/1000000)⟩⟩, ⟨.polynomial 27, [6, 423, 418], ⟨areaIndex (3,4,5), true, (159689/500000)⟩⟩, ⟨.polynomial 28, [7, 2, 412], ⟨areaIndex (3,4,9), true, (10027/25000)⟩⟩, ⟨.polynomial 29, [420, 418, 2], ⟨areaIndex (4,5,1), true, (312613/1000000)⟩⟩, ⟨.polynomial 60, [19, 409], ⟨areaIndex (2,4,8), true, (21009/200000)⟩⟩, ⟨.polynomial 34, [1], ⟨areaIndex (3,4,1), false, (687387/1000000)⟩⟩, ⟨.polynomial 35, [4], ⟨areaIndex (3,5,1), false, (340311/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,5,1), false, (340311/500000)⟩, ⟨areaIndex (3,4,1), false, (687387/1000000)⟩, ⟨areaIndex (2,4,8), true, (21009/200000)⟩, ⟨areaIndex (4,5,1), true, (312613/1000000)⟩, ⟨areaIndex (3,4,9), true, (10027/25000)⟩, ⟨areaIndex (3,4,5), true, (159689/500000)⟩, ⟨areaIndex (5,1,7), true, (126613/1000000)⟩, ⟨areaIndex (3,7,9), true, (87351/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [412, 13, 460, 29, 35, 20, 422], ⟨areaIndex (1,6,7), true, (128251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [413, 14, 461, 30, 454, 11, 16], ⟨areaIndex (1,6,9), true, (75881/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [413, 444, 11, 31, 25, 29, 431], ⟨areaIndex (3,6,7), true, (13507/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [350, 36, 31, 32, 25, 5, 421], ⟨areaIndex (4,6,8), true, (136721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [407, 18, 440, 17, 471, 15, 457], ⟨areaIndex (0,1,6), true, (48391/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [403, 429, 434, 17, 133, 18, 447], ⟨areaIndex (2,6,7), true, (53713/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [404, 430, 435, 18, 7, 6], ⟨areaIndex (3,1,7), false, (114951/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [405, 431, 436, 19, 23, 22, 423], ⟨areaIndex (1,7,9), true, (88001/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (1,7,9), true, (88001/500000)⟩, ⟨areaIndex (3,1,7), false, (114951/200000)⟩, ⟨areaIndex (2,6,7), true, (53713/500000)⟩, ⟨areaIndex (0,1,6), true, (48391/500000)⟩, ⟨areaIndex (4,6,8), true, (136721/1000000)⟩, ⟨areaIndex (3,6,7), true, (13507/100000)⟩, ⟨areaIndex (1,6,9), true, (75881/500000)⟩, ⟨areaIndex (1,6,7), true, (128251/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 7, 5, 436, 477, 475, 32], ⟨areaIndex (0,2,6), true, (66809/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [402, 1, 426, 431, 469, 4, 17], ⟨areaIndex (0,6,7), true, (103003/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [403, 2, 427, 432, 443, 14], ⟨areaIndex (3,4,7), true, (6669/50000)⟩⟩, ⟨.polynomial 41, [471, 462, 7], ⟨areaIndex (0,4,8), true, (322721/1000000)⟩⟩, ⟨.polynomial 49, [440, 438, 10], ⟨areaIndex (3,1,9), true, (168881/500000)⟩⟩, ⟨.polynomial 51, [435, 430, 5], ⟨areaIndex (4,1,9), true, (181001/500000)⟩⟩, ⟨.polynomial 60, [2, 426], ⟨areaIndex (2,4,8), true, (105049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [362, 9, 5, 6, 3, 0, 433], ⟨areaIndex (4,6,8), true, (5469/40000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (4,6,8), true, (5469/40000)⟩, ⟨areaIndex (2,4,8), true, (105049/1000000)⟩, ⟨areaIndex (4,1,9), true, (181001/500000)⟩, ⟨areaIndex (3,1,9), true, (168881/500000)⟩, ⟨areaIndex (0,4,8), true, (322721/1000000)⟩, ⟨areaIndex (3,4,7), true, (6669/50000)⟩, ⟨areaIndex (0,6,7), true, (103003/1000000)⟩, ⟨areaIndex (0,2,6), true, (66809/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [414, 440, 445, 5, 3, 2, 432], ⟨areaIndex (1,7,9), true, (176011/1000000)⟩⟩, ⟨.polynomial 41, [477, 468, 1], ⟨areaIndex (0,4,8), true, (12909/40000)⟩⟩, ⟨.polynomial 51, [440, 435, 1], ⟨areaIndex (4,1,9), true, (362011/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (4,1,9), true, (362011/1000000)⟩, ⟨areaIndex (0,4,8), true, (12909/40000)⟩, ⟨areaIndex (1,7,9), true, (176011/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-12909/40000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-301077/1000000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-362011/1000000),[])]
def factor5 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,8), true, (12909/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((12909/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨areaIndex (2,4,9), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨areaIndex (4,1,9), true, (362011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((362011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((212291/500000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(690253/1000000)), ((43301/200000),(43143/62500)), ((258719/500000),(220/251)), ((258709/500000),(838387/1000000)), ((76471/125000),1), ((31/251),(55377/100000)), ((31/251),(553493/1000000)), ((786429/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((212291/500000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(690253/1000000)), ((43301/200000),(690307/1000000)), ((383893/1000000),(220/251)), ((258709/500000),(220/251)), ((76471/125000),1), ((31/251),(55377/100000)), ((31/251),(553493/1000000)), ((786429/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(55377/100000)⟩, ⟨1,1,false,(287709/500000)⟩, ⟨1,2,true,(212291/500000)⟩, ⟨2,12,false,(553493/1000000)⟩, ⟨2,13,true,(140327/200000)⟩, ⟨3,10,true,(76471/125000)⟩, ⟨4,13,true,(786429/1000000)⟩, ⟨5,6,false,(690253/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,8,true,(258719/500000)⟩, ⟨7,9,false,(838387/1000000)⟩, ⟨8,7,false,(43143/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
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
  exact coordinate_bounds p hbox hs hstate51


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,3) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (4,6,9) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-14504953672069/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((13217679809139/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1595141026867/6902500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((12724686809139/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb6 := (Bracket.fact (6,0,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (6,0,3) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (7,0,4) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb9 := (Bracket.fact (3,6,5) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb10 := (Bracket.fact (6,2,1) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb11 := (Bracket.fact (7,2,5) false) :: tb10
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
  have hf15 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb16 := (Bracket.fact (7,8,0) false) :: tb15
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
  have hf17 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,3) true) :: tb17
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
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (4,8,9), false, (5575104149/7875125000)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,9), false, (26438663729/31500500000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (72232979/125500000)⟩, ⟨areaIndex (2,8,9), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (1245447789/2200000000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (26438663729/31500500000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,7), false, (9222257/12550000)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (143750243/251000000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,8,9), true, (93/1000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (53267021/125500000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (128407532043/302500000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (5575104149/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((5575104149/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,9) true (26438663729/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26438663729/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (72232979/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((72232979/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1245447789/2200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1245447789/2200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26438663729/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26438663729/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (9222257/12550000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((9222257/12550000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (143750243/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((143750243/251000000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (53267021/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-53267021/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (128407532043/302500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-128407532043/302500000000))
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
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
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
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
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 4 9 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (9,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.1
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.2
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 45, 74, 50, 11], ⟨areaIndex (0,2,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 1, [58, 49, 55, 54, 11], ⟨areaIndex (2,3,5), true, (29603/250000)⟩⟩, ⟨.polynomial 2, [57, 52, 56, 53, 8], ⟨areaIndex (2,3,4), true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [56, 46, 53, 52, 11], ⟨areaIndex (2,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [44, 37, 42, 39, 6], ⟨areaIndex (3,4,6), true, (11851/125000)⟩⟩, ⟨.polynomial 5, [2, 35, 55, 46, 17], ⟨areaIndex (3,4,9), true, (73633/250000)⟩⟩, ⟨.polynomial 6, [58, 30, 56, 35, 7], ⟨areaIndex (2,4,7), true, (180709/1000000)⟩⟩, ⟨.polynomial 7, [47, 31, 1, 36, 8], ⟨areaIndex (3,4,7), true, (29041/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,7), true, (29041/250000)⟩, ⟨areaIndex (2,4,7), true, (180709/1000000)⟩, ⟨areaIndex (3,4,9), true, (73633/250000)⟩, ⟨areaIndex (3,4,6), true, (11851/125000)⟩, ⟨areaIndex (2,4,6), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (103239/1000000)⟩, ⟨areaIndex (2,3,5), true, (29603/250000)⟩, ⟨areaIndex (0,2,9), true, (103239/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 39, 76, 44, 13], ⟨areaIndex (0,5,7), true, (11367/100000)⟩⟩, ⟨.polynomial 9, [7, 39, 57, 50, 21], ⟨areaIndex (3,5,9), true, (32193/250000)⟩⟩, ⟨.polynomial 10, [47, 41, 46, 42, 15], ⟨areaIndex (5,1,7), true, (56831/500000)⟩⟩, ⟨.polynomial 11, [85, 39, 71, 63, 18], ⟨areaIndex (0,4,1), true, (28889/250000)⟩⟩, ⟨.polynomial 12, [11, 40, 72, 62, 26], ⟨areaIndex (2,1,9), true, (55607/500000)⟩⟩, ⟨.polynomial 13, [62, 77, 56, 81, 61, 80, 32], ⟨areaIndex (5,6,9), true, (112813/1000000)⟩⟩, ⟨.polynomial 14, [42, 87, 1, 81, 64, 76, 25], ⟨areaIndex (0,6,9), true, (719/6250)⟩⟩, ⟨.polynomial 15, [56, 77, 47, 85, 52, 82, 19], ⟨areaIndex (0,5,6), true, (104241/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,6), true, (104241/1000000)⟩, ⟨areaIndex (0,6,9), true, (719/6250)⟩, ⟨areaIndex (5,6,9), true, (112813/1000000)⟩, ⟨areaIndex (2,1,9), true, (55607/500000)⟩, ⟨areaIndex (0,4,1), true, (28889/250000)⟩, ⟨areaIndex (5,1,7), true, (56831/500000)⟩, ⟨areaIndex (3,5,9), true, (32193/250000)⟩, ⟨areaIndex (0,5,7), true, (11367/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 6, 40, 87, 80, 52, 21], ⟨areaIndex (0,7,9), true, (134477/1000000)⟩⟩, ⟨.polynomial 17, [46, 7, 41, 54, 45, 53, 22], ⟨areaIndex (1,7,9), true, (134469/1000000)⟩⟩, ⟨.polynomial 18, [48, 74, 66, 10, 68, 54, 30], ⟨areaIndex (3,7,9), true, (38261/250000)⟩⟩, ⟨.polynomial 19, [89, 86, 14], ⟨areaIndex (0,3,4), true, (35101/125000)⟩⟩, ⟨.polynomial 20, [90, 5, 53], ⟨areaIndex (0,3,9), true, (3763/12500)⟩⟩, ⟨.polynomial 21, [87, 12, 52], ⟨areaIndex (0,4,5), true, (29967/100000)⟩⟩, ⟨.polynomial 22, [88, 5, 46], ⟨areaIndex (0,4,9), true, (320477/1000000)⟩⟩, ⟨.polynomial 23, [16, 33, 47], ⟨areaIndex (2,7,9), false, (301393/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,7,9), false, (301393/500000)⟩, ⟨areaIndex (0,4,9), true, (320477/1000000)⟩, ⟨areaIndex (0,4,5), true, (29967/100000)⟩, ⟨areaIndex (0,3,9), true, (3763/12500)⟩, ⟨areaIndex (0,3,4), true, (35101/125000)⟩, ⟨areaIndex (3,7,9), true, (38261/250000)⟩, ⟨areaIndex (1,7,9), true, (134469/1000000)⟩, ⟨areaIndex (0,7,9), true, (134477/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [73, 67, 10], ⟨areaIndex (2,5,9), true, (298813/1000000)⟩⟩, ⟨.polynomial 25, [17, 61, 56], ⟨areaIndex (3,4,5), true, (75541/250000)⟩⟩, ⟨.polynomial 26, [18, 7, 50], ⟨areaIndex (3,4,9), true, (11319/31250)⟩⟩, ⟨.polynomial 27, [58, 56, 16], ⟨areaIndex (4,5,1), true, (149831/500000)⟩⟩, ⟨.polynomial 28, [57, 52, 10], ⟨areaIndex (4,1,9), true, (320469/1000000)⟩⟩, ⟨.polynomial 29, [4, 47], ⟨areaIndex (0,5,9), true, (97267/1000000)⟩⟩, ⟨.polynomial 30, [27], ⟨areaIndex (2,3,1), true, (103239/1000000)⟩⟩, ⟨.polynomial 31, [3], ⟨areaIndex (3,4,1), false, (350169/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,1), false, (350169/500000)⟩, ⟨areaIndex (2,3,1), true, (103239/1000000)⟩, ⟨areaIndex (0,5,9), true, (97267/1000000)⟩, ⟨areaIndex (4,1,9), true, (320469/1000000)⟩, ⟨areaIndex (4,5,1), true, (149831/500000)⟩, ⟨areaIndex (3,4,9), true, (11319/31250)⟩, ⟨areaIndex (3,4,5), true, (75541/250000)⟩, ⟨areaIndex (2,5,9), true, (298813/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [6], ⟨areaIndex (3,5,1), false, (174459/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [52, 29, 100, 106, 94, 79, 62], ⟨areaIndex (1,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [52, 83, 18, 107, 14, 31, 8], ⟨areaIndex (3,4,6), true, (153983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [53, 84, 19, 108, 104, 91, 71], ⟨areaIndex (3,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [52, 1, 103, 106, 99, 73, 8], ⟨areaIndex (5,1,6), true, (76311/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [53, 2, 104, 107, 97, 71, 8], ⟨areaIndex (1,6,9), true, (138813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [53, 2, 97, 108, 103, 77, 63], ⟨areaIndex (4,6,8), true, (24577/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [52, 59, 24, 97, 115, 94, 93], ⟨areaIndex (2,3,6), true, (22547/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,6), true, (22547/200000)⟩, ⟨areaIndex (4,6,8), true, (24577/200000)⟩, ⟨areaIndex (1,6,9), true, (138813/1000000)⟩, ⟨areaIndex (5,1,6), true, (76311/500000)⟩, ⟨areaIndex (3,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,4,6), true, (153983/1000000)⟩, ⟨areaIndex (1,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,5,1), false, (174459/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 66, 83, 36, 114, 28, 100], ⟨areaIndex (0,1,6), true, (95393/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [51, 65, 83, 34, 60, 58], ⟨areaIndex (0,2,7), false, (296303/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 66, 84, 35, 116, 30, 102], ⟨areaIndex (0,1,7), true, (100179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, false⟩, [53, 67, 85, 36, 54, 50], ⟨areaIndex (2,1,7), false, (359751/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [53, 7, 91, 93, 41, 18, 84], ⟨areaIndex (3,4,6), true, (160869/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [1, 11, 89, 92, 20, 68, 67], ⟨areaIndex (5,6,9), true, (126773/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [22, 67, 89, 90, 39, 96], ⟨areaIndex (2,4,6), true, (134953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [52, 78, 83, 39, 118, 25], ⟨areaIndex (0,5,7), true, (11701/100000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,5,7), true, (11701/100000)⟩, ⟨areaIndex (2,4,6), true, (134953/1000000)⟩, ⟨areaIndex (5,6,9), true, (126773/1000000)⟩, ⟨areaIndex (3,4,6), true, (160869/1000000)⟩, ⟨areaIndex (2,1,7), false, (359751/500000)⟩, ⟨areaIndex (0,1,7), true, (100179/1000000)⟩, ⟨areaIndex (0,2,7), false, (296303/500000)⟩, ⟨areaIndex (0,1,6), true, (95393/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [53, 79, 84, 40, 27, 25, 18], ⟨areaIndex (0,7,9), true, (166259/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [54, 80, 85, 41, 9, 2, 98], ⟨areaIndex (2,6,7), true, (102967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [55, 81, 86, 42, 104, 100, 25], ⟨areaIndex (2,7,9), true, (70011/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [56, 82, 87, 43, 19, 18], ⟨areaIndex (3,1,7), false, (36667/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [57, 83, 88, 44, 89, 24], ⟨areaIndex (5,1,7), true, (117001/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [58, 84, 89, 45, 87, 24, 76], ⟨areaIndex (1,7,9), true, (2497/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [59, 85, 90, 46, 87, 80, 8], ⟨areaIndex (6,7,9), true, (12987/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 21, 19, 90, 131, 129, 127], ⟨areaIndex (0,2,6), true, (30621/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,2,6), true, (30621/250000)⟩, ⟨areaIndex (6,7,9), true, (12987/100000)⟩, ⟨areaIndex (1,7,9), true, (2497/15625)⟩, ⟨areaIndex (5,1,7), true, (117001/1000000)⟩, ⟨areaIndex (3,1,7), false, (36667/62500)⟩, ⟨areaIndex (2,7,9), true, (70011/200000)⟩, ⟨areaIndex (2,6,7), true, (102967/1000000)⟩, ⟨areaIndex (0,7,9), true, (166259/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [57, 2, 80, 85, 123, 15, 41], ⟨areaIndex (0,6,7), true, (96947/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [58, 3, 81, 86, 54, 26, 111], ⟨areaIndex (2,3,7), true, (131637/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, false⟩, [59, 4, 82, 87, 69, 65], ⟨areaIndex (2,1,7), false, (171181/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [60, 5, 83, 88, 69, 46], ⟨areaIndex (2,7,9), false, (115057/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [61, 6, 84, 89, 100, 33], ⟨areaIndex (3,4,7), true, (127099/1000000)⟩⟩, ⟨.polynomial 33, [5, 128, 14], ⟨areaIndex (0,2,4), true, (350437/1000000)⟩⟩, ⟨.polynomial 34, [6, 5, 12], ⟨areaIndex (0,2,7), true, (161199/500000)⟩⟩, ⟨.polynomial 35, [133, 130, 18], ⟨areaIndex (0,3,4), true, (346869/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,4), true, (346869/1000000)⟩, ⟨areaIndex (0,2,7), true, (161199/500000)⟩, ⟨areaIndex (0,2,4), true, (350437/1000000)⟩, ⟨areaIndex (3,4,7), true, (127099/1000000)⟩, ⟨areaIndex (2,7,9), false, (115057/200000)⟩, ⟨areaIndex (2,1,7), false, (171181/250000)⟩, ⟨areaIndex (2,3,7), true, (131637/1000000)⟩, ⟨areaIndex (0,6,7), true, (96947/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [134, 7, 28], ⟨areaIndex (0,3,7), true, (19251/62500)⟩⟩, ⟨.polynomial 37, [131, 17, 96], ⟨areaIndex (0,4,5), true, (30301/100000)⟩⟩, ⟨.polynomial 38, [133, 124, 27], ⟨areaIndex (0,4,8), true, (61777/200000)⟩⟩, ⟨.polynomial 39, [133, 18, 91], ⟨areaIndex (0,4,9), true, (352259/1000000)⟩⟩, ⟨.polynomial 40, [28, 111, 101], ⟨areaIndex (2,3,9), true, (59747/200000)⟩⟩, ⟨.polynomial 41, [118, 112, 23], ⟨areaIndex (2,5,9), true, (312773/1000000)⟩⟩, ⟨.polynomial 42, [117, 20, 36], ⟨areaIndex (2,1,7), true, (78509/250000)⟩⟩, ⟨.polynomial 43, [10, 107, 102], ⟨areaIndex (3,4,5), true, (313099/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,5), true, (313099/1000000)⟩, ⟨areaIndex (2,1,7), true, (78509/250000)⟩, ⟨areaIndex (2,5,9), true, (312773/1000000)⟩, ⟨areaIndex (2,3,9), true, (59747/200000)⟩, ⟨areaIndex (0,4,9), true, (352259/1000000)⟩, ⟨areaIndex (0,4,8), true, (61777/200000)⟩, ⟨areaIndex (0,4,5), true, (30301/100000)⟩, ⟨areaIndex (0,3,7), true, (19251/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [11, 53, 96], ⟨areaIndex (3,4,9), true, (373143/1000000)⟩⟩, ⟨.polynomial 45, [108, 37, 39], ⟨areaIndex (3,1,7), true, (164569/500000)⟩⟩, ⟨.polynomial 46, [109, 107, 36], ⟨areaIndex (3,1,9), true, (324813/1000000)⟩⟩, ⟨.polynomial 47, [106, 104, 22], ⟨areaIndex (4,5,1), true, (303001/1000000)⟩⟩, ⟨.polynomial 48, [105, 100, 22], ⟨areaIndex (4,1,9), true, (21613/62500)⟩⟩, ⟨.polynomial 49, [104, 101, 22], ⟨areaIndex (4,6,9), true, (31587/100000)⟩⟩, ⟨.polynomial 0, [16, 65, 152, 128, 89], ⟨areaIndex (0,2,9), true, (118101/1000000)⟩⟩, ⟨.polynomial 2, [134, 129, 10, 130, 85], ⟨areaIndex (2,3,4), true, (105333/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,3,4), true, (105333/1000000)⟩, ⟨areaIndex (0,2,9), true, (118101/1000000)⟩, ⟨areaIndex (4,6,9), true, (31587/100000)⟩, ⟨areaIndex (4,1,9), true, (21613/62500)⟩, ⟨areaIndex (4,5,1), true, (303001/1000000)⟩, ⟨areaIndex (3,1,9), true, (324813/1000000)⟩, ⟨areaIndex (3,1,7), true, (164569/500000)⟩, ⟨areaIndex (3,4,9), true, (373143/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [73, 123, 130, 30, 20], ⟨areaIndex (2,4,6), true, (38357/250000)⟩⟩, ⟨.polynomial 7, [121, 105, 8, 110, 82], ⟨areaIndex (3,4,7), true, (64433/500000)⟩⟩, ⟨.polynomial 11, [156, 5, 142, 134, 89], ⟨areaIndex (0,4,1), true, (126531/1000000)⟩⟩, ⟨.polynomial 12, [4, 6, 143, 133, 97], ⟨areaIndex (2,1,9), true, (25111/200000)⟩⟩, ⟨.polynomial 13, [133, 16, 127, 18, 14, 151, 103], ⟨areaIndex (5,6,9), true, (5219/40000)⟩⟩, ⟨.polynomial 15, [13, 44, 9, 155, 122, 152, 53], ⟨areaIndex (0,5,6), true, (69623/500000)⟩⟩, ⟨.polynomial 51, [9, 156, 11, 153, 13, 45, 54], ⟨areaIndex (0,6,9), true, (139879/1000000)⟩⟩, ⟨.polynomial 18, [117, 29, 17, 5, 137, 123, 99], ⟨areaIndex (3,7,9), true, (33939/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,7,9), true, (33939/200000)⟩, ⟨areaIndex (0,6,9), true, (139879/1000000)⟩, ⟨areaIndex (0,5,6), true, (69623/500000)⟩, ⟨areaIndex (5,6,9), true, (5219/40000)⟩, ⟨areaIndex (2,1,9), true, (25111/200000)⟩, ⟨areaIndex (0,4,1), true, (126531/1000000)⟩, ⟨areaIndex (3,4,7), true, (64433/500000)⟩, ⟨areaIndex (2,4,6), true, (38357/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [125, 112, 14, 118, 124, 11, 91], ⟨areaIndex (5,1,7), true, (121817/1000000)⟩⟩, ⟨.polynomial 53, [33, 156, 8], ⟨areaIndex (0,2,4), true, (23057/62500)⟩⟩, ⟨.polynomial 24, [139, 133, 5], ⟨areaIndex (2,5,9), true, (12659/40000)⟩⟩, ⟨.polynomial 25, [9, 127, 122], ⟨areaIndex (3,4,5), true, (157433/500000)⟩⟩, ⟨.polynomial 26, [10, 4, 116], ⟨areaIndex (3,4,9), true, (391561/1000000)⟩⟩, ⟨.polynomial 27, [124, 122, 4], ⟨areaIndex (4,5,1), true, (307817/1000000)⟩⟩, ⟨.polynomial 54, [27, 113], ⟨areaIndex (2,4,8), true, (50273/500000)⟩⟩, ⟨.polynomial 55, [32, 35], ⟨areaIndex (0,2,9), true, (141097/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,2,9), true, (141097/1000000)⟩, ⟨areaIndex (2,4,8), true, (50273/500000)⟩, ⟨areaIndex (4,5,1), true, (307817/1000000)⟩, ⟨areaIndex (3,4,9), true, (391561/1000000)⟩, ⟨areaIndex (3,4,5), true, (157433/500000)⟩, ⟨areaIndex (2,5,9), true, (12659/40000)⟩, ⟨areaIndex (0,2,4), true, (23057/62500)⟩, ⟨areaIndex (5,1,7), true, (121817/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [18, 97], ⟨areaIndex (4,1,6), true, (34537/250000)⟩⟩, ⟨.polynomial 57, [19, 97], ⟨areaIndex (6,8,9), true, (97281/1000000)⟩⟩, ⟨.polynomial 30, [18], ⟨areaIndex (2,3,1), true, (105333/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨areaIndex (3,4,1), false, (692183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [119, 19, 167, 44, 57, 29, 129], ⟨areaIndex (1,6,7), true, (31097/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [119, 150, 15, 45, 37, 21, 9], ⟨areaIndex (3,4,6), true, (87541/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [120, 151, 16, 46, 37, 44, 138], ⟨areaIndex (3,6,7), true, (129777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [61, 53, 46, 47, 36, 8, 128], ⟨areaIndex (4,6,8), true, (26349/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,6,8), true, (26349/200000)⟩, ⟨areaIndex (3,6,7), true, (129777/1000000)⟩, ⟨areaIndex (3,4,6), true, (87541/500000)⟩, ⟨areaIndex (1,6,7), true, (31097/250000)⟩, ⟨areaIndex (3,4,1), false, (692183/1000000)⟩, ⟨areaIndex (2,3,1), true, (105333/1000000)⟩, ⟨areaIndex (6,8,9), true, (97281/1000000)⟩, ⟨areaIndex (4,1,6), true, (34537/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [120, 2, 171, 174, 164, 29, 27], ⟨areaIndex (1,6,9), true, (146697/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [118, 7, 18, 163, 181, 160, 36], ⟨areaIndex (2,3,6), true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [116, 28, 149, 25, 180, 23, 166], ⟨areaIndex (0,1,6), true, (96557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [117, 131, 56, 100, 181, 24, 167], ⟨areaIndex (0,1,7), true, (106391/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [49, 7, 58, 155, 17, 131, 130], ⟨areaIndex (5,6,9), true, (33399/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [114, 140, 145, 27, 3, 28, 158], ⟨areaIndex (2,6,7), true, (106291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [115, 141, 146, 28, 41, 160, 19], ⟨areaIndex (2,7,9), true, (183287/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [116, 142, 147, 29, 36, 34, 134], ⟨areaIndex (1,7,9), true, (34261/200000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,7,9), true, (34261/200000)⟩, ⟨areaIndex (2,7,9), true, (183287/500000)⟩, ⟨areaIndex (2,6,7), true, (106291/1000000)⟩, ⟨areaIndex (5,6,9), true, (33399/250000)⟩, ⟨areaIndex (0,1,7), true, (106391/1000000)⟩, ⟨areaIndex (0,1,6), true, (96557/1000000)⟩, ⟨areaIndex (2,3,6), true, (114829/1000000)⟩, ⟨areaIndex (1,6,9), true, (146697/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [117, 143, 148, 30, 145, 34, 3], ⟨areaIndex (6,7,9), true, (1381/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 16, 148, 11, 189, 23, 187], ⟨areaIndex (0,2,6), true, (13007/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [115, 2, 138, 143, 181, 7, 27], ⟨areaIndex (0,6,7), true, (101149/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [116, 3, 139, 144, 35, 16, 46], ⟨areaIndex (2,3,7), true, (68291/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [117, 4, 140, 145, 126, 32], ⟨areaIndex (2,7,9), false, (71621/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [118, 5, 141, 146, 157, 24], ⟨areaIndex (3,4,7), true, (65921/500000)⟩⟩, ⟨.polynomial 34, [4, 3, 8], ⟨areaIndex (0,2,7), true, (33751/100000)⟩⟩, ⟨.polynomial 35, [189, 186, 17], ⟨areaIndex (0,3,4), true, (180541/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,4), true, (180541/500000)⟩, ⟨areaIndex (0,2,7), true, (33751/100000)⟩, ⟨areaIndex (3,4,7), true, (65921/500000)⟩, ⟨areaIndex (2,7,9), false, (71621/125000)⟩, ⟨areaIndex (2,3,7), true, (68291/500000)⟩, ⟨areaIndex (0,6,7), true, (101149/1000000)⟩, ⟨areaIndex (0,2,6), true, (13007/100000)⟩, ⟨areaIndex (6,7,9), true, (1381/10000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 36, [190, 5, 17], ⟨areaIndex (0,3,7), true, (161963/500000)⟩⟩, ⟨.polynomial 38, [188, 179, 17], ⟨areaIndex (0,4,8), true, (63549/200000)⟩⟩, ⟨.polynomial 40, [16, 165, 155], ⟨areaIndex (2,3,9), true, (300829/1000000)⟩⟩, ⟨.polynomial 41, [172, 166, 14], ⟨areaIndex (2,5,9), true, (79899/250000)⟩⟩, ⟨.polynomial 42, [171, 14, 23], ⟨areaIndex (2,1,7), true, (323679/1000000)⟩⟩, ⟨.polynomial 43, [7, 161, 156], ⟨areaIndex (3,4,5), true, (158921/500000)⟩⟩, ⟨.polynomial 44, [8, 38, 150], ⟨areaIndex (3,4,9), true, (394537/1000000)⟩⟩, ⟨.polynomial 45, [162, 24, 26], ⟨areaIndex (3,1,7), true, (69433/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,1,7), true, (69433/200000)⟩, ⟨areaIndex (3,4,9), true, (394537/1000000)⟩, ⟨areaIndex (3,4,5), true, (158921/500000)⟩, ⟨areaIndex (2,1,7), true, (323679/1000000)⟩, ⟨areaIndex (2,5,9), true, (79899/250000)⟩, ⟨areaIndex (2,3,9), true, (300829/1000000)⟩, ⟨areaIndex (0,4,8), true, (63549/200000)⟩, ⟨areaIndex (0,3,7), true, (161963/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [163, 161, 23], ⟨areaIndex (3,1,9), true, (332697/1000000)⟩⟩, ⟨.polynomial 48, [158, 153, 17], ⟨areaIndex (4,1,9), true, (71461/200000)⟩⟩, ⟨.polynomial 49, [157, 154, 17], ⟨areaIndex (4,6,9), true, (3241/10000)⟩⟩, ⟨.polynomial 2, [186, 181, 8, 36, 137], ⟨areaIndex (2,3,4), true, (21629/200000)⟩⟩, ⟨.polynomial 50, [125, 175, 182, 22, 15], ⟨areaIndex (2,4,6), true, (79037/500000)⟩⟩, ⟨.polynomial 7, [173, 157, 6, 162, 134], ⟨areaIndex (3,4,7), true, (132323/1000000)⟩⟩, ⟨.polynomial 11, [208, 4, 194, 186, 141], ⟨areaIndex (0,4,1), true, (6421/50000)⟩⟩, ⟨.polynomial 12, [39, 5, 195, 185, 149], ⟨areaIndex (2,1,9), true, (68481/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,1,9), true, (68481/500000)⟩, ⟨areaIndex (0,4,1), true, (6421/50000)⟩, ⟨areaIndex (3,4,7), true, (132323/1000000)⟩, ⟨areaIndex (2,4,6), true, (79037/500000)⟩, ⟨areaIndex (2,3,4), true, (21629/200000)⟩, ⟨areaIndex (4,6,9), true, (3241/10000)⟩, ⟨areaIndex (4,1,9), true, (71461/200000)⟩, ⟨areaIndex (3,1,9), true, (332697/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [10, 29, 42, 206, 173, 203, 36], ⟨areaIndex (0,5,6), true, (142721/1000000)⟩⟩, ⟨.polynomial 51, [7, 207, 8, 204, 10, 30, 37], ⟨areaIndex (0,6,9), true, (147743/1000000)⟩⟩, ⟨.polynomial 18, [168, 22, 14, 4, 188, 174, 150], ⟨areaIndex (3,7,9), true, (173237/1000000)⟩⟩, ⟨.polynomial 52, [176, 163, 11, 169, 175, 9, 142], ⟨areaIndex (5,1,7), true, (125089/1000000)⟩⟩, ⟨.polynomial 25, [6, 176, 171], ⟨areaIndex (3,4,5), true, (318323/1000000)⟩⟩, ⟨.polynomial 26, [7, 2, 165], ⟨areaIndex (3,4,9), true, (2491/6250)⟩⟩, ⟨.polynomial 27, [173, 171, 2], ⟨areaIndex (4,5,1), true, (311089/1000000)⟩⟩, ⟨.polynomial 54, [21, 162], ⟨areaIndex (2,4,8), true, (10343/100000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,4,8), true, (10343/100000)⟩, ⟨areaIndex (4,5,1), true, (311089/1000000)⟩, ⟨areaIndex (3,4,9), true, (2491/6250)⟩, ⟨areaIndex (3,4,5), true, (318323/1000000)⟩, ⟨areaIndex (5,1,7), true, (125089/1000000)⟩, ⟨areaIndex (3,7,9), true, (173237/1000000)⟩, ⟨areaIndex (0,6,9), true, (147743/1000000)⟩, ⟨areaIndex (0,5,6), true, (142721/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [25, 27], ⟨areaIndex (0,2,9), true, (5939/40000)⟩⟩, ⟨.polynomial 57, [14, 145], ⟨areaIndex (6,8,9), true, (19963/200000)⟩⟩, ⟨.polynomial 30, [14], ⟨areaIndex (2,3,1), true, (21629/200000)⟩⟩, ⟨.polynomial 31, [4], ⟨areaIndex (3,4,1), false, (688911/1000000)⟩⟩, ⟨.polynomial 32, [7], ⟨areaIndex (3,5,1), false, (681677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [168, 16, 216, 35, 41, 24, 178], ⟨areaIndex (1,6,7), true, (127159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [168, 199, 13, 36, 30, 18, 9], ⟨areaIndex (3,4,6), true, (5683/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [169, 200, 14, 37, 30, 35, 187], ⟨areaIndex (3,6,7), true, (133139/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,6,7), true, (133139/1000000)⟩, ⟨areaIndex (3,4,6), true, (5683/31250)⟩, ⟨areaIndex (1,6,7), true, (127159/1000000)⟩, ⟨areaIndex (3,5,1), false, (681677/1000000)⟩, ⟨areaIndex (3,4,1), false, (688911/1000000)⟩, ⟨areaIndex (2,3,1), true, (21629/200000)⟩, ⟨areaIndex (6,8,9), true, (19963/200000)⟩, ⟨areaIndex (0,2,9), true, (5939/40000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [110, 42, 37, 38, 30, 8, 177], ⟨areaIndex (4,6,8), true, (13509/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [169, 2, 220, 223, 213, 24, 23], ⟨areaIndex (1,6,9), true, (37211/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [167, 8, 16, 212, 230, 209, 31], ⟨areaIndex (2,3,6), true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [165, 24, 198, 22, 229, 20, 215], ⟨areaIndex (0,1,6), true, (48379/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [166, 180, 45, 149, 230, 21, 216], ⟨areaIndex (0,1,7), true, (107813/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [98, 7, 47, 204, 33, 180, 179], ⟨areaIndex (5,6,9), true, (3377/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [163, 189, 194, 24, 3, 25, 207], ⟨areaIndex (2,6,7), true, (107077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [164, 190, 195, 25, 36, 209, 35], ⟨areaIndex (2,7,9), true, (11521/31250)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,7,9), true, (11521/31250)⟩, ⟨areaIndex (2,6,7), true, (107077/1000000)⟩, ⟨areaIndex (5,6,9), true, (3377/25000)⟩, ⟨areaIndex (0,1,7), true, (107813/1000000)⟩, ⟨areaIndex (0,1,6), true, (48379/500000)⟩, ⟨areaIndex (2,3,6), true, (115051/1000000)⟩, ⟨areaIndex (1,6,9), true, (37211/250000)⟩, ⟨areaIndex (4,6,8), true, (13509/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [165, 191, 196, 26, 12, 11], ⟨areaIndex (3,1,7), false, (575933/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [166, 192, 197, 27, 32, 31, 184], ⟨areaIndex (1,7,9), true, (174437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [167, 193, 198, 28, 195, 31, 4], ⟨areaIndex (6,7,9), true, (28003/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 13, 11, 198, 239, 237, 44], ⟨areaIndex (0,2,6), true, (66241/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [165, 2, 188, 193, 231, 8, 26], ⟨areaIndex (0,6,7), true, (25613/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [166, 3, 189, 194, 33, 18, 42], ⟨areaIndex (2,3,7), true, (69639/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [167, 4, 190, 195, 176, 30], ⟨areaIndex (2,7,9), false, (4569/8000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [168, 5, 191, 196, 207, 25], ⟨areaIndex (3,4,7), true, (132973/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,4,7), true, (132973/1000000)⟩, ⟨areaIndex (2,7,9), false, (4569/8000)⟩, ⟨areaIndex (2,3,7), true, (69639/500000)⟩, ⟨areaIndex (0,6,7), true, (25613/250000)⟩, ⟨areaIndex (0,2,6), true, (66241/500000)⟩, ⟨areaIndex (6,7,9), true, (28003/200000)⟩, ⟨areaIndex (1,7,9), true, (174437/1000000)⟩, ⟨areaIndex (3,1,7), false, (575933/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [4, 3, 9], ⟨areaIndex (0,2,7), true, (342011/1000000)⟩⟩, ⟨.polynomial 36, [239, 4, 17], ⟨areaIndex (0,3,7), true, (328591/1000000)⟩⟩, ⟨.polynomial 38, [237, 228, 17], ⟨areaIndex (0,4,8), true, (32109/100000)⟩⟩, ⟨.polynomial 40, [16, 214, 204], ⟨areaIndex (2,3,9), true, (301051/1000000)⟩⟩, ⟨.polynomial 41, [221, 215, 14], ⟨areaIndex (2,5,9), true, (8027/25000)⟩⟩, ⟨.polynomial 42, [220, 14, 23], ⟨areaIndex (2,1,7), true, (81809/250000)⟩⟩, ⟨.polynomial 43, [6, 210, 205], ⟨areaIndex (3,4,5), true, (318973/1000000)⟩⟩, ⟨.polynomial 44, [7, 36, 199], ⟨areaIndex (3,4,9), true, (39921/100000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,4,9), true, (39921/100000)⟩, ⟨areaIndex (3,4,5), true, (318973/1000000)⟩, ⟨areaIndex (2,1,7), true, (81809/250000)⟩, ⟨areaIndex (2,5,9), true, (8027/25000)⟩, ⟨areaIndex (2,3,9), true, (301051/1000000)⟩, ⟨areaIndex (0,4,8), true, (32109/100000)⟩, ⟨areaIndex (0,3,7), true, (328591/1000000)⟩, ⟨areaIndex (0,2,7), true, (342011/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [211, 24, 26], ⟨areaIndex (3,1,7), true, (176649/500000)⟩⟩, ⟨.polynomial 46, [212, 210, 23], ⟨areaIndex (3,1,9), true, (83711/250000)⟩⟩, ⟨.polynomial 48, [207, 202, 16], ⟨areaIndex (4,1,9), true, (360437/1000000)⟩⟩, ⟨.polynomial 49, [206, 203, 16], ⟨areaIndex (4,6,9), true, (65203/200000)⟩⟩, ⟨.polynomial 2, [235, 230, 8, 36, 186], ⟨areaIndex (2,3,4), true, (109161/1000000)⟩⟩, ⟨.polynomial 50, [174, 224, 231, 22, 14], ⟨areaIndex (2,4,6), true, (7977/50000)⟩⟩, ⟨.polynomial 7, [222, 206, 6, 211, 183], ⟨areaIndex (3,4,7), true, (66539/500000)⟩⟩, ⟨.polynomial 11, [257, 4, 243, 235, 190], ⟨areaIndex (0,4,1), true, (64467/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,1), true, (64467/500000)⟩, ⟨areaIndex (3,4,7), true, (66539/500000)⟩, ⟨areaIndex (2,4,6), true, (7977/50000)⟩, ⟨areaIndex (2,3,4), true, (109161/1000000)⟩, ⟨areaIndex (4,6,9), true, (65203/200000)⟩, ⟨areaIndex (4,1,9), true, (360437/1000000)⟩, ⟨areaIndex (3,1,9), true, (83711/250000)⟩, ⟨areaIndex (3,1,7), true, (176649/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 12, [39, 5, 244, 234, 198], ⟨areaIndex (2,1,9), true, (140657/1000000)⟩⟩, ⟨.polynomial 15, [10, 29, 42, 255, 222, 252, 37], ⟨areaIndex (0,5,6), true, (36023/250000)⟩⟩, ⟨.polynomial 51, [7, 256, 8, 253, 10, 30, 38], ⟨areaIndex (0,6,9), true, (149929/1000000)⟩⟩, ⟨.polynomial 18, [217, 21, 14, 4, 237, 223, 199], ⟨areaIndex (3,7,9), true, (174237/1000000)⟩⟩, ⟨.polynomial 52, [225, 212, 11, 218, 224, 9, 191], ⟨areaIndex (5,1,7), true, (25223/200000)⟩⟩, ⟨.polynomial 25, [6, 225, 220], ⟨areaIndex (3,4,5), true, (159539/500000)⟩⟩, ⟨.polynomial 26, [7, 2, 214], ⟨areaIndex (3,4,9), true, (80063/200000)⟩⟩, ⟨.polynomial 27, [222, 220, 2], ⟨areaIndex (4,5,1), true, (62423/200000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,5,1), true, (62423/200000)⟩, ⟨areaIndex (3,4,9), true, (80063/200000)⟩, ⟨areaIndex (3,4,5), true, (159539/500000)⟩, ⟨areaIndex (5,1,7), true, (25223/200000)⟩, ⟨areaIndex (3,7,9), true, (174237/1000000)⟩, ⟨areaIndex (0,6,9), true, (149929/1000000)⟩, ⟨areaIndex (0,5,6), true, (36023/250000)⟩, ⟨areaIndex (2,1,9), true, (140657/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 54, [21, 211], ⟨areaIndex (2,4,8), true, (104519/1000000)⟩⟩, ⟨.polynomial 55, [24, 26], ⟨areaIndex (0,2,9), true, (151071/1000000)⟩⟩, ⟨.polynomial 57, [14, 194], ⟨areaIndex (6,8,9), true, (20081/200000)⟩⟩, ⟨.polynomial 30, [14], ⟨areaIndex (2,3,1), true, (109161/1000000)⟩⟩, ⟨.polynomial 31, [4], ⟨areaIndex (3,4,1), false, (137577/200000)⟩⟩, ⟨.polynomial 32, [7], ⟨areaIndex (3,5,1), false, (340461/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [217, 16, 265, 34, 41, 24, 227], ⟨areaIndex (1,6,7), true, (25599/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [218, 17, 266, 35, 259, 14, 20], ⟨areaIndex (1,6,9), true, (37693/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,6,9), true, (37693/250000)⟩, ⟨areaIndex (1,6,7), true, (25599/200000)⟩, ⟨areaIndex (3,5,1), false, (340461/500000)⟩, ⟨areaIndex (3,4,1), false, (137577/200000)⟩, ⟨areaIndex (2,3,1), true, (109161/1000000)⟩, ⟨areaIndex (6,8,9), true, (20081/200000)⟩, ⟨areaIndex (0,2,9), true, (151071/1000000)⟩, ⟨areaIndex (2,4,8), true, (104519/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [218, 249, 14, 36, 30, 34, 236], ⟨areaIndex (3,6,7), true, (134417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [159, 42, 36, 37, 30, 8, 226], ⟨areaIndex (4,6,8), true, (34051/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [215, 7, 15, 260, 278, 257, 30], ⟨areaIndex (2,3,6), true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [213, 23, 246, 21, 277, 19, 263], ⟨areaIndex (0,1,6), true, (24203/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [214, 228, 44, 197, 278, 20, 264], ⟨areaIndex (0,1,7), true, (54057/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [146, 6, 46, 252, 32, 228, 227], ⟨areaIndex (5,6,9), true, (67817/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [211, 237, 242, 23, 3, 24, 255], ⟨areaIndex (2,6,7), true, (53659/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [212, 238, 243, 24, 35, 257, 34], ⟨areaIndex (2,7,9), true, (14767/40000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,7,9), true, (14767/40000)⟩, ⟨areaIndex (2,6,7), true, (53659/500000)⟩, ⟨areaIndex (5,6,9), true, (67817/500000)⟩, ⟨areaIndex (0,1,7), true, (54057/500000)⟩, ⟨areaIndex (0,1,6), true, (24203/250000)⟩, ⟨areaIndex (2,3,6), true, (4603/40000)⟩, ⟨areaIndex (4,6,8), true, (34051/250000)⟩, ⟨areaIndex (3,6,7), true, (134417/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [213, 239, 244, 25, 11, 10], ⟨areaIndex (3,1,7), false, (287563/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [214, 240, 245, 26, 31, 30, 232], ⟨areaIndex (1,7,9), true, (17529/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [215, 241, 246, 27, 243, 30, 4], ⟨areaIndex (6,7,9), true, (35127/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 12, 10, 246, 287, 285, 42], ⟨areaIndex (0,2,6), true, (26653/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [213, 2, 236, 241, 279, 8, 25], ⟨areaIndex (0,6,7), true, (51407/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [214, 3, 237, 242, 32, 17, 41], ⟨areaIndex (2,3,7), true, (28033/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [215, 4, 238, 243, 224, 29], ⟨areaIndex (2,7,9), false, (17829/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [216, 5, 239, 244, 255, 24], ⟨areaIndex (3,4,7), true, (16657/125000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,4,7), true, (16657/125000)⟩, ⟨areaIndex (2,7,9), false, (17829/31250)⟩, ⟨areaIndex (2,3,7), true, (28033/200000)⟩, ⟨areaIndex (0,6,7), true, (51407/500000)⟩, ⟨areaIndex (0,2,6), true, (26653/200000)⟩, ⟨areaIndex (6,7,9), true, (35127/250000)⟩, ⟨areaIndex (1,7,9), true, (17529/100000)⟩, ⟨areaIndex (3,1,7), false, (287563/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [4, 3, 9], ⟨areaIndex (0,2,7), true, (343397/1000000)⟩⟩, ⟨.polynomial 36, [287, 4, 16], ⟨areaIndex (0,3,7), true, (330231/1000000)⟩⟩, ⟨.polynomial 38, [285, 276, 16], ⟨areaIndex (0,4,8), true, (80551/250000)⟩⟩, ⟨.polynomial 40, [16, 262, 252], ⟨areaIndex (2,3,9), true, (12043/40000)⟩⟩, ⟨.polynomial 41, [269, 263, 14], ⟨areaIndex (2,5,9), true, (160817/500000)⟩⟩, ⟨.polynomial 42, [268, 14, 22], ⟨areaIndex (2,1,7), true, (328313/1000000)⟩⟩, ⟨.polynomial 43, [6, 258, 253], ⟨areaIndex (3,4,5), true, (39907/125000)⟩⟩, ⟨.polynomial 44, [7, 35, 247], ⟨areaIndex (3,4,9), true, (400493/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,9), true, (400493/1000000)⟩, ⟨areaIndex (3,4,5), true, (39907/125000)⟩, ⟨areaIndex (2,1,7), true, (328313/1000000)⟩, ⟨areaIndex (2,5,9), true, (160817/500000)⟩, ⟨areaIndex (2,3,9), true, (12043/40000)⟩, ⟨areaIndex (0,4,8), true, (80551/250000)⟩, ⟨areaIndex (0,3,7), true, (330231/1000000)⟩, ⟨areaIndex (0,2,7), true, (343397/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 45, [259, 23, 25], ⟨areaIndex (3,1,7), true, (88853/250000)⟩⟩, ⟨.polynomial 46, [260, 258, 25], ⟨areaIndex (3,1,9), true, (84193/250000)⟩⟩, ⟨.polynomial 48, [255, 250, 16], ⟨areaIndex (4,1,9), true, (36129/100000)⟩⟩, ⟨.polynomial 49, [254, 251, 16], ⟨areaIndex (4,6,9), true, (81627/250000)⟩⟩, ⟨.polynomial 2, [283, 278, 8, 35, 234], ⟨areaIndex (2,3,4), true, (54769/500000)⟩⟩, ⟨.polynomial 50, [222, 272, 279, 22, 14], ⟨areaIndex (2,4,6), true, (4/25)⟩⟩, ⟨.polynomial 7, [270, 254, 6, 259, 231], ⟨areaIndex (3,4,7), true, (26657/200000)⟩⟩, ⟨.polynomial 11, [305, 4, 291, 283, 238], ⟨areaIndex (0,4,1), true, (64537/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,4,1), true, (64537/500000)⟩, ⟨areaIndex (3,4,7), true, (26657/200000)⟩, ⟨areaIndex (2,4,6), true, (4/25)⟩, ⟨areaIndex (2,3,4), true, (54769/500000)⟩, ⟨areaIndex (4,6,9), true, (81627/250000)⟩, ⟨areaIndex (4,1,9), true, (36129/100000)⟩, ⟨areaIndex (3,1,9), true, (84193/250000)⟩, ⟨areaIndex (3,1,7), true, (88853/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 12, [38, 5, 292, 282, 246], ⟨areaIndex (2,1,9), true, (5677/40000)⟩⟩, ⟨.polynomial 15, [10, 29, 41, 303, 270, 300, 36], ⟨areaIndex (0,5,6), true, (144511/1000000)⟩⟩, ⟨.polynomial 51, [7, 304, 8, 301, 10, 30, 37], ⟨areaIndex (0,6,9), true, (7537/50000)⟩⟩, ⟨.polynomial 18, [265, 21, 14, 4, 285, 271, 247], ⟨areaIndex (3,7,9), true, (174559/1000000)⟩⟩, ⟨.polynomial 52, [273, 260, 11, 266, 272, 9, 239], ⟨areaIndex (5,1,7), true, (31611/250000)⟩⟩, ⟨.polynomial 25, [6, 273, 268], ⟨areaIndex (3,4,5), true, (63857/200000)⟩⟩, ⟨.polynomial 26, [7, 2, 262], ⟨areaIndex (3,4,9), true, (100211/250000)⟩⟩, ⟨.polynomial 27, [270, 268, 2], ⟨areaIndex (4,5,1), true, (78111/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,5,1), true, (78111/250000)⟩, ⟨areaIndex (3,4,9), true, (100211/250000)⟩, ⟨areaIndex (3,4,5), true, (63857/200000)⟩, ⟨areaIndex (5,1,7), true, (31611/250000)⟩, ⟨areaIndex (3,7,9), true, (174559/1000000)⟩, ⟨areaIndex (0,6,9), true, (7537/50000)⟩, ⟨areaIndex (0,5,6), true, (144511/1000000)⟩, ⟨areaIndex (2,1,9), true, (5677/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 54, [21, 259], ⟨areaIndex (2,4,8), true, (104881/1000000)⟩⟩, ⟨.polynomial 55, [24, 26], ⟨areaIndex (0,2,9), true, (37971/250000)⟩⟩, ⟨.polynomial 57, [14, 242], ⟨areaIndex (6,8,9), true, (100557/1000000)⟩⟩, ⟨.polynomial 30, [14], ⟨areaIndex (2,3,1), true, (54769/500000)⟩⟩, ⟨.polynomial 31, [4], ⟨areaIndex (3,4,1), false, (171889/250000)⟩⟩, ⟨.polynomial 32, [7], ⟨areaIndex (3,5,1), false, (136143/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [265, 16, 313, 34, 41, 24, 275], ⟨areaIndex (1,6,7), true, (6411/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [266, 17, 314, 35, 307, 14, 20], ⟨areaIndex (1,6,9), true, (151411/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,6,9), true, (151411/1000000)⟩, ⟨areaIndex (1,6,7), true, (6411/50000)⟩, ⟨areaIndex (3,5,1), false, (136143/200000)⟩, ⟨areaIndex (3,4,1), false, (171889/250000)⟩, ⟨areaIndex (2,3,1), true, (54769/500000)⟩, ⟨areaIndex (6,8,9), true, (100557/1000000)⟩, ⟨areaIndex (0,2,9), true, (37971/250000)⟩, ⟨areaIndex (2,4,8), true, (104881/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [266, 297, 14, 36, 30, 34, 284], ⟨areaIndex (3,6,7), true, (33713/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [207, 42, 36, 37, 30, 8, 274], ⟨areaIndex (4,6,8), true, (17071/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [263, 7, 15, 308, 326, 305, 30], ⟨areaIndex (2,3,6), true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [261, 23, 294, 21, 325, 19, 311], ⟨areaIndex (0,1,6), true, (96827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [262, 276, 44, 245, 326, 20, 312], ⟨areaIndex (0,1,7), true, (54097/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [194, 6, 46, 300, 32, 276, 275], ⟨areaIndex (5,6,9), true, (135813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [259, 285, 290, 23, 3, 24, 303], ⟨areaIndex (2,6,7), true, (107393/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [260, 286, 291, 24, 35, 305, 34], ⟨areaIndex (2,7,9), true, (14773/40000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,7,9), true, (14773/40000)⟩, ⟨areaIndex (2,6,7), true, (107393/1000000)⟩, ⟨areaIndex (5,6,9), true, (135813/1000000)⟩, ⟨areaIndex (0,1,7), true, (54097/500000)⟩, ⟨areaIndex (0,1,6), true, (96827/1000000)⟩, ⟨areaIndex (2,3,6), true, (115077/1000000)⟩, ⟨areaIndex (4,6,8), true, (17071/125000)⟩, ⟨areaIndex (3,6,7), true, (33713/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [261, 287, 292, 25, 11, 10], ⟨areaIndex (3,1,7), false, (143719/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [262, 288, 293, 26, 31, 30, 280], ⟨areaIndex (1,7,9), true, (175739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [263, 289, 294, 27, 291, 30, 4], ⟨areaIndex (6,7,9), true, (35161/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 12, 10, 294, 335, 333, 42], ⟨areaIndex (0,2,6), true, (133507/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [261, 2, 284, 289, 327, 8, 25], ⟨areaIndex (0,6,7), true, (102947/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [262, 3, 285, 290, 32, 17, 41], ⟨areaIndex (2,3,7), true, (28097/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [263, 4, 286, 291, 272, 29], ⟨areaIndex (2,7,9), false, (570323/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [264, 5, 287, 292, 303, 24], ⟨areaIndex (3,4,7), true, (66671/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,4,7), true, (66671/500000)⟩, ⟨areaIndex (2,7,9), false, (570323/1000000)⟩, ⟨areaIndex (2,3,7), true, (28097/200000)⟩, ⟨areaIndex (0,6,7), true, (102947/1000000)⟩, ⟨areaIndex (0,2,6), true, (133507/1000000)⟩, ⟨areaIndex (6,7,9), true, (35161/250000)⟩, ⟨areaIndex (1,7,9), true, (175739/1000000)⟩, ⟨areaIndex (3,1,7), false, (143719/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 34, [4, 3, 9], ⟨areaIndex (0,2,7), true, (343847/1000000)⟩⟩, ⟨.polynomial 36, [335, 4, 16], ⟨areaIndex (0,3,7), true, (330799/1000000)⟩⟩, ⟨.polynomial 38, [333, 324, 16], ⟨areaIndex (0,4,8), true, (40321/125000)⟩⟩, ⟨.polynomial 40, [16, 310, 300], ⟨areaIndex (2,3,9), true, (301077/1000000)⟩⟩, ⟨.polynomial 41, [317, 311, 14], ⟨areaIndex (2,5,9), true, (321813/1000000)⟩⟩, ⟨.polynomial 42, [316, 14, 22], ⟨areaIndex (2,1,7), true, (328613/1000000)⟩⟩, ⟨.polynomial 43, [6, 306, 301], ⟨areaIndex (3,4,5), true, (159671/500000)⟩⟩, ⟨.polynomial 44, [7, 35, 295], ⟨areaIndex (3,4,9), true, (400901/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,4,9), true, (400901/1000000)⟩, ⟨areaIndex (3,4,5), true, (159671/500000)⟩, ⟨areaIndex (2,1,7), true, (328613/1000000)⟩, ⟨areaIndex (2,5,9), true, (321813/1000000)⟩, ⟨areaIndex (2,3,9), true, (301077/1000000)⟩, ⟨areaIndex (0,4,8), true, (40321/125000)⟩, ⟨areaIndex (0,3,7), true, (330799/1000000)⟩, ⟨areaIndex (0,2,7), true, (343847/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [307, 23, 25], ⟨areaIndex (3,1,7), true, (44509/125000)⟩⟩, ⟨.polynomial 46, [308, 306, 25], ⟨areaIndex (3,1,9), true, (337411/1000000)⟩⟩, ⟨.polynomial 48, [303, 298, 16], ⟨areaIndex (4,1,9), true, (361739/1000000)⟩⟩, ⟨.polynomial 49, [302, 299, 16], ⟨areaIndex (4,6,9), true, (81661/250000)⟩⟩, ⟨.polynomial 2, [331, 326, 8, 35, 282], ⟨areaIndex (2,3,4), true, (109663/1000000)⟩⟩, ⟨.polynomial 50, [270, 320, 327, 22, 14], ⟨areaIndex (2,4,6), true, (160149/1000000)⟩⟩, ⟨.polynomial 7, [318, 302, 6, 307, 279], ⟨areaIndex (3,4,7), true, (133351/1000000)⟩⟩, ⟨.polynomial 11, [353, 4, 339, 331, 286], ⟨areaIndex (0,4,1), true, (32287/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,4,1), true, (32287/250000)⟩, ⟨areaIndex (3,4,7), true, (133351/1000000)⟩, ⟨areaIndex (2,4,6), true, (160149/1000000)⟩, ⟨areaIndex (2,3,4), true, (109663/1000000)⟩, ⟨areaIndex (4,6,9), true, (81661/250000)⟩, ⟨areaIndex (4,1,9), true, (361739/1000000)⟩, ⟨areaIndex (3,1,9), true, (337411/1000000)⟩, ⟨areaIndex (3,1,7), true, (44509/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 12, [38, 5, 340, 330, 294], ⟨areaIndex (2,1,9), true, (35589/250000)⟩⟩, ⟨.polynomial 15, [10, 29, 41, 351, 318, 348, 36], ⟨areaIndex (0,5,6), true, (36161/250000)⟩⟩, ⟨.polynomial 51, [7, 352, 8, 349, 10, 30, 37], ⟨areaIndex (0,6,9), true, (75513/500000)⟩⟩, ⟨.polynomial 18, [313, 21, 14, 4, 333, 319, 295], ⟨areaIndex (3,7,9), true, (43667/250000)⟩⟩, ⟨.polynomial 52, [321, 308, 11, 314, 320, 9, 287], ⟨areaIndex (5,1,7), true, (126567/1000000)⟩⟩, ⟨.polynomial 25, [6, 321, 316], ⟨areaIndex (3,4,5), true, (319351/1000000)⟩⟩, ⟨.polynomial 26, [7, 2, 310], ⟨areaIndex (3,4,9), true, (401019/1000000)⟩⟩, ⟨.polynomial 27, [318, 316, 2], ⟨areaIndex (4,5,1), true, (312567/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,5,1), true, (312567/1000000)⟩, ⟨areaIndex (3,4,9), true, (401019/1000000)⟩, ⟨areaIndex (3,4,5), true, (319351/1000000)⟩, ⟨areaIndex (5,1,7), true, (126567/1000000)⟩, ⟨areaIndex (3,7,9), true, (43667/250000)⟩, ⟨areaIndex (0,6,9), true, (75513/500000)⟩, ⟨areaIndex (0,5,6), true, (36161/250000)⟩, ⟨areaIndex (2,1,9), true, (35589/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [21, 307], ⟨areaIndex (2,4,8), true, (21/200)⟩⟩, ⟨.polynomial 55, [24, 26], ⟨areaIndex (0,2,9), true, (19019/125000)⟩⟩, ⟨.polynomial 30, [13], ⟨areaIndex (2,3,1), true, (109663/1000000)⟩⟩, ⟨.polynomial 31, [3], ⟨areaIndex (3,4,1), false, (687433/1000000)⟩⟩, ⟨.polynomial 32, [6], ⟨areaIndex (3,5,1), false, (680649/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [312, 15, 360, 33, 40, 23, 322], ⟨areaIndex (1,6,7), true, (128283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [313, 16, 361, 34, 354, 13, 19], ⟨areaIndex (1,6,9), true, (3033/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [313, 344, 13, 35, 29, 33, 331], ⟨areaIndex (3,6,7), true, (27001/200000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,6,7), true, (27001/200000)⟩, ⟨areaIndex (1,6,9), true, (3033/20000)⟩, ⟨areaIndex (1,6,7), true, (128283/1000000)⟩, ⟨areaIndex (3,5,1), false, (680649/1000000)⟩, ⟨areaIndex (3,4,1), false, (687433/1000000)⟩, ⟨areaIndex (2,3,1), true, (109663/1000000)⟩, ⟨areaIndex (0,2,9), true, (19019/125000)⟩, ⟨areaIndex (2,4,8), true, (21/200)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [254, 41, 35, 36, 29, 7, 321], ⟨areaIndex (4,6,8), true, (136687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [307, 21, 340, 19, 371, 17, 357], ⟨areaIndex (0,1,6), true, (19367/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [308, 322, 42, 291, 372, 18, 358], ⟨areaIndex (0,1,7), true, (108231/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [240, 5, 44, 346, 30, 322, 321], ⟨areaIndex (5,6,9), true, (33967/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [305, 331, 336, 21, 49, 22, 349], ⟨areaIndex (2,6,7), true, (107417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [306, 332, 337, 22, 33, 351, 32], ⟨areaIndex (2,7,9), true, (36937/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [307, 333, 338, 23, 10, 9], ⟨areaIndex (3,1,7), false, (114957/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [308, 334, 339, 24, 29, 28, 326], ⟨areaIndex (1,7,9), true, (35183/200000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (1,7,9), true, (35183/200000)⟩, ⟨areaIndex (3,1,7), false, (114957/200000)⟩, ⟨areaIndex (2,7,9), true, (36937/100000)⟩, ⟨areaIndex (2,6,7), true, (107417/1000000)⟩, ⟨areaIndex (5,6,9), true, (33967/250000)⟩, ⟨areaIndex (0,1,7), true, (108231/1000000)⟩, ⟨areaIndex (0,1,6), true, (19367/200000)⟩, ⟨areaIndex (4,6,8), true, (136687/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [309, 335, 340, 25, 337, 28, 4], ⟨areaIndex (6,7,9), true, (35171/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 11, 9, 340, 381, 379, 40], ⟨areaIndex (0,2,6), true, (66793/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [307, 2, 330, 335, 373, 8, 23], ⟨areaIndex (0,6,7), true, (20599/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [308, 3, 331, 336, 30, 16, 39], ⟨areaIndex (2,3,7), true, (14059/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [309, 4, 332, 337, 318, 27], ⟨areaIndex (2,7,9), false, (570253/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [310, 5, 333, 338, 349, 22], ⟨areaIndex (3,4,7), true, (13337/100000)⟩⟩, ⟨.polynomial 34, [4, 3, 9], ⟨areaIndex (0,2,7), true, (171999/500000)⟩⟩, ⟨.polynomial 36, [381, 4, 15], ⟨areaIndex (0,3,7), true, (331/1000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,3,7), true, (331/1000)⟩, ⟨areaIndex (0,2,7), true, (171999/500000)⟩, ⟨areaIndex (3,4,7), true, (13337/100000)⟩, ⟨areaIndex (2,7,9), false, (570253/1000000)⟩, ⟨areaIndex (2,3,7), true, (14059/100000)⟩, ⟨areaIndex (0,6,7), true, (20599/200000)⟩, ⟨areaIndex (0,2,6), true, (66793/500000)⟩, ⟨areaIndex (6,7,9), true, (35171/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [379, 370, 15], ⟨areaIndex (0,4,8), true, (322687/1000000)⟩⟩, ⟨.polynomial 41, [362, 356, 13], ⟨areaIndex (2,5,9), true, (80467/250000)⟩⟩, ⟨.polynomial 42, [361, 13, 20], ⟨areaIndex (2,1,7), true, (3287/10000)⟩⟩, ⟨.polynomial 43, [5, 351, 346], ⟨areaIndex (3,4,5), true, (31937/100000)⟩⟩, ⟨.polynomial 44, [6, 32, 340], ⟨areaIndex (3,4,9), true, (200519/500000)⟩⟩, ⟨.polynomial 45, [352, 21, 23], ⟨areaIndex (3,1,7), true, (5567/15625)⟩⟩, ⟨.polynomial 46, [353, 351, 23], ⟨areaIndex (3,1,9), true, (6753/20000)⟩⟩, ⟨.polynomial 48, [348, 343, 15], ⟨areaIndex (4,1,9), true, (72383/200000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (4,1,9), true, (72383/200000)⟩, ⟨areaIndex (3,1,9), true, (6753/20000)⟩, ⟨areaIndex (3,1,7), true, (5567/15625)⟩, ⟨areaIndex (3,4,9), true, (200519/500000)⟩, ⟨areaIndex (3,4,5), true, (31937/100000)⟩, ⟨areaIndex (2,1,7), true, (3287/10000)⟩, ⟨areaIndex (2,5,9), true, (80467/250000)⟩, ⟨areaIndex (0,4,8), true, (322687/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 49, [347, 344, 15], ⟨areaIndex (4,6,9), true, (81671/250000)⟩⟩, ⟨.polynomial 2, [376, 371, 53, 32, 327], ⟨areaIndex (2,3,4), true, (13713/125000)⟩⟩, ⟨.polynomial 50, [315, 365, 372, 21, 13], ⟨areaIndex (2,4,6), true, (160197/1000000)⟩⟩, ⟨.polynomial 7, [363, 347, 6, 352, 324], ⟨areaIndex (3,4,7), true, (133373/1000000)⟩⟩, ⟨.polynomial 11, [398, 4, 384, 376, 331], ⟨areaIndex (0,4,1), true, (129177/1000000)⟩⟩, ⟨.polynomial 12, [35, 5, 385, 375, 339], ⟨areaIndex (2,1,9), true, (17813/125000)⟩⟩, ⟨.polynomial 15, [10, 28, 38, 396, 363, 393, 34], ⟨areaIndex (0,5,6), true, (72347/500000)⟩⟩, ⟨.polynomial 51, [7, 397, 8, 394, 10, 29, 35], ⟨areaIndex (0,6,9), true, (151133/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,6,9), true, (151133/1000000)⟩, ⟨areaIndex (0,5,6), true, (72347/500000)⟩, ⟨areaIndex (2,1,9), true, (17813/125000)⟩, ⟨areaIndex (0,4,1), true, (129177/1000000)⟩, ⟨areaIndex (3,4,7), true, (133373/1000000)⟩, ⟨areaIndex (2,4,6), true, (160197/1000000)⟩, ⟨areaIndex (2,3,4), true, (13713/125000)⟩, ⟨areaIndex (4,6,9), true, (81671/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 18, [358, 20, 14, 4, 378, 364, 340], ⟨areaIndex (3,7,9), true, (174703/1000000)⟩⟩, ⟨.polynomial 52, [366, 353, 11, 359, 365, 9, 332], ⟨areaIndex (5,1,7), true, (12661/100000)⟩⟩, ⟨.polynomial 25, [6, 366, 361], ⟨areaIndex (3,4,5), true, (319373/1000000)⟩⟩, ⟨.polynomial 26, [7, 2, 355], ⟨areaIndex (3,4,9), true, (100269/250000)⟩⟩, ⟨.polynomial 27, [363, 361, 2], ⟨areaIndex (4,5,1), true, (31261/100000)⟩⟩, ⟨.polynomial 54, [20, 352], ⟨areaIndex (2,4,8), true, (52519/500000)⟩⟩, ⟨.polynomial 30, [12], ⟨areaIndex (2,3,1), true, (13713/125000)⟩⟩, ⟨.polynomial 31, [2], ⟨areaIndex (3,4,1), false, (68739/100000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,4,1), false, (68739/100000)⟩, ⟨areaIndex (2,3,1), true, (13713/125000)⟩, ⟨areaIndex (2,4,8), true, (52519/500000)⟩, ⟨areaIndex (4,5,1), true, (31261/100000)⟩, ⟨areaIndex (3,4,9), true, (100269/250000)⟩, ⟨areaIndex (3,4,5), true, (319373/1000000)⟩, ⟨areaIndex (5,1,7), true, (12661/100000)⟩, ⟨areaIndex (3,7,9), true, (174703/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 32, [5], ⟨areaIndex (3,5,1), false, (680627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [356, 14, 404, 31, 38, 22, 366], ⟨areaIndex (1,6,7), true, (8019/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [357, 15, 405, 32, 398, 12, 18], ⟨areaIndex (1,6,9), true, (30347/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [357, 388, 12, 33, 27, 31, 375], ⟨areaIndex (3,6,7), true, (135057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [298, 39, 33, 34, 27, 6, 365], ⟨areaIndex (4,6,8), true, (5469/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [351, 20, 384, 18, 415, 16, 401], ⟨areaIndex (0,1,6), true, (48419/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [352, 366, 40, 335, 416, 17, 402], ⟨areaIndex (0,1,7), true, (21649/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [284, 5, 42, 390, 29, 366, 365], ⟨areaIndex (5,6,9), true, (27177/200000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (5,6,9), true, (27177/200000)⟩, ⟨areaIndex (0,1,7), true, (21649/200000)⟩, ⟨areaIndex (0,1,6), true, (48419/500000)⟩, ⟨areaIndex (4,6,8), true, (5469/40000)⟩, ⟨areaIndex (3,6,7), true, (135057/1000000)⟩, ⟨areaIndex (1,6,9), true, (30347/200000)⟩, ⟨areaIndex (1,6,7), true, (8019/62500)⟩, ⟨areaIndex (3,5,1), false, (680627/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [349, 375, 380, 20, 93, 21, 393], ⟨areaIndex (2,6,7), true, (4297/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [350, 376, 381, 21, 9, 8], ⟨areaIndex (3,1,7), false, (287377/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [351, 377, 382, 22, 27, 26, 369], ⟨areaIndex (1,7,9), true, (87991/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [352, 378, 383, 23, 380, 26, 3], ⟨areaIndex (6,7,9), true, (17587/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 10, 8, 383, 424, 422, 37], ⟨areaIndex (0,2,6), true, (133613/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [350, 2, 373, 378, 416, 7, 21], ⟨areaIndex (0,6,7), true, (103013/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [351, 3, 374, 379, 28, 15, 82], ⟨areaIndex (2,3,7), true, (9/64)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [352, 4, 375, 380, 361, 25], ⟨areaIndex (2,7,9), false, (570229/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,7,9), false, (570229/1000000)⟩, ⟨areaIndex (2,3,7), true, (9/64)⟩, ⟨areaIndex (0,6,7), true, (103013/1000000)⟩, ⟨areaIndex (0,2,6), true, (133613/1000000)⟩, ⟨areaIndex (6,7,9), true, (17587/125000)⟩, ⟨areaIndex (1,7,9), true, (87991/500000)⟩, ⟨areaIndex (3,1,7), false, (287377/500000)⟩, ⟨areaIndex (2,6,7), true, (4297/40000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [353, 5, 376, 381, 392, 20], ⟨areaIndex (3,4,7), true, (133379/1000000)⟩⟩, ⟨.polynomial 34, [4, 3, 8], ⟨areaIndex (0,2,7), true, (344051/1000000)⟩⟩, ⟨.polynomial 36, [424, 4, 14], ⟨areaIndex (0,3,7), true, (33107/100000)⟩⟩, ⟨.polynomial 38, [422, 413, 14], ⟨areaIndex (0,4,8), true, (12909/40000)⟩⟩, ⟨.polynomial 42, [403, 11, 18], ⟨areaIndex (2,1,7), true, (328729/1000000)⟩⟩, ⟨.polynomial 43, [4, 393, 388], ⟨areaIndex (3,4,5), true, (319379/1000000)⟩⟩, ⟨.polynomial 44, [5, 29, 382], ⟨areaIndex (3,4,9), true, (200541/500000)⟩⟩, ⟨.polynomial 45, [394, 19, 21], ⟨areaIndex (3,1,7), true, (356361/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,1,7), true, (356361/1000000)⟩, ⟨areaIndex (3,4,9), true, (200541/500000)⟩, ⟨areaIndex (3,4,5), true, (319379/1000000)⟩, ⟨areaIndex (2,1,7), true, (328729/1000000)⟩, ⟨areaIndex (0,4,8), true, (12909/40000)⟩, ⟨areaIndex (0,3,7), true, (33107/100000)⟩, ⟨areaIndex (0,2,7), true, (344051/1000000)⟩, ⟨areaIndex (3,4,7), true, (133379/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 46, [395, 393, 21], ⟨areaIndex (3,1,9), true, (67547/200000)⟩⟩, ⟨.polynomial 48, [390, 385, 14], ⟨areaIndex (4,1,9), true, (180991/500000)⟩⟩, ⟨.polynomial 49, [389, 386, 14], ⟨areaIndex (4,6,9), true, (40837/125000)⟩⟩, ⟨.polynomial 50, [356, 406, 413, 18, 11], ⟨areaIndex (2,4,6), true, (80107/500000)⟩⟩, ⟨.polynomial 7, [404, 388, 5, 393, 365], ⟨areaIndex (3,4,7), true, (6669/50000)⟩⟩, ⟨.polynomial 11, [439, 3, 425, 417, 372], ⟨areaIndex (0,4,1), true, (32297/250000)⟩⟩, ⟨.polynomial 15, [8, 24, 33, 436, 403, 433, 30], ⟨areaIndex (0,5,6), true, (144711/1000000)⟩⟩, ⟨.polynomial 51, [5, 437, 6, 434, 8, 25, 31], ⟨areaIndex (0,6,9), true, (151171/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,6,9), true, (151171/1000000)⟩, ⟨areaIndex (0,5,6), true, (144711/1000000)⟩, ⟨areaIndex (0,4,1), true, (32297/250000)⟩, ⟨areaIndex (3,4,7), true, (6669/50000)⟩, ⟨areaIndex (2,4,6), true, (80107/500000)⟩, ⟨areaIndex (4,6,9), true, (40837/125000)⟩, ⟨areaIndex (4,1,9), true, (180991/500000)⟩, ⟨areaIndex (3,1,9), true, (67547/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 52, [405, 392, 8, 398, 404, 6, 371], ⟨areaIndex (5,1,7), true, (63313/500000)⟩⟩, ⟨.polynomial 25, [4, 405, 400], ⟨areaIndex (3,4,5), true, (15969/50000)⟩⟩, ⟨.polynomial 27, [401, 399, 1], ⟨areaIndex (4,5,1), true, (156313/500000)⟩⟩, ⟨.polynomial 54, [15, 390], ⟨areaIndex (2,4,8), true, (105051/1000000)⟩⟩, ⟨.polynomial 31, [1], ⟨areaIndex (3,4,1), false, (343687/500000)⟩⟩, ⟨.polynomial 32, [3], ⟨areaIndex (3,5,1), false, (34031/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [393, 10, 441, 25, 31, 17, 403], ⟨areaIndex (1,6,7), true, (128311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [393, 424, 8, 26, 20, 24, 411], ⟨areaIndex (3,6,7), true, (5403/40000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,6,7), true, (5403/40000)⟩, ⟨areaIndex (1,6,7), true, (128311/1000000)⟩, ⟨areaIndex (3,5,1), false, (34031/50000)⟩, ⟨areaIndex (3,4,1), false, (343687/500000)⟩, ⟨areaIndex (2,4,8), true, (105051/1000000)⟩, ⟨areaIndex (4,5,1), true, (156313/500000)⟩, ⟨areaIndex (3,4,5), true, (15969/50000)⟩, ⟨areaIndex (5,1,7), true, (63313/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [334, 31, 26, 27, 20, 4, 401], ⟨areaIndex (4,6,8), true, (68369/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [387, 14, 420, 13, 451, 11, 437], ⟨areaIndex (0,1,6), true, (96839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [383, 409, 414, 13, 127, 14, 427], ⟨areaIndex (2,6,7), true, (107427/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [384, 410, 415, 14, 6, 5], ⟨areaIndex (3,1,7), false, (574743/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [385, 411, 416, 15, 19, 18, 403], ⟨areaIndex (1,7,9), true, (176007/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 6, 5, 416, 457, 455, 27], ⟨areaIndex (0,2,6), true, (66811/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [383, 1, 406, 411, 449, 4, 14], ⟨areaIndex (0,6,7), true, (103019/1000000)⟩⟩, ⟨.polynomial 38, [450, 441, 6], ⟨areaIndex (0,4,8), true, (161369/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,4,8), true, (161369/500000)⟩, ⟨areaIndex (0,6,7), true, (103019/1000000)⟩, ⟨areaIndex (0,2,6), true, (66811/500000)⟩, ⟨areaIndex (1,7,9), true, (176007/1000000)⟩, ⟨areaIndex (3,1,7), false, (574743/1000000)⟩, ⟨areaIndex (2,6,7), true, (107427/1000000)⟩, ⟨areaIndex (0,1,6), true, (96839/1000000)⟩, ⟨areaIndex (4,6,8), true, (68369/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 54, [0, 403], ⟨areaIndex (2,4,8), true, (21011/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [343, 6, 2, 3, 1, 0, 410], ⟨areaIndex (4,6,8), true, (68371/500000)⟩⟩, ⟨.polynomial 38, [453, 444, 0], ⟨areaIndex (0,4,8), true, (161371/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,4,8), true, (161371/500000)⟩, ⟨areaIndex (4,6,8), true, (68371/500000)⟩, ⟨areaIndex (2,4,8), true, (21011/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-161371/500000),[])]

def coordinateFactors : List Polynomial := [factor0]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,8), true, (161371/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((161371/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(287709/500000)), ((212291/500000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(690253/1000000)), ((43301/200000),(43143/62500)), ((258719/500000),(220/251)), ((258709/500000),(838387/1000000)), ((76471/125000),1), ((31/251),(553753/1000000)), ((31/251),(553493/1000000)), ((786429/1000000),1)]

def cutGroup0 : List Cut := [⟨0,11,false,(553753/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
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
  exact coordinate_bounds p hbox hs hstate48


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpp.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRpmmppmmm
