module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmpm

/-! The scalar contradiction of the AB/EF route Rpmmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpmmmp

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,9) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2253708223121/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-75021436733/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((319901/5500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (3,5,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1642918863813/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (5,6,8) true) :: tb3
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
  have hf5 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (6,0,3) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (7,0,4) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb8 := (Bracket.fact (3,6,9) false) :: tb7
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
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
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
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb14 := (Bracket.fact (7,8,0) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb15 := (Bracket.fact (7,8,1) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,9,0) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,9,0) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,2) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (7,9,3) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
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

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,8), false, (31657/55000)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,8), false, (17163283939/30250000000)⟩, ⟨areaIndex (0,3,7), false, (48400/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (279/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,7), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (93/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,9), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,9), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (17163283939/30250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((17163283939/30250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (48400/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((48400/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 1 9 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (4,6,0,1,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 2 9 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.supportPent (2,7,5,9,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,2,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.six 0 6 4 1 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.six 3 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C106

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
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
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.1
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.2
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,0) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 35, 32], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [2, 33, 28], ⟨areaIndex (1,7,9), false, (194791/500000)⟩⟩, ⟨.polynomial 2, [89, 74, 88, 81, 18], ⟨areaIndex (0,2,8), true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [80, 69, 78, 75, 15], ⟨areaIndex (0,5,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [91, 45, 86, 63, 18], ⟨areaIndex (2,3,5), true, (115297/1000000)⟩⟩, ⟨.polynomial 5, [81, 39, 79, 42, 18], ⟨areaIndex (4,1,8), true, (125347/1000000)⟩⟩, ⟨.polynomial 6, [63, 38, 62, 41, 8], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 7, [54, 39, 53, 42, 9], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,7), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,8), true, (125347/1000000)⟩, ⟨areaIndex (2,3,5), true, (115297/1000000)⟩, ⟨areaIndex (0,5,6), true, (120173/1000000)⟩, ⟨areaIndex (0,2,8), true, (103239/1000000)⟩, ⟨areaIndex (1,7,9), false, (194791/500000)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 31, 80, 50, 13], ⟨areaIndex (0,5,7), true, (180709/1000000)⟩⟩, ⟨.polynomial 9, [82, 43, 81, 46, 22], ⟨areaIndex (5,1,8), true, (9161/31250)⟩⟩, ⟨.polynomial 10, [82, 43, 81, 44, 23], ⟨areaIndex (5,8,9), true, (106073/1000000)⟩⟩, ⟨.polynomial 11, [54, 34, 53, 1, 16], ⟨areaIndex (5,1,7), true, (115941/1000000)⟩⟩, ⟨.polynomial 12, [55, 34, 54, 38, 11], ⟨areaIndex (3,5,9), true, (30879/250000)⟩⟩, ⟨.polynomial 13, [98, 44, 81, 69, 21], ⟨areaIndex (0,4,1), true, (22731/200000)⟩⟩, ⟨.polynomial 14, [11, 55, 86, 73, 23], ⟨areaIndex (0,3,8), true, (55607/500000)⟩⟩, ⟨.polynomial 15, [39, 12, 63, 87, 67, 81, 25], ⟨areaIndex (2,5,6), true, (47229/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,5,6), true, (47229/500000)⟩, ⟨areaIndex (0,3,8), true, (55607/500000)⟩, ⟨areaIndex (0,4,1), true, (22731/200000)⟩, ⟨areaIndex (3,5,9), true, (30879/250000)⟩, ⟨areaIndex (5,1,7), true, (115941/1000000)⟩, ⟨areaIndex (5,8,9), true, (106073/1000000)⟩, ⟨areaIndex (5,1,8), true, (9161/31250)⟩, ⟨areaIndex (0,5,7), true, (180709/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [57, 100, 88, 77, 1, 0, 32], ⟨areaIndex (2,6,8), true, (4609/40000)⟩⟩, ⟨.polynomial 17, [89, 65, 6, 101, 88, 0, 27], ⟨areaIndex (2,5,6), true, (97117/1000000)⟩⟩, ⟨.polynomial 18, [64, 66, 49, 79, 62, 69, 21], ⟨areaIndex (2,4,6), true, (33103/250000)⟩⟩, ⟨.polynomial 19, [60, 102, 91, 77, 4, 71, 35], ⟨areaIndex (2,8,9), true, (87123/500000)⟩⟩, ⟨.polynomial 20, [6, 68, 90, 75, 95, 69, 38], ⟨areaIndex (4,1,6), true, (108523/1000000)⟩⟩, ⟨.polynomial 21, [96, 1, 87, 76, 95, 69, 39], ⟨areaIndex (4,6,8), true, (118313/1000000)⟩⟩, ⟨.polynomial 22, [68, 70, 1, 80, 62, 77, 30], ⟨areaIndex (3,4,6), true, (131189/1000000)⟩⟩, ⟨.polynomial 23, [55, 10, 50, 66, 54, 65, 30], ⟨areaIndex (1,7,9), true, (33403/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,7,9), true, (33403/250000)⟩, ⟨areaIndex (3,4,6), true, (131189/1000000)⟩, ⟨areaIndex (4,6,8), true, (118313/1000000)⟩, ⟨areaIndex (4,1,6), true, (108523/1000000)⟩, ⟨areaIndex (2,8,9), true, (87123/500000)⟩, ⟨areaIndex (2,4,6), true, (33103/250000)⟩, ⟨areaIndex (2,5,6), true, (97117/1000000)⟩, ⟨areaIndex (2,6,8), true, (4609/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78, 18, 47, 80, 77, 56, 26], ⟨areaIndex (2,7,8), true, (33477/250000)⟩⟩, ⟨.polynomial 25, [79, 56, 47, 81, 77, 57, 27], ⟨areaIndex (2,7,9), true, (128681/1000000)⟩⟩, ⟨.polynomial 26, [68, 20, 49, 72, 67, 58, 28], ⟨areaIndex (3,7,8), true, (33477/250000)⟩⟩, ⟨.polynomial 27, [69, 58, 49, 73, 14, 59, 29], ⟨areaIndex (3,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 28, [14, 51, 60, 100, 97, 62, 28], ⟨areaIndex (0,4,7), true, (19959/200000)⟩⟩, ⟨.polynomial 29, [63, 98, 101, 61, 103, 17, 42], ⟨areaIndex (1,7,8), true, (76477/500000)⟩⟩, ⟨.polynomial 30, [11, 98, 105, 79, 114, 61, 50], ⟨areaIndex (1,6,9), true, (18611/200000)⟩⟩, ⟨.polynomial 31, [84, 96, 103, 79, 28, 55, 50], ⟨areaIndex (6,8,9), true, (72529/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (6,8,9), true, (72529/500000)⟩, ⟨areaIndex (1,6,9), true, (18611/200000)⟩, ⟨areaIndex (1,7,8), true, (76477/500000)⟩, ⟨areaIndex (0,4,7), true, (19959/200000)⟩, ⟨areaIndex (3,7,9), true, (33403/250000)⟩, ⟨areaIndex (3,7,8), true, (33477/250000)⟩, ⟨areaIndex (2,7,9), true, (128681/1000000)⟩, ⟨areaIndex (2,7,8), true, (33477/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [116, 107, 13], ⟨areaIndex (0,2,4), true, (79603/250000)⟩⟩, ⟨.polynomial 33, [114, 108, 10], ⟨areaIndex (0,3,4), true, (317189/1000000)⟩⟩, ⟨.polynomial 34, [5, 25, 69], ⟨areaIndex (0,4,5), true, (5836/15625)⟩⟩, ⟨.polynomial 35, [110, 101, 13], ⟨areaIndex (0,4,8), true, (304313/1000000)⟩⟩, ⟨.polynomial 36, [27, 47, 59], ⟨areaIndex (0,7,8), false, (301393/500000)⟩⟩, ⟨.polynomial 37, [103, 102, 5], ⟨areaIndex (0,8,9), true, (165529/500000)⟩⟩, ⟨.polynomial 38, [31, 12, 65], ⟨areaIndex (2,4,9), true, (41917/125000)⟩⟩, ⟨.polynomial 39, [93, 14, 62], ⟨areaIndex (2,5,8), true, (79977/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,8), true, (79977/250000)⟩, ⟨areaIndex (2,4,9), true, (41917/125000)⟩, ⟨areaIndex (0,8,9), true, (165529/500000)⟩, ⟨areaIndex (0,7,8), false, (301393/500000)⟩, ⟨areaIndex (0,4,8), true, (304313/1000000)⟩, ⟨areaIndex (0,4,5), true, (5836/15625)⟩, ⟨areaIndex (0,3,4), true, (317189/1000000)⟩, ⟨areaIndex (0,2,4), true, (79603/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [91, 88, 9], ⟨areaIndex (2,1,9), true, (55811/200000)⟩⟩, ⟨.polynomial 41, [33, 83, 76], ⟨areaIndex (3,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 42, [34, 14, 69], ⟨areaIndex (3,4,9), true, (340267/1000000)⟩⟩, ⟨.polynomial 43, [85, 16, 66], ⟨areaIndex (3,5,8), true, (79977/250000)⟩⟩, ⟨.polynomial 44, [84, 82, 13], ⟨areaIndex (3,1,9), true, (55811/200000)⟩⟩, ⟨.polynomial 45, [80, 77, 33], ⟨areaIndex (4,5,1), true, (301941/1000000)⟩⟩, ⟨.polynomial 46, [78, 73, 22], ⟨areaIndex (4,1,9), true, (79903/250000)⟩⟩, ⟨.polynomial 47, [35, 70, 17], ⟨areaIndex (5,1,8), true, (72379/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,1,8), true, (72379/200000)⟩, ⟨areaIndex (4,1,9), true, (79903/250000)⟩, ⟨areaIndex (4,5,1), true, (301941/1000000)⟩, ⟨areaIndex (3,1,9), true, (55811/200000)⟩, ⟨areaIndex (3,5,8), true, (79977/250000)⟩, ⟨areaIndex (3,4,9), true, (340267/1000000)⟩, ⟨areaIndex (3,4,5), true, (59931/200000)⟩, ⟨areaIndex (2,1,9), true, (55811/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [12, 68], ⟨areaIndex (2,4,8), true, (99057/1000000)⟩⟩, ⟨.polynomial 49, [85, 51], ⟨areaIndex (4,1,6), true, (122023/1000000)⟩⟩, ⟨.polynomial 50, [4], ⟨areaIndex (3,4,1), false, (698059/1000000)⟩⟩, ⟨.polynomial 51, [9], ⟨areaIndex (3,5,1), false, (140069/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [72, 33, 127, 136, 121, 102, 84], ⟨areaIndex (1,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [73, 34, 128, 137, 121, 12, 6], ⟨areaIndex (1,6,9), true, (7431/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [73, 36, 50, 138, 39, 113, 10], ⟨areaIndex (3,6,8), true, (63073/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [73, 103, 120, 139, 21, 118, 12], ⟨areaIndex (3,4,6), true, (6767/40000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,4,6), true, (6767/40000)⟩, ⟨areaIndex (3,6,8), true, (63073/500000)⟩, ⟨areaIndex (1,6,9), true, (7431/50000)⟩, ⟨areaIndex (1,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,5,1), false, (140069/200000)⟩, ⟨areaIndex (3,4,1), false, (698059/1000000)⟩, ⟨areaIndex (4,1,6), true, (122023/1000000)⟩, ⟨areaIndex (2,4,8), true, (99057/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 104, 121, 140, 138, 51, 43], ⟨areaIndex (3,5,6), true, (166571/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [75, 105, 122, 141, 137, 117, 29], ⟨areaIndex (3,6,7), true, (64807/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [76, 106, 123, 142, 49, 112, 80], ⟨areaIndex (5,6,7), true, (107171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [76, 3, 134, 140, 132, 102, 13], ⟨areaIndex (5,1,6), true, (152873/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [76, 3, 56, 141, 24, 105, 94], ⟨areaIndex (4,6,8), true, (66579/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [76, 3, 128, 142, 132, 48, 83], ⟨areaIndex (5,6,9), true, (48347/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [74, 1, 128, 137, 27, 134], ⟨areaIndex (0,5,6), true, (26369/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [74, 88, 129, 0, 150, 58, 122], ⟨areaIndex (2,3,6), true, (19073/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,6), true, (19073/200000)⟩, ⟨areaIndex (0,5,6), true, (26369/200000)⟩, ⟨areaIndex (5,6,9), true, (48347/500000)⟩, ⟨areaIndex (4,6,8), true, (66579/500000)⟩, ⟨areaIndex (5,1,6), true, (152873/1000000)⟩, ⟨areaIndex (5,6,7), true, (107171/1000000)⟩, ⟨areaIndex (3,6,7), true, (64807/500000)⟩, ⟨areaIndex (3,5,6), true, (166571/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [75, 87, 128, 55, 151, 59, 123], ⟨areaIndex (2,3,7), true, (100097/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [28, 86, 131, 132, 56, 137], ⟨areaIndex (0,5,6), true, (134953/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,5, false⟩, [74, 12, 114, 117, 85, 139, 137], ⟨areaIndex (0,5,6), false, (436973/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [75, 13, 115, 118, 130, 113, 24], ⟨areaIndex (3,4,6), true, (186501/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [76, 14, 116, 119, 3, 107, 40], ⟨areaIndex (3,6,7), true, (67209/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [76, 104, 111, 61, 5, 50, 51], ⟨areaIndex (2,6,7), true, (1589/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [77, 105, 112, 62, 128, 31, 122], ⟨areaIndex (2,7,9), true, (26431/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [78, 106, 113, 63, 26, 24, 97], ⟨areaIndex (1,7,9), true, (39919/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,7,9), true, (39919/250000)⟩, ⟨areaIndex (2,7,9), true, (26431/200000)⟩, ⟨areaIndex (2,6,7), true, (1589/15625)⟩, ⟨areaIndex (3,6,7), true, (67209/500000)⟩, ⟨areaIndex (3,4,6), true, (186501/1000000)⟩, ⟨areaIndex (0,5,6), false, (436973/1000000)⟩, ⟨areaIndex (0,5,6), true, (134953/1000000)⟩, ⟨areaIndex (2,3,7), true, (100097/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [79, 107, 114, 64, 110, 101, 10], ⟨areaIndex (6,7,9), true, (61891/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [22, 23, 113, 5, 160, 40, 158], ⟨areaIndex (0,2,6), true, (12303/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [23, 24, 114, 6, 81, 76], ⟨areaIndex (4,5,6), false, (4989/10000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,3, true⟩, [80, 98, 48, 117, 91, 89], ⟨areaIndex (0,3,7), false, (684929/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [81, 99, 49, 118, 61, 87], ⟨areaIndex (0,7,8), false, (115057/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [82, 100, 50, 119, 155, 148, 39], ⟨areaIndex (0,7,9), true, (161517/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, false⟩, [83, 101, 51, 120, 26, 82], ⟨areaIndex (3,1,7), false, (117103/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [84, 102, 52, 121, 122, 31], ⟨areaIndex (5,1,7), true, (127049/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (5,1,7), true, (127049/1000000)⟩, ⟨areaIndex (3,1,7), false, (117103/200000)⟩, ⟨areaIndex (0,7,9), true, (161517/1000000)⟩, ⟨areaIndex (0,7,8), false, (115057/200000)⟩, ⟨areaIndex (0,3,7), false, (684929/1000000)⟩, ⟨areaIndex (4,5,6), false, (4989/10000)⟩, ⟨areaIndex (0,2,6), true, (12303/100000)⟩, ⟨areaIndex (6,7,9), true, (61891/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [1, 27, 11, 120, 28, 122], ⟨areaIndex (3,5,6), false, (43311/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [2, 28, 12, 121, 68, 107, 103], ⟨areaIndex (5,6,9), true, (99153/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [84, 2, 114, 117, 157, 16, 152], ⟨areaIndex (0,6,7), true, (49889/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [8, 24, 113, 118, 69, 156, 153], ⟨areaIndex (0,1,7), true, (24359/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [9, 25, 114, 119, 35, 44, 67], ⟨areaIndex (2,7,8), true, (143239/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [10, 26, 115, 120, 130, 41, 30], ⟨areaIndex (3,7,8), true, (35369/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [87, 14, 113, 118, 142, 47], ⟨areaIndex (2,4,7), true, (122757/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [88, 15, 114, 119, 133, 44], ⟨areaIndex (3,4,7), true, (61777/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,4,7), true, (61777/500000)⟩, ⟨areaIndex (2,4,7), true, (122757/1000000)⟩, ⟨areaIndex (3,7,8), true, (35369/250000)⟩, ⟨areaIndex (2,7,8), true, (143239/1000000)⟩, ⟨areaIndex (0,1,7), true, (24359/250000)⟩, ⟨areaIndex (0,6,7), true, (49889/500000)⟩, ⟨areaIndex (5,6,9), true, (99153/1000000)⟩, ⟨areaIndex (3,5,6), false, (43311/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [89, 16, 115, 120, 90, 114], ⟨areaIndex (5,1,7), false, (93639/250000)⟩⟩, ⟨.polynomial 52, [15, 23, 71], ⟨areaIndex (0,2,5), true, (3551/10000)⟩⟩, ⟨.polynomial 53, [16, 7, 20], ⟨areaIndex (0,2,7), true, (40563/125000)⟩⟩, ⟨.polynomial 54, [17, 156, 139], ⟨areaIndex (0,2,9), true, (30903/100000)⟩⟩, ⟨.polynomial 55, [173, 167, 24], ⟨areaIndex (0,3,4), true, (372501/1000000)⟩⟩, ⟨.polynomial 56, [174, 10, 24], ⟨areaIndex (0,3,7), true, (81799/250000)⟩⟩, ⟨.polynomial 57, [169, 160, 33], ⟨areaIndex (0,4,8), true, (159579/500000)⟩⟩, ⟨.polynomial 58, [66, 17, 122], ⟨areaIndex (0,4,9), true, (44289/125000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,9), true, (44289/125000)⟩, ⟨areaIndex (0,4,8), true, (159579/500000)⟩, ⟨areaIndex (0,3,7), true, (81799/250000)⟩, ⟨areaIndex (0,3,4), true, (372501/1000000)⟩, ⟨areaIndex (0,2,9), true, (30903/100000)⟩, ⟨areaIndex (0,2,7), true, (40563/125000)⟩, ⟨areaIndex (0,2,5), true, (3551/10000)⟩, ⟨areaIndex (5,1,7), false, (93639/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [9, 25, 123], ⟨areaIndex (2,4,9), true, (43489/125000)⟩⟩, ⟨.polynomial 60, [79, 148, 37], ⟨areaIndex (2,5,1), true, (34299/100000)⟩⟩, ⟨.polynomial 61, [152, 13, 121], ⟨areaIndex (2,5,8), true, (329239/1000000)⟩⟩, ⟨.polynomial 62, [150, 29, 46], ⟨areaIndex (2,1,7), true, (62553/200000)⟩⟩, ⟨.polynomial 63, [151, 148, 46], ⟨areaIndex (2,1,9), true, (16731/50000)⟩⟩, ⟨.polynomial 64, [13, 73, 128], ⟨areaIndex (3,4,9), true, (175083/500000)⟩⟩, ⟨.polynomial 65, [144, 16, 125], ⟨areaIndex (3,5,8), true, (81869/250000)⟩⟩, ⟨.polynomial 66, [143, 34, 50], ⟨areaIndex (3,1,7), true, (345487/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,1,7), true, (345487/1000000)⟩, ⟨areaIndex (3,5,8), true, (81869/250000)⟩, ⟨areaIndex (3,4,9), true, (175083/500000)⟩, ⟨areaIndex (2,1,9), true, (16731/50000)⟩, ⟨areaIndex (2,1,7), true, (62553/200000)⟩, ⟨areaIndex (2,5,8), true, (329239/1000000)⟩, ⟨areaIndex (2,5,1), true, (34299/100000)⟩, ⟨areaIndex (2,4,9), true, (43489/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [144, 142, 50], ⟨areaIndex (3,1,9), true, (16731/50000)⟩⟩, ⟨.polynomial 0, [140, 137, 25], ⟨areaIndex (4,5,1), true, (313049/1000000)⟩⟩, ⟨.polynomial 1, [138, 133, 34], ⟨areaIndex (4,1,9), true, (86419/250000)⟩⟩, ⟨.polynomial 68, [137, 134, 34], ⟨areaIndex (4,6,9), true, (154891/500000)⟩⟩, ⟨.polynomial 69, [28, 131, 78], ⟨areaIndex (5,1,8), true, (373003/1000000)⟩⟩, ⟨.polynomial 70, [50, 132, 130], ⟨areaIndex (5,6,8), true, (293171/1000000)⟩⟩, ⟨.polynomial 2, [197, 182, 20, 95, 126], ⟨areaIndex (0,2,8), true, (118693/1000000)⟩⟩, ⟨.polynomial 71, [102, 177, 183, 28, 34], ⟨areaIndex (0,5,6), true, (149581/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,5,6), true, (149581/1000000)⟩, ⟨areaIndex (0,2,8), true, (118693/1000000)⟩, ⟨areaIndex (5,6,8), true, (293171/1000000)⟩, ⟨areaIndex (5,1,8), true, (373003/1000000)⟩, ⟨areaIndex (4,6,9), true, (154891/500000)⟩, ⟨areaIndex (4,1,9), true, (86419/250000)⟩, ⟨areaIndex (4,5,1), true, (313049/1000000)⟩, ⟨areaIndex (3,1,9), true, (16731/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 4, [199, 9, 194, 171, 126], ⟨areaIndex (2,3,5), true, (123243/1000000)⟩⟩, ⟨.polynomial 72, [169, 140, 16, 145, 114], ⟨areaIndex (2,4,7), true, (124789/1000000)⟩⟩, ⟨.polynomial 73, [160, 141, 12, 146, 115], ⟨areaIndex (3,4,7), true, (125153/1000000)⟩⟩, ⟨.polynomial 11, [158, 138, 157, 6, 120], ⟨areaIndex (5,1,7), true, (128843/1000000)⟩⟩, ⟨.polynomial 12, [159, 138, 158, 142, 27], ⟨areaIndex (3,5,9), true, (128471/1000000)⟩⟩, ⟨.polynomial 13, [202, 10, 185, 173, 125], ⟨areaIndex (0,4,1), true, (31107/250000)⟩⟩, ⟨.polynomial 14, [7, 15, 190, 177, 127], ⟨areaIndex (0,3,8), true, (61603/500000)⟩⟩, ⟨.polynomial 74, [18, 141, 48, 145, 117], ⟨areaIndex (2,5,9), true, (111427/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,5,9), true, (111427/1000000)⟩, ⟨areaIndex (0,3,8), true, (61603/500000)⟩, ⟨areaIndex (0,4,1), true, (31107/250000)⟩, ⟨areaIndex (3,5,9), true, (128471/1000000)⟩, ⟨areaIndex (5,1,7), true, (128843/1000000)⟩, ⟨areaIndex (3,4,7), true, (125153/1000000)⟩, ⟨areaIndex (2,4,7), true, (124789/1000000)⟩, ⟨areaIndex (2,3,5), true, (123243/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [56, 24, 168, 27, 178, 195, 140], ⟨areaIndex (3,6,9), true, (11171/100000)⟩⟩, ⟨.polynomial 76, [62, 26, 144, 196, 11, 92, 134], ⟨areaIndex (6,7,8), true, (104507/1000000)⟩⟩, ⟨.polynomial 77, [15, 203, 17, 197, 20, 192, 71], ⟨areaIndex (0,6,9), true, (34321/250000)⟩⟩, ⟨.polynomial 78, [17, 189, 14, 198, 157, 193, 56], ⟨areaIndex (4,1,8), true, (165803/1000000)⟩⟩, ⟨.polynomial 15, [42, 13, 172, 196, 4, 190, 134], ⟨areaIndex (2,5,6), true, (49443/500000)⟩⟩, ⟨.polynomial 79, [22, 210, 197, 187, 6, 27, 141], ⟨areaIndex (2,1,8), true, (39149/250000)⟩⟩, ⟨.polynomial 16, [23, 52, 198, 62, 7, 1, 142], ⟨areaIndex (2,6,8), true, (1083/8000)⟩⟩, ⟨.polynomial 17, [199, 175, 116, 53, 198, 0, 137], ⟨areaIndex (2,5,6), true, (102889/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,5,6), true, (102889/1000000)⟩, ⟨areaIndex (2,6,8), true, (1083/8000)⟩, ⟨areaIndex (2,1,8), true, (39149/250000)⟩, ⟨areaIndex (2,5,6), true, (49443/500000)⟩, ⟨areaIndex (4,1,8), true, (165803/1000000)⟩, ⟨areaIndex (0,6,9), true, (34321/250000)⟩, ⟨areaIndex (6,7,8), true, (104507/1000000)⟩, ⟨areaIndex (3,6,9), true, (11171/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 18, [174, 176, 21, 64, 26, 179, 131], ⟨areaIndex (2,4,6), true, (9511/62500)⟩⟩, ⟨.polynomial 19, [26, 37, 201, 187, 10, 9, 145], ⟨areaIndex (2,8,9), true, (204759/1000000)⟩⟩, ⟨.polynomial 21, [205, 0, 196, 33, 35, 178, 148], ⟨areaIndex (4,6,8), true, (70433/500000)⟩⟩, ⟨.polynomial 24, [185, 7, 154, 187, 32, 163, 133], ⟨areaIndex (2,7,8), true, (74281/500000)⟩⟩, ⟨.polynomial 25, [186, 25, 154, 188, 12, 164, 134], ⟨areaIndex (2,7,9), true, (4451/31250)⟩⟩, ⟨.polynomial 26, [175, 9, 156, 179, 30, 165, 135], ⟨areaIndex (3,7,8), true, (148277/1000000)⟩⟩, ⟨.polynomial 27, [176, 27, 156, 180, 17, 166, 136], ⟨areaIndex (3,7,9), true, (72593/500000)⟩⟩, ⟨.polynomial 80, [222, 25, 194, 23, 16, 7, 54], ⟨areaIndex (0,2,8), true, (124339/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,2,8), true, (124339/1000000)⟩, ⟨areaIndex (3,7,9), true, (72593/500000)⟩, ⟨areaIndex (3,7,8), true, (148277/1000000)⟩, ⟨areaIndex (2,7,9), true, (4451/31250)⟩, ⟨areaIndex (2,7,8), true, (74281/500000)⟩, ⟨areaIndex (4,6,8), true, (70433/500000)⟩, ⟨areaIndex (2,8,9), true, (204759/1000000)⟩, ⟨areaIndex (2,4,6), true, (9511/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [18, 159, 168, 208, 52, 170, 136], ⟨areaIndex (0,4,7), true, (2537/25000)⟩⟩, ⟨.polynomial 29, [171, 53, 209, 169, 42, 21, 150], ⟨areaIndex (1,7,8), true, (166267/1000000)⟩⟩, ⟨.polynomial 31, [39, 15, 210, 186, 2, 56, 157], ⟨areaIndex (6,8,9), true, (11057/62500)⟩⟩, ⟨.polynomial 81, [65, 27, 11], ⟨areaIndex (0,2,5), true, (751/2000)⟩⟩, ⟨.polynomial 82, [221, 17, 19], ⟨areaIndex (0,3,9), true, (170997/500000)⟩⟩, ⟨.polynomial 35, [216, 207, 10], ⟨areaIndex (0,4,8), true, (163433/500000)⟩⟩, ⟨.polynomial 83, [59, 208, 20], ⟨areaIndex (0,7,8), true, (59457/200000)⟩⟩, ⟨.polynomial 37, [209, 20, 4], ⟨areaIndex (0,8,9), true, (101799/250000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,8,9), true, (101799/250000)⟩, ⟨areaIndex (0,7,8), true, (59457/200000)⟩, ⟨areaIndex (0,4,8), true, (163433/500000)⟩, ⟨areaIndex (0,3,9), true, (170997/500000)⟩, ⟨areaIndex (0,2,5), true, (751/2000)⟩, ⟨areaIndex (6,8,9), true, (11057/62500)⟩, ⟨areaIndex (1,7,8), true, (166267/1000000)⟩, ⟨areaIndex (0,4,7), true, (2537/25000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [30, 11, 171], ⟨areaIndex (2,4,9), true, (360221/1000000)⟩⟩, ⟨.polynomial 84, [17, 196, 85], ⟨areaIndex (2,5,1), true, (174381/500000)⟩⟩, ⟨.polynomial 39, [200, 14, 169], ⟨areaIndex (2,5,8), true, (167281/500000)⟩⟩, ⟨.polynomial 41, [32, 189, 182], ⟨areaIndex (3,4,5), true, (311153/1000000)⟩⟩, ⟨.polynomial 42, [33, 13, 175], ⟨areaIndex (3,4,9), true, (363339/1000000)⟩⟩, ⟨.polynomial 43, [191, 15, 172], ⟨areaIndex (3,5,8), true, (334277/1000000)⟩⟩, ⟨.polynomial 44, [190, 29, 96], ⟨areaIndex (3,1,9), true, (35333/100000)⟩⟩, ⟨.polynomial 45, [186, 183, 35], ⟨areaIndex (4,5,1), true, (314843/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,5,1), true, (314843/1000000)⟩, ⟨areaIndex (3,1,9), true, (35333/100000)⟩, ⟨areaIndex (3,5,8), true, (334277/1000000)⟩, ⟨areaIndex (3,4,9), true, (363339/1000000)⟩, ⟨areaIndex (3,4,5), true, (311153/1000000)⟩, ⟨areaIndex (2,5,8), true, (167281/500000)⟩, ⟨areaIndex (2,5,1), true, (174381/500000)⟩, ⟨areaIndex (2,4,9), true, (360221/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [36, 175, 14], ⟨areaIndex (5,1,8), true, (38811/100000)⟩⟩, ⟨.polynomial 85, [94, 176, 31], ⟨areaIndex (5,6,8), true, (152339/500000)⟩⟩, ⟨.polynomial 48, [12, 174], ⟨areaIndex (2,4,8), true, (106399/1000000)⟩⟩, ⟨.polynomial 86, [64, 78], ⟨areaIndex (0,2,8), true, (71009/500000)⟩⟩, ⟨.polynomial 87, [48, 157], ⟨areaIndex (4,1,6), true, (27097/200000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (685157/1000000)⟩⟩, ⟨.polynomial 51, [10], ⟨areaIndex (3,5,1), false, (688847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [179, 30, 234, 85, 232, 13, 7], ⟨areaIndex (5,1,6), true, (167027/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (5,1,6), true, (167027/1000000)⟩, ⟨areaIndex (3,5,1), false, (688847/1000000)⟩, ⟨areaIndex (3,4,1), false, (685157/1000000)⟩, ⟨areaIndex (4,1,6), true, (27097/200000)⟩, ⟨areaIndex (0,2,8), true, (71009/500000)⟩, ⟨areaIndex (2,4,8), true, (106399/1000000)⟩, ⟨areaIndex (5,6,8), true, (152339/500000)⟩, ⟨areaIndex (5,1,8), true, (38811/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [180, 31, 235, 86, 76, 60, 192], ⟨areaIndex (1,6,7), true, (61799/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [181, 32, 236, 87, 229, 60, 54], ⟨areaIndex (1,6,9), true, (170619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,5, false⟩, [180, 210, 39, 88, 181, 233], ⟨areaIndex (0,5,6), false, (102787/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [181, 211, 40, 89, 70, 226, 14], ⟨areaIndex (3,4,6), true, (39189/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [182, 212, 41, 90, 246, 51, 47], ⟨areaIndex (3,5,6), true, (173023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [183, 213, 42, 91, 71, 100, 30], ⟨areaIndex (3,6,7), true, (36607/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [90, 0, 83, 247, 24, 211, 194], ⟨areaIndex (4,6,8), true, (142997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [178, 13, 233, 55, 254, 54, 226], ⟨areaIndex (2,3,6), true, (6013/62500)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,3,6), true, (6013/62500)⟩, ⟨areaIndex (4,6,8), true, (142997/1000000)⟩, ⟨areaIndex (3,6,7), true, (36607/250000)⟩, ⟨areaIndex (3,5,6), true, (173023/1000000)⟩, ⟨areaIndex (3,4,6), true, (39189/200000)⟩, ⟨areaIndex (0,5,6), false, (102787/250000)⟩, ⟨areaIndex (1,6,9), true, (170619/1000000)⟩, ⟨areaIndex (1,6,7), true, (61799/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [179, 191, 25, 159, 255, 55, 227], ⟨areaIndex (2,3,7), true, (103257/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [177, 7, 217, 220, 0, 65, 34], ⟨areaIndex (3,6,7), true, (14917/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [177, 205, 212, 55, 2, 41, 42], ⟨areaIndex (2,6,7), true, (106703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [178, 206, 213, 56, 13, 12], ⟨areaIndex (3,1,7), false, (11539/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [179, 207, 214, 57, 21, 65, 198], ⟨areaIndex (1,7,9), true, (175889/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [180, 208, 215, 58, 52, 65, 91], ⟨areaIndex (6,7,9), true, (67607/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [16, 17, 214, 10, 181, 176], ⟨areaIndex (4,5,6), false, (31091/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [16, 15, 215, 10, 262, 35, 260], ⟨areaIndex (0,2,6), true, (131139/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,2,6), true, (131139/1000000)⟩, ⟨areaIndex (4,5,6), false, (31091/62500)⟩, ⟨areaIndex (6,7,9), true, (67607/500000)⟩, ⟨areaIndex (1,7,9), true, (175889/1000000)⟩, ⟨areaIndex (3,1,7), false, (11539/20000)⟩, ⟨areaIndex (2,6,7), true, (106703/1000000)⟩, ⟨areaIndex (3,6,7), true, (14917/100000)⟩, ⟨areaIndex (2,3,7), true, (103257/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [181, 199, 42, 218, 57, 187], ⟨areaIndex (0,7,8), false, (573347/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [182, 200, 43, 219, 36, 248, 33], ⟨areaIndex (0,7,9), true, (183997/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [183, 201, 44, 220, 221, 25], ⟨areaIndex (5,1,7), true, (32821/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [7, 18, 9, 219, 62, 205, 201], ⟨areaIndex (5,6,9), true, (50299/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [182, 1, 212, 215, 255, 68, 250], ⟨areaIndex (0,6,7), true, (51071/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 122, 211, 216, 63, 254, 251], ⟨areaIndex (0,1,7), true, (9977/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [7, 123, 212, 217, 27, 35, 55], ⟨areaIndex (2,7,8), true, (154471/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [184, 10, 210, 215, 239, 38], ⟨areaIndex (2,4,7), true, (63389/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,4,7), true, (63389/500000)⟩, ⟨areaIndex (2,7,8), true, (154471/1000000)⟩, ⟨areaIndex (0,1,7), true, (9977/100000)⟩, ⟨areaIndex (0,6,7), true, (51071/500000)⟩, ⟨areaIndex (5,6,9), true, (50299/500000)⟩, ⟨areaIndex (5,1,7), true, (32821/250000)⟩, ⟨areaIndex (0,7,9), true, (183997/1000000)⟩, ⟨areaIndex (0,7,8), false, (573347/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [185, 11, 211, 216, 230, 35], ⟨areaIndex (3,4,7), true, (63641/500000)⟩⟩, ⟨.polynomial 53, [9, 4, 14], ⟨areaIndex (0,2,7), true, (21249/62500)⟩⟩, ⟨.polynomial 54, [10, 63, 234], ⟨areaIndex (0,2,9), true, (361423/1000000)⟩⟩, ⟨.polynomial 55, [268, 262, 23], ⟨areaIndex (0,3,4), true, (76389/200000)⟩⟩, ⟨.polynomial 57, [263, 254, 21], ⟨areaIndex (0,4,8), true, (328997/1000000)⟩⟩, ⟨.polynomial 58, [52, 11, 216], ⟨areaIndex (0,4,9), true, (378477/1000000)⟩⟩, ⟨.polynomial 88, [9, 256, 68], ⟨areaIndex (0,7,8), true, (299649/1000000)⟩⟩, ⟨.polynomial 59, [7, 58, 218], ⟨areaIndex (2,4,9), true, (36221/100000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,9), true, (36221/100000)⟩, ⟨areaIndex (0,7,8), true, (299649/1000000)⟩, ⟨areaIndex (0,4,9), true, (378477/1000000)⟩, ⟨areaIndex (0,4,8), true, (328997/1000000)⟩, ⟨areaIndex (0,3,4), true, (76389/200000)⟩, ⟨areaIndex (0,2,9), true, (361423/1000000)⟩, ⟨areaIndex (0,2,7), true, (21249/62500)⟩, ⟨areaIndex (3,4,7), true, (63641/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 60, [64, 243, 32], ⟨areaIndex (2,5,1), true, (90729/250000)⟩⟩, ⟨.polynomial 61, [247, 10, 216], ⟨areaIndex (2,5,8), true, (340471/1000000)⟩⟩, ⟨.polynomial 62, [245, 23, 33], ⟨areaIndex (2,1,7), true, (323301/1000000)⟩⟩, ⟨.polynomial 63, [246, 243, 33], ⟨areaIndex (2,1,9), true, (356619/1000000)⟩⟩, ⟨.polynomial 89, [32, 236, 39], ⟨areaIndex (3,4,1), true, (42443/100000)⟩⟩, ⟨.polynomial 64, [12, 62, 224], ⟨areaIndex (3,4,9), true, (91367/250000)⟩⟩, ⟨.polynomial 90, [33, 238, 38], ⟨areaIndex (3,5,1), true, (8661/20000)⟩⟩, ⟨.polynomial 66, [239, 29, 38], ⟨areaIndex (3,1,7), true, (45721/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,1,7), true, (45721/125000)⟩, ⟨areaIndex (3,5,1), true, (8661/20000)⟩, ⟨areaIndex (3,4,9), true, (91367/250000)⟩, ⟨areaIndex (3,4,1), true, (42443/100000)⟩, ⟨areaIndex (2,1,9), true, (356619/1000000)⟩, ⟨areaIndex (2,1,7), true, (323301/1000000)⟩, ⟨areaIndex (2,5,8), true, (340471/1000000)⟩, ⟨areaIndex (2,5,1), true, (90729/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 67, [240, 79, 38], ⟨areaIndex (3,1,9), true, (375329/1000000)⟩⟩, ⟨.polynomial 0, [236, 233, 22], ⟨areaIndex (4,5,1), true, (79321/250000)⟩⟩, ⟨.polynomial 1, [234, 229, 29], ⟨areaIndex (4,1,9), true, (361889/1000000)⟩⟩, ⟨.polynomial 68, [233, 230, 29], ⟨areaIndex (4,6,9), true, (160607/500000)⟩⟩, ⟨.polynomial 69, [25, 227, 66], ⟨areaIndex (5,1,8), true, (390551/1000000)⟩⟩, ⟨.polynomial 71, [196, 271, 277, 24, 28], ⟨areaIndex (0,5,6), true, (38237/250000)⟩⟩, ⟨.polynomial 4, [293, 56, 288, 265, 220], ⟨areaIndex (2,3,5), true, (62179/500000)⟩⟩, ⟨.polynomial 91, [270, 6, 269, 9, 49], ⟨areaIndex (2,3,9), true, (12569/125000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,3,9), true, (12569/125000)⟩, ⟨areaIndex (2,3,5), true, (62179/500000)⟩, ⟨areaIndex (0,5,6), true, (38237/250000)⟩, ⟨areaIndex (5,1,8), true, (390551/1000000)⟩, ⟨areaIndex (4,6,9), true, (160607/500000)⟩, ⟨areaIndex (4,1,9), true, (361889/1000000)⟩, ⟨areaIndex (4,5,1), true, (79321/250000)⟩, ⟨areaIndex (3,1,9), true, (375329/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [264, 235, 16, 240, 209], ⟨areaIndex (2,4,7), true, (127099/1000000)⟩⟩, ⟨.polynomial 73, [12, 236, 11, 241, 210], ⟨areaIndex (3,4,7), true, (31907/250000)⟩⟩, ⟨.polynomial 11, [11, 233, 252, 5, 215], ⟨areaIndex (5,1,7), true, (133073/1000000)⟩⟩, ⟨.polynomial 12, [12, 233, 253, 237, 122], ⟨areaIndex (3,5,9), true, (26123/200000)⟩⟩, ⟨.polynomial 13, [297, 9, 280, 268, 220], ⟨areaIndex (0,4,1), true, (15881/125000)⟩⟩, ⟨.polynomial 14, [57, 63, 285, 272, 222], ⟨areaIndex (0,3,8), true, (66729/500000)⟩⟩, ⟨.polynomial 92, [273, 9, 88, 64, 223], ⟨areaIndex (3,1,8), true, (105641/1000000)⟩⟩, ⟨.polynomial 74, [19, 237, 82, 241, 213], ⟨areaIndex (2,5,9), true, (29783/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,5,9), true, (29783/250000)⟩, ⟨areaIndex (3,1,8), true, (105641/1000000)⟩, ⟨areaIndex (0,3,8), true, (66729/500000)⟩, ⟨areaIndex (0,4,1), true, (15881/125000)⟩, ⟨areaIndex (3,5,9), true, (26123/200000)⟩, ⟨areaIndex (5,1,7), true, (133073/1000000)⟩, ⟨areaIndex (3,4,7), true, (31907/250000)⟩, ⟨areaIndex (2,4,7), true, (127099/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 75, [48, 26, 264, 28, 8, 291, 236], ⟨areaIndex (3,6,9), true, (117803/1000000)⟩⟩, ⟨.polynomial 77, [14, 298, 16, 292, 19, 287, 59], ⟨areaIndex (0,6,9), true, (149673/1000000)⟩⟩, ⟨.polynomial 78, [16, 284, 13, 293, 252, 288, 55], ⟨areaIndex (4,1,8), true, (36229/200000)⟩⟩, ⟨.polynomial 79, [69, 304, 291, 281, 5, 26, 235], ⟨areaIndex (2,1,8), true, (164363/1000000)⟩⟩, ⟨.polynomial 16, [70, 44, 292, 52, 6, 92, 236], ⟨areaIndex (2,6,8), true, (4433/31250)⟩⟩, ⟨.polynomial 17, [293, 269, 210, 45, 292, 0, 231], ⟨areaIndex (2,5,6), true, (52279/500000)⟩⟩, ⟨.polynomial 18, [25, 270, 19, 54, 24, 273, 225], ⟨areaIndex (2,4,6), true, (156923/1000000)⟩⟩, ⟨.polynomial 19, [73, 36, 295, 15, 9, 7, 239], ⟨areaIndex (2,8,9), true, (117797/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,8,9), true, (117797/500000)⟩, ⟨areaIndex (2,4,6), true, (156923/1000000)⟩, ⟨areaIndex (2,5,6), true, (52279/500000)⟩, ⟨areaIndex (2,6,8), true, (4433/31250)⟩, ⟨areaIndex (2,1,8), true, (164363/1000000)⟩, ⟨areaIndex (4,1,8), true, (36229/200000)⟩, ⟨areaIndex (0,6,9), true, (149673/1000000)⟩, ⟨areaIndex (3,6,9), true, (117803/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 20, [11, 272, 294, 32, 299, 28, 242], ⟨areaIndex (4,1,6), true, (136673/1000000)⟩⟩, ⟨.polynomial 21, [300, 1, 291, 33, 36, 273, 243], ⟨areaIndex (4,6,8), true, (37437/250000)⟩⟩, ⟨.polynomial 93, [45, 2, 35, 274, 292, 93, 244], ⟨areaIndex (6,7,8), true, (113237/1000000)⟩⟩, ⟨.polynomial 94, [22, 19, 12, 11, 77, 31, 68], ⟨areaIndex (2,8,9), true, (49667/200000)⟩⟩, ⟨.polynomial 25, [282, 25, 250, 284, 12, 260, 230], ⟨areaIndex (2,7,9), true, (18287/125000)⟩⟩, ⟨.polynomial 26, [271, 10, 252, 32, 79, 261, 231], ⟨areaIndex (3,7,8), true, (151857/1000000)⟩⟩, ⟨.polynomial 27, [272, 27, 252, 33, 18, 262, 232], ⟨areaIndex (3,7,9), true, (74077/500000)⟩⟩, ⟨.polynomial 28, [18, 254, 263, 303, 49, 265, 231], ⟨areaIndex (0,4,7), true, (102029/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,4,7), true, (102029/1000000)⟩, ⟨areaIndex (3,7,9), true, (74077/500000)⟩, ⟨areaIndex (3,7,8), true, (151857/1000000)⟩, ⟨areaIndex (2,7,9), true, (18287/125000)⟩, ⟨areaIndex (2,8,9), true, (49667/200000)⟩, ⟨areaIndex (6,7,8), true, (113237/1000000)⟩, ⟨areaIndex (4,6,8), true, (37437/250000)⟩, ⟨areaIndex (4,1,6), true, (136673/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 29, [266, 50, 304, 264, 43, 21, 245], ⟨areaIndex (1,7,8), true, (42609/250000)⟩⟩, ⟨.polynomial 31, [39, 15, 305, 281, 77, 53, 252], ⟨areaIndex (6,8,9), true, (94049/500000)⟩⟩, ⟨.polynomial 82, [315, 16, 17], ⟨areaIndex (0,3,9), true, (90119/250000)⟩⟩, ⟨.polynomial 35, [310, 301, 9], ⟨areaIndex (0,4,8), true, (83937/250000)⟩⟩, ⟨.polynomial 83, [55, 302, 9], ⟨areaIndex (0,7,8), true, (308379/1000000)⟩⟩, ⟨.polynomial 37, [303, 19, 3], ⟨areaIndex (0,8,9), true, (430771/1000000)⟩⟩, ⟨.polynomial 38, [29, 9, 265], ⟨areaIndex (2,4,9), true, (73279/200000)⟩⟩, ⟨.polynomial 84, [17, 290, 79], ⟨areaIndex (2,5,1), true, (72917/200000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,5,1), true, (72917/200000)⟩, ⟨areaIndex (2,4,9), true, (73279/200000)⟩, ⟨areaIndex (0,8,9), true, (430771/1000000)⟩, ⟨areaIndex (0,7,8), true, (308379/1000000)⟩, ⟨areaIndex (0,4,8), true, (83937/250000)⟩, ⟨areaIndex (0,3,9), true, (90119/250000)⟩, ⟨areaIndex (6,8,9), true, (94049/500000)⟩, ⟨areaIndex (1,7,8), true, (42609/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [30, 282, 275], ⟨areaIndex (3,4,5), true, (78407/250000)⟩⟩, ⟨.polynomial 95, [77, 281, 16], ⟨areaIndex (3,4,1), true, (212809/500000)⟩⟩, ⟨.polynomial 42, [32, 11, 269], ⟨areaIndex (3,4,9), true, (184391/500000)⟩⟩, ⟨.polynomial 43, [285, 13, 266], ⟨areaIndex (3,5,8), true, (337857/1000000)⟩⟩, ⟨.polynomial 44, [284, 27, 82], ⟨areaIndex (3,1,9), true, (190711/500000)⟩⟩, ⟨.polynomial 45, [280, 277, 34], ⟨areaIndex (4,5,1), true, (319073/1000000)⟩⟩, ⟨.polynomial 47, [35, 269, 13], ⟨areaIndex (5,1,8), true, (396509/1000000)⟩⟩, ⟨.polynomial 85, [188, 270, 20], ⟨areaIndex (5,6,8), true, (4897/15625)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,6,8), true, (4897/15625)⟩, ⟨areaIndex (5,1,8), true, (396509/1000000)⟩, ⟨areaIndex (4,5,1), true, (319073/1000000)⟩, ⟨areaIndex (3,1,9), true, (190711/500000)⟩, ⟨areaIndex (3,5,8), true, (337857/1000000)⟩, ⟨areaIndex (3,4,9), true, (184391/500000)⟩, ⟨areaIndex (3,4,1), true, (212809/500000)⟩, ⟨areaIndex (3,4,5), true, (78407/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 48, [12, 268], ⟨areaIndex (2,4,8), true, (10929/100000)⟩⟩, ⟨.polynomial 86, [63, 72], ⟨areaIndex (0,2,8), true, (149437/1000000)⟩⟩, ⟨.polynomial 96, [64, 268], ⟨areaIndex (2,7,9), true, (29739/200000)⟩⟩, ⟨.polynomial 87, [47, 252], ⟨areaIndex (4,1,6), true, (28097/200000)⟩⟩, ⟨.polynomial 50, [6], ⟨areaIndex (3,4,1), false, (680927/1000000)⟩⟩, ⟨.polynomial 50, [11], ⟨areaIndex (4,5,1), false, (287191/500000)⟩⟩, ⟨.polynomial 51, [13], ⟨areaIndex (3,5,1), false, (171593/250000)⟩⟩, ⟨.polynomial 51, [56], ⟨areaIndex (3,4,5), false, (11339/20000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,4,5), false, (11339/20000)⟩, ⟨areaIndex (3,5,1), false, (171593/250000)⟩, ⟨areaIndex (4,5,1), false, (287191/500000)⟩, ⟨areaIndex (3,4,1), false, (680927/1000000)⟩, ⟨areaIndex (4,1,6), true, (28097/200000)⟩, ⟨areaIndex (2,7,9), true, (29739/200000)⟩, ⟨areaIndex (0,2,8), true, (149437/1000000)⟩, ⟨areaIndex (2,4,8), true, (10929/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [276, 33, 331, 80, 329, 16, 10], ⟨areaIndex (5,1,6), true, (172571/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [277, 34, 332, 81, 75, 62, 289], ⟨areaIndex (1,6,7), true, (6279/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [278, 35, 333, 82, 326, 62, 55], ⟨areaIndex (1,6,9), true, (35927/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [277, 307, 41, 83, 71, 322, 16], ⟨areaIndex (3,4,6), true, (202519/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [271, 12, 326, 54, 347, 53, 319], ⟨areaIndex (2,3,6), true, (96327/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [272, 284, 24, 252, 348, 54, 320], ⟨areaIndex (2,3,7), true, (3251/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [270, 3, 310, 313, 55, 63, 50], ⟨areaIndex (3,5,6), true, (87623/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [271, 4, 311, 314, 1, 63, 32], ⟨areaIndex (3,6,7), true, (153451/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,6,7), true, (153451/1000000)⟩, ⟨areaIndex (3,5,6), true, (87623/500000)⟩, ⟨areaIndex (2,3,7), true, (3251/31250)⟩, ⟨areaIndex (2,3,6), true, (96327/1000000)⟩, ⟨areaIndex (3,4,6), true, (202519/1000000)⟩, ⟨areaIndex (1,6,9), true, (35927/200000)⟩, ⟨areaIndex (1,6,7), true, (6279/50000)⟩, ⟨areaIndex (5,1,6), true, (172571/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [8, 299, 306, 54, 3, 41, 42], ⟨areaIndex (2,6,7), true, (108119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [9, 300, 307, 55, 12, 10], ⟨areaIndex (3,1,7), false, (57289/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [10, 301, 308, 56, 21, 63, 292], ⟨areaIndex (1,7,9), true, (92209/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [11, 302, 309, 57, 50, 63, 87], ⟨areaIndex (6,7,9), true, (139609/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 16, 308, 8, 15], ⟨areaIndex (3,4,6), false, (223721/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [16, 17, 309, 9, 13, 15], ⟨areaIndex (4,5,6), false, (494401/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [275, 293, 40, 312, 56, 281], ⟨areaIndex (0,7,8), false, (571691/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [276, 294, 41, 313, 36, 342, 33], ⟨areaIndex (0,7,9), true, (190793/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,7,9), true, (190793/1000000)⟩, ⟨areaIndex (0,7,8), false, (571691/1000000)⟩, ⟨areaIndex (4,5,6), false, (494401/1000000)⟩, ⟨areaIndex (3,4,6), false, (223721/500000)⟩, ⟨areaIndex (6,7,9), true, (139609/1000000)⟩, ⟨areaIndex (1,7,9), true, (92209/500000)⟩, ⟨areaIndex (3,1,7), false, (57289/100000)⟩, ⟨areaIndex (2,6,7), true, (108119/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [277, 295, 42, 314, 73, 25], ⟨areaIndex (5,1,7), true, (33509/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 15, 9, 313, 360, 358, 87], ⟨areaIndex (0,2,6), true, (66547/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [8, 16, 10, 314, 62, 300, 296], ⟨areaIndex (5,6,9), true, (20249/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 2, 307, 310, 350, 69, 345], ⟨areaIndex (0,6,7), true, (51353/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 217, 306, 311, 63, 349, 346], ⟨areaIndex (0,1,7), true, (5019/50000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [7, 218, 307, 312, 28, 83, 56], ⟨areaIndex (2,7,8), true, (79451/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [279, 11, 305, 310, 334, 39], ⟨areaIndex (2,4,7), true, (3993/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [280, 12, 306, 311, 37, 36], ⟨areaIndex (3,4,7), true, (25671/200000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,4,7), true, (25671/200000)⟩, ⟨areaIndex (2,4,7), true, (3993/31250)⟩, ⟨areaIndex (2,7,8), true, (79451/500000)⟩, ⟨areaIndex (0,1,7), true, (5019/50000)⟩, ⟨areaIndex (0,6,7), true, (51353/500000)⟩, ⟨areaIndex (5,6,9), true, (20249/200000)⟩, ⟨areaIndex (0,2,6), true, (66547/500000)⟩, ⟨areaIndex (5,1,7), true, (33509/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [281, 13, 307, 312, 26, 306], ⟨areaIndex (5,1,7), false, (23359/62500)⟩⟩, ⟨.polynomial 53, [7, 5, 16], ⟨areaIndex (0,2,7), true, (343919/1000000)⟩⟩, ⟨.polynomial 54, [8, 64, 330], ⟨areaIndex (0,2,9), true, (375767/1000000)⟩⟩, ⟨.polynomial 54, [301, 9, 331], ⟨areaIndex (0,6,9), false, (21843/62500)⟩⟩, ⟨.polynomial 55, [365, 359, 24], ⟨areaIndex (0,3,4), true, (388519/1000000)⟩⟩, ⟨.polynomial 58, [53, 13, 312], ⟨areaIndex (0,4,9), true, (192911/500000)⟩⟩, ⟨.polynomial 88, [10, 352, 59], ⟨areaIndex (0,7,8), true, (308943/1000000)⟩⟩, ⟨.polynomial 59, [8, 36, 314], ⟨areaIndex (2,4,9), true, (369471/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,4,9), true, (369471/1000000)⟩, ⟨areaIndex (0,7,8), true, (308943/1000000)⟩, ⟨areaIndex (0,4,9), true, (192911/500000)⟩, ⟨areaIndex (0,3,4), true, (388519/1000000)⟩, ⟨areaIndex (0,6,9), false, (21843/62500)⟩, ⟨areaIndex (0,2,9), true, (375767/1000000)⟩, ⟨areaIndex (0,2,7), true, (343919/1000000)⟩, ⟨areaIndex (5,1,7), false, (23359/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 60, [66, 339, 31], ⟨areaIndex (2,5,1), true, (370129/1000000)⟩⟩, ⟨.polynomial 61, [343, 11, 312], ⟨areaIndex (2,5,8), true, (172451/500000)⟩⟩, ⟨.polynomial 62, [341, 25, 32], ⟨areaIndex (2,1,7), true, (326699/1000000)⟩⟩, ⟨.polynomial 63, [342, 339, 32], ⟨areaIndex (2,1,9), true, (73127/200000)⟩⟩, ⟨.polynomial 89, [32, 332, 40], ⟨areaIndex (3,4,1), true, (109001/250000)⟩⟩, ⟨.polynomial 64, [13, 62, 320], ⟨areaIndex (3,4,9), true, (369509/1000000)⟩⟩, ⟨.polynomial 90, [31, 334, 37], ⟨areaIndex (3,5,1), true, (440817/1000000)⟩⟩, ⟨.polynomial 66, [335, 31, 37], ⟨areaIndex (3,1,7), true, (372031/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,1,7), true, (372031/1000000)⟩, ⟨areaIndex (3,5,1), true, (440817/1000000)⟩, ⟨areaIndex (3,4,9), true, (369509/1000000)⟩, ⟨areaIndex (3,4,1), true, (109001/250000)⟩, ⟨areaIndex (2,1,9), true, (73127/200000)⟩, ⟨areaIndex (2,1,7), true, (326699/1000000)⟩, ⟨areaIndex (2,5,8), true, (172451/500000)⟩, ⟨areaIndex (2,5,1), true, (370129/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 67, [336, 79, 37], ⟨areaIndex (3,1,9), true, (195219/500000)⟩⟩, ⟨.polynomial 1, [329, 324, 30], ⟨areaIndex (4,1,9), true, (185209/500000)⟩⟩, ⟨.polynomial 68, [328, 325, 30], ⟨areaIndex (4,6,9), true, (325609/1000000)⟩⟩, ⟨.polynomial 69, [26, 322, 66], ⟨areaIndex (5,1,8), true, (12421/31250)⟩⟩, ⟨.polynomial 71, [291, 366, 372, 24, 29], ⟨areaIndex (0,5,6), true, (38519/250000)⟩⟩, ⟨.polynomial 4, [388, 57, 383, 360, 315], ⟨areaIndex (2,3,5), true, (24989/200000)⟩⟩, ⟨.polynomial 97, [365, 85, 41, 8, 33], ⟨areaIndex (2,3,9), true, (52017/500000)⟩⟩, ⟨.polynomial 98, [67, 336, 17, 337, 316], ⟨areaIndex (4,8,9), true, (19451/200000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (4,8,9), true, (19451/200000)⟩, ⟨areaIndex (2,3,9), true, (52017/500000)⟩, ⟨areaIndex (2,3,5), true, (24989/200000)⟩, ⟨areaIndex (0,5,6), true, (38519/250000)⟩, ⟨areaIndex (5,1,8), true, (12421/31250)⟩, ⟨areaIndex (4,6,9), true, (325609/1000000)⟩, ⟨areaIndex (4,1,9), true, (185209/500000)⟩, ⟨areaIndex (3,1,9), true, (195219/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 72, [360, 331, 16, 336, 305], ⟨areaIndex (2,4,7), true, (128273/1000000)⟩⟩, ⟨.polynomial 73, [12, 332, 11, 337, 306], ⟨areaIndex (3,4,7), true, (130151/1000000)⟩⟩, ⟨.polynomial 11, [11, 329, 348, 6, 311], ⟨areaIndex (5,1,7), true, (135447/1000000)⟩⟩, ⟨.polynomial 12, [12, 329, 349, 333, 26], ⟨areaIndex (3,5,9), true, (132831/1000000)⟩⟩, ⟨.polynomial 13, [393, 10, 376, 364, 316], ⟨areaIndex (0,4,1), true, (64213/500000)⟩⟩, ⟨.polynomial 99, [94, 335, 12, 9, 54], ⟨areaIndex (1,8,9), true, (240413/1000000)⟩⟩, ⟨.polynomial 14, [60, 66, 382, 369, 319], ⟨areaIndex (0,3,8), true, (2741/20000)⟩⟩, ⟨.polynomial 92, [370, 11, 91, 67, 320], ⟨areaIndex (3,1,8), true, (55101/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,1,8), true, (55101/500000)⟩, ⟨areaIndex (0,3,8), true, (2741/20000)⟩, ⟨areaIndex (1,8,9), true, (240413/1000000)⟩, ⟨areaIndex (0,4,1), true, (64213/500000)⟩, ⟨areaIndex (3,5,9), true, (132831/1000000)⟩, ⟨areaIndex (5,1,7), true, (135447/1000000)⟩, ⟨areaIndex (3,4,7), true, (130151/1000000)⟩, ⟨areaIndex (2,4,7), true, (128273/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 74, [20, 334, 61, 338, 310], ⟨areaIndex (2,5,9), true, (122779/1000000)⟩⟩, ⟨.polynomial 75, [52, 27, 361, 28, 10, 388, 333], ⟨areaIndex (3,6,9), true, (481/4000)⟩⟩, ⟨.polynomial 77, [16, 395, 17, 389, 20, 384, 61], ⟨areaIndex (0,6,9), true, (154383/1000000)⟩⟩, ⟨.polynomial 100, [5, 390, 11, 385, 17, 381, 31], ⟨areaIndex (4,1,8), true, (23553/125000)⟩⟩, ⟨.polynomial 79, [72, 401, 388, 378, 5, 27, 332], ⟨areaIndex (2,1,8), true, (83679/500000)⟩⟩, ⟨.polynomial 16, [73, 43, 389, 56, 6, 95, 333], ⟨areaIndex (2,6,8), true, (71961/500000)⟩⟩, ⟨.polynomial 17, [390, 366, 307, 44, 389, 0, 328], ⟨areaIndex (2,5,6), true, (52507/500000)⟩⟩, ⟨.polynomial 18, [26, 367, 21, 58, 25, 370, 322], ⟨areaIndex (2,4,6), true, (160281/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,4,6), true, (160281/1000000)⟩, ⟨areaIndex (2,5,6), true, (52507/500000)⟩, ⟨areaIndex (2,6,8), true, (71961/500000)⟩, ⟨areaIndex (2,1,8), true, (83679/500000)⟩, ⟨areaIndex (4,1,8), true, (23553/125000)⟩, ⟨areaIndex (0,6,9), true, (154383/1000000)⟩, ⟨areaIndex (3,6,9), true, (481/4000)⟩, ⟨areaIndex (2,5,9), true, (122779/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 21, [395, 92, 386, 32, 84, 368, 338], ⟨areaIndex (4,6,8), true, (154071/1000000)⟩⟩, ⟨.polynomial 93, [45, 93, 34, 369, 387, 70, 339], ⟨areaIndex (6,7,8), true, (23651/200000)⟩⟩, ⟨.polynomial 94, [22, 19, 10, 9, 78, 30, 67], ⟨areaIndex (2,8,9), true, (8123/31250)⟩⟩, ⟨.polynomial 101, [408, 9, 391, 62, 40, 363, 331], ⟨areaIndex (0,3,6), true, (23927/250000)⟩⟩, ⟨.polynomial 26, [366, 8, 347, 31, 80, 356, 70], ⟨areaIndex (3,7,8), true, (77903/500000)⟩⟩, ⟨.polynomial 27, [367, 27, 347, 32, 17, 357, 71], ⟨areaIndex (3,7,9), true, (152077/1000000)⟩⟩, ⟨.polynomial 28, [17, 349, 358, 398, 49, 360, 326], ⟨areaIndex (0,4,7), true, (102249/1000000)⟩⟩, ⟨.polynomial 29, [361, 50, 399, 359, 91, 20, 340], ⟨areaIndex (1,7,8), true, (6919/40000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,7,8), true, (6919/40000)⟩, ⟨areaIndex (0,4,7), true, (102249/1000000)⟩, ⟨areaIndex (3,7,9), true, (152077/1000000)⟩, ⟨areaIndex (3,7,8), true, (77903/500000)⟩, ⟨areaIndex (0,3,6), true, (23927/250000)⟩, ⟨areaIndex (2,8,9), true, (8123/31250)⟩, ⟨areaIndex (6,7,8), true, (23651/200000)⟩, ⟨areaIndex (4,6,8), true, (154071/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 31, [38, 13, 400, 376, 78, 53, 347], ⟨areaIndex (6,8,9), true, (38527/200000)⟩⟩, ⟨.polynomial 33, [5, 404, 69], ⟨areaIndex (0,3,4), true, (391227/1000000)⟩⟩, ⟨.polynomial 102, [6, 29, 67], ⟨areaIndex (0,3,5), true, (42503/100000)⟩⟩, ⟨.polynomial 82, [7, 16, 17], ⟨areaIndex (0,3,9), true, (370341/1000000)⟩⟩, ⟨.polynomial 35, [407, 398, 11], ⟨areaIndex (0,4,8), true, (340071/1000000)⟩⟩, ⟨.polynomial 83, [57, 399, 11], ⟨areaIndex (0,7,8), true, (313961/1000000)⟩⟩, ⟨.polynomial 37, [400, 19, 5], ⟨areaIndex (0,8,9), true, (220009/500000)⟩⟩, ⟨.polynomial 38, [30, 84, 362], ⟨areaIndex (2,4,9), true, (23123/62500)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,4,9), true, (23123/62500)⟩, ⟨areaIndex (0,8,9), true, (220009/500000)⟩, ⟨areaIndex (0,7,8), true, (313961/1000000)⟩, ⟨areaIndex (0,4,8), true, (340071/1000000)⟩, ⟨areaIndex (0,3,9), true, (370341/1000000)⟩, ⟨areaIndex (0,3,5), true, (42503/100000)⟩, ⟨areaIndex (0,3,4), true, (391227/1000000)⟩, ⟨areaIndex (6,8,9), true, (38527/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 84, [17, 387, 79], ⟨areaIndex (2,5,1), true, (74117/200000)⟩⟩, ⟨.polynomial 41, [31, 379, 372], ⟨areaIndex (3,4,5), true, (316151/1000000)⟩⟩, ⟨.polynomial 42, [32, 12, 365], ⟨areaIndex (3,4,9), true, (93807/250000)⟩⟩, ⟨.polynomial 43, [381, 14, 362], ⟨areaIndex (3,5,8), true, (170903/500000)⟩⟩, ⟨.polynomial 44, [380, 26, 81], ⟨areaIndex (3,1,9), true, (78577/200000)⟩⟩, ⟨.polynomial 45, [376, 373, 34], ⟨areaIndex (4,5,1), true, (321447/1000000)⟩⟩, ⟨.polynomial 47, [35, 365, 14], ⟨areaIndex (5,1,8), true, (200711/500000)⟩⟩, ⟨.polynomial 85, [284, 366, 21], ⟨areaIndex (5,6,8), true, (159213/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (5,6,8), true, (159213/500000)⟩, ⟨areaIndex (5,1,8), true, (200711/500000)⟩, ⟨areaIndex (4,5,1), true, (321447/1000000)⟩, ⟨areaIndex (3,1,9), true, (78577/200000)⟩, ⟨areaIndex (3,5,8), true, (170903/500000)⟩, ⟨areaIndex (3,4,9), true, (93807/250000)⟩, ⟨areaIndex (3,4,5), true, (316151/1000000)⟩, ⟨areaIndex (2,5,1), true, (74117/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 48, [11, 364], ⟨areaIndex (2,4,8), true, (110697/1000000)⟩⟩, ⟨.polynomial 86, [63, 74], ⟨areaIndex (0,2,8), true, (37931/250000)⟩⟩, ⟨.polynomial 87, [47, 347], ⟨areaIndex (4,1,6), true, (17801/125000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (678553/1000000)⟩⟩, ⟨.polynomial 50, [55], ⟨areaIndex (4,5,1), false, (140999/250000)⟩⟩, ⟨.polynomial 51, [11], ⟨areaIndex (3,5,1), false, (683849/1000000)⟩⟩, ⟨.polynomial 51, [55], ⟨areaIndex (3,4,5), false, (559183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [371, 31, 426, 77, 424, 14, 9], ⟨areaIndex (5,1,6), true, (87239/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (5,1,6), true, (87239/500000)⟩, ⟨areaIndex (3,4,5), false, (559183/1000000)⟩, ⟨areaIndex (3,5,1), false, (683849/1000000)⟩, ⟨areaIndex (4,5,1), false, (140999/250000)⟩, ⟨areaIndex (3,4,1), false, (678553/1000000)⟩, ⟨areaIndex (4,1,6), true, (17801/125000)⟩, ⟨areaIndex (0,2,8), true, (37931/250000)⟩, ⟨areaIndex (2,4,8), true, (110697/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [372, 32, 427, 78, 75, 61, 384], ⟨areaIndex (1,6,7), true, (31553/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [373, 33, 428, 79, 421, 61, 55], ⟨areaIndex (1,6,9), true, (183257/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [372, 402, 39, 80, 24, 417, 15], ⟨areaIndex (3,4,6), true, (103223/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [366, 11, 421, 54, 442, 53, 414], ⟨areaIndex (2,3,6), true, (96389/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [367, 379, 22, 347, 443, 54, 415], ⟨areaIndex (2,3,7), true, (52221/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [365, 3, 405, 408, 55, 62, 49], ⟨areaIndex (3,5,6), true, (22157/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [366, 4, 406, 409, 1, 62, 32], ⟨areaIndex (3,6,7), true, (77687/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [8, 394, 401, 53, 3, 39, 40], ⟨areaIndex (2,6,7), true, (54511/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,6,7), true, (54511/500000)⟩, ⟨areaIndex (3,6,7), true, (77687/500000)⟩, ⟨areaIndex (3,5,6), true, (22157/125000)⟩, ⟨areaIndex (2,3,7), true, (52221/500000)⟩, ⟨areaIndex (2,3,6), true, (96389/1000000)⟩, ⟨areaIndex (3,4,6), true, (103223/500000)⟩, ⟨areaIndex (1,6,9), true, (183257/1000000)⟩, ⟨areaIndex (1,6,7), true, (31553/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [9, 395, 402, 54, 57, 24, 47], ⟨areaIndex (2,7,9), true, (1221/8000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [10, 396, 403, 55, 13, 11], ⟨areaIndex (3,1,7), false, (113847/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 397, 404, 56, 21, 64, 388], ⟨areaIndex (1,7,9), true, (189013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 398, 405, 57, 49, 64, 88], ⟨areaIndex (6,7,9), true, (3543/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 17, 404, 9, 16], ⟨areaIndex (3,4,6), false, (88629/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [17, 18, 405, 10, 14, 16], ⟨areaIndex (4,5,6), false, (485687/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [371, 389, 41, 408, 35, 438], ⟨areaIndex (0,5,7), true, (180807/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [372, 390, 42, 409, 56, 378], ⟨areaIndex (0,7,8), false, (57111/100000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,7,8), false, (57111/100000)⟩, ⟨areaIndex (0,5,7), true, (180807/1000000)⟩, ⟨areaIndex (4,5,6), false, (485687/1000000)⟩, ⟨areaIndex (3,4,6), false, (88629/200000)⟩, ⟨areaIndex (6,7,9), true, (3543/25000)⟩, ⟨areaIndex (1,7,9), true, (189013/1000000)⟩, ⟨areaIndex (3,1,7), false, (113847/200000)⟩, ⟨areaIndex (2,7,9), true, (1221/8000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [373, 391, 43, 410, 36, 439, 33], ⟨areaIndex (0,7,9), true, (193881/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [374, 392, 44, 411, 74, 26], ⟨areaIndex (5,1,7), true, (27217/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [8, 17, 11, 410, 457, 455, 88], ⟨areaIndex (0,2,6), true, (66997/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [9, 18, 12, 411, 63, 397, 393], ⟨areaIndex (5,6,9), true, (101831/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [23, 2, 404, 407, 447, 71, 442], ⟨areaIndex (0,6,7), true, (103071/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [7, 314, 403, 408, 64, 446, 443], ⟨areaIndex (0,1,7), true, (100817/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [8, 315, 404, 409, 29, 84, 56], ⟨areaIndex (2,7,8), true, (10119/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [376, 12, 402, 407, 431, 39], ⟨areaIndex (2,4,7), true, (128353/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,4,7), true, (128353/1000000)⟩, ⟨areaIndex (2,7,8), true, (10119/62500)⟩, ⟨areaIndex (0,1,7), true, (100817/1000000)⟩, ⟨areaIndex (0,6,7), true, (103071/1000000)⟩, ⟨areaIndex (5,6,9), true, (101831/1000000)⟩, ⟨areaIndex (0,2,6), true, (66997/500000)⟩, ⟨areaIndex (5,1,7), true, (27217/200000)⟩, ⟨areaIndex (0,7,9), true, (193881/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [377, 13, 403, 408, 83, 37], ⟨areaIndex (3,4,7), true, (5243/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [378, 14, 404, 409, 28, 403], ⟨areaIndex (5,1,7), false, (183357/500000)⟩⟩, ⟨.polynomial 53, [7, 5, 18], ⟨areaIndex (0,2,7), true, (346087/1000000)⟩⟩, ⟨.polynomial 54, [8, 64, 427], ⟨areaIndex (0,2,9), true, (381377/1000000)⟩⟩, ⟨.polynomial 54, [398, 9, 428], ⟨areaIndex (0,6,9), false, (87147/250000)⟩⟩, ⟨.polynomial 55, [57, 456, 26], ⟨areaIndex (0,3,4), true, (197577/500000)⟩⟩, ⟨.polynomial 103, [58, 81, 24], ⟨areaIndex (0,3,5), true, (2669/6250)⟩⟩, ⟨.polynomial 58, [56, 14, 410], ⟨areaIndex (0,4,9), true, (38913/100000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,4,9), true, (38913/100000)⟩, ⟨areaIndex (0,3,5), true, (2669/6250)⟩, ⟨areaIndex (0,3,4), true, (197577/500000)⟩, ⟨areaIndex (0,6,9), false, (87147/250000)⟩, ⟨areaIndex (0,2,9), true, (381377/1000000)⟩, ⟨areaIndex (0,2,7), true, (346087/1000000)⟩, ⟨areaIndex (5,1,7), false, (183357/500000)⟩, ⟨areaIndex (3,4,7), true, (5243/40000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 88, [11, 450, 62], ⟨areaIndex (0,7,8), true, (157163/500000)⟩⟩, ⟨.polynomial 59, [9, 24, 412], ⟨areaIndex (2,4,9), true, (186989/500000)⟩⟩, ⟨.polynomial 60, [67, 437, 34], ⟨areaIndex (2,5,1), true, (93123/250000)⟩⟩, ⟨.polynomial 61, [441, 12, 410], ⟨areaIndex (2,5,8), true, (5436/15625)⟩⟩, ⟨.polynomial 62, [439, 28, 35], ⟨areaIndex (2,1,7), true, (164117/500000)⟩⟩, ⟨.polynomial 63, [440, 437, 35], ⟨areaIndex (2,1,9), true, (369257/1000000)⟩⟩, ⟨.polynomial 89, [35, 430, 43], ⟨areaIndex (3,4,1), true, (220927/500000)⟩⟩, ⟨.polynomial 64, [14, 65, 418], ⟨areaIndex (3,4,9), true, (47019/125000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,4,9), true, (47019/125000)⟩, ⟨areaIndex (3,4,1), true, (220927/500000)⟩, ⟨areaIndex (2,1,9), true, (369257/1000000)⟩, ⟨areaIndex (2,1,7), true, (164117/500000)⟩, ⟨areaIndex (2,5,8), true, (5436/15625)⟩, ⟨areaIndex (2,5,1), true, (93123/250000)⟩, ⟨areaIndex (2,4,9), true, (186989/500000)⟩, ⟨areaIndex (0,7,8), true, (157163/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 90, [34, 432, 40], ⟨areaIndex (3,5,1), true, (222367/500000)⟩⟩, ⟨.polynomial 67, [433, 79, 39], ⟨areaIndex (3,1,9), true, (396507/1000000)⟩⟩, ⟨.polynomial 1, [426, 421, 31], ⟨areaIndex (4,1,9), true, (375013/1000000)⟩⟩, ⟨.polynomial 68, [425, 422, 31], ⟨areaIndex (4,6,9), true, (8193/25000)⟩⟩, ⟨.polynomial 69, [26, 419, 68], ⟨areaIndex (5,1,8), true, (20103/50000)⟩⟩, ⟨.polynomial 71, [30, 463, 469, 24, 29], ⟨areaIndex (0,5,6), true, (38673/250000)⟩⟩, ⟨.polynomial 4, [485, 58, 15, 457, 412], ⟨areaIndex (2,3,5), true, (63011/500000)⟩⟩, ⟨.polynomial 97, [462, 85, 43, 7, 34], ⟨areaIndex (2,3,9), true, (107053/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,3,9), true, (107053/1000000)⟩, ⟨areaIndex (2,3,5), true, (63011/500000)⟩, ⟨areaIndex (0,5,6), true, (38673/250000)⟩, ⟨areaIndex (5,1,8), true, (20103/50000)⟩, ⟨areaIndex (4,6,9), true, (8193/25000)⟩, ⟨areaIndex (4,1,9), true, (375013/1000000)⟩, ⟨areaIndex (3,1,9), true, (396507/1000000)⟩, ⟨areaIndex (3,5,1), true, (222367/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 98, [67, 433, 16, 434, 413], ⟨areaIndex (4,8,9), true, (98283/1000000)⟩⟩, ⟨.polynomial 72, [457, 428, 15, 433, 402], ⟨areaIndex (2,4,7), true, (129001/1000000)⟩⟩, ⟨.polynomial 73, [11, 429, 10, 434, 403], ⟨areaIndex (3,4,7), true, (132169/1000000)⟩⟩, ⟨.polynomial 8, [20, 426, 475, 445, 408], ⟨areaIndex (0,5,7), true, (45283/250000)⟩⟩, ⟨.polynomial 11, [11, 427, 446, 7, 409], ⟨areaIndex (5,1,7), true, (136821/1000000)⟩⟩, ⟨.polynomial 12, [12, 427, 447, 431, 27], ⟨areaIndex (3,5,9), true, (136371/1000000)⟩⟩, ⟨.polynomial 13, [491, 11, 474, 462, 414], ⟨areaIndex (0,4,1), true, (8073/62500)⟩⟩, ⟨.polynomial 99, [95, 433, 13, 10, 57], ⟨areaIndex (1,8,9), true, (248107/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (1,8,9), true, (248107/1000000)⟩, ⟨areaIndex (0,4,1), true, (8073/62500)⟩, ⟨areaIndex (3,5,9), true, (136371/1000000)⟩, ⟨areaIndex (5,1,7), true, (136821/1000000)⟩, ⟨areaIndex (0,5,7), true, (45283/250000)⟩, ⟨areaIndex (3,4,7), true, (132169/1000000)⟩, ⟨areaIndex (2,4,7), true, (129001/1000000)⟩, ⟨areaIndex (4,8,9), true, (98283/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 14, [62, 68, 480, 467, 417], ⟨areaIndex (0,3,8), true, (34671/250000)⟩⟩, ⟨.polynomial 92, [468, 12, 92, 69, 418], ⟨areaIndex (3,1,8), true, (112703/1000000)⟩⟩, ⟨.polynomial 74, [20, 432, 49, 436, 408], ⟨areaIndex (2,5,9), true, (62291/500000)⟩⟩, ⟨.polynomial 75, [55, 27, 459, 29, 11, 486, 431], ⟨areaIndex (3,6,9), true, (122047/1000000)⟩⟩, ⟨.polynomial 77, [17, 88, 18, 487, 20, 482, 64], ⟨areaIndex (0,6,9), true, (19849/125000)⟩⟩, ⟨.polynomial 100, [5, 488, 12, 483, 18, 479, 32], ⟨areaIndex (4,1,8), true, (192463/1000000)⟩⟩, ⟨.polynomial 79, [74, 499, 486, 476, 5, 27, 430], ⟨areaIndex (2,1,8), true, (168841/1000000)⟩⟩, ⟨.polynomial 16, [75, 44, 487, 59, 6, 96, 431], ⟨areaIndex (2,6,8), true, (145189/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,6,8), true, (145189/1000000)⟩, ⟨areaIndex (2,1,8), true, (168841/1000000)⟩, ⟨areaIndex (4,1,8), true, (192463/1000000)⟩, ⟨areaIndex (0,6,9), true, (19849/125000)⟩, ⟨areaIndex (3,6,9), true, (122047/1000000)⟩, ⟨areaIndex (2,5,9), true, (62291/500000)⟩, ⟨areaIndex (3,1,8), true, (112703/1000000)⟩, ⟨areaIndex (0,3,8), true, (34671/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 17, [488, 464, 405, 45, 487, 0, 426], ⟨areaIndex (2,5,6), true, (105257/1000000)⟩⟩, ⟨.polynomial 18, [26, 465, 22, 61, 25, 468, 420], ⟨areaIndex (2,4,6), true, (2033/12500)⟩⟩, ⟨.polynomial 21, [493, 95, 484, 32, 85, 466, 436], ⟨areaIndex (4,6,8), true, (39343/250000)⟩⟩, ⟨.polynomial 93, [46, 96, 34, 467, 485, 58, 437], ⟨areaIndex (6,7,8), true, (24399/200000)⟩⟩, ⟨.polynomial 94, [23, 20, 10, 9, 80, 30, 70], ⟨areaIndex (2,8,9), true, (67009/250000)⟩⟩, ⟨.polynomial 101, [506, 9, 489, 65, 41, 461, 429], ⟨areaIndex (0,3,6), true, (19383/200000)⟩⟩, ⟨.polynomial 26, [464, 8, 445, 31, 82, 454, 73], ⟨areaIndex (3,7,8), true, (160957/1000000)⟩⟩, ⟨.polynomial 27, [465, 28, 445, 32, 17, 455, 74], ⟨areaIndex (3,7,9), true, (157183/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,7,9), true, (157183/1000000)⟩, ⟨areaIndex (3,7,8), true, (160957/1000000)⟩, ⟨areaIndex (0,3,6), true, (19383/200000)⟩, ⟨areaIndex (2,8,9), true, (67009/250000)⟩, ⟨areaIndex (6,7,8), true, (24399/200000)⟩, ⟨areaIndex (4,6,8), true, (39343/250000)⟩, ⟨areaIndex (2,4,6), true, (2033/12500)⟩, ⟨areaIndex (2,5,6), true, (105257/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 28, [17, 447, 456, 496, 50, 458, 424], ⟨areaIndex (0,4,7), true, (5119/50000)⟩⟩, ⟨.polynomial 29, [459, 51, 497, 457, 92, 20, 438], ⟨areaIndex (1,7,8), true, (1091/6250)⟩⟩, ⟨.polynomial 31, [38, 13, 498, 474, 80, 54, 445], ⟨areaIndex (6,8,9), true, (39199/200000)⟩⟩, ⟨.polynomial 33, [5, 502, 72], ⟨areaIndex (0,3,4), true, (396361/1000000)⟩⟩, ⟨.polynomial 102, [6, 30, 70], ⟨areaIndex (0,3,5), true, (428863/1000000)⟩⟩, ⟨.polynomial 104, [7, 56, 70], ⟨areaIndex (0,3,7), true, (2221/6250)⟩⟩, ⟨.polynomial 82, [8, 17, 18], ⟨areaIndex (0,3,9), true, (188877/500000)⟩⟩, ⟨.polynomial 35, [506, 497, 12], ⟨areaIndex (0,4,8), true, (85843/250000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,4,8), true, (85843/250000)⟩, ⟨areaIndex (0,3,9), true, (188877/500000)⟩, ⟨areaIndex (0,3,7), true, (2221/6250)⟩, ⟨areaIndex (0,3,5), true, (428863/1000000)⟩, ⟨areaIndex (0,3,4), true, (396361/1000000)⟩, ⟨areaIndex (6,8,9), true, (39199/200000)⟩, ⟨areaIndex (1,7,8), true, (1091/6250)⟩, ⟨areaIndex (0,4,7), true, (5119/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 83, [59, 498, 12], ⟨areaIndex (0,7,8), true, (159033/500000)⟩⟩, ⟨.polynomial 37, [499, 20, 6], ⟨areaIndex (0,8,9), true, (447787/1000000)⟩⟩, ⟨.polynomial 38, [32, 73, 461], ⟨areaIndex (2,4,9), true, (187313/500000)⟩⟩, ⟨.polynomial 84, [18, 486, 83], ⟨areaIndex (2,5,1), true, (74547/200000)⟩⟩, ⟨.polynomial 41, [33, 478, 471], ⟨areaIndex (3,4,5), true, (318169/1000000)⟩⟩, ⟨.polynomial 42, [34, 13, 464], ⟨areaIndex (3,4,9), true, (23897/62500)⟩⟩, ⟨.polynomial 43, [480, 15, 461], ⟨areaIndex (3,5,8), true, (346957/1000000)⟩⟩, ⟨.polynomial 44, [479, 27, 85], ⟨areaIndex (3,1,9), true, (12447/31250)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (3,1,9), true, (12447/31250)⟩, ⟨areaIndex (3,5,8), true, (346957/1000000)⟩, ⟨areaIndex (3,4,9), true, (23897/62500)⟩, ⟨areaIndex (3,4,5), true, (318169/1000000)⟩, ⟨areaIndex (2,5,1), true, (74547/200000)⟩, ⟨areaIndex (2,4,9), true, (187313/500000)⟩, ⟨areaIndex (0,8,9), true, (447787/1000000)⟩, ⟨areaIndex (0,7,8), true, (159033/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 45, [475, 472, 35], ⟨areaIndex (4,5,1), true, (322821/1000000)⟩⟩, ⟨.polynomial 47, [36, 464, 15], ⟨areaIndex (5,1,8), true, (404381/1000000)⟩⟩, ⟨.polynomial 85, [383, 465, 22], ⟨areaIndex (5,6,8), true, (161083/500000)⟩⟩, ⟨.polynomial 48, [11, 463], ⟨areaIndex (2,4,8), true, (27943/250000)⟩⟩, ⟨.polynomial 86, [65, 76], ⟨areaIndex (0,2,8), true, (152877/1000000)⟩⟩, ⟨.polynomial 87, [49, 446], ⟨areaIndex (4,1,6), true, (143331/1000000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (677179/1000000)⟩⟩, ⟨.polynomial 50, [56], ⟨areaIndex (4,5,1), false, (279073/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,5,1), false, (279073/500000)⟩, ⟨areaIndex (3,4,1), false, (677179/1000000)⟩, ⟨areaIndex (4,1,6), true, (143331/1000000)⟩, ⟨areaIndex (0,2,8), true, (152877/1000000)⟩, ⟨areaIndex (2,4,8), true, (27943/250000)⟩, ⟨areaIndex (5,6,8), true, (161083/500000)⟩, ⟨areaIndex (5,1,8), true, (404381/1000000)⟩, ⟨areaIndex (4,5,1), true, (322821/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [11], ⟨areaIndex (3,5,1), false, (681831/1000000)⟩⟩, ⟨.polynomial 51, [56], ⟨areaIndex (3,4,5), false, (277633/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [470, 32, 525, 79, 523, 14, 9], ⟨areaIndex (5,1,6), true, (175333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [471, 33, 526, 80, 77, 62, 483], ⟨areaIndex (1,6,7), true, (126547/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [472, 34, 527, 81, 520, 62, 57], ⟨areaIndex (1,6,9), true, (184999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [471, 501, 40, 82, 25, 516, 15], ⟨areaIndex (3,4,6), true, (6543/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [472, 502, 41, 83, 24, 97, 30], ⟨areaIndex (3,6,7), true, (78631/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [473, 503, 42, 84, 51, 509, 477], ⟨areaIndex (5,6,7), true, (107239/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (5,6,7), true, (107239/1000000)⟩, ⟨areaIndex (3,6,7), true, (78631/500000)⟩, ⟨areaIndex (3,4,6), true, (6543/31250)⟩, ⟨areaIndex (1,6,9), true, (184999/1000000)⟩, ⟨areaIndex (1,6,7), true, (126547/1000000)⟩, ⟨areaIndex (5,1,6), true, (175333/1000000)⟩, ⟨areaIndex (3,4,5), false, (277633/500000)⟩, ⟨areaIndex (3,5,1), false, (681831/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [467, 13, 522, 58, 543, 57, 515], ⟨areaIndex (2,3,6), true, (96503/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [468, 480, 24, 53, 544, 58, 516], ⟨areaIndex (2,3,7), true, (104983/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [90, 38, 524, 85, 54, 530], ⟨areaIndex (0,5,6), true, (30949/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [467, 6, 507, 510, 60, 66, 53], ⟨areaIndex (3,5,6), true, (17919/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 495, 502, 57, 3, 42, 43], ⟨areaIndex (2,6,7), true, (109663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [11, 496, 503, 58, 61, 26, 50], ⟨areaIndex (2,7,9), true, (3901/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [12, 497, 504, 59, 15, 13], ⟨areaIndex (3,1,7), false, (283427/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [13, 498, 505, 60, 23, 68, 489], ⟨areaIndex (1,7,9), true, (23921/125000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (1,7,9), true, (23921/125000)⟩, ⟨areaIndex (3,1,7), false, (283427/500000)⟩, ⟨areaIndex (2,7,9), true, (3901/25000)⟩, ⟨areaIndex (2,6,7), true, (109663/1000000)⟩, ⟨areaIndex (3,5,6), true, (17919/100000)⟩, ⟨areaIndex (0,5,6), true, (30949/200000)⟩, ⟨areaIndex (2,3,7), true, (104983/1000000)⟩, ⟨areaIndex (2,3,6), true, (96503/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [14, 499, 506, 61, 52, 68, 92], ⟨areaIndex (6,7,9), true, (2861/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [18, 19, 505, 11, 18], ⟨areaIndex (3,4,6), false, (27553/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [19, 20, 506, 12, 16, 18], ⟨areaIndex (4,5,6), false, (120221/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [472, 490, 44, 509, 38, 539], ⟨areaIndex (0,5,7), true, (181427/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [473, 491, 45, 510, 59, 479], ⟨areaIndex (0,7,8), false, (285423/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [474, 492, 46, 511, 38, 540, 35], ⟨areaIndex (0,7,9), true, (98167/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [475, 493, 47, 512, 77, 28], ⟨areaIndex (5,1,7), true, (34299/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [8, 19, 16, 511, 558, 556, 92], ⟨areaIndex (0,2,6), true, (67261/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,2,6), true, (67261/500000)⟩, ⟨areaIndex (5,1,7), true, (34299/250000)⟩, ⟨areaIndex (0,7,9), true, (98167/500000)⟩, ⟨areaIndex (0,7,8), false, (285423/500000)⟩, ⟨areaIndex (0,5,7), true, (181427/1000000)⟩, ⟨areaIndex (4,5,6), false, (120221/250000)⟩, ⟨areaIndex (3,4,6), false, (27553/62500)⟩, ⟨areaIndex (6,7,9), true, (2861/20000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [9, 20, 17, 512, 66, 498, 494], ⟨areaIndex (5,6,9), true, (51341/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 17, 503, 508, 66, 546, 543], ⟨areaIndex (0,1,7), true, (20213/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [7, 18, 504, 509, 30, 86, 58], ⟨areaIndex (2,7,8), true, (163901/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [476, 11, 502, 507, 550, 545, 62], ⟨areaIndex (0,6,7), true, (10363/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [477, 12, 503, 508, 532, 41], ⟨areaIndex (2,4,7), true, (64553/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [478, 13, 504, 509, 86, 39], ⟨areaIndex (3,4,7), true, (133171/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [479, 14, 505, 510, 30, 504], ⟨areaIndex (5,1,7), false, (181377/500000)⟩⟩, ⟨.polynomial 53, [7, 3, 18], ⟨areaIndex (0,2,7), true, (69563/200000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,2,7), true, (69563/200000)⟩, ⟨areaIndex (5,1,7), false, (181377/500000)⟩, ⟨areaIndex (3,4,7), true, (133171/1000000)⟩, ⟨areaIndex (2,4,7), true, (64553/500000)⟩, ⟨areaIndex (0,6,7), true, (10363/100000)⟩, ⟨areaIndex (2,7,8), true, (163901/1000000)⟩, ⟨areaIndex (0,1,7), true, (20213/200000)⟩, ⟨areaIndex (5,6,9), true, (51341/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 54, [8, 67, 528], ⟨areaIndex (0,2,9), true, (193157/500000)⟩⟩, ⟨.polynomial 54, [499, 9, 529], ⟨areaIndex (0,6,9), false, (17403/50000)⟩⟩, ⟨.polynomial 55, [60, 557, 28], ⟨areaIndex (0,3,4), true, (399291/1000000)⟩⟩, ⟨.polynomial 103, [61, 24, 23], ⟨areaIndex (0,3,5), true, (8617/20000)⟩⟩, ⟨.polynomial 58, [59, 14, 511], ⟨areaIndex (0,4,9), true, (195857/500000)⟩⟩, ⟨.polynomial 88, [9, 551, 65], ⟨areaIndex (0,7,8), true, (2549/8000)⟩⟩, ⟨.polynomial 59, [9, 24, 513], ⟨areaIndex (2,4,9), true, (189073/500000)⟩⟩, ⟨.polynomial 60, [70, 538, 36], ⟨areaIndex (2,5,1), true, (37359/100000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,5,1), true, (37359/100000)⟩, ⟨areaIndex (2,4,9), true, (189073/500000)⟩, ⟨areaIndex (0,7,8), true, (2549/8000)⟩, ⟨areaIndex (0,4,9), true, (195857/500000)⟩, ⟨areaIndex (0,3,5), true, (8617/20000)⟩, ⟨areaIndex (0,3,4), true, (399291/1000000)⟩, ⟨areaIndex (0,6,9), false, (17403/50000)⟩, ⟨areaIndex (0,2,9), true, (193157/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 61, [542, 13, 511], ⟨areaIndex (2,5,8), true, (349901/1000000)⟩⟩, ⟨.polynomial 62, [540, 28, 37], ⟨areaIndex (2,1,7), true, (32921/100000)⟩⟩, ⟨.polynomial 63, [541, 538, 37], ⟨areaIndex (2,1,9), true, (370999/1000000)⟩⟩, ⟨.polynomial 89, [37, 531, 45], ⟨areaIndex (3,4,1), true, (445707/1000000)⟩⟩, ⟨.polynomial 64, [14, 68, 519], ⟨areaIndex (3,4,9), true, (191677/500000)⟩⟩, ⟨.polynomial 90, [33, 533, 42], ⟨areaIndex (3,5,1), true, (447523/1000000)⟩⟩, ⟨.polynomial 67, [534, 82, 41], ⟨areaIndex (3,1,9), true, (200023/500000)⟩⟩, ⟨.polynomial 1, [527, 522, 31], ⟨areaIndex (4,1,9), true, (47171/125000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (4,1,9), true, (47171/125000)⟩, ⟨areaIndex (3,1,9), true, (200023/500000)⟩, ⟨areaIndex (3,5,1), true, (447523/1000000)⟩, ⟨areaIndex (3,4,9), true, (191677/500000)⟩, ⟨areaIndex (3,4,1), true, (445707/1000000)⟩, ⟨areaIndex (2,1,9), true, (370999/1000000)⟩, ⟨areaIndex (2,1,7), true, (32921/100000)⟩, ⟨areaIndex (2,5,8), true, (349901/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 68, [526, 523, 31], ⟨areaIndex (4,6,9), true, (6581/20000)⟩⟩, ⟨.polynomial 69, [26, 520, 71], ⟨areaIndex (5,1,8), true, (101189/250000)⟩⟩, ⟨.polynomial 71, [30, 564, 570, 22, 29], ⟨areaIndex (0,5,6), true, (19443/125000)⟩⟩, ⟨.polynomial 4, [586, 60, 15, 558, 513], ⟨areaIndex (2,3,5), true, (127491/1000000)⟩⟩, ⟨.polynomial 97, [563, 88, 43, 7, 34], ⟨areaIndex (2,3,9), true, (3427/31250)⟩⟩, ⟨.polynomial 98, [69, 534, 16, 535, 514], ⟨areaIndex (4,8,9), true, (24769/250000)⟩⟩, ⟨.polynomial 72, [558, 529, 15, 534, 503], ⟨areaIndex (2,4,7), true, (64837/500000)⟩⟩, ⟨.polynomial 73, [11, 530, 10, 535, 504], ⟨areaIndex (3,4,7), true, (33489/250000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (3,4,7), true, (33489/250000)⟩, ⟨areaIndex (2,4,7), true, (64837/500000)⟩, ⟨areaIndex (4,8,9), true, (24769/250000)⟩, ⟨areaIndex (2,3,9), true, (3427/31250)⟩, ⟨areaIndex (2,3,5), true, (127491/1000000)⟩, ⟨areaIndex (0,5,6), true, (19443/125000)⟩, ⟨areaIndex (5,1,8), true, (101189/250000)⟩, ⟨areaIndex (4,6,9), true, (6581/20000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 8, [20, 527, 576, 546, 509], ⟨areaIndex (0,5,7), true, (45437/250000)⟩⟩, ⟨.polynomial 11, [11, 528, 547, 7, 510], ⟨areaIndex (5,1,7), true, (137707/1000000)⟩⟩, ⟨.polynomial 12, [12, 528, 548, 532, 27], ⟨areaIndex (3,5,9), true, (5543/40000)⟩⟩, ⟨.polynomial 13, [592, 11, 575, 563, 515], ⟨areaIndex (0,4,1), true, (129549/1000000)⟩⟩, ⟨.polynomial 99, [98, 534, 13, 10, 59], ⟨areaIndex (1,8,9), true, (63213/250000)⟩⟩, ⟨.polynomial 14, [64, 70, 581, 568, 518], ⟨areaIndex (0,3,8), true, (35023/250000)⟩⟩, ⟨.polynomial 92, [569, 12, 95, 71, 519], ⟨areaIndex (3,1,8), true, (57321/500000)⟩⟩, ⟨.polynomial 74, [20, 533, 49, 537, 509], ⟨areaIndex (2,5,9), true, (125813/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,5,9), true, (125813/1000000)⟩, ⟨areaIndex (3,1,8), true, (57321/500000)⟩, ⟨areaIndex (0,3,8), true, (35023/250000)⟩, ⟨areaIndex (1,8,9), true, (63213/250000)⟩, ⟨areaIndex (0,4,1), true, (129549/1000000)⟩, ⟨areaIndex (3,5,9), true, (5543/40000)⟩, ⟨areaIndex (5,1,7), true, (137707/1000000)⟩, ⟨areaIndex (0,5,7), true, (45437/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 75, [55, 27, 560, 29, 11, 587, 532], ⟨areaIndex (3,6,9), true, (123383/1000000)⟩⟩, ⟨.polynomial 77, [17, 91, 18, 588, 20, 583, 66], ⟨areaIndex (0,6,9), true, (32319/200000)⟩⟩, ⟨.polynomial 100, [5, 589, 12, 584, 18, 580, 32], ⟨areaIndex (4,1,8), true, (12179/62500)⟩⟩, ⟨.polynomial 79, [76, 600, 587, 577, 5, 27, 531], ⟨areaIndex (2,1,8), true, (170161/1000000)⟩⟩, ⟨.polynomial 16, [77, 44, 588, 59, 6, 99, 532], ⟨areaIndex (2,6,8), true, (146483/1000000)⟩⟩, ⟨.polynomial 17, [589, 565, 506, 45, 588, 0, 527], ⟨areaIndex (2,5,6), true, (52729/500000)⟩⟩, ⟨.polynomial 18, [26, 566, 22, 61, 25, 569, 521], ⟨areaIndex (2,4,6), true, (164521/1000000)⟩⟩, ⟨.polynomial 21, [594, 98, 585, 32, 87, 567, 537], ⟨areaIndex (4,6,8), true, (159887/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (4,6,8), true, (159887/1000000)⟩, ⟨areaIndex (2,4,6), true, (164521/1000000)⟩, ⟨areaIndex (2,5,6), true, (52729/500000)⟩, ⟨areaIndex (2,6,8), true, (146483/1000000)⟩, ⟨areaIndex (2,1,8), true, (170161/1000000)⟩, ⟨areaIndex (4,1,8), true, (12179/62500)⟩, ⟨areaIndex (0,6,9), true, (32319/200000)⟩, ⟨areaIndex (3,6,9), true, (123383/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 93, [44, 99, 34, 568, 586, 58, 538], ⟨areaIndex (6,7,8), true, (15619/125000)⟩⟩, ⟨.polynomial 94, [23, 20, 10, 9, 82, 30, 72], ⟨areaIndex (2,8,9), true, (1719/6250)⟩⟩, ⟨.polynomial 101, [607, 9, 590, 65, 41, 562, 530], ⟨areaIndex (0,3,6), true, (97947/1000000)⟩⟩, ⟨.polynomial 26, [565, 8, 546, 31, 84, 555, 75], ⟨areaIndex (3,7,8), true, (2571/15625)⟩⟩, ⟨.polynomial 27, [566, 28, 546, 32, 17, 556, 76], ⟨areaIndex (3,7,9), true, (160233/1000000)⟩⟩, ⟨.polynomial 28, [17, 548, 557, 597, 51, 559, 525], ⟨areaIndex (0,4,7), true, (102449/1000000)⟩⟩, ⟨.polynomial 29, [560, 52, 598, 558, 94, 20, 539], ⟨areaIndex (1,7,8), true, (175689/1000000)⟩⟩, ⟨.polynomial 31, [38, 13, 599, 575, 82, 54, 546], ⟨areaIndex (6,8,9), true, (99117/500000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (6,8,9), true, (99117/500000)⟩, ⟨areaIndex (1,7,8), true, (175689/1000000)⟩, ⟨areaIndex (0,4,7), true, (102449/1000000)⟩, ⟨areaIndex (3,7,9), true, (160233/1000000)⟩, ⟨areaIndex (3,7,8), true, (2571/15625)⟩, ⟨areaIndex (0,3,6), true, (97947/1000000)⟩, ⟨areaIndex (2,8,9), true, (1719/6250)⟩, ⟨areaIndex (6,7,8), true, (15619/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 33, [5, 603, 74], ⟨areaIndex (0,3,4), true, (400323/1000000)⟩⟩, ⟨.polynomial 102, [6, 30, 69], ⟨areaIndex (0,3,5), true, (432681/1000000)⟩⟩, ⟨.polynomial 104, [7, 54, 75], ⟨areaIndex (0,3,7), true, (358839/1000000)⟩⟩, ⟨.polynomial 82, [8, 17, 18], ⟨areaIndex (0,3,9), true, (15317/40000)⟩⟩, ⟨.polynomial 35, [607, 598, 12], ⟨areaIndex (0,4,8), true, (345887/1000000)⟩⟩, ⟨.polynomial 83, [57, 599, 12], ⟨areaIndex (0,7,8), true, (160791/500000)⟩⟩, ⟨.polynomial 37, [600, 20, 6], ⟨areaIndex (0,8,9), true, (452829/1000000)⟩⟩, ⟨.polynomial 38, [32, 73, 562], ⟨areaIndex (2,4,9), true, (189357/500000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (2,4,9), true, (189357/500000)⟩, ⟨areaIndex (0,8,9), true, (452829/1000000)⟩, ⟨areaIndex (0,7,8), true, (160791/500000)⟩, ⟨areaIndex (0,4,8), true, (345887/1000000)⟩, ⟨areaIndex (0,3,9), true, (15317/40000)⟩, ⟨areaIndex (0,3,7), true, (358839/1000000)⟩, ⟨areaIndex (0,3,5), true, (432681/1000000)⟩, ⟨areaIndex (0,3,4), true, (400323/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 84, [18, 587, 85], ⟨areaIndex (2,5,1), true, (373791/1000000)⟩⟩, ⟨.polynomial 41, [33, 579, 572], ⟨areaIndex (3,4,5), true, (79989/250000)⟩⟩, ⟨.polynomial 42, [34, 13, 565], ⟨areaIndex (3,4,9), true, (387189/1000000)⟩⟩, ⟨.polynomial 43, [581, 15, 562], ⟨areaIndex (3,5,8), true, (21909/62500)⟩⟩, ⟨.polynomial 44, [580, 27, 87], ⟨areaIndex (3,1,9), true, (200691/500000)⟩⟩, ⟨.polynomial 45, [576, 573, 35], ⟨areaIndex (4,5,1), true, (323707/1000000)⟩⟩, ⟨.polynomial 47, [36, 565, 15], ⟨areaIndex (5,1,8), true, (101599/250000)⟩⟩, ⟨.polynomial 85, [87, 566, 22], ⟨areaIndex (5,6,8), true, (325191/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (5,6,8), true, (325191/1000000)⟩, ⟨areaIndex (5,1,8), true, (101599/250000)⟩, ⟨areaIndex (4,5,1), true, (323707/1000000)⟩, ⟨areaIndex (3,1,9), true, (200691/500000)⟩, ⟨areaIndex (3,5,8), true, (21909/62500)⟩, ⟨areaIndex (3,4,9), true, (387189/1000000)⟩, ⟨areaIndex (3,4,5), true, (79989/250000)⟩, ⟨areaIndex (2,5,1), true, (373791/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 48, [11, 564], ⟨areaIndex (2,4,8), true, (11259/100000)⟩⟩, ⟨.polynomial 86, [65, 76], ⟨areaIndex (0,2,8), true, (15373/100000)⟩⟩, ⟨.polynomial 87, [49, 547], ⟨areaIndex (4,1,6), true, (17989/125000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (676293/1000000)⟩⟩, ⟨.polynomial 50, [56], ⟨areaIndex (4,5,1), false, (554293/1000000)⟩⟩, ⟨.polynomial 51, [11], ⟨areaIndex (3,5,1), false, (170011/250000)⟩⟩, ⟨.polynomial 51, [56], ⟨areaIndex (3,4,5), false, (552477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [571, 32, 626, 79, 624, 14, 9], ⟨areaIndex (5,1,6), true, (10989/62500)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (5,1,6), true, (10989/62500)⟩, ⟨areaIndex (3,4,5), false, (552477/1000000)⟩, ⟨areaIndex (3,5,1), false, (170011/250000)⟩, ⟨areaIndex (4,5,1), false, (554293/1000000)⟩, ⟨areaIndex (3,4,1), false, (676293/1000000)⟩, ⟨areaIndex (4,1,6), true, (17989/125000)⟩, ⟨areaIndex (0,2,8), true, (15373/100000)⟩, ⟨areaIndex (2,4,8), true, (11259/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [572, 33, 627, 80, 78, 62, 584], ⟨areaIndex (1,6,7), true, (126759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [573, 34, 628, 81, 621, 62, 57], ⟨areaIndex (1,6,9), true, (185909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [572, 602, 40, 82, 25, 617, 15], ⟨areaIndex (3,4,6), true, (52853/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [573, 603, 41, 83, 24, 97, 30], ⟨areaIndex (3,6,7), true, (2483/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [574, 604, 42, 84, 51, 610, 578], ⟨areaIndex (5,6,7), true, (107339/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [568, 13, 623, 58, 644, 57, 616], ⟨areaIndex (2,3,6), true, (96659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [569, 581, 24, 53, 645, 58, 617], ⟨areaIndex (2,3,7), true, (52827/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [90, 38, 625, 83, 54, 631], ⟨areaIndex (0,5,6), true, (38899/250000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,5,6), true, (38899/250000)⟩, ⟨areaIndex (2,3,7), true, (52827/500000)⟩, ⟨areaIndex (2,3,6), true, (96659/1000000)⟩, ⟨areaIndex (5,6,7), true, (107339/1000000)⟩, ⟨areaIndex (3,6,7), true, (2483/15625)⟩, ⟨areaIndex (3,4,6), true, (52853/250000)⟩, ⟨areaIndex (1,6,9), true, (185909/1000000)⟩, ⟨areaIndex (1,6,7), true, (126759/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [568, 6, 608, 611, 60, 66, 53], ⟨areaIndex (3,5,6), true, (180991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 596, 603, 57, 3, 42, 43], ⟨areaIndex (2,6,7), true, (22043/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [11, 597, 604, 58, 61, 26, 50], ⟨areaIndex (2,7,9), true, (158869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [12, 598, 605, 59, 15, 13], ⟨areaIndex (3,1,7), false, (564939/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [13, 599, 606, 60, 23, 68, 590], ⟨areaIndex (1,7,9), true, (192779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [14, 600, 607, 61, 52, 68, 92], ⟨areaIndex (6,7,9), true, (144271/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [18, 19, 606, 11, 18], ⟨areaIndex (3,4,6), false, (439381/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [19, 20, 607, 12, 16, 18], ⟨areaIndex (4,5,6), false, (119421/250000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (4,5,6), false, (119421/250000)⟩, ⟨areaIndex (3,4,6), false, (439381/1000000)⟩, ⟨areaIndex (6,7,9), true, (144271/1000000)⟩, ⟨areaIndex (1,7,9), true, (192779/1000000)⟩, ⟨areaIndex (3,1,7), false, (564939/1000000)⟩, ⟨areaIndex (2,7,9), true, (158869/1000000)⟩, ⟨areaIndex (2,6,7), true, (22043/200000)⟩, ⟨areaIndex (3,5,6), true, (180991/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [20, 21, 608, 13, 574, 569], ⟨areaIndex (4,6,9), false, (320731/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [574, 592, 45, 611, 39, 641], ⟨areaIndex (0,5,7), true, (45511/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [575, 593, 46, 612, 60, 581], ⟨areaIndex (0,7,8), false, (570619/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [576, 594, 47, 613, 39, 642, 36], ⟨areaIndex (0,7,9), true, (6187/31250)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [577, 595, 48, 614, 78, 29], ⟨areaIndex (5,1,7), true, (34493/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [9, 20, 17, 613, 660, 658, 93], ⟨areaIndex (0,2,6), true, (134947/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [10, 21, 18, 614, 67, 600, 596], ⟨areaIndex (5,6,9), true, (4129/40000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [7, 18, 605, 610, 30, 86, 58], ⟨areaIndex (2,7,8), true, (16539/100000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (2,7,8), true, (16539/100000)⟩, ⟨areaIndex (5,6,9), true, (4129/40000)⟩, ⟨areaIndex (0,2,6), true, (134947/1000000)⟩, ⟨areaIndex (5,1,7), true, (34493/250000)⟩, ⟨areaIndex (0,7,9), true, (6187/31250)⟩, ⟨areaIndex (0,7,8), false, (570619/1000000)⟩, ⟨areaIndex (0,5,7), true, (45511/250000)⟩, ⟨areaIndex (4,6,9), false, (320731/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [577, 11, 603, 608, 651, 646, 62], ⟨areaIndex (0,6,7), true, (104083/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [578, 12, 604, 609, 633, 41], ⟨areaIndex (2,4,7), true, (64883/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [579, 13, 605, 610, 86, 39], ⟨areaIndex (3,4,7), true, (5383/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [580, 14, 606, 611, 30, 605], ⟨areaIndex (5,1,7), false, (180073/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 14, 607, 610, 72, 650, 648], ⟨areaIndex (0,1,7), true, (5061/50000)⟩⟩, ⟨.polynomial 53, [7, 4, 19], ⟨areaIndex (0,2,7), true, (69849/200000)⟩⟩, ⟨.polynomial 54, [8, 68, 630], ⟨areaIndex (0,2,9), true, (194771/500000)⟩⟩, ⟨.polynomial 54, [601, 9, 631], ⟨areaIndex (0,6,9), false, (69527/200000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,6,9), false, (69527/200000)⟩, ⟨areaIndex (0,2,9), true, (194771/500000)⟩, ⟨areaIndex (0,2,7), true, (69849/200000)⟩, ⟨areaIndex (0,1,7), true, (5061/50000)⟩, ⟨areaIndex (5,1,7), false, (180073/500000)⟩, ⟨areaIndex (3,4,7), true, (5383/40000)⟩, ⟨areaIndex (2,4,7), true, (64883/500000)⟩, ⟨areaIndex (0,6,7), true, (104083/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 55, [61, 659, 29], ⟨areaIndex (0,3,4), true, (402359/1000000)⟩⟩, ⟨.polynomial 103, [62, 25, 24], ⟨areaIndex (0,3,5), true, (217267/500000)⟩⟩, ⟨.polynomial 58, [60, 14, 613], ⟨areaIndex (0,4,9), true, (393433/1000000)⟩⟩, ⟨.polynomial 88, [10, 653, 66], ⟨areaIndex (0,7,8), true, (64407/200000)⟩⟩, ⟨.polynomial 59, [10, 25, 615], ⟨areaIndex (2,4,9), true, (76327/200000)⟩⟩, ⟨.polynomial 60, [71, 640, 37], ⟨areaIndex (2,5,1), true, (187141/500000)⟩⟩, ⟨.polynomial 61, [644, 14, 613], ⟨areaIndex (2,5,8), true, (35139/100000)⟩⟩, ⟨.polynomial 62, [642, 29, 38], ⟨areaIndex (2,1,7), true, (164987/500000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,1,7), true, (164987/500000)⟩, ⟨areaIndex (2,5,8), true, (35139/100000)⟩, ⟨areaIndex (2,5,1), true, (187141/500000)⟩, ⟨areaIndex (2,4,9), true, (76327/200000)⟩, ⟨areaIndex (0,7,8), true, (64407/200000)⟩, ⟨areaIndex (0,4,9), true, (393433/1000000)⟩, ⟨areaIndex (0,3,5), true, (217267/500000)⟩, ⟨areaIndex (0,3,4), true, (402359/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 63, [643, 640, 38], ⟨areaIndex (2,1,9), true, (371909/1000000)⟩⟩, ⟨.polynomial 89, [38, 633, 46], ⟨areaIndex (3,4,1), true, (112081/250000)⟩⟩, ⟨.polynomial 64, [15, 69, 621], ⟨areaIndex (3,4,9), true, (12119/31250)⟩⟩, ⟨.polynomial 90, [34, 635, 43], ⟨areaIndex (3,5,1), true, (89963/200000)⟩⟩, ⟨.polynomial 67, [636, 83, 42], ⟨areaIndex (3,1,9), true, (100573/250000)⟩⟩, ⟨.polynomial 1, [629, 624, 32], ⟨areaIndex (4,1,9), true, (378779/1000000)⟩⟩, ⟨.polynomial 68, [628, 625, 32], ⟨areaIndex (4,6,9), true, (330271/1000000)⟩⟩, ⟨.polynomial 69, [26, 622, 72], ⟨areaIndex (5,1,8), true, (406661/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (5,1,8), true, (406661/1000000)⟩, ⟨areaIndex (4,6,9), true, (330271/1000000)⟩, ⟨areaIndex (4,1,9), true, (378779/1000000)⟩, ⟨areaIndex (3,1,9), true, (100573/250000)⟩, ⟨areaIndex (3,5,1), true, (89963/200000)⟩, ⟨areaIndex (3,4,9), true, (12119/31250)⟩, ⟨areaIndex (3,4,1), true, (112081/250000)⟩, ⟨areaIndex (2,1,9), true, (371909/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 105, [675, 668, 13, 670, 16], ⟨areaIndex (0,4,1), true, (130131/1000000)⟩⟩, ⟨.polynomial 71, [31, 667, 673, 24, 30], ⟨areaIndex (0,5,6), true, (156257/1000000)⟩⟩, ⟨.polynomial 4, [689, 62, 16, 661, 616], ⟨areaIndex (2,3,5), true, (64341/500000)⟩⟩, ⟨.polynomial 97, [666, 90, 45, 8, 36], ⟨areaIndex (2,3,9), true, (27857/250000)⟩⟩, ⟨.polynomial 98, [71, 637, 17, 638, 617], ⟨areaIndex (4,8,9), true, (99647/1000000)⟩⟩, ⟨.polynomial 72, [661, 632, 16, 637, 606], ⟨areaIndex (2,4,7), true, (65119/500000)⟩⟩, ⟨.polynomial 73, [12, 633, 11, 638, 607], ⟨areaIndex (3,4,7), true, (67549/500000)⟩⟩, ⟨.polynomial 8, [21, 630, 679, 649, 612], ⟨areaIndex (0,5,7), true, (182343/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (0,5,7), true, (182343/1000000)⟩, ⟨areaIndex (3,4,7), true, (67549/500000)⟩, ⟨areaIndex (2,4,7), true, (65119/500000)⟩, ⟨areaIndex (4,8,9), true, (99647/1000000)⟩, ⟨areaIndex (2,3,9), true, (27857/250000)⟩, ⟨areaIndex (2,3,5), true, (64341/500000)⟩, ⟨areaIndex (0,5,6), true, (156257/1000000)⟩, ⟨areaIndex (0,4,1), true, (130131/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 11, [12, 631, 650, 8, 613], ⟨areaIndex (5,1,7), true, (27677/200000)⟩⟩, ⟨.polynomial 12, [13, 631, 651, 635, 29], ⟨areaIndex (3,5,9), true, (14017/100000)⟩⟩, ⟨.polynomial 99, [99, 636, 13, 10, 60], ⟨areaIndex (1,8,9), true, (51249/200000)⟩⟩, ⟨.polynomial 14, [65, 71, 683, 670, 620], ⟨areaIndex (0,3,8), true, (70551/500000)⟩⟩, ⟨.polynomial 92, [671, 12, 96, 72, 621], ⟨areaIndex (3,1,8), true, (58063/500000)⟩⟩, ⟨.polynomial 74, [20, 635, 50, 639, 611], ⟨areaIndex (2,5,9), true, (25341/200000)⟩⟩, ⟨.polynomial 75, [56, 27, 662, 29, 10, 689, 634], ⟨areaIndex (3,6,9), true, (124363/1000000)⟩⟩, ⟨.polynomial 77, [17, 92, 18, 690, 20, 685, 67], ⟨areaIndex (0,6,9), true, (40877/250000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (0,6,9), true, (40877/250000)⟩, ⟨areaIndex (3,6,9), true, (124363/1000000)⟩, ⟨areaIndex (2,5,9), true, (25341/200000)⟩, ⟨areaIndex (3,1,8), true, (58063/500000)⟩, ⟨areaIndex (0,3,8), true, (70551/500000)⟩, ⟨areaIndex (1,8,9), true, (51249/200000)⟩, ⟨areaIndex (3,5,9), true, (14017/100000)⟩, ⟨areaIndex (5,1,7), true, (27677/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 100, [5, 691, 11, 686, 18, 682, 32], ⟨areaIndex (4,1,8), true, (9827/50000)⟩⟩, ⟨.polynomial 79, [77, 702, 689, 679, 5, 27, 633], ⟨areaIndex (2,1,8), true, (42771/250000)⟩⟩, ⟨.polynomial 16, [78, 44, 690, 60, 6, 100, 634], ⟨areaIndex (2,6,8), true, (147481/1000000)⟩⟩, ⟨.polynomial 17, [691, 667, 608, 45, 690, 0, 629], ⟨areaIndex (2,5,6), true, (6601/62500)⟩⟩, ⟨.polynomial 18, [26, 668, 22, 62, 25, 671, 623], ⟨areaIndex (2,4,6), true, (165757/1000000)⟩⟩, ⟨.polynomial 21, [696, 99, 687, 32, 88, 669, 639], ⟨areaIndex (4,6,8), true, (161989/1000000)⟩⟩, ⟨.polynomial 93, [45, 100, 34, 670, 688, 59, 640], ⟨areaIndex (6,7,8), true, (63719/500000)⟩⟩, ⟨.polynomial 94, [23, 19, 10, 9, 83, 30, 73], ⟨areaIndex (2,8,9), true, (139989/500000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (2,8,9), true, (139989/500000)⟩, ⟨areaIndex (6,7,8), true, (63719/500000)⟩, ⟨areaIndex (4,6,8), true, (161989/1000000)⟩, ⟨areaIndex (2,4,6), true, (165757/1000000)⟩, ⟨areaIndex (2,5,6), true, (6601/62500)⟩, ⟨areaIndex (2,6,8), true, (147481/1000000)⟩, ⟨areaIndex (2,1,8), true, (42771/250000)⟩, ⟨areaIndex (4,1,8), true, (9827/50000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 101, [709, 9, 692, 66, 41, 664, 632], ⟨areaIndex (0,3,6), true, (24663/250000)⟩⟩, ⟨.polynomial 26, [667, 8, 648, 31, 85, 657, 76], ⟨areaIndex (3,7,8), true, (16701/100000)⟩⟩, ⟨.polynomial 27, [668, 28, 648, 32, 16, 658, 77], ⟨areaIndex (3,7,9), true, (16229/100000)⟩⟩, ⟨.polynomial 28, [26, 650, 659, 699, 46, 661, 627], ⟨areaIndex (0,4,7), true, (102531/1000000)⟩⟩, ⟨.polynomial 29, [662, 47, 700, 660, 95, 19, 641], ⟨areaIndex (1,7,8), true, (22069/125000)⟩⟩, ⟨.polynomial 31, [38, 13, 701, 677, 83, 54, 648], ⟨areaIndex (6,8,9), true, (39961/200000)⟩⟩, ⟨.polynomial 33, [5, 705, 75], ⟨areaIndex (0,3,4), true, (50383/125000)⟩⟩, ⟨.polynomial 102, [6, 29, 70], ⟨areaIndex (0,3,5), true, (4359/10000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (0,3,5), true, (4359/10000)⟩, ⟨areaIndex (0,3,4), true, (50383/125000)⟩, ⟨areaIndex (6,8,9), true, (39961/200000)⟩, ⟨areaIndex (1,7,8), true, (22069/125000)⟩, ⟨areaIndex (0,4,7), true, (102531/1000000)⟩, ⟨areaIndex (3,7,9), true, (16229/100000)⟩, ⟨areaIndex (3,7,8), true, (16701/100000)⟩, ⟨areaIndex (0,3,6), true, (24663/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 104, [7, 55, 76], ⟨areaIndex (0,3,7), true, (361647/1000000)⟩⟩, ⟨.polynomial 82, [8, 17, 18], ⟨areaIndex (0,3,9), true, (386523/1000000)⟩⟩, ⟨.polynomial 35, [709, 700, 12], ⟨areaIndex (0,4,8), true, (347989/1000000)⟩⟩, ⟨.polynomial 83, [58, 701, 12], ⟨areaIndex (0,7,8), true, (324521/1000000)⟩⟩, ⟨.polynomial 37, [702, 20, 6], ⟨areaIndex (0,8,9), true, (456313/1000000)⟩⟩, ⟨.polynomial 38, [31, 74, 664], ⟨areaIndex (2,4,9), true, (382107/1000000)⟩⟩, ⟨.polynomial 84, [18, 689, 86], ⟨areaIndex (2,5,1), true, (9361/25000)⟩⟩, ⟨.polynomial 41, [32, 681, 674], ⟨areaIndex (3,4,5), true, (160549/500000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (3,4,5), true, (160549/500000)⟩, ⟨areaIndex (2,5,1), true, (9361/25000)⟩, ⟨areaIndex (2,4,9), true, (382107/1000000)⟩, ⟨areaIndex (0,8,9), true, (456313/1000000)⟩, ⟨areaIndex (0,7,8), true, (324521/1000000)⟩, ⟨areaIndex (0,4,8), true, (347989/1000000)⟩, ⟨areaIndex (0,3,9), true, (386523/1000000)⟩, ⟨areaIndex (0,3,7), true, (361647/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 42, [33, 13, 667], ⟨areaIndex (3,4,9), true, (97597/250000)⟩⟩, ⟨.polynomial 43, [683, 15, 664], ⟨areaIndex (3,5,8), true, (35301/100000)⟩⟩, ⟨.polynomial 44, [682, 27, 88], ⟨areaIndex (3,1,9), true, (50409/125000)⟩⟩, ⟨.polynomial 45, [678, 675, 34], ⟨areaIndex (4,5,1), true, (64877/200000)⟩⟩, ⟨.polynomial 47, [35, 667, 15], ⟨areaIndex (5,1,8), true, (407937/1000000)⟩⟩, ⟨.polynomial 85, [88, 668, 22], ⟨areaIndex (5,6,8), true, (327777/1000000)⟩⟩, ⟨.polynomial 48, [11, 666], ⟨areaIndex (2,4,8), true, (4531/40000)⟩⟩, ⟨.polynomial 86, [65, 76], ⟨areaIndex (0,2,8), true, (154439/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,2,8), true, (154439/1000000)⟩, ⟨areaIndex (2,4,8), true, (4531/40000)⟩, ⟨areaIndex (5,6,8), true, (327777/1000000)⟩, ⟨areaIndex (5,1,8), true, (407937/1000000)⟩, ⟨areaIndex (4,5,1), true, (64877/200000)⟩, ⟨areaIndex (3,1,9), true, (50409/125000)⟩, ⟨areaIndex (3,5,8), true, (35301/100000)⟩, ⟨areaIndex (3,4,9), true, (97597/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 87, [49, 649], ⟨areaIndex (4,1,6), true, (72223/500000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (135123/200000)⟩⟩, ⟨.polynomial 50, [56], ⟨areaIndex (4,5,1), false, (137919/250000)⟩⟩, ⟨.polynomial 51, [11], ⟨areaIndex (3,5,1), false, (339451/500000)⟩⟩, ⟨.polynomial 51, [56], ⟨areaIndex (3,4,5), false, (110037/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [673, 32, 728, 79, 726, 14, 9], ⟨areaIndex (5,1,6), true, (88093/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [674, 33, 729, 80, 73, 62, 686], ⟨areaIndex (1,6,7), true, (63457/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [675, 34, 730, 81, 723, 62, 57], ⟨areaIndex (1,6,9), true, (186483/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (1,6,9), true, (186483/1000000)⟩, ⟨areaIndex (1,6,7), true, (63457/500000)⟩, ⟨areaIndex (5,1,6), true, (88093/500000)⟩, ⟨areaIndex (3,4,5), false, (110037/200000)⟩, ⟨areaIndex (3,5,1), false, (339451/500000)⟩, ⟨areaIndex (4,5,1), false, (137919/250000)⟩, ⟨areaIndex (3,4,1), false, (135123/200000)⟩, ⟨areaIndex (4,1,6), true, (72223/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [674, 704, 40, 82, 25, 719, 15], ⟨areaIndex (3,4,6), true, (106411/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [675, 705, 41, 83, 24, 98, 30], ⟨areaIndex (3,6,7), true, (80147/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [676, 706, 42, 84, 50, 712, 680], ⟨areaIndex (5,6,7), true, (21487/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [670, 13, 725, 57, 746, 56, 718], ⟨areaIndex (2,3,6), true, (48393/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [671, 683, 24, 52, 747, 57, 719], ⟨areaIndex (2,3,7), true, (106211/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [90, 38, 727, 84, 53, 733], ⟨areaIndex (0,5,6), true, (78153/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [670, 6, 710, 713, 59, 66, 52], ⟨areaIndex (3,5,6), true, (7297/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 698, 705, 56, 3, 42, 43], ⟨areaIndex (2,6,7), true, (27653/250000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (2,6,7), true, (27653/250000)⟩, ⟨areaIndex (3,5,6), true, (7297/40000)⟩, ⟨areaIndex (0,5,6), true, (78153/500000)⟩, ⟨areaIndex (2,3,7), true, (106211/1000000)⟩, ⟨areaIndex (2,3,6), true, (48393/500000)⟩, ⟨areaIndex (5,6,7), true, (21487/200000)⟩, ⟨areaIndex (3,6,7), true, (80147/500000)⟩, ⟨areaIndex (3,4,6), true, (106411/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [11, 699, 706, 57, 60, 26, 50], ⟨areaIndex (2,7,9), true, (160933/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [12, 700, 707, 58, 15, 13], ⟨areaIndex (3,1,7), false, (563589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [13, 701, 708, 59, 23, 68, 692], ⟨areaIndex (1,7,9), true, (24219/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [14, 702, 709, 60, 52, 68, 92], ⟨areaIndex (6,7,9), true, (18147/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [18, 19, 708, 11, 18], ⟨areaIndex (3,4,6), false, (438169/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [19, 20, 709, 12, 16, 18], ⟨areaIndex (4,5,6), false, (237709/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [20, 21, 710, 13, 676, 671], ⟨areaIndex (4,6,9), false, (640713/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [676, 694, 45, 713, 39, 743], ⟨areaIndex (0,5,7), true, (45641/250000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (0,5,7), true, (45641/250000)⟩, ⟨areaIndex (4,6,9), false, (640713/1000000)⟩, ⟨areaIndex (4,5,6), false, (237709/500000)⟩, ⟨areaIndex (3,4,6), false, (438169/1000000)⟩, ⟨areaIndex (6,7,9), true, (18147/125000)⟩, ⟨areaIndex (1,7,9), true, (24219/125000)⟩, ⟨areaIndex (3,1,7), false, (563589/1000000)⟩, ⟨areaIndex (2,7,9), true, (160933/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [677, 695, 46, 714, 60, 683], ⟨areaIndex (0,7,8), false, (71307/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [678, 696, 47, 715, 39, 744, 36], ⟨areaIndex (0,7,9), true, (24891/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [679, 697, 48, 716, 78, 29], ⟨areaIndex (5,1,7), true, (138591/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [9, 20, 17, 715, 762, 760, 93], ⟨areaIndex (0,2,6), true, (135283/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [10, 21, 18, 716, 66, 702, 698], ⟨areaIndex (5,6,9), true, (51811/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [7, 18, 707, 712, 30, 86, 58], ⟨areaIndex (2,7,8), true, (33309/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [679, 11, 705, 710, 753, 748, 62], ⟨areaIndex (0,6,7), true, (13049/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [680, 12, 706, 711, 735, 41], ⟨areaIndex (2,4,7), true, (65157/500000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (2,4,7), true, (65157/500000)⟩, ⟨areaIndex (0,6,7), true, (13049/125000)⟩, ⟨areaIndex (2,7,8), true, (33309/200000)⟩, ⟨areaIndex (5,6,9), true, (51811/500000)⟩, ⟨areaIndex (0,2,6), true, (135283/1000000)⟩, ⟨areaIndex (5,1,7), true, (138591/1000000)⟩, ⟨areaIndex (0,7,9), true, (24891/125000)⟩, ⟨areaIndex (0,7,8), false, (71307/125000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [681, 13, 707, 712, 86, 39], ⟨areaIndex (3,4,7), true, (27103/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [682, 14, 708, 713, 30, 707], ⟨areaIndex (5,1,7), false, (2867/8000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 14, 709, 712, 81, 752, 750], ⟨areaIndex (0,1,7), true, (101413/1000000)⟩⟩, ⟨.polynomial 53, [7, 4, 19], ⟨areaIndex (0,2,7), true, (350287/1000000)⟩⟩, ⟨.polynomial 54, [8, 68, 732], ⟨areaIndex (0,2,9), true, (391791/1000000)⟩⟩, ⟨.polynomial 54, [703, 9, 733], ⟨areaIndex (0,6,9), false, (347299/1000000)⟩⟩, ⟨.polynomial 55, [61, 761, 29], ⟨areaIndex (0,3,4), true, (202237/500000)⟩⟩, ⟨.polynomial 103, [62, 25, 24], ⟨areaIndex (0,3,5), true, (437383/1000000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (0,3,5), true, (437383/1000000)⟩, ⟨areaIndex (0,3,4), true, (202237/500000)⟩, ⟨areaIndex (0,6,9), false, (347299/1000000)⟩, ⟨areaIndex (0,2,9), true, (391791/1000000)⟩, ⟨areaIndex (0,2,7), true, (350287/1000000)⟩, ⟨areaIndex (0,1,7), true, (101413/1000000)⟩, ⟨areaIndex (5,1,7), false, (2867/8000)⟩, ⟨areaIndex (3,4,7), true, (27103/200000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 58, [60, 14, 715], ⟨areaIndex (0,4,9), true, (394659/1000000)⟩⟩, ⟨.polynomial 88, [10, 755, 66], ⟨areaIndex (0,7,8), true, (32483/100000)⟩⟩, ⟨.polynomial 59, [10, 25, 717], ⟨areaIndex (2,4,9), true, (384247/1000000)⟩⟩, ⟨.polynomial 60, [71, 742, 37], ⟨areaIndex (2,5,1), true, (187401/500000)⟩⟩, ⟨.polynomial 61, [746, 14, 715], ⟨areaIndex (2,5,8), true, (70509/200000)⟩⟩, ⟨.polynomial 62, [744, 29, 38], ⟨areaIndex (2,1,7), true, (165263/500000)⟩⟩, ⟨.polynomial 63, [745, 742, 38], ⟨areaIndex (2,1,9), true, (372483/1000000)⟩⟩, ⟨.polynomial 89, [38, 735, 46], ⟨areaIndex (3,4,1), true, (112567/250000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (3,4,1), true, (112567/250000)⟩, ⟨areaIndex (2,1,9), true, (372483/1000000)⟩, ⟨areaIndex (2,1,7), true, (165263/500000)⟩, ⟨areaIndex (2,5,8), true, (70509/200000)⟩, ⟨areaIndex (2,5,1), true, (187401/500000)⟩, ⟨areaIndex (2,4,9), true, (384247/1000000)⟩, ⟨areaIndex (0,7,8), true, (32483/100000)⟩, ⟨areaIndex (0,4,9), true, (394659/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 64, [15, 69, 723], ⟨areaIndex (3,4,9), true, (78161/200000)⟩⟩, ⟨.polynomial 90, [34, 737, 43], ⟨areaIndex (3,5,1), true, (451611/1000000)⟩⟩, ⟨.polynomial 67, [738, 83, 42], ⟨areaIndex (3,1,9), true, (201923/500000)⟩⟩, ⟨.polynomial 1, [731, 726, 32], ⟨areaIndex (4,1,9), true, (47469/125000)⟩⟩, ⟨.polynomial 68, [730, 727, 32], ⟨areaIndex (4,6,9), true, (41397/125000)⟩⟩, ⟨.polynomial 69, [26, 724, 72], ⟨areaIndex (5,1,8), true, (408143/1000000)⟩⟩, ⟨.polynomial 105, [777, 770, 13, 772, 16], ⟨areaIndex (0,4,1), true, (26117/200000)⟩⟩, ⟨.polynomial 71, [31, 769, 775, 24, 30], ⟨areaIndex (0,5,6), true, (156763/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (0,5,6), true, (156763/1000000)⟩, ⟨areaIndex (0,4,1), true, (26117/200000)⟩, ⟨areaIndex (5,1,8), true, (408143/1000000)⟩, ⟨areaIndex (4,6,9), true, (41397/125000)⟩, ⟨areaIndex (4,1,9), true, (47469/125000)⟩, ⟨areaIndex (3,1,9), true, (201923/500000)⟩, ⟨areaIndex (3,5,1), true, (451611/1000000)⟩, ⟨areaIndex (3,4,9), true, (78161/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 4, [791, 62, 16, 763, 718], ⟨areaIndex (2,3,5), true, (64777/500000)⟩⟩, ⟨.polynomial 97, [768, 90, 45, 8, 36], ⟨areaIndex (2,3,9), true, (112719/1000000)⟩⟩, ⟨.polynomial 98, [71, 739, 17, 740, 719], ⟨areaIndex (4,8,9), true, (1564/15625)⟩⟩, ⟨.polynomial 72, [763, 734, 16, 739, 708], ⟨areaIndex (2,4,7), true, (6533/50000)⟩⟩, ⟨.polynomial 73, [12, 735, 11, 740, 709], ⟨areaIndex (3,4,7), true, (16987/125000)⟩⟩, ⟨.polynomial 8, [21, 732, 781, 751, 714], ⟨areaIndex (0,5,7), true, (182803/1000000)⟩⟩, ⟨.polynomial 11, [12, 733, 752, 8, 715], ⟨areaIndex (5,1,7), true, (27783/200000)⟩⟩, ⟨.polynomial 12, [13, 733, 753, 737, 29], ⟨areaIndex (3,5,9), true, (141329/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (3,5,9), true, (141329/1000000)⟩, ⟨areaIndex (5,1,7), true, (27783/200000)⟩, ⟨areaIndex (0,5,7), true, (182803/1000000)⟩, ⟨areaIndex (3,4,7), true, (16987/125000)⟩, ⟨areaIndex (2,4,7), true, (6533/50000)⟩, ⟨areaIndex (4,8,9), true, (1564/15625)⟩, ⟨areaIndex (2,3,9), true, (112719/1000000)⟩, ⟨areaIndex (2,3,5), true, (64777/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 99, [99, 738, 13, 10, 60], ⟨areaIndex (1,8,9), true, (64673/250000)⟩⟩, ⟨.polynomial 14, [65, 71, 785, 772, 722], ⟨areaIndex (0,3,8), true, (141851/1000000)⟩⟩, ⟨.polynomial 92, [773, 12, 96, 72, 723], ⟨areaIndex (3,1,8), true, (58589/500000)⟩⟩, ⟨.polynomial 74, [20, 737, 50, 741, 713], ⟨areaIndex (2,5,9), true, (25467/200000)⟩⟩, ⟨.polynomial 75, [56, 27, 764, 29, 10, 791, 736], ⟨areaIndex (3,6,9), true, (125067/1000000)⟩⟩, ⟨.polynomial 77, [17, 92, 18, 792, 20, 787, 67], ⟨areaIndex (0,6,9), true, (41209/250000)⟩⟩, ⟨.polynomial 100, [5, 793, 11, 788, 18, 784, 32], ⟨areaIndex (4,1,8), true, (98883/500000)⟩⟩, ⟨.polynomial 79, [77, 804, 791, 781, 5, 27, 735], ⟨areaIndex (2,1,8), true, (687/4000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (2,1,8), true, (687/4000)⟩, ⟨areaIndex (4,1,8), true, (98883/500000)⟩, ⟨areaIndex (0,6,9), true, (41209/250000)⟩, ⟨areaIndex (3,6,9), true, (125067/1000000)⟩, ⟨areaIndex (2,5,9), true, (25467/200000)⟩, ⟨areaIndex (3,1,8), true, (58589/500000)⟩, ⟨areaIndex (0,3,8), true, (141851/1000000)⟩, ⟨areaIndex (1,8,9), true, (64673/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 16, [78, 44, 792, 60, 6, 100, 736], ⟨areaIndex (2,6,8), true, (37053/250000)⟩⟩, ⟨.polynomial 17, [793, 769, 710, 45, 792, 0, 731], ⟨areaIndex (2,5,6), true, (52867/500000)⟩⟩, ⟨.polynomial 18, [26, 770, 22, 62, 25, 773, 725], ⟨areaIndex (2,4,6), true, (166629/1000000)⟩⟩, ⟨.polynomial 21, [798, 99, 789, 32, 88, 771, 741], ⟨areaIndex (4,6,8), true, (163549/1000000)⟩⟩, ⟨.polynomial 93, [45, 100, 34, 772, 790, 59, 742], ⟨areaIndex (6,7,8), true, (64633/500000)⟩⟩, ⟨.polynomial 94, [23, 19, 10, 9, 83, 30, 73], ⟨areaIndex (2,8,9), true, (283423/1000000)⟩⟩, ⟨.polynomial 101, [811, 9, 794, 66, 41, 766, 734], ⟨areaIndex (0,3,6), true, (99149/1000000)⟩⟩, ⟨.polynomial 26, [769, 8, 750, 31, 85, 759, 76], ⟨areaIndex (3,7,8), true, (168753/1000000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (3,7,8), true, (168753/1000000)⟩, ⟨areaIndex (0,3,6), true, (99149/1000000)⟩, ⟨areaIndex (2,8,9), true, (283423/1000000)⟩, ⟨areaIndex (6,7,8), true, (64633/500000)⟩, ⟨areaIndex (4,6,8), true, (163549/1000000)⟩, ⟨areaIndex (2,4,6), true, (166629/1000000)⟩, ⟨areaIndex (2,5,6), true, (52867/500000)⟩, ⟨areaIndex (2,6,8), true, (37053/250000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 27, [770, 28, 750, 32, 16, 760, 77], ⟨areaIndex (3,7,9), true, (163747/1000000)⟩⟩, ⟨.polynomial 28, [26, 752, 761, 801, 46, 763, 729], ⟨areaIndex (0,4,7), true, (102603/1000000)⟩⟩, ⟨.polynomial 29, [764, 47, 802, 762, 95, 19, 743], ⟨areaIndex (1,7,8), true, (177267/1000000)⟩⟩, ⟨.polynomial 31, [38, 13, 803, 779, 83, 54, 750], ⟨areaIndex (6,8,9), true, (25119/125000)⟩⟩, ⟨.polynomial 33, [5, 807, 75], ⟨areaIndex (0,3,4), true, (404971/1000000)⟩⟩, ⟨.polynomial 104, [6, 54, 75], ⟨areaIndex (0,3,7), true, (72767/200000)⟩⟩, ⟨.polynomial 82, [7, 16, 17], ⟨areaIndex (0,3,9), true, (97263/250000)⟩⟩, ⟨.polynomial 35, [810, 801, 11], ⟨areaIndex (0,4,8), true, (349549/1000000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (0,4,8), true, (349549/1000000)⟩, ⟨areaIndex (0,3,9), true, (97263/250000)⟩, ⟨areaIndex (0,3,7), true, (72767/200000)⟩, ⟨areaIndex (0,3,4), true, (404971/1000000)⟩, ⟨areaIndex (6,8,9), true, (25119/125000)⟩, ⟨areaIndex (1,7,8), true, (177267/1000000)⟩, ⟨areaIndex (0,4,7), true, (102603/1000000)⟩, ⟨areaIndex (3,7,9), true, (163747/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 83, [57, 802, 11], ⟨areaIndex (0,7,8), true, (163329/500000)⟩⟩, ⟨.polynomial 37, [803, 19, 5], ⟨areaIndex (0,8,9), true, (114697/250000)⟩⟩, ⟨.polynomial 38, [30, 73, 765], ⟨areaIndex (2,4,9), true, (384593/1000000)⟩⟩, ⟨.polynomial 84, [17, 790, 85], ⟨areaIndex (2,5,1), true, (9373/25000)⟩⟩, ⟨.polynomial 41, [31, 782, 775], ⟨areaIndex (3,4,5), true, (40237/125000)⟩⟩, ⟨.polynomial 42, [32, 12, 768], ⟨areaIndex (3,4,9), true, (392643/1000000)⟩⟩, ⟨.polynomial 43, [784, 14, 765], ⟨areaIndex (3,5,8), true, (354753/1000000)⟩⟩, ⟨.polynomial 44, [783, 26, 87], ⟨areaIndex (3,1,9), true, (8091/20000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (3,1,9), true, (8091/20000)⟩, ⟨areaIndex (3,5,8), true, (354753/1000000)⟩, ⟨areaIndex (3,4,9), true, (392643/1000000)⟩, ⟨areaIndex (3,4,5), true, (40237/125000)⟩, ⟨areaIndex (2,5,1), true, (9373/25000)⟩, ⟨areaIndex (2,4,9), true, (384593/1000000)⟩, ⟨areaIndex (0,8,9), true, (114697/250000)⟩, ⟨areaIndex (0,7,8), true, (163329/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 45, [779, 776, 33], ⟨areaIndex (4,5,1), true, (64983/200000)⟩⟩, ⟨.polynomial 47, [34, 768, 14], ⟨areaIndex (5,1,8), true, (204591/500000)⟩⟩, ⟨.polynomial 85, [87, 769, 21], ⟨areaIndex (5,6,8), true, (329701/1000000)⟩⟩, ⟨.polynomial 48, [11, 767], ⟨areaIndex (2,4,8), true, (56891/500000)⟩⟩, ⟨.polynomial 86, [64, 75], ⟨areaIndex (0,2,8), true, (38739/250000)⟩⟩, ⟨.polynomial 87, [48, 750], ⟨areaIndex (4,1,6), true, (72421/500000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (135017/200000)⟩⟩, ⟨.polynomial 50, [55], ⟨areaIndex (4,5,1), false, (137433/250000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (4,5,1), false, (137433/250000)⟩, ⟨areaIndex (3,4,1), false, (135017/200000)⟩, ⟨areaIndex (4,1,6), true, (72421/500000)⟩, ⟨areaIndex (0,2,8), true, (38739/250000)⟩, ⟨areaIndex (2,4,8), true, (56891/500000)⟩, ⟨areaIndex (5,6,8), true, (329701/1000000)⟩, ⟨areaIndex (5,1,8), true, (204591/500000)⟩, ⟨areaIndex (4,5,1), true, (64983/200000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 51, [11], ⟨areaIndex (3,5,1), false, (84763/125000)⟩⟩, ⟨.polynomial 51, [55], ⟨areaIndex (3,4,5), false, (548389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [774, 31, 829, 78, 827, 14, 9], ⟨areaIndex (5,1,6), true, (176467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [775, 32, 830, 79, 72, 61, 787], ⟨areaIndex (1,6,7), true, (63523/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [776, 33, 831, 80, 824, 61, 56], ⟨areaIndex (1,6,9), true, (18689/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [775, 805, 39, 81, 24, 820, 15], ⟨areaIndex (3,4,6), true, (106917/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [776, 806, 40, 82, 24, 97, 29], ⟨areaIndex (3,6,7), true, (161359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [777, 807, 41, 83, 49, 813, 781], ⟨areaIndex (5,6,7), true, (107509/1000000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (5,6,7), true, (107509/1000000)⟩, ⟨areaIndex (3,6,7), true, (161359/1000000)⟩, ⟨areaIndex (3,4,6), true, (106917/500000)⟩, ⟨areaIndex (1,6,9), true, (18689/100000)⟩, ⟨areaIndex (1,6,7), true, (63523/500000)⟩, ⟨areaIndex (5,1,6), true, (176467/1000000)⟩, ⟨areaIndex (3,4,5), false, (548389/1000000)⟩, ⟨areaIndex (3,5,1), false, (84763/125000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [771, 13, 826, 56, 847, 55, 819], ⟨areaIndex (2,3,6), true, (48439/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [772, 784, 24, 51, 848, 56, 820], ⟨areaIndex (2,3,7), true, (106623/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [770, 5, 810, 813, 57, 64, 50], ⟨areaIndex (3,5,6), true, (183493/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [9, 798, 805, 54, 2, 40, 41], ⟨areaIndex (2,6,7), true, (110901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [10, 799, 806, 55, 58, 25, 48], ⟨areaIndex (2,7,9), true, (162447/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 800, 807, 56, 14, 12], ⟨areaIndex (3,1,7), false, (281297/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [12, 801, 808, 57, 22, 66, 792], ⟨areaIndex (1,7,9), true, (6077/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [13, 802, 809, 58, 50, 66, 90], ⟨areaIndex (6,7,9), true, (145849/1000000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (6,7,9), true, (145849/1000000)⟩, ⟨areaIndex (1,7,9), true, (6077/31250)⟩, ⟨areaIndex (3,1,7), false, (281297/500000)⟩, ⟨areaIndex (2,7,9), true, (162447/1000000)⟩, ⟨areaIndex (2,6,7), true, (110901/1000000)⟩, ⟨areaIndex (3,5,6), true, (183493/1000000)⟩, ⟨areaIndex (2,3,7), true, (106623/1000000)⟩, ⟨areaIndex (2,3,6), true, (48439/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [17, 18, 808, 10, 17], ⟨areaIndex (3,4,6), false, (437243/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 19, 809, 11, 15, 17], ⟨areaIndex (4,5,6), false, (473713/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [17, 15, 810, 7, 776, 803, 771], ⟨areaIndex (4,6,9), false, (320047/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [776, 794, 43, 813, 36, 842, 33], ⟨areaIndex (0,7,9), true, (199937/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [777, 795, 44, 814, 74, 26], ⟨areaIndex (5,1,7), true, (139083/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 17, 14, 813, 860, 858, 89], ⟨areaIndex (0,2,6), true, (135531/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [8, 18, 15, 814, 62, 800, 796], ⟨areaIndex (5,6,9), true, (103913/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [5, 15, 805, 810, 27, 82, 54], ⟨areaIndex (2,7,8), true, (33483/200000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (2,7,8), true, (33483/200000)⟩, ⟨areaIndex (5,6,9), true, (103913/1000000)⟩, ⟨areaIndex (0,2,6), true, (135531/1000000)⟩, ⟨areaIndex (5,1,7), true, (139083/1000000)⟩, ⟨areaIndex (0,7,9), true, (199937/1000000)⟩, ⟨areaIndex (4,6,9), false, (320047/500000)⟩, ⟨areaIndex (4,5,6), false, (473713/1000000)⟩, ⟨areaIndex (3,4,6), false, (437243/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [777, 9, 803, 808, 851, 846, 58], ⟨areaIndex (0,6,7), true, (52303/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [778, 10, 804, 809, 833, 38], ⟨areaIndex (2,4,7), true, (32679/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [779, 11, 805, 810, 82, 36], ⟨areaIndex (3,4,7), true, (136193/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [780, 12, 806, 811, 27, 805], ⟨areaIndex (5,1,7), false, (357059/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 12, 807, 810, 77, 850, 848], ⟨areaIndex (0,1,7), true, (101563/1000000)⟩⟩, ⟨.polynomial 53, [7, 4, 17], ⟨areaIndex (0,2,7), true, (175519/500000)⟩⟩, ⟨.polynomial 54, [8, 64, 830], ⟨areaIndex (0,2,9), true, (393367/1000000)⟩⟩, ⟨.polynomial 54, [801, 9, 831], ⟨areaIndex (0,6,9), false, (347051/1000000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (0,6,9), false, (347051/1000000)⟩, ⟨areaIndex (0,2,9), true, (393367/1000000)⟩, ⟨areaIndex (0,2,7), true, (175519/500000)⟩, ⟨areaIndex (0,1,7), true, (101563/1000000)⟩, ⟨areaIndex (5,1,7), false, (357059/1000000)⟩, ⟨areaIndex (3,4,7), true, (136193/1000000)⟩, ⟨areaIndex (2,4,7), true, (32679/250000)⟩, ⟨areaIndex (0,6,7), true, (52303/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 55, [57, 859, 26], ⟨areaIndex (0,3,4), true, (405983/1000000)⟩⟩, ⟨.polynomial 58, [55, 13, 812], ⟨areaIndex (0,4,9), true, (19777/50000)⟩⟩, ⟨.polynomial 59, [8, 21, 813], ⟨areaIndex (2,4,9), true, (386163/1000000)⟩⟩, ⟨.polynomial 61, [841, 11, 810], ⟨areaIndex (2,5,8), true, (70683/200000)⟩⟩, ⟨.polynomial 62, [839, 24, 32], ⟨areaIndex (2,1,7), true, (330947/1000000)⟩⟩, ⟨.polynomial 63, [840, 837, 32], ⟨areaIndex (2,1,9), true, (37289/100000)⟩⟩, ⟨.polynomial 89, [32, 830, 40], ⟨areaIndex (3,4,1), true, (112919/250000)⟩⟩, ⟨.polynomial 64, [12, 62, 818], ⟨areaIndex (3,4,9), true, (19647/50000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (3,4,9), true, (19647/50000)⟩, ⟨areaIndex (3,4,1), true, (112919/250000)⟩, ⟨areaIndex (2,1,9), true, (37289/100000)⟩, ⟨areaIndex (2,1,7), true, (330947/1000000)⟩, ⟨areaIndex (2,5,8), true, (70683/200000)⟩, ⟨areaIndex (2,4,9), true, (386163/1000000)⟩, ⟨areaIndex (0,4,9), true, (19777/50000)⟩, ⟨areaIndex (0,3,4), true, (405983/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 90, [29, 832, 37], ⟨areaIndex (3,5,1), true, (2831/6250)⟩⟩, ⟨.polynomial 67, [833, 76, 36], ⟨areaIndex (3,1,9), true, (404957/1000000)⟩⟩, ⟨.polynomial 1, [826, 821, 27], ⟨areaIndex (4,1,9), true, (23779/62500)⟩⟩, ⟨.polynomial 68, [825, 822, 27], ⟨areaIndex (4,6,9), true, (331849/1000000)⟩⟩, ⟨.polynomial 69, [23, 819, 65], ⟨areaIndex (5,1,8), true, (8187/20000)⟩⟩, ⟨.polynomial 105, [872, 865, 11, 867, 13], ⟨areaIndex (0,4,1), true, (26183/200000)⟩⟩, ⟨.polynomial 97, [861, 81, 37, 6, 29], ⟨areaIndex (2,3,9), true, (113663/1000000)⟩⟩, ⟨.polynomial 98, [63, 832, 13, 833, 812], ⟨areaIndex (4,8,9), true, (4017/40000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (4,8,9), true, (4017/40000)⟩, ⟨areaIndex (2,3,9), true, (113663/1000000)⟩, ⟨areaIndex (0,4,1), true, (26183/200000)⟩, ⟨areaIndex (5,1,8), true, (8187/20000)⟩, ⟨areaIndex (4,6,9), true, (331849/1000000)⟩, ⟨areaIndex (4,1,9), true, (23779/62500)⟩, ⟨areaIndex (3,1,9), true, (404957/1000000)⟩, ⟨areaIndex (3,5,1), true, (2831/6250)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 72, [856, 827, 13, 832, 801], ⟨areaIndex (2,4,7), true, (13097/100000)⟩⟩, ⟨.polynomial 73, [10, 828, 9, 833, 802], ⟨areaIndex (3,4,7), true, (136469/1000000)⟩⟩, ⟨.polynomial 11, [9, 825, 844, 5, 807], ⟨areaIndex (5,1,7), true, (2177/15625)⟩⟩, ⟨.polynomial 12, [10, 825, 845, 829, 23], ⟨areaIndex (3,5,9), true, (142201/1000000)⟩⟩, ⟨.polynomial 99, [89, 830, 10, 7, 51], ⟨areaIndex (1,8,9), true, (26053/100000)⟩⟩, ⟨.polynomial 92, [864, 8, 85, 62, 814], ⟨areaIndex (3,1,8), true, (117949/1000000)⟩⟩, ⟨.polynomial 74, [16, 828, 41, 832, 804], ⟨areaIndex (2,5,9), true, (63897/500000)⟩⟩, ⟨.polynomial 75, [46, 21, 855, 22, 8, 882, 827], ⟨areaIndex (3,6,9), true, (62787/500000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (3,6,9), true, (62787/500000)⟩, ⟨areaIndex (2,5,9), true, (63897/500000)⟩, ⟨areaIndex (3,1,8), true, (117949/1000000)⟩, ⟨areaIndex (1,8,9), true, (26053/100000)⟩, ⟨areaIndex (3,5,9), true, (142201/1000000)⟩, ⟨areaIndex (5,1,7), true, (2177/15625)⟩, ⟨areaIndex (3,4,7), true, (136469/1000000)⟩, ⟨areaIndex (2,4,7), true, (13097/100000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 77, [13, 81, 14, 883, 16, 878, 57], ⟨areaIndex (0,6,9), true, (41449/250000)⟩⟩, ⟨.polynomial 100, [4, 884, 9, 879, 14, 875, 25], ⟨areaIndex (4,1,8), true, (198679/1000000)⟩⟩, ⟨.polynomial 18, [19, 858, 15, 49, 18, 861, 813], ⟨areaIndex (2,4,6), true, (167257/1000000)⟩⟩, ⟨.polynomial 21, [886, 85, 877, 24, 75, 859, 829], ⟨areaIndex (4,6,8), true, (164667/1000000)⟩⟩, ⟨.polynomial 94, [15, 13, 6, 5, 69, 22, 59], ⟨areaIndex (2,8,9), true, (142961/500000)⟩⟩, ⟨.polynomial 101, [898, 5, 881, 52, 30, 853, 821], ⟨areaIndex (0,3,6), true, (99501/1000000)⟩⟩, ⟨.polynomial 26, [856, 4, 837, 23, 71, 846, 62], ⟨areaIndex (3,7,8), true, (170037/1000000)⟩⟩, ⟨.polynomial 27, [857, 20, 837, 24, 11, 847, 63], ⟨areaIndex (3,7,9), true, (5151/31250)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (3,7,9), true, (5151/31250)⟩, ⟨areaIndex (3,7,8), true, (170037/1000000)⟩, ⟨areaIndex (0,3,6), true, (99501/1000000)⟩, ⟨areaIndex (2,8,9), true, (142961/500000)⟩, ⟨areaIndex (4,6,8), true, (164667/1000000)⟩, ⟨areaIndex (2,4,6), true, (167257/1000000)⟩, ⟨areaIndex (4,1,8), true, (198679/1000000)⟩, ⟨areaIndex (0,6,9), true, (41449/250000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 28, [18, 839, 848, 888, 35, 850, 816], ⟨areaIndex (0,4,7), true, (1604/15625)⟩⟩, ⟨.polynomial 29, [851, 36, 889, 849, 81, 14, 830], ⟨areaIndex (1,7,8), true, (17781/100000)⟩⟩, ⟨.polynomial 31, [30, 9, 890, 866, 69, 43, 837], ⟨areaIndex (6,8,9), true, (40359/200000)⟩⟩, ⟨.polynomial 33, [5, 894, 61], ⟨areaIndex (0,3,4), true, (81267/200000)⟩⟩, ⟨.polynomial 104, [6, 43, 61], ⟨areaIndex (0,3,7), true, (182733/500000)⟩⟩, ⟨.polynomial 82, [7, 12, 13], ⟨areaIndex (0,3,9), true, (390871/1000000)⟩⟩, ⟨.polynomial 35, [897, 888, 10], ⟨areaIndex (0,4,8), true, (350667/1000000)⟩⟩, ⟨.polynomial 37, [889, 14, 4], ⟨areaIndex (0,8,9), true, (460591/1000000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (0,8,9), true, (460591/1000000)⟩, ⟨areaIndex (0,4,8), true, (350667/1000000)⟩, ⟨areaIndex (0,3,9), true, (390871/1000000)⟩, ⟨areaIndex (0,3,7), true, (182733/500000)⟩, ⟨areaIndex (0,3,4), true, (81267/200000)⟩, ⟨areaIndex (6,8,9), true, (40359/200000)⟩, ⟨areaIndex (1,7,8), true, (17781/100000)⟩, ⟨areaIndex (0,4,7), true, (1604/15625)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 38, [23, 59, 851], ⟨areaIndex (2,4,9), true, (386417/1000000)⟩⟩, ⟨.polynomial 41, [23, 867, 860], ⟨areaIndex (3,4,5), true, (322469/1000000)⟩⟩, ⟨.polynomial 42, [24, 10, 853], ⟨areaIndex (3,4,9), true, (394301/1000000)⟩⟩, ⟨.polynomial 43, [869, 12, 850], ⟨areaIndex (3,5,8), true, (356037/1000000)⟩⟩, ⟨.polynomial 44, [868, 20, 71], ⟨areaIndex (3,1,9), true, (50683/125000)⟩⟩, ⟨.polynomial 45, [864, 861, 26], ⟨areaIndex (4,5,1), true, (20333/62500)⟩⟩, ⟨.polynomial 47, [27, 853, 12], ⟨areaIndex (5,1,8), true, (205069/500000)⟩⟩, ⟨.polynomial 87, [35, 832], ⟨areaIndex (4,1,6), true, (145137/1000000)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (4,1,6), true, (145137/1000000)⟩, ⟨areaIndex (5,1,8), true, (205069/500000)⟩, ⟨areaIndex (4,5,1), true, (20333/62500)⟩, ⟨areaIndex (3,1,9), true, (50683/125000)⟩, ⟨areaIndex (3,5,8), true, (356037/1000000)⟩, ⟨areaIndex (3,4,9), true, (394301/1000000)⟩, ⟨areaIndex (3,4,5), true, (322469/1000000)⟩, ⟨areaIndex (2,4,9), true, (386417/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 50, [2], ⟨areaIndex (3,4,1), false, (42167/62500)⟩⟩, ⟨.polynomial 50, [42], ⟨areaIndex (4,5,1), false, (137081/250000)⟩⟩, ⟨.polynomial 51, [8], ⟨areaIndex (3,5,1), false, (677531/1000000)⟩⟩, ⟨.polynomial 51, [42], ⟨areaIndex (3,4,5), false, (3419/6250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [856, 25, 911, 62, 55, 47, 868], ⟨areaIndex (1,6,7), true, (63573/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [857, 26, 912, 63, 905, 47, 42], ⟨areaIndex (1,6,9), true, (46797/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [856, 886, 29, 64, 18, 901, 11], ⟨areaIndex (3,4,6), true, (214573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [857, 887, 30, 65, 18, 77, 23], ⟨areaIndex (3,6,7), true, (20269/125000)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (3,6,7), true, (20269/125000)⟩, ⟨areaIndex (3,4,6), true, (214573/1000000)⟩, ⟨areaIndex (1,6,9), true, (46797/250000)⟩, ⟨areaIndex (1,6,7), true, (63573/500000)⟩, ⟨areaIndex (3,4,5), false, (3419/6250)⟩, ⟨areaIndex (3,5,1), false, (677531/1000000)⟩, ⟨areaIndex (4,5,1), false, (137081/250000)⟩, ⟨areaIndex (3,4,1), false, (42167/62500)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [4, 875, 882, 38, 41, 15, 33], ⟨areaIndex (2,7,9), true, (81779/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [5, 876, 883, 39, 8, 6], ⟨areaIndex (3,1,7), false, (561861/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [6, 877, 884, 40, 13, 47, 868], ⟨areaIndex (1,7,9), true, (194991/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [848, 866, 28, 885, 21, 914, 19], ⟨areaIndex (0,7,9), true, (100261/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [849, 867, 29, 886, 51, 13], ⟨areaIndex (5,1,7), true, (27891/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 8, 5, 885, 932, 930, 63], ⟨areaIndex (0,2,6), true, (13571/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [847, 3, 873, 878, 902, 21], ⟨areaIndex (2,4,7), true, (131011/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [848, 4, 874, 879, 56, 20], ⟨areaIndex (3,4,7), true, (136689/1000000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (3,4,7), true, (136689/1000000)⟩, ⟨areaIndex (2,4,7), true, (131011/1000000)⟩, ⟨areaIndex (0,2,6), true, (13571/100000)⟩, ⟨areaIndex (5,1,7), true, (27891/200000)⟩, ⟨areaIndex (0,7,9), true, (100261/500000)⟩, ⟨areaIndex (1,7,9), true, (194991/1000000)⟩, ⟨areaIndex (3,1,7), false, (561861/1000000)⟩, ⟨areaIndex (2,7,9), true, (81779/500000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 54, [866, 2, 896], ⟨areaIndex (0,6,9), false, (43359/125000)⟩⟩, ⟨.polynomial 58, [32, 5, 876], ⟨areaIndex (0,4,9), true, (198089/500000)⟩⟩, ⟨.polynomial 59, [3, 9, 877], ⟨areaIndex (2,4,9), true, (387569/1000000)⟩⟩, ⟨.polynomial 63, [902, 899, 13], ⟨areaIndex (2,1,9), true, (93297/250000)⟩⟩, ⟨.polynomial 89, [13, 892, 20], ⟨areaIndex (3,4,1), true, (45271/100000)⟩⟩, ⟨.polynomial 64, [5, 37, 880], ⟨areaIndex (3,4,9), true, (394521/1000000)⟩⟩, ⟨.polynomial 67, [894, 46, 16], ⟨areaIndex (3,1,9), true, (202881/500000)⟩⟩, ⟨.polynomial 1, [887, 882, 12], ⟨areaIndex (4,1,9), true, (380991/1000000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (4,1,9), true, (380991/1000000)⟩, ⟨areaIndex (3,1,9), true, (202881/500000)⟩, ⟨areaIndex (3,4,9), true, (394521/1000000)⟩, ⟨areaIndex (3,4,1), true, (45271/100000)⟩, ⟨areaIndex (2,1,9), true, (93297/250000)⟩, ⟨areaIndex (2,4,9), true, (387569/1000000)⟩, ⟨areaIndex (0,4,9), true, (198089/500000)⟩, ⟨areaIndex (0,6,9), false, (43359/125000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 69, [11, 879, 38], ⟨areaIndex (5,1,8), true, (82053/200000)⟩⟩, ⟨.polynomial 98, [34, 890, 7, 891, 870], ⟨areaIndex (4,8,9), true, (100661/1000000)⟩⟩, ⟨.polynomial 99, [52, 884, 3, 1, 23], ⟨areaIndex (1,8,9), true, (26189/100000)⟩⟩, ⟨.polynomial 77, [3, 45, 4, 934, 5, 929, 26], ⟨areaIndex (0,6,9), true, (166503/1000000)⟩⟩, ⟨.polynomial 100, [1, 935, 2, 930, 4, 926, 11], ⟨areaIndex (4,1,8), true, (199351/1000000)⟩⟩, ⟨.polynomial 21, [936, 48, 927, 10, 38, 909, 879], ⟨areaIndex (4,6,8), true, (82739/500000)⟩⟩, ⟨.polynomial 26, [904, 1, 885, 9, 34, 894, 28], ⟨areaIndex (3,7,8), true, (170981/1000000)⟩⟩, ⟨.polynomial 106, [17, 3, 911], ⟨areaIndex (0,2,9), true, (395213/1000000)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (0,2,9), true, (395213/1000000)⟩, ⟨areaIndex (3,7,8), true, (170981/1000000)⟩, ⟨areaIndex (4,6,8), true, (82739/500000)⟩, ⟨areaIndex (4,1,8), true, (199351/1000000)⟩, ⟨areaIndex (0,6,9), true, (166503/1000000)⟩, ⟨areaIndex (1,8,9), true, (26189/100000)⟩, ⟨areaIndex (4,8,9), true, (100661/1000000)⟩, ⟨areaIndex (5,1,8), true, (82053/200000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 35, [939, 930, 2], ⟨areaIndex (0,4,8), true, (175739/500000)⟩⟩, ⟨.polynomial 43, [907, 2, 888], ⟨areaIndex (3,5,8), true, (356981/1000000)⟩⟩]
def state108 : List Endpoint := [⟨areaIndex (3,5,8), true, (356981/1000000)⟩, ⟨areaIndex (0,4,8), true, (175739/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-395213/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-175739/500000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-356981/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-380991/1000000),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[4]),(-1,[3])]
def factor13 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor14 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor15 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-93297/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state108, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,9), true, (395213/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((395213/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (175739/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((175739/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,8), true, (356981/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((356981/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (380991/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((380991/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨areaIndex (2,1,9), true, (93297/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((93297/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((64173/500000),(550643/1000000)), ((151049/1000000),(550643/1000000)), ((226423/500000),(827849/1000000)), ((113281/250000),(827849/1000000)), ((113281/250000),(827849/1000000)), ((113281/250000),(843977/1000000)), ((25991/200000),(5957/12500)), ((221347/1000000),(122087/200000)), ((532939/1000000),(833687/1000000)), ((545989/1000000),(52239/62500)), ((98131/125000),1), ((3209/25000),(123219/250000)), ((148163/1000000),(31657/55000)), ((416939/500000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((75301/500000),(31657/55000)), ((23343/55000),(875731/1000000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((31/251),(241291/500000)), ((43301/200000),(627797/1000000)), ((372203/1000000),(220/251)), ((258709/500000),(220/251)), ((781399/1000000),1), ((64059/500000),(525017/1000000)), ((31/251),(31657/55000)), ((805409/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(75301/500000)⟩, ⟨0,13,true,(85829/125000)⟩, ⟨1,11,false,(525017/1000000)⟩, ⟨2,10,true,(10962/15625)⟩, ⟨3,11,true,(64059/500000)⟩, ⟨4,2,false,(875731/1000000)⟩, ⟨5,10,true,(781399/1000000)⟩, ⟨6,13,true,(805409/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((75301/500000),(575213/1000000)), ((23343/55000),(875731/1000000)), ((437957/1000000),(875731/1000000)), ((23343/55000),(875731/1000000)), ((23343/55000),(220/251)), ((31/251),(241291/500000)), ((8683/40000),(627797/1000000)), ((258709/500000),(838189/1000000)), ((258709/500000),(859757/1000000)), ((781399/1000000),1), ((64059/500000),(525017/1000000)), ((31/251),(31657/55000)), ((805409/1000000),1)]
def cutGroup1 : List Cut := [⟨7,7,true,(8683/40000)⟩, ⟨8,8,true,(258709/500000)⟩, ⟨9,9,false,(859757/1000000)⟩, ⟨10,8,false,(838189/1000000)⟩, ⟨11,4,false,(875731/1000000)⟩, ⟨12,3,false,(875731/1000000)⟩, ⟨13,1,false,(575213/1000000)⟩, ⟨13,3,true,(437957/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((128253/1000000),(575213/1000000)), ((150971/1000000),(575213/1000000)), ((23343/55000),(875571/1000000)), ((226423/500000),(875731/1000000)), ((23343/55000),(875731/1000000)), ((23343/55000),(220/251)), ((31/251),(241291/500000)), ((8683/40000),(627797/1000000)), ((258709/500000),(838189/1000000)), ((258709/500000),(859757/1000000)), ((781399/1000000),1), ((64159/500000),(524253/1000000)), ((124291/1000000),(31657/55000)), ((805409/1000000),1)]
def cutGroup2 : List Cut := [⟨14,0,false,(575213/1000000)⟩, ⟨15,0,true,(128253/1000000)⟩, ⟨0,1,true,(150971/1000000)⟩, ⟨1,3,true,(226423/500000)⟩, ⟨1,11,false,(524253/1000000)⟩, ⟨16,12,true,(124291/1000000)⟩, ⟨3,11,true,(64159/500000)⟩, ⟨4,2,false,(875571/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((128253/1000000),(575213/1000000)), ((150971/1000000),(575213/1000000)), ((23343/55000),(875571/1000000)), ((226423/500000),(875731/1000000)), ((23343/55000),(875731/1000000)), ((23343/55000),(422177/500000)), ((129869/1000000),(96489/200000)), ((221261/1000000),(627797/1000000)), ((258709/500000),(417871/500000)), ((532127/1000000),(855861/1000000)), ((781399/1000000),1), ((64159/500000),(524253/1000000)), ((124291/1000000),(31657/55000)), ((404471/500000),1)]
def cutGroup3 : List Cut := [⟨6,5,false,(422177/500000)⟩, ⟨6,13,true,(404471/500000)⟩, ⟨17,6,true,(129869/1000000)⟩, ⟨18,9,true,(532127/1000000)⟩, ⟨7,7,true,(221261/1000000)⟩, ⟨19,6,false,(96489/200000)⟩, ⟨9,9,false,(855861/1000000)⟩, ⟨10,8,false,(417871/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((64173/500000),(115027/200000)), ((150971/1000000),(559427/1000000)), ((23343/55000),(875571/1000000)), ((226423/500000),(422177/500000)), ((226423/500000),(875571/1000000)), ((226423/500000),(422177/500000)), ((129869/1000000),(96489/200000)), ((221261/1000000),(627197/1000000)), ((258709/500000),(417871/500000)), ((532127/1000000),(855861/1000000)), ((781399/1000000),1), ((64159/500000),(524253/1000000)), ((124291/1000000),(31657/55000)), ((404471/500000),1)]
def cutGroup4 : List Cut := [⟨20,7,false,(627197/1000000)⟩, ⟨21,3,false,(422177/500000)⟩, ⟨21,5,true,(226423/500000)⟩, ⟨11,4,false,(875571/1000000)⟩, ⟨12,4,true,(226423/500000)⟩, ⟨13,1,false,(559427/1000000)⟩, ⟨14,0,false,(115027/200000)⟩, ⟨15,0,true,(64173/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64173/500000),(115027/200000)), ((151049/1000000),(559427/1000000)), ((23343/55000),(827849/1000000)), ((113281/250000),(422177/500000)), ((226423/500000),(875571/1000000)), ((226423/500000),(422177/500000)), ((129869/1000000),(96489/200000)), ((221261/1000000),(627197/1000000)), ((258709/500000),(417871/500000)), ((532127/1000000),(855861/1000000)), ((781399/1000000),1), ((3209/25000),(123219/250000)), ((148163/1000000),(31657/55000)), ((404471/500000),1)]
def cutGroup5 : List Cut := [⟨0,1,true,(151049/1000000)⟩, ⟨1,3,true,(113281/250000)⟩, ⟨1,11,false,(123219/250000)⟩, ⟨16,12,true,(64943/500000)⟩, ⟨3,11,true,(3209/25000)⟩, ⟨22,12,true,(148163/1000000)⟩, ⟨4,2,false,(870111/1000000)⟩, ⟨5,2,false,(827849/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((64173/500000),(115027/200000)), ((151049/1000000),(559427/1000000)), ((23343/55000),(827849/1000000)), ((113281/250000),(422177/500000)), ((226423/500000),(875571/1000000)), ((226423/500000),(843977/1000000)), ((25991/200000),(5957/12500)), ((221347/1000000),(627197/1000000)), ((532939/1000000),(417871/500000)), ((545989/1000000),(855861/1000000)), ((98131/125000),1), ((3209/25000),(123219/250000)), ((148163/1000000),(31657/55000)), ((416939/500000),1)]
def cutGroup6 : List Cut := [⟨5,10,true,(98131/125000)⟩, ⟨6,5,false,(843977/1000000)⟩, ⟨6,13,true,(416939/500000)⟩, ⟨17,6,true,(25991/200000)⟩, ⟨18,9,true,(545989/1000000)⟩, ⟨7,7,true,(221347/1000000)⟩, ⟨19,6,false,(5957/12500)⟩, ⟨8,8,true,(532939/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((64173/500000),(115027/200000)), ((151049/1000000),(559427/1000000)), ((226423/500000),(827849/1000000)), ((113281/250000),(827849/1000000)), ((226423/500000),(827849/1000000)), ((113281/250000),(843977/1000000)), ((25991/200000),(5957/12500)), ((221347/1000000),(122087/200000)), ((532939/1000000),(833687/1000000)), ((545989/1000000),(52239/62500)), ((98131/125000),1), ((3209/25000),(123219/250000)), ((148163/1000000),(31657/55000)), ((416939/500000),1)]
def cutGroup7 : List Cut := [⟨9,9,false,(52239/62500)⟩, ⟨10,8,false,(833687/1000000)⟩, ⟨20,7,false,(122087/200000)⟩, ⟨21,3,false,(843977/1000000)⟩, ⟨21,5,true,(113281/250000)⟩, ⟨11,2,true,(226423/500000)⟩, ⟨11,4,false,(827849/1000000)⟩, ⟨12,3,false,(827849/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨12,4,true,(113281/250000)⟩, ⟨13,1,false,(550643/1000000)⟩, ⟨14,0,false,(550643/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state108, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hEQS hFQR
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
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  exact coordinate_bounds p hbox hs hstate108


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-32191068859/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-11982939877/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((85816376293/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-255514616821/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((20102782983/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((11523042999/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((2409278923/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((11826232767/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-65298543453/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5443910901/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((89382499591/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,0,3) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,0,4) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb14 := (Bracket.fact (3,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb15 := (Bracket.fact (6,2,1) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb16 := (Bracket.fact (7,2,5) false) :: tb15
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
  have hf17 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (6,9,0) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (7,9,3) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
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

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (203932888159/250000000000)⟩, ⟨areaIndex (4,1,9), false, (136719/250000)⟩, ⟨areaIndex (4,5,1), false, (136719/250000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (342491158277/500000000000)⟩, ⟨areaIndex (3,5,8), false, (6838978949/12500000000)⟩, ⟨areaIndex (3,4,9), false, (799385516867/1000000000000)⟩, ⟨areaIndex (3,4,5), false, (68378503941/125000000000)⟩, ⟨areaIndex (2,1,9), false, (6288598678479/11000000000000)⟩, ⟨areaIndex (2,5,8), false, (810176653/1000000000)⟩, ⟨areaIndex (2,4,1), false, (13149076277/15625000000)⟩, ⟨areaIndex (2,3,8), false, (52121637/156250000)⟩, ⟨areaIndex (2,3,5), false, (423/625)⟩, ⟨areaIndex (0,8,9), false, (435825962859/500000000000)⟩, ⟨areaIndex (0,5,8), false, (108955957033/125000000000)⟩, ⟨areaIndex (0,4,8), false, (699489/1000000)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,8), false, (262241722559/500000000000)⟩, ⟨areaIndex (0,3,7), false, (69515071641/100000000000)⟩, ⟨areaIndex (0,3,5), false, (827849/1000000)⟩, ⟨areaIndex (0,3,4), false, (390063854947/500000000000)⟩, ⟨areaIndex (0,2,9), false, (6208129242261/11000000000000)⟩, ⟨areaIndex (0,2,8), false, (541917352417/1000000000000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (232921989/625000000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,1,7), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (56621496059/125000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (113281/250000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,8), true, (1768950667/10000000000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (354063340753/1000000000000)⟩, ⟨areaIndex (2,4,1), true, (113281/250000)⟩, ⟨areaIndex (2,3,9), true, (93/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (113220420047/250000000000)⟩, ⟨areaIndex (0,2,9), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (203932888159/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((203932888159/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (136719/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((136719/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (136719/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((136719/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (342491158277/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((342491158277/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (6838978949/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((6838978949/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (799385516867/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((799385516867/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (68378503941/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((68378503941/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (6288598678479/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((6288598678479/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (810176653/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((810176653/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (13149076277/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((13149076277/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (52121637/156250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((52121637/156250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (423/625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((423/625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (435825962859/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((435825962859/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (108955957033/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((108955957033/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (699489/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((699489/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (262241722559/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((262241722559/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (69515071641/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((69515071641/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (827849/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((827849/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (390063854947/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((390063854947/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6208129242261/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6208129242261/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (541917352417/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((541917352417/1000000000000))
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
    cap_seed hs (0,2,3) true (232921989/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((232921989/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (56621496059/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-56621496059/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (113281/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-113281/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (1768950667/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-1768950667/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (354063340753/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-354063340753/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (113281/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-113281/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (113220420047/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-113220420047/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 1 9 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (4,6,0,1,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,2,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.six 0 6 4 1 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.supportPent (5,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.six 2 1 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C100

namespace C101
def rel : Relation := Relation.six 3 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C104

namespace C105
def rel : Relation := Relation.supportPent (3,5,9,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨4,5,6,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C109

namespace C110
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C111

namespace C112
def rel : Relation := Relation.six 2 9 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C112

namespace C113
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C113

namespace C114
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C116

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.1
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have h := p.upper_area.2
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,5,9,6,2) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C106.rel true (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel false (by decide) (by decide +kernel),
    equation_clause hs C109.rel false (by decide) (by decide +kernel),
    equation_clause hs C110.rel true (by decide) (by decide +kernel),
    equation_clause hs C111.rel false (by decide) (by decide +kernel),
    equation_clause hs C112.rel false (by decide) (by decide +kernel),
    equation_clause hs C113.rel false (by decide) (by decide +kernel),
    equation_clause hs C114.rel false (by decide) (by decide +kernel),
    equation_clause hs C115.rel true (by decide) (by decide +kernel),
    equation_clause hs C116.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 45, 39], ⟨areaIndex (3,4,7), false, (361029/1000000)⟩⟩, ⟨.polynomial 1, [3, 40, 37], ⟨areaIndex (5,1,7), false, (90219/250000)⟩⟩, ⟨.polynomial 2, [3, 38, 33], ⟨areaIndex (1,7,9), false, (90219/250000)⟩⟩, ⟨.polynomial 3, [90, 75, 89, 82, 22], ⟨areaIndex (0,2,8), true, (54653/500000)⟩⟩, ⟨.polynomial 4, [82, 70, 81, 76, 19], ⟨areaIndex (0,5,6), true, (32341/250000)⟩⟩, ⟨.polynomial 5, [92, 49, 87, 65, 22], ⟨areaIndex (2,3,5), true, (5191/40000)⟩⟩, ⟨.polynomial 6, [64, 37, 63, 42, 7], ⟨areaIndex (2,4,7), true, (137267/1000000)⟩⟩, ⟨.polynomial 7, [56, 43, 55, 46, 9], ⟨areaIndex (3,4,7), true, (62251/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,7), true, (62251/500000)⟩, ⟨areaIndex (2,4,7), true, (137267/1000000)⟩, ⟨areaIndex (2,3,5), true, (5191/40000)⟩, ⟨areaIndex (0,5,6), true, (32341/250000)⟩, ⟨areaIndex (0,2,8), true, (54653/500000)⟩, ⟨areaIndex (1,7,9), false, (90219/250000)⟩, ⟨areaIndex (5,1,7), false, (90219/250000)⟩, ⟨areaIndex (3,4,7), false, (361029/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 40, 55, 44, 7], ⟨areaIndex (4,1,8), true, (140679/1000000)⟩⟩, ⟨.polynomial 9, [91, 36, 81, 54, 14], ⟨areaIndex (0,5,7), true, (48737/250000)⟩⟩, ⟨.polynomial 10, [83, 48, 82, 51, 26], ⟨areaIndex (5,1,8), true, (9161/31250)⟩⟩, ⟨.polynomial 11, [83, 48, 82, 49, 27], ⟨areaIndex (5,8,9), true, (106073/1000000)⟩⟩, ⟨.polynomial 12, [58, 39, 57, 1, 17], ⟨areaIndex (5,1,7), true, (126827/1000000)⟩⟩, ⟨.polynomial 13, [59, 39, 58, 43, 11], ⟨areaIndex (3,5,9), true, (1407/10000)⟩⟩, ⟨.polynomial 14, [99, 49, 82, 72, 22], ⟨areaIndex (0,4,1), true, (59549/500000)⟩⟩, ⟨.polynomial 15, [11, 59, 87, 75, 24], ⟨areaIndex (0,3,8), true, (23461/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,8), true, (23461/200000)⟩, ⟨areaIndex (0,4,1), true, (59549/500000)⟩, ⟨areaIndex (3,5,9), true, (1407/10000)⟩, ⟨areaIndex (5,1,7), true, (126827/1000000)⟩, ⟨areaIndex (5,8,9), true, (106073/1000000)⟩, ⟨areaIndex (5,1,8), true, (9161/31250)⟩, ⟨areaIndex (0,5,7), true, (48737/250000)⟩, ⟨areaIndex (4,1,8), true, (140679/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 46, 67, 53, 17], ⟨areaIndex (2,5,9), true, (13457/125000)⟩⟩, ⟨.polynomial 17, [52, 101, 68, 94, 74, 87, 27], ⟨areaIndex (0,6,9), true, (100793/1000000)⟩⟩, ⟨.polynomial 18, [46, 14, 68, 90, 1, 84, 31], ⟨areaIndex (2,5,6), true, (48597/500000)⟩⟩, ⟨.polynomial 19, [63, 103, 91, 81, 3, 0, 38], ⟨areaIndex (2,6,8), true, (61539/500000)⟩⟩, ⟨.polynomial 20, [92, 70, 8, 104, 91, 0, 33], ⟨areaIndex (2,5,6), true, (49247/500000)⟩⟩, ⟨.polynomial 21, [51, 14, 56, 77, 58, 74, 23], ⟨areaIndex (2,7,9), true, (59117/500000)⟩⟩, ⟨.polynomial 22, [66, 105, 94, 81, 6, 5, 41], ⟨areaIndex (2,8,9), true, (93623/500000)⟩⟩, ⟨.polynomial 23, [8, 73, 93, 80, 100, 74, 44], ⟨areaIndex (4,1,6), true, (15493/125000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,1,6), true, (15493/125000)⟩, ⟨areaIndex (2,8,9), true, (93623/500000)⟩, ⟨areaIndex (2,7,9), true, (59117/500000)⟩, ⟨areaIndex (2,5,6), true, (49247/500000)⟩, ⟨areaIndex (2,6,8), true, (61539/500000)⟩, ⟨areaIndex (2,5,6), true, (48597/500000)⟩, ⟨areaIndex (0,6,9), true, (100793/1000000)⟩, ⟨areaIndex (2,5,9), true, (13457/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [101, 1, 90, 81, 99, 74, 45], ⟨areaIndex (4,6,8), true, (135173/1000000)⟩⟩, ⟨.polynomial 25, [92, 2, 90, 75, 91, 3, 46], ⟨areaIndex (6,7,8), true, (12039/125000)⟩⟩, ⟨.polynomial 26, [102, 12, 57, 108, 100, 71, 33], ⟨areaIndex (0,7,9), true, (148347/1000000)⟩⟩, ⟨.polynomial 27, [63, 13, 58, 73, 62, 72, 34], ⟨areaIndex (1,7,9), true, (74181/500000)⟩⟩, ⟨.polynomial 28, [61, 91, 78, 76, 85, 71, 31], ⟨areaIndex (2,4,6), true, (146399/1000000)⟩⟩, ⟨.polynomial 29, [91, 64, 79, 77, 88, 5, 39], ⟨areaIndex (3,6,9), true, (18921/200000)⟩⟩, ⟨.polynomial 30, [86, 21, 57, 88, 85, 66, 32], ⟨areaIndex (2,7,8), true, (74213/500000)⟩⟩, ⟨.polynomial 31, [87, 66, 57, 89, 14, 67, 33], ⟨areaIndex (2,7,9), true, (14281/100000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,7,9), true, (14281/100000)⟩, ⟨areaIndex (2,7,8), true, (74213/500000)⟩, ⟨areaIndex (3,6,9), true, (18921/200000)⟩, ⟨areaIndex (2,4,6), true, (146399/1000000)⟩, ⟨areaIndex (1,7,9), true, (74181/500000)⟩, ⟨areaIndex (0,7,9), true, (148347/1000000)⟩, ⟨areaIndex (6,7,8), true, (12039/125000)⟩, ⟨areaIndex (4,6,8), true, (135173/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [77, 23, 59, 80, 76, 68, 34], ⟨areaIndex (3,7,8), true, (74213/500000)⟩⟩, ⟨.polynomial 33, [78, 68, 59, 81, 19, 69, 35], ⟨areaIndex (3,7,9), true, (148429/1000000)⟩⟩, ⟨.polynomial 34, [19, 61, 70, 106, 103, 72, 34], ⟨areaIndex (0,4,7), true, (51651/500000)⟩⟩, ⟨.polynomial 35, [73, 104, 107, 71, 110, 22, 51], ⟨areaIndex (1,7,8), true, (39339/250000)⟩⟩, ⟨.polynomial 36, [7, 104, 113, 87, 120, 71, 60], ⟨areaIndex (1,6,9), true, (4747/50000)⟩⟩, ⟨.polynomial 37, [121, 114, 8], ⟨areaIndex (0,2,4), true, (332399/1000000)⟩⟩, ⟨.polynomial 38, [119, 20, 8], ⟨areaIndex (0,3,9), true, (144199/500000)⟩⟩, ⟨.polynomial 39, [4, 29, 78], ⟨areaIndex (0,4,5), true, (313/800)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,5), true, (313/800)⟩, ⟨areaIndex (0,3,9), true, (144199/500000)⟩, ⟨areaIndex (0,2,4), true, (332399/1000000)⟩, ⟨areaIndex (1,6,9), true, (4747/50000)⟩, ⟨areaIndex (1,7,8), true, (39339/250000)⟩, ⟨areaIndex (0,4,7), true, (51651/500000)⟩, ⟨areaIndex (3,7,9), true, (148429/1000000)⟩, ⟨areaIndex (3,7,8), true, (74213/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [117, 106, 15], ⟨areaIndex (0,4,8), true, (321173/1000000)⟩⟩, ⟨.polynomial 41, [6, 14, 72], ⟨areaIndex (0,4,9), true, (344649/1000000)⟩⟩, ⟨.polynomial 42, [109, 108, 16], ⟨areaIndex (0,7,8), true, (35289/125000)⟩⟩, ⟨.polynomial 43, [36, 11, 74], ⟨areaIndex (2,4,9), true, (373077/1000000)⟩⟩, ⟨.polynomial 44, [100, 13, 71], ⟨areaIndex (2,5,8), true, (167213/500000)⟩⟩, ⟨.polynomial 45, [99, 95, 8], ⟨areaIndex (2,1,9), true, (14047/50000)⟩⟩, ⟨.polynomial 46, [38, 91, 85], ⟨areaIndex (3,4,5), true, (155251/500000)⟩⟩, ⟨.polynomial 47, [39, 13, 78], ⟨areaIndex (3,4,9), true, (365931/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,9), true, (365931/1000000)⟩, ⟨areaIndex (3,4,5), true, (155251/500000)⟩, ⟨areaIndex (2,1,9), true, (14047/50000)⟩, ⟨areaIndex (2,5,8), true, (167213/500000)⟩, ⟨areaIndex (2,4,9), true, (373077/1000000)⟩, ⟨areaIndex (0,7,8), true, (35289/125000)⟩, ⟨areaIndex (0,4,9), true, (344649/1000000)⟩, ⟨areaIndex (0,4,8), true, (321173/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [93, 15, 75], ⟨areaIndex (3,5,8), true, (167213/500000)⟩⟩, ⟨.polynomial 49, [92, 19, 12], ⟨areaIndex (3,1,9), true, (56509/200000)⟩⟩, ⟨.polynomial 50, [89, 86, 37], ⟨areaIndex (4,5,1), true, (312827/1000000)⟩⟩, ⟨.polynomial 51, [87, 82, 23], ⟨areaIndex (4,1,9), true, (167181/500000)⟩⟩, ⟨.polynomial 52, [39, 79, 16], ⟨areaIndex (5,1,8), true, (377183/1000000)⟩⟩, ⟨.polynomial 53, [82, 80, 27], ⟨areaIndex (5,6,8), true, (35289/125000)⟩⟩, ⟨.polynomial 54, [13, 78], ⟨areaIndex (2,4,8), true, (52273/500000)⟩⟩, ⟨.polynomial 55, [95, 57], ⟨areaIndex (4,1,6), true, (32463/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,1,6), true, (32463/250000)⟩, ⟨areaIndex (2,4,8), true, (52273/500000)⟩, ⟨areaIndex (5,6,8), true, (35289/125000)⟩, ⟨areaIndex (5,1,8), true, (377183/1000000)⟩, ⟨areaIndex (4,1,9), true, (167181/500000)⟩, ⟨areaIndex (4,5,1), true, (312827/1000000)⟩, ⟨areaIndex (3,1,9), true, (56509/200000)⟩, ⟨areaIndex (3,5,8), true, (167213/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [5], ⟨areaIndex (3,4,1), false, (687173/1000000)⟩⟩, ⟨.polynomial 57, [10], ⟨areaIndex (3,5,1), false, (344749/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [82, 29, 135, 142, 127, 111, 94], ⟨areaIndex (1,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [83, 30, 136, 143, 127, 13, 7], ⟨areaIndex (1,6,9), true, (75431/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 110, 42, 144, 142, 54, 46], ⟨areaIndex (3,5,6), true, (92409/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [82, 111, 43, 145, 141, 122, 27], ⟨areaIndex (3,6,7), true, (132783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [83, 112, 44, 146, 52, 118, 88], ⟨areaIndex (5,6,7), true, (109799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [82, 2, 58, 144, 22, 110, 101], ⟨areaIndex (4,6,8), true, (143939/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,6,8), true, (143939/1000000)⟩, ⟨areaIndex (5,6,7), true, (109799/1000000)⟩, ⟨areaIndex (3,6,7), true, (132783/1000000)⟩, ⟨areaIndex (3,5,6), true, (92409/500000)⟩, ⟨areaIndex (1,6,9), true, (75431/500000)⟩, ⟨areaIndex (1,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,5,1), false, (344749/500000)⟩, ⟨areaIndex (3,4,1), false, (687173/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [82, 2, 131, 145, 135, 50, 90], ⟨areaIndex (5,6,9), true, (99381/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [80, 1, 131, 142, 25, 137], ⟨areaIndex (0,5,6), true, (4509/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [80, 12, 132, 0, 153, 60, 126], ⟨areaIndex (2,3,6), true, (96923/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, true⟩, [81, 94, 24, 57, 90, 89], ⟨areaIndex (0,2,7), false, (291631/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [82, 95, 25, 58, 155, 62, 128], ⟨areaIndex (2,3,7), true, (10491/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [77, 9, 119, 123, 133, 117, 21], ⟨areaIndex (3,4,6), true, (97991/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [78, 10, 120, 124, 1, 112, 36], ⟨areaIndex (3,6,7), true, (140309/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [78, 110, 116, 63, 32, 29, 142], ⟨areaIndex (0,7,9), true, (84501/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,7,9), true, (84501/500000)⟩, ⟨areaIndex (3,6,7), true, (140309/1000000)⟩, ⟨areaIndex (3,4,6), true, (97991/500000)⟩, ⟨areaIndex (2,3,7), true, (10491/100000)⟩, ⟨areaIndex (0,2,7), false, (291631/500000)⟩, ⟨areaIndex (2,3,6), true, (96923/1000000)⟩, ⟨areaIndex (0,5,6), true, (4509/31250)⟩, ⟨areaIndex (5,6,9), true, (99381/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [79, 111, 117, 64, 5, 43, 51], ⟨areaIndex (2,6,7), true, (105691/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [80, 112, 118, 65, 132, 29, 56], ⟨areaIndex (2,7,9), true, (143951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [81, 113, 119, 66, 24, 22, 104], ⟨areaIndex (1,7,9), true, (83129/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [82, 114, 120, 67, 45, 108, 10], ⟨areaIndex (6,7,9), true, (397/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 20, 119, 6, 163, 38, 161], ⟨areaIndex (0,2,6), true, (125399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [20, 21, 120, 7, 20], ⟨areaIndex (3,4,6), false, (464321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [21, 22, 121, 8, 85, 80], ⟨areaIndex (4,5,6), false, (59119/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,3, true⟩, [84, 106, 46, 124, 98, 96], ⟨areaIndex (0,3,7), false, (158891/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,7), false, (158891/250000)⟩, ⟨areaIndex (4,5,6), false, (59119/125000)⟩, ⟨areaIndex (3,4,6), false, (464321/1000000)⟩, ⟨areaIndex (0,2,6), true, (125399/1000000)⟩, ⟨areaIndex (6,7,9), true, (397/3125)⟩, ⟨areaIndex (1,7,9), true, (83129/500000)⟩, ⟨areaIndex (2,7,9), true, (143951/1000000)⟩, ⟨areaIndex (2,6,7), true, (105691/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [85, 107, 47, 125, 64, 94], ⟨areaIndex (0,7,8), false, (27769/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,3, true⟩, [86, 108, 48, 126, 93, 92], ⟨areaIndex (2,3,7), false, (62927/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,1, false⟩, [87, 109, 49, 127, 24, 86], ⟨areaIndex (3,1,7), false, (571529/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [88, 110, 50, 128, 129, 30], ⟨areaIndex (5,1,7), true, (14111/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [1, 25, 13, 127, 26, 129], ⟨areaIndex (3,5,6), false, (41973/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [2, 26, 14, 128, 71, 115, 111], ⟨areaIndex (5,6,9), true, (51427/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [88, 2, 122, 125, 163, 20, 156], ⟨areaIndex (0,6,7), true, (101721/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [89, 3, 123, 126, 32, 42, 139], ⟨areaIndex (2,7,8), true, (77971/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,7,8), true, (77971/500000)⟩, ⟨areaIndex (0,6,7), true, (101721/1000000)⟩, ⟨areaIndex (5,6,9), true, (51427/500000)⟩, ⟨areaIndex (3,5,6), false, (41973/100000)⟩, ⟨areaIndex (5,1,7), true, (14111/100000)⟩, ⟨areaIndex (3,1,7), false, (571529/1000000)⟩, ⟨areaIndex (2,3,7), false, (62927/125000)⟩, ⟨areaIndex (0,7,8), false, (27769/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [9, 25, 122, 127, 73, 161, 158], ⟨areaIndex (0,1,7), true, (49529/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [90, 14, 120, 125, 147, 45], ⟨areaIndex (2,4,7), true, (140501/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [91, 15, 121, 126, 138, 42], ⟨areaIndex (3,4,7), true, (27857/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [92, 16, 122, 127, 93, 121], ⟨areaIndex (5,1,7), false, (345061/1000000)⟩⟩, ⟨.polynomial 58, [15, 26, 71], ⟨areaIndex (0,2,5), true, (368181/1000000)⟩⟩, ⟨.polynomial 59, [16, 6, 20], ⟨areaIndex (0,2,7), true, (332811/1000000)⟩⟩, ⟨.polynomial 60, [17, 76, 144], ⟨areaIndex (0,2,9), true, (39899/125000)⟩⟩, ⟨.polynomial 60, [116, 18, 145], ⟨areaIndex (0,6,9), false, (345977/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,6,9), false, (345977/1000000)⟩, ⟨areaIndex (0,2,9), true, (39899/125000)⟩, ⟨areaIndex (0,2,7), true, (332811/1000000)⟩, ⟨areaIndex (0,2,5), true, (368181/1000000)⟩, ⟨areaIndex (5,1,7), false, (345061/1000000)⟩, ⟨areaIndex (3,4,7), true, (27857/200000)⟩, ⟨areaIndex (2,4,7), true, (140501/1000000)⟩, ⟨areaIndex (0,1,7), true, (49529/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [177, 173, 26], ⟨areaIndex (0,3,4), true, (190991/500000)⟩⟩, ⟨.polynomial 62, [178, 10, 26], ⟨areaIndex (0,3,7), true, (33503/100000)⟩⟩, ⟨.polynomial 63, [175, 164, 34], ⟨areaIndex (0,4,8), true, (329939/1000000)⟩⟩, ⟨.polynomial 64, [64, 27, 130], ⟨areaIndex (0,4,9), true, (45663/125000)⟩⟩, ⟨.polynomial 65, [13, 166, 74], ⟨areaIndex (0,7,8), true, (291033/1000000)⟩⟩, ⟨.polynomial 66, [11, 27, 132], ⟨areaIndex (2,4,9), true, (94363/250000)⟩⟩, ⟨.polynomial 67, [158, 14, 129], ⟨areaIndex (2,5,8), true, (170971/500000)⟩⟩, ⟨.polynomial 68, [157, 153, 43], ⟨areaIndex (2,1,9), true, (168431/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,1,9), true, (168431/500000)⟩, ⟨areaIndex (2,5,8), true, (170971/500000)⟩, ⟨areaIndex (2,4,9), true, (94363/250000)⟩, ⟨areaIndex (0,7,8), true, (291033/1000000)⟩, ⟨areaIndex (0,4,9), true, (45663/125000)⟩, ⟨areaIndex (0,4,8), true, (329939/1000000)⟩, ⟨areaIndex (0,3,7), true, (33503/100000)⟩, ⟨areaIndex (0,3,4), true, (190991/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [13, 70, 135], ⟨areaIndex (3,4,9), true, (190357/500000)⟩⟩, ⟨.polynomial 70, [148, 34, 46], ⟨areaIndex (3,1,7), true, (175689/500000)⟩⟩, ⟨.polynomial 71, [149, 76, 46], ⟨areaIndex (3,1,9), true, (338467/1000000)⟩⟩, ⟨.polynomial 2, [143, 138, 32], ⟨areaIndex (4,1,9), true, (176129/500000)⟩⟩, ⟨.polynomial 72, [142, 139, 32], ⟨areaIndex (4,6,9), true, (3913/12500)⟩⟩, ⟨.polynomial 73, [25, 136, 73], ⟨areaIndex (5,1,8), true, (195733/500000)⟩⟩, ⟨.polynomial 74, [47, 137, 84], ⟨areaIndex (5,6,8), true, (299111/1000000)⟩⟩, ⟨.polynomial 3, [198, 183, 18, 95, 130], ⟨areaIndex (0,2,8), true, (65067/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,8), true, (65067/500000)⟩, ⟨areaIndex (5,6,8), true, (299111/1000000)⟩, ⟨areaIndex (5,1,8), true, (195733/500000)⟩, ⟨areaIndex (4,6,9), true, (3913/12500)⟩, ⟨areaIndex (4,1,9), true, (176129/500000)⟩, ⟨areaIndex (3,1,9), true, (338467/1000000)⟩, ⟨areaIndex (3,1,7), true, (175689/500000)⟩, ⟨areaIndex (3,4,9), true, (190357/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [102, 178, 184, 25, 31], ⟨areaIndex (0,5,6), true, (79877/500000)⟩⟩, ⟨.polynomial 5, [200, 64, 195, 173, 130], ⟨areaIndex (2,3,5), true, (139603/1000000)⟩⟩, ⟨.polynomial 76, [178, 84, 47, 9, 36], ⟨areaIndex (2,3,9), true, (98419/1000000)⟩⟩, ⟨.polynomial 77, [178, 66, 175, 161, 127], ⟨areaIndex (3,1,8), true, (108197/1000000)⟩⟩, ⟨.polynomial 78, [17, 153, 16, 154, 132], ⟨areaIndex (4,8,9), true, (46853/500000)⟩⟩, ⟨.polynomial 6, [175, 148, 15, 153, 118], ⟨areaIndex (2,4,7), true, (28249/200000)⟩⟩, ⟨.polynomial 79, [166, 149, 13, 154, 119], ⟨areaIndex (3,4,7), true, (141799/1000000)⟩⟩, ⟨.polynomial 12, [165, 146, 164, 9, 124], ⟨areaIndex (5,1,7), true, (71769/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,1,7), true, (71769/500000)⟩, ⟨areaIndex (3,4,7), true, (141799/1000000)⟩, ⟨areaIndex (2,4,7), true, (28249/200000)⟩, ⟨areaIndex (4,8,9), true, (46853/500000)⟩, ⟨areaIndex (3,1,8), true, (108197/1000000)⟩, ⟨areaIndex (2,3,9), true, (98419/1000000)⟩, ⟨areaIndex (2,3,5), true, (139603/1000000)⟩, ⟨areaIndex (0,5,6), true, (79877/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 13, [166, 146, 165, 150, 28], ⟨areaIndex (3,5,9), true, (147149/1000000)⟩⟩, ⟨.polynomial 14, [206, 13, 189, 179, 129], ⟨areaIndex (0,4,1), true, (26203/200000)⟩⟩, ⟨.polynomial 80, [6, 152, 15, 12, 64], ⟨areaIndex (1,8,9), true, (5169/25000)⟩⟩, ⟨.polynomial 15, [11, 74, 195, 183, 132], ⟨areaIndex (0,3,8), true, (133381/1000000)⟩⟩, ⟨.polynomial 81, [184, 14, 176, 75, 133], ⟨areaIndex (3,1,8), true, (23591/200000)⟩⟩, ⟨.polynomial 82, [21, 151, 51, 155, 122], ⟨areaIndex (2,5,9), true, (30977/250000)⟩⟩, ⟨.polynomial 83, [59, 26, 176, 29, 11, 203, 150], ⟨areaIndex (3,6,9), true, (116063/1000000)⟩⟩, ⟨.polynomial 84, [19, 208, 20, 204, 22, 197, 70], ⟨areaIndex (0,6,9), true, (29001/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,6,9), true, (29001/200000)⟩, ⟨areaIndex (3,6,9), true, (116063/1000000)⟩, ⟨areaIndex (2,5,9), true, (30977/250000)⟩, ⟨areaIndex (3,1,8), true, (23591/200000)⟩, ⟨areaIndex (0,3,8), true, (133381/1000000)⟩, ⟨areaIndex (1,8,9), true, (5169/25000)⟩, ⟨areaIndex (0,4,1), true, (26203/200000)⟩, ⟨areaIndex (3,5,9), true, (147149/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [5, 205, 11, 198, 20, 194, 32], ⟨areaIndex (4,1,8), true, (87727/500000)⟩⟩, ⟨.polynomial 18, [43, 17, 179, 201, 3, 195, 142], ⟨areaIndex (2,5,6), true, (102621/1000000)⟩⟩, ⟨.polynomial 19, [81, 53, 202, 63, 6, 0, 149], ⟨areaIndex (2,6,8), true, (148443/1000000)⟩⟩, ⟨.polynomial 20, [203, 181, 119, 54, 202, 0, 144], ⟨areaIndex (2,5,6), true, (105143/1000000)⟩⟩, ⟨.polynomial 86, [180, 182, 24, 65, 27, 186, 135], ⟨areaIndex (2,4,6), true, (161867/1000000)⟩⟩, ⟨.polynomial 22, [84, 38, 205, 18, 9, 7, 152], ⟨areaIndex (2,8,9), true, (115707/500000)⟩⟩, ⟨.polynomial 24, [211, 0, 200, 32, 35, 184, 155], ⟨areaIndex (4,6,8), true, (154699/1000000)⟩⟩, ⟨.polynomial 87, [48, 86, 34, 74, 201, 180, 154], ⟨areaIndex (6,7,8), true, (116513/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (6,7,8), true, (116513/1000000)⟩, ⟨areaIndex (4,6,8), true, (154699/1000000)⟩, ⟨areaIndex (2,8,9), true, (115707/500000)⟩, ⟨areaIndex (2,4,6), true, (161867/1000000)⟩, ⟨areaIndex (2,5,6), true, (105143/1000000)⟩, ⟨areaIndex (2,6,8), true, (148443/1000000)⟩, ⟨areaIndex (2,5,6), true, (102621/1000000)⟩, ⟨areaIndex (4,1,8), true, (87727/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 30, [192, 7, 163, 194, 33, 172, 138], ⟨areaIndex (2,7,8), true, (165043/1000000)⟩⟩, ⟨.polynomial 31, [193, 29, 163, 195, 11, 173, 139], ⟨areaIndex (2,7,9), true, (9877/62500)⟩⟩, ⟨.polynomial 32, [183, 9, 165, 186, 89, 174, 140], ⟨areaIndex (3,7,8), true, (32753/200000)⟩⟩, ⟨.polynomial 33, [184, 31, 165, 187, 18, 175, 141], ⟨areaIndex (3,7,9), true, (2531/15625)⟩⟩, ⟨.polynomial 88, [227, 29, 200, 27, 16, 8, 55], ⟨areaIndex (0,2,8), true, (135083/1000000)⟩⟩, ⟨.polynomial 89, [205, 21, 199, 186, 204, 180, 84], ⟨areaIndex (2,5,7), true, (11667/125000)⟩⟩, ⟨.polynomial 34, [20, 169, 178, 214, 53, 180, 142], ⟨areaIndex (0,4,7), true, (105351/1000000)⟩⟩, ⟨.polynomial 35, [181, 54, 215, 179, 44, 23, 159], ⟨areaIndex (1,7,8), true, (87763/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (1,7,8), true, (87763/500000)⟩, ⟨areaIndex (0,4,7), true, (105351/1000000)⟩, ⟨areaIndex (2,5,7), true, (11667/125000)⟩, ⟨areaIndex (0,2,8), true, (135083/1000000)⟩, ⟨areaIndex (3,7,9), true, (2531/15625)⟩, ⟨areaIndex (3,7,8), true, (32753/200000)⟩, ⟨areaIndex (2,7,9), true, (9877/62500)⟩, ⟨areaIndex (2,7,8), true, (165043/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 90, [41, 16, 216, 194, 3, 58, 167], ⟨areaIndex (6,8,9), true, (92767/500000)⟩⟩, ⟨.polynomial 91, [68, 32, 13], ⟨areaIndex (0,2,5), true, (48787/125000)⟩⟩, ⟨.polynomial 38, [227, 18, 19], ⟨areaIndex (0,3,9), true, (88517/250000)⟩⟩, ⟨.polynomial 40, [224, 213, 12], ⟨areaIndex (0,4,8), true, (340699/1000000)⟩⟩, ⟨.polynomial 42, [61, 214, 12], ⟨areaIndex (0,7,8), true, (155617/500000)⟩⟩, ⟨.polynomial 92, [215, 21, 4], ⟨areaIndex (0,8,9), true, (423539/1000000)⟩⟩, ⟨.polynomial 43, [32, 12, 181], ⟨areaIndex (2,4,9), true, (392277/1000000)⟩⟩, ⟨.polynomial 44, [9, 14, 178], ⟨areaIndex (2,5,8), true, (351379/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,5,8), true, (351379/1000000)⟩, ⟨areaIndex (2,4,9), true, (392277/1000000)⟩, ⟨areaIndex (0,8,9), true, (423539/1000000)⟩, ⟨areaIndex (0,7,8), true, (155617/500000)⟩, ⟨areaIndex (0,4,8), true, (340699/1000000)⟩, ⟨areaIndex (0,3,9), true, (88517/250000)⟩, ⟨areaIndex (0,2,5), true, (48787/125000)⟩, ⟨areaIndex (6,8,9), true, (92767/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [33, 197, 191], ⟨areaIndex (3,4,5), true, (327799/1000000)⟩⟩, ⟨.polynomial 47, [34, 13, 184], ⟨areaIndex (3,4,9), true, (396783/1000000)⟩⟩, ⟨.polynomial 48, [199, 15, 181], ⟨areaIndex (3,5,8), true, (69953/200000)⟩⟩, ⟨.polynomial 49, [198, 28, 95], ⟨areaIndex (3,1,9), true, (14397/40000)⟩⟩, ⟨.polynomial 50, [195, 192, 36], ⟨areaIndex (4,5,1), true, (164769/500000)⟩⟩, ⟨.polynomial 52, [37, 184, 13], ⟨areaIndex (5,1,8), true, (12877/31250)⟩⟩, ⟨.polynomial 53, [95, 185, 22], ⟨areaIndex (5,6,8), true, (19957/62500)⟩⟩, ⟨.polynomial 54, [11, 183], ⟨areaIndex (2,4,8), true, (55451/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,4,8), true, (55451/500000)⟩, ⟨areaIndex (5,6,8), true, (19957/62500)⟩, ⟨areaIndex (5,1,8), true, (12877/31250)⟩, ⟨areaIndex (4,5,1), true, (164769/500000)⟩, ⟨areaIndex (3,1,9), true, (14397/40000)⟩, ⟨areaIndex (3,5,8), true, (69953/200000)⟩, ⟨areaIndex (3,4,9), true, (396783/1000000)⟩, ⟨areaIndex (3,4,5), true, (327799/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 93, [66, 79], ⟨areaIndex (0,2,8), true, (15213/100000)⟩⟩, ⟨.polynomial 94, [4, 82], ⟨areaIndex (5,1,6), true, (88593/500000)⟩⟩, ⟨.polynomial 95, [53, 163], ⟨areaIndex (4,1,6), true, (72847/500000)⟩⟩, ⟨.polynomial 56, [6], ⟨areaIndex (3,4,1), false, (335231/500000)⟩⟩, ⟨.polynomial 57, [11], ⟨areaIndex (3,5,1), false, (672201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [189, 32, 242, 88, 233, 61, 57], ⟨areaIndex (1,6,9), true, (34597/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [187, 216, 38, 89, 69, 230, 12], ⟨areaIndex (3,4,6), true, (208117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [188, 217, 39, 90, 249, 53, 46], ⟨areaIndex (3,5,6), true, (96451/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,5,6), true, (96451/500000)⟩, ⟨areaIndex (3,4,6), true, (208117/1000000)⟩, ⟨areaIndex (1,6,9), true, (34597/200000)⟩, ⟨areaIndex (3,5,1), false, (672201/1000000)⟩, ⟨areaIndex (3,4,1), false, (335231/500000)⟩, ⟨areaIndex (4,1,6), true, (72847/500000)⟩, ⟨areaIndex (5,1,6), true, (88593/500000)⟩, ⟨areaIndex (0,2,8), true, (15213/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [189, 218, 40, 91, 70, 99, 28], ⟨areaIndex (3,6,7), true, (155511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [190, 219, 41, 92, 159, 27, 195], ⟨areaIndex (5,6,7), true, (21977/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [190, 3, 247, 251, 81, 64, 206], ⟨areaIndex (1,6,7), true, (125417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,3, true⟩, [91, 2, 84, 252, 196, 89], ⟨areaIndex (2,3,6), false, (48857/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [186, 13, 238, 59, 259, 58, 232], ⟨areaIndex (2,3,6), true, (24493/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [187, 200, 24, 163, 260, 59, 233], ⟨areaIndex (2,3,7), true, (2741/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [182, 8, 224, 228, 0, 68, 34], ⟨areaIndex (3,6,7), true, (157479/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [182, 214, 220, 56, 2, 42, 43], ⟨areaIndex (2,6,7), true, (110693/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,6,7), true, (110693/1000000)⟩, ⟨areaIndex (3,6,7), true, (157479/1000000)⟩, ⟨areaIndex (2,3,7), true, (2741/25000)⟩, ⟨areaIndex (2,3,6), true, (24493/250000)⟩, ⟨areaIndex (2,3,6), false, (48857/125000)⟩, ⟨areaIndex (1,6,7), true, (125417/1000000)⟩, ⟨areaIndex (5,6,7), true, (21977/200000)⟩, ⟨areaIndex (3,6,7), true, (155511/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [183, 215, 221, 57, 12, 11], ⟨areaIndex (3,1,7), false, (4461/8000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [184, 216, 222, 58, 21, 69, 207], ⟨areaIndex (1,7,9), true, (22807/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [185, 217, 223, 59, 51, 69, 92], ⟨areaIndex (6,7,9), true, (140833/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 16, 222, 12, 15], ⟨areaIndex (3,4,6), false, (53971/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [16, 17, 223, 13, 27, 15], ⟨areaIndex (3,5,6), false, (387419/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [17, 18, 224, 14, 188, 183], ⟨areaIndex (4,5,6), false, (471103/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [17, 20, 225, 14, 269, 36, 267], ⟨areaIndex (0,2,6), true, (134131/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [18, 21, 226, 15, 189, 220, 184], ⟨areaIndex (4,6,9), false, (30173/50000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,6,9), false, (30173/50000)⟩, ⟨areaIndex (0,2,6), true, (134131/1000000)⟩, ⟨areaIndex (4,5,6), false, (471103/1000000)⟩, ⟨areaIndex (3,5,6), false, (387419/1000000)⟩, ⟨areaIndex (3,4,6), false, (53971/125000)⟩, ⟨areaIndex (6,7,9), true, (140833/1000000)⟩, ⟨areaIndex (1,7,9), true, (22807/125000)⟩, ⟨areaIndex (3,1,7), false, (4461/8000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [189, 211, 45, 229, 60, 198], ⟨areaIndex (0,7,8), false, (69081/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [190, 212, 46, 230, 38, 256, 35], ⟨areaIndex (0,7,9), true, (96781/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [191, 213, 47, 231, 232, 28], ⟨areaIndex (5,1,7), true, (919/6250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [10, 16, 12, 230, 66, 217, 213], ⟨areaIndex (5,6,9), true, (52589/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [190, 1, 224, 227, 265, 75, 258], ⟨areaIndex (0,6,7), true, (104351/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [7, 19, 223, 228, 29, 37, 58], ⟨areaIndex (2,7,8), true, (33157/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [191, 12, 221, 226, 248, 39], ⟨areaIndex (2,4,7), true, (71883/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [192, 13, 222, 227, 239, 37], ⟨areaIndex (3,4,7), true, (36133/250000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,4,7), true, (36133/250000)⟩, ⟨areaIndex (2,4,7), true, (71883/500000)⟩, ⟨areaIndex (2,7,8), true, (33157/200000)⟩, ⟨areaIndex (0,6,7), true, (104351/1000000)⟩, ⟨areaIndex (5,6,9), true, (52589/500000)⟩, ⟨areaIndex (5,1,7), true, (919/6250)⟩, ⟨areaIndex (0,7,9), true, (96781/500000)⟩, ⟨areaIndex (0,7,8), false, (69081/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 13, 223, 226, 70, 262, 260], ⟨areaIndex (0,1,7), true, (101871/1000000)⟩⟩, ⟨.polynomial 59, [10, 4, 17], ⟨areaIndex (0,2,7), true, (13967/40000)⟩⟩, ⟨.polynomial 60, [11, 66, 244], ⟨areaIndex (0,2,9), true, (46517/125000)⟩⟩, ⟨.polynomial 60, [216, 12, 245], ⟨areaIndex (0,6,9), false, (67449/200000)⟩⟩, ⟨.polynomial 61, [277, 273, 29], ⟨areaIndex (0,3,4), true, (394117/1000000)⟩⟩, ⟨.polynomial 64, [54, 11, 228], ⟨areaIndex (0,4,9), true, (391913/1000000)⟩⟩, ⟨.polynomial 65, [9, 264, 62], ⟨areaIndex (0,7,8), true, (39233/125000)⟩⟩, ⟨.polynomial 66, [8, 61, 230], ⟨areaIndex (2,4,9), true, (197399/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,4,9), true, (197399/500000)⟩, ⟨areaIndex (0,7,8), true, (39233/125000)⟩, ⟨areaIndex (0,4,9), true, (391913/1000000)⟩, ⟨areaIndex (0,3,4), true, (394117/1000000)⟩, ⟨areaIndex (0,6,9), false, (67449/200000)⟩, ⟨areaIndex (0,2,9), true, (46517/125000)⟩, ⟨areaIndex (0,2,7), true, (13967/40000)⟩, ⟨areaIndex (0,1,7), true, (101871/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 96, [68, 254, 38], ⟨areaIndex (2,5,1), true, (375329/1000000)⟩⟩, ⟨.polynomial 67, [59, 11, 228], ⟨areaIndex (2,5,8), true, (352121/1000000)⟩⟩, ⟨.polynomial 68, [256, 252, 36], ⟨areaIndex (2,1,9), true, (71797/200000)⟩⟩, ⟨.polynomial 69, [11, 63, 234], ⟨areaIndex (3,4,9), true, (99879/250000)⟩⟩, ⟨.polynomial 97, [36, 247, 42], ⟨areaIndex (3,5,1), true, (28943/62500)⟩⟩, ⟨.polynomial 70, [248, 30, 34], ⟨areaIndex (3,1,7), true, (46987/125000)⟩⟩, ⟨.polynomial 71, [249, 79, 40], ⟨areaIndex (3,1,9), true, (11939/31250)⟩⟩, ⟨.polynomial 2, [243, 238, 29], ⟨areaIndex (4,1,9), true, (46057/125000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,1,9), true, (46057/125000)⟩, ⟨areaIndex (3,1,9), true, (11939/31250)⟩, ⟨areaIndex (3,1,7), true, (46987/125000)⟩, ⟨areaIndex (3,5,1), true, (28943/62500)⟩, ⟨areaIndex (3,4,9), true, (99879/250000)⟩, ⟨areaIndex (2,1,9), true, (71797/200000)⟩, ⟨areaIndex (2,5,8), true, (352121/1000000)⟩, ⟨areaIndex (2,5,1), true, (375329/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [242, 239, 29], ⟨areaIndex (4,6,9), true, (326833/1000000)⟩⟩, ⟨.polynomial 73, [22, 236, 65], ⟨areaIndex (5,1,8), true, (207783/500000)⟩⟩, ⟨.polynomial 74, [40, 237, 74], ⟨areaIndex (5,6,8), true, (159699/500000)⟩⟩, ⟨.polynomial 98, [288, 279, 13, 281, 15], ⟨areaIndex (0,4,1), true, (133721/1000000)⟩⟩, ⟨.polynomial 75, [202, 278, 284, 23, 27], ⟨areaIndex (0,5,6), true, (163847/1000000)⟩⟩, ⟨.polynomial 5, [300, 58, 295, 273, 230], ⟨areaIndex (2,3,5), true, (142323/1000000)⟩⟩, ⟨.polynomial 76, [278, 87, 41, 10, 34], ⟨areaIndex (2,3,9), true, (28913/250000)⟩⟩, ⟨.polynomial 78, [67, 252, 17, 253, 231], ⟨areaIndex (4,8,9), true, (98743/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (4,8,9), true, (98743/1000000)⟩, ⟨areaIndex (2,3,9), true, (28913/250000)⟩, ⟨areaIndex (2,3,5), true, (142323/1000000)⟩, ⟨areaIndex (0,5,6), true, (163847/1000000)⟩, ⟨areaIndex (0,4,1), true, (133721/1000000)⟩, ⟨areaIndex (5,6,8), true, (159699/500000)⟩, ⟨areaIndex (5,1,8), true, (207783/500000)⟩, ⟨areaIndex (4,6,9), true, (326833/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 6, [274, 247, 16, 252, 217], ⟨areaIndex (2,4,7), true, (72097/500000)⟩⟩, ⟨.polynomial 79, [265, 248, 13, 253, 218], ⟨areaIndex (3,4,7), true, (144997/1000000)⟩⟩, ⟨.polynomial 12, [13, 245, 263, 8, 223], ⟨areaIndex (5,1,7), true, (74677/500000)⟩⟩, ⟨.polynomial 13, [14, 245, 264, 249, 127], ⟨areaIndex (3,5,9), true, (1199/8000)⟩⟩, ⟨.polynomial 80, [95, 250, 13, 10, 55], ⟨areaIndex (1,8,9), true, (252507/1000000)⟩⟩, ⟨.polynomial 15, [60, 66, 293, 281, 230], ⟨areaIndex (0,3,8), true, (7267/50000)⟩⟩, ⟨.polynomial 81, [282, 12, 274, 67, 231], ⟨areaIndex (3,1,8), true, (12407/100000)⟩⟩, ⟨.polynomial 82, [20, 249, 85, 253, 220], ⟨areaIndex (2,5,9), true, (66619/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,5,9), true, (66619/500000)⟩, ⟨areaIndex (3,1,8), true, (12407/100000)⟩, ⟨areaIndex (0,3,8), true, (7267/50000)⟩, ⟨areaIndex (1,8,9), true, (252507/1000000)⟩, ⟨areaIndex (3,5,9), true, (1199/8000)⟩, ⟨areaIndex (5,1,7), true, (74677/500000)⟩, ⟨areaIndex (3,4,7), true, (144997/1000000)⟩, ⟨areaIndex (2,4,7), true, (72097/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 83, [51, 26, 274, 27, 9, 301, 248], ⟨areaIndex (3,6,9), true, (24871/200000)⟩⟩, ⟨.polynomial 99, [11, 291, 70, 42, 285, 12, 234], ⟨areaIndex (0,3,6), true, (93051/1000000)⟩⟩, ⟨.polynomial 84, [18, 0, 19, 303, 22, 296, 62], ⟨areaIndex (0,6,9), true, (159547/1000000)⟩⟩, ⟨.polynomial 85, [6, 304, 11, 297, 19, 293, 31], ⟨areaIndex (4,1,8), true, (49617/250000)⟩⟩, ⟨.polynomial 18, [40, 67, 278, 300, 4, 294, 241], ⟨areaIndex (2,5,6), true, (53309/500000)⟩⟩, ⟨.polynomial 100, [74, 314, 301, 292, 7, 28, 248], ⟨areaIndex (2,1,8), true, (183149/1000000)⟩⟩, ⟨.polynomial 19, [75, 47, 302, 57, 8, 1, 249], ⟨areaIndex (2,6,8), true, (157519/1000000)⟩⟩, ⟨.polynomial 20, [303, 281, 219, 48, 302, 0, 244], ⟨areaIndex (2,5,6), true, (53587/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,5,6), true, (53587/500000)⟩, ⟨areaIndex (2,6,8), true, (157519/1000000)⟩, ⟨areaIndex (2,1,8), true, (183149/1000000)⟩, ⟨areaIndex (2,5,6), true, (53309/500000)⟩, ⟨areaIndex (4,1,8), true, (49617/250000)⟩, ⟨areaIndex (0,6,9), true, (159547/1000000)⟩, ⟨areaIndex (0,3,6), true, (93051/1000000)⟩, ⟨areaIndex (3,6,9), true, (24871/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 86, [280, 282, 24, 59, 28, 286, 235], ⟨areaIndex (2,4,6), true, (167237/1000000)⟩⟩, ⟨.polynomial 22, [78, 38, 305, 18, 11, 9, 252], ⟨areaIndex (2,8,9), true, (277571/1000000)⟩⟩, ⟨.polynomial 24, [311, 0, 300, 34, 86, 284, 255], ⟨areaIndex (4,6,8), true, (166937/1000000)⟩⟩, ⟨.polynomial 25, [46, 1, 36, 285, 301, 97, 256], ⟨areaIndex (6,7,8), true, (64541/500000)⟩⟩, ⟨.polynomial 101, [321, 11, 304, 63, 41, 279, 244], ⟨areaIndex (0,3,6), true, (1511/15625)⟩⟩, ⟨.polynomial 30, [95, 9, 264, 295, 35, 273, 239], ⟨areaIndex (2,7,8), true, (17081/100000)⟩⟩, ⟨.polynomial 31, [96, 30, 264, 296, 14, 274, 240], ⟨areaIndex (2,7,9), true, (162599/1000000)⟩⟩, ⟨.polynomial 32, [284, 11, 266, 287, 84, 275, 241], ⟨areaIndex (3,7,8), true, (170287/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,7,8), true, (170287/1000000)⟩, ⟨areaIndex (2,7,9), true, (162599/1000000)⟩, ⟨areaIndex (2,7,8), true, (17081/100000)⟩, ⟨areaIndex (0,3,6), true, (1511/15625)⟩, ⟨areaIndex (6,7,8), true, (64541/500000)⟩, ⟨areaIndex (4,6,8), true, (166937/1000000)⟩, ⟨areaIndex (2,8,9), true, (277571/1000000)⟩, ⟨areaIndex (2,4,6), true, (167237/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 33, [285, 32, 266, 288, 20, 276, 242], ⟨areaIndex (3,7,9), true, (82601/500000)⟩⟩, ⟨.polynomial 88, [328, 30, 301, 28, 19, 9, 60], ⟨areaIndex (0,2,8), true, (156209/1000000)⟩⟩, ⟨.polynomial 89, [306, 23, 300, 287, 305, 281, 78], ⟨areaIndex (2,5,7), true, (96469/1000000)⟩⟩, ⟨.polynomial 34, [31, 270, 279, 315, 50, 281, 243], ⟨areaIndex (0,4,7), true, (105981/1000000)⟩⟩, ⟨.polynomial 35, [282, 51, 316, 280, 96, 25, 260], ⟨areaIndex (1,7,8), true, (36203/200000)⟩⟩, ⟨.polynomial 90, [43, 18, 317, 295, 3, 57, 268], ⟨areaIndex (6,8,9), true, (19877/100000)⟩⟩, ⟨.polynomial 91, [63, 33, 14], ⟨areaIndex (0,2,5), true, (12661/31250)⟩⟩, ⟨.polynomial 102, [10, 324, 80], ⟨areaIndex (0,3,4), true, (397821/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,4), true, (397821/1000000)⟩, ⟨areaIndex (0,2,5), true, (12661/31250)⟩, ⟨areaIndex (6,8,9), true, (19877/100000)⟩, ⟨areaIndex (1,7,8), true, (36203/200000)⟩, ⟨areaIndex (0,4,7), true, (105981/1000000)⟩, ⟨areaIndex (2,5,7), true, (96469/1000000)⟩, ⟨areaIndex (0,2,8), true, (156209/1000000)⟩, ⟨areaIndex (3,7,9), true, (82601/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 103, [11, 35, 80], ⟨areaIndex (0,3,5), true, (453453/1000000)⟩⟩, ⟨.polynomial 104, [12, 60, 74], ⟨areaIndex (0,3,7), true, (179267/500000)⟩⟩, ⟨.polynomial 38, [13, 23, 25], ⟨areaIndex (0,3,9), true, (190303/500000)⟩⟩, ⟨.polynomial 40, [328, 317, 16], ⟨areaIndex (0,4,8), true, (352937/1000000)⟩⟩, ⟨.polynomial 42, [63, 318, 16], ⟨areaIndex (0,7,8), true, (326433/1000000)⟩⟩, ⟨.polynomial 92, [319, 26, 7], ⟨areaIndex (0,8,9), true, (451317/1000000)⟩⟩, ⟨.polynomial 43, [37, 15, 285], ⟨areaIndex (2,4,9), true, (399793/1000000)⟩⟩, ⟨.polynomial 44, [12, 17, 282], ⟨areaIndex (2,5,8), true, (360279/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,5,8), true, (360279/1000000)⟩, ⟨areaIndex (2,4,9), true, (399793/1000000)⟩, ⟨areaIndex (0,8,9), true, (451317/1000000)⟩, ⟨areaIndex (0,7,8), true, (326433/1000000)⟩, ⟨areaIndex (0,4,8), true, (352937/1000000)⟩, ⟨areaIndex (0,3,9), true, (190303/500000)⟩, ⟨areaIndex (0,3,7), true, (179267/500000)⟩, ⟨areaIndex (0,3,5), true, (453453/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 46, [38, 301, 295], ⟨areaIndex (3,4,5), true, (330997/1000000)⟩⟩, ⟨.polynomial 47, [39, 16, 288], ⟨areaIndex (3,4,9), true, (403199/1000000)⟩⟩, ⟨.polynomial 48, [303, 18, 285], ⟨areaIndex (3,5,8), true, (356287/1000000)⟩⟩, ⟨.polynomial 49, [302, 34, 93], ⟨areaIndex (3,1,9), true, (19517/50000)⟩⟩, ⟨.polynomial 50, [299, 296, 41], ⟨areaIndex (4,5,1), true, (167677/500000)⟩⟩, ⟨.polynomial 52, [42, 288, 16], ⟨areaIndex (5,1,8), true, (423369/1000000)⟩⟩, ⟨.polynomial 53, [92, 289, 26], ⟨areaIndex (5,6,8), true, (331967/1000000)⟩⟩, ⟨.polynomial 54, [11, 287], ⟨areaIndex (2,4,8), true, (22977/200000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,4,8), true, (22977/200000)⟩, ⟨areaIndex (5,6,8), true, (331967/1000000)⟩, ⟨areaIndex (5,1,8), true, (423369/1000000)⟩, ⟨areaIndex (4,5,1), true, (167677/500000)⟩, ⟨areaIndex (3,1,9), true, (19517/50000)⟩, ⟨areaIndex (3,5,8), true, (356287/1000000)⟩, ⟨areaIndex (3,4,9), true, (403199/1000000)⟩, ⟨areaIndex (3,4,5), true, (330997/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 93, [70, 79], ⟨areaIndex (0,2,8), true, (80271/500000)⟩⟩, ⟨.polynomial 94, [4, 83], ⟨areaIndex (5,1,6), true, (180919/1000000)⟩⟩, ⟨.polynomial 95, [57, 267], ⟨areaIndex (4,1,6), true, (76057/500000)⟩⟩, ⟨.polynomial 105, [86, 95], ⟨areaIndex (2,3,5), false, (313481/500000)⟩⟩, ⟨.polynomial 56, [7], ⟨areaIndex (3,4,1), false, (332323/500000)⟩⟩, ⟨.polynomial 57, [12], ⟨areaIndex (3,5,1), false, (669003/1000000)⟩⟩, ⟨.polynomial 57, [65], ⟨areaIndex (3,4,5), false, (33557/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [295, 38, 348, 88, 339, 68, 63], ⟨areaIndex (1,6,9), true, (45599/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,6,9), true, (45599/250000)⟩, ⟨areaIndex (3,4,5), false, (33557/62500)⟩, ⟨areaIndex (3,5,1), false, (669003/1000000)⟩, ⟨areaIndex (3,4,1), false, (332323/500000)⟩, ⟨areaIndex (2,3,5), false, (313481/500000)⟩, ⟨areaIndex (4,1,6), true, (76057/500000)⟩, ⟨areaIndex (5,1,6), true, (180919/1000000)⟩, ⟨areaIndex (0,2,8), true, (80271/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [293, 322, 45, 89, 24, 336, 14], ⟨areaIndex (3,4,6), true, (27119/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [294, 323, 46, 90, 23, 99, 32], ⟨areaIndex (3,6,7), true, (81929/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [295, 324, 47, 91, 264, 31, 300], ⟨areaIndex (5,6,7), true, (5539/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [295, 2, 352, 38, 82, 69, 311], ⟨areaIndex (1,6,7), true, (129191/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,3, true⟩, [196, 2, 87, 39, 301, 194], ⟨areaIndex (2,3,6), false, (77411/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [291, 14, 343, 64, 364, 63, 337], ⟨areaIndex (2,3,6), true, (49131/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [292, 305, 25, 268, 365, 64, 338], ⟨areaIndex (2,3,7), true, (111471/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [287, 7, 329, 333, 65, 74, 59], ⟨areaIndex (3,5,6), true, (48933/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,5,6), true, (48933/250000)⟩, ⟨areaIndex (2,3,7), true, (111471/1000000)⟩, ⟨areaIndex (2,3,6), true, (49131/500000)⟩, ⟨areaIndex (2,3,6), false, (77411/200000)⟩, ⟨areaIndex (1,6,7), true, (129191/1000000)⟩, ⟨areaIndex (5,6,7), true, (5539/50000)⟩, ⟨areaIndex (3,6,7), true, (81929/500000)⟩, ⟨areaIndex (3,4,6), true, (27119/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [9, 319, 325, 62, 2, 47, 48], ⟨areaIndex (2,6,7), true, (14077/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [10, 320, 326, 63, 66, 26, 57], ⟨areaIndex (2,7,9), true, (84809/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 321, 327, 64, 13, 12], ⟨areaIndex (3,1,7), false, (552369/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [12, 322, 328, 65, 23, 75, 313], ⟨areaIndex (1,7,9), true, (38443/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [13, 323, 329, 66, 59, 75, 96], ⟨areaIndex (6,7,9), true, (146893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 18, 328, 12, 16], ⟨areaIndex (3,4,6), false, (104883/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [17, 19, 329, 13, 29, 16], ⟨areaIndex (3,5,6), false, (11749/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 20, 330, 14, 16, 289], ⟨areaIndex (4,5,6), false, (18723/40000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,5,6), false, (18723/40000)⟩, ⟨areaIndex (3,5,6), false, (11749/31250)⟩, ⟨areaIndex (3,4,6), false, (104883/250000)⟩, ⟨areaIndex (6,7,9), true, (146893/1000000)⟩, ⟨areaIndex (1,7,9), true, (38443/200000)⟩, ⟨areaIndex (3,1,7), false, (552369/1000000)⟩, ⟨areaIndex (2,7,9), true, (84809/500000)⟩, ⟨areaIndex (2,6,7), true, (14077/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [18, 22, 331, 8, 375, 41, 373], ⟨areaIndex (0,2,6), true, (136393/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [19, 23, 332, 9, 295, 326, 290], ⟨areaIndex (4,6,9), false, (37591/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [295, 317, 50, 335, 41, 362], ⟨areaIndex (0,5,7), true, (39009/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [296, 318, 51, 336, 69, 305], ⟨areaIndex (0,7,8), false, (110123/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [297, 319, 52, 337, 41, 363, 38], ⟨areaIndex (0,7,9), true, (101397/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,3, true⟩, [298, 320, 53, 338, 25, 304], ⟨areaIndex (2,3,7), false, (470521/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [299, 321, 54, 339, 89, 32], ⟨areaIndex (5,1,7), true, (150681/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [12, 19, 21, 338, 75, 325, 321], ⟨areaIndex (5,6,9), true, (53151/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,6,9), true, (53151/500000)⟩, ⟨areaIndex (5,1,7), true, (150681/1000000)⟩, ⟨areaIndex (2,3,7), false, (470521/1000000)⟩, ⟨areaIndex (0,7,9), true, (101397/500000)⟩, ⟨areaIndex (0,7,8), false, (110123/200000)⟩, ⟨areaIndex (0,5,7), true, (39009/200000)⟩, ⟨areaIndex (4,6,9), false, (37591/62500)⟩, ⟨areaIndex (0,2,6), true, (136393/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [298, 1, 332, 335, 373, 83, 366], ⟨areaIndex (0,6,7), true, (13131/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [9, 22, 331, 336, 33, 41, 66], ⟨areaIndex (2,7,8), true, (10757/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [299, 14, 329, 334, 356, 43], ⟨areaIndex (2,4,7), true, (36261/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [300, 15, 330, 335, 347, 41], ⟨areaIndex (3,4,7), true, (145623/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [10, 15, 331, 334, 88, 370, 368], ⟨areaIndex (0,1,7), true, (20589/200000)⟩⟩, ⟨.polynomial 60, [12, 74, 351], ⟨areaIndex (0,2,9), true, (19447/50000)⟩⟩, ⟨.polynomial 60, [323, 13, 352], ⟨areaIndex (0,6,9), false, (334983/1000000)⟩⟩, ⟨.polynomial 61, [66, 380, 30], ⟨areaIndex (0,3,4), true, (6354/15625)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,3,4), true, (6354/15625)⟩, ⟨areaIndex (0,6,9), false, (334983/1000000)⟩, ⟨areaIndex (0,2,9), true, (19447/50000)⟩, ⟨areaIndex (0,1,7), true, (20589/200000)⟩, ⟨areaIndex (3,4,7), true, (145623/1000000)⟩, ⟨areaIndex (2,4,7), true, (36261/250000)⟩, ⟨areaIndex (2,7,8), true, (10757/62500)⟩, ⟨areaIndex (0,6,7), true, (13131/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 106, [67, 91, 24], ⟨areaIndex (0,3,5), true, (456283/1000000)⟩⟩, ⟨.polynomial 64, [61, 12, 336], ⟨areaIndex (0,4,9), true, (16071/40000)⟩⟩, ⟨.polynomial 65, [9, 372, 70], ⟨areaIndex (0,7,8), true, (32713/100000)⟩⟩, ⟨.polynomial 66, [8, 25, 338], ⟨areaIndex (2,4,9), true, (203831/500000)⟩⟩, ⟨.polynomial 67, [65, 10, 335], ⟨areaIndex (2,5,8), true, (361581/1000000)⟩⟩, ⟨.polynomial 68, [363, 359, 37], ⟨areaIndex (2,1,9), true, (92099/250000)⟩⟩, ⟨.polynomial 107, [37, 353, 43], ⟨areaIndex (3,4,1), true, (231033/500000)⟩⟩, ⟨.polynomial 69, [11, 70, 342], ⟨areaIndex (3,4,9), true, (16153/40000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,4,9), true, (16153/40000)⟩, ⟨areaIndex (3,4,1), true, (231033/500000)⟩, ⟨areaIndex (2,1,9), true, (92099/250000)⟩, ⟨areaIndex (2,5,8), true, (361581/1000000)⟩, ⟨areaIndex (2,4,9), true, (203831/500000)⟩, ⟨areaIndex (0,7,8), true, (32713/100000)⟩, ⟨areaIndex (0,4,9), true, (16071/40000)⟩, ⟨areaIndex (0,3,5), true, (456283/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 97, [32, 355, 46], ⟨areaIndex (3,5,1), true, (469651/1000000)⟩⟩, ⟨.polynomial 70, [356, 39, 37], ⟨areaIndex (3,1,7), true, (386049/1000000)⟩⟩, ⟨.polynomial 71, [357, 89, 42], ⟨areaIndex (3,1,9), true, (399751/1000000)⟩⟩, ⟨.polynomial 2, [351, 346, 31], ⟨areaIndex (4,1,9), true, (75643/200000)⟩⟩, ⟨.polynomial 72, [350, 347, 31], ⟨areaIndex (4,6,9), true, (332893/1000000)⟩⟩, ⟨.polynomial 73, [22, 344, 72], ⟨areaIndex (5,1,8), true, (53087/125000)⟩⟩, ⟨.polynomial 74, [43, 345, 82], ⟨areaIndex (5,6,8), true, (166431/500000)⟩⟩, ⟨.polynomial 98, [396, 387, 13, 389, 16], ⟨areaIndex (0,4,1), true, (68681/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,4,1), true, (68681/500000)⟩, ⟨areaIndex (5,6,8), true, (166431/500000)⟩, ⟨areaIndex (5,1,8), true, (53087/125000)⟩, ⟨areaIndex (4,6,9), true, (332893/1000000)⟩, ⟨areaIndex (4,1,9), true, (75643/200000)⟩, ⟨areaIndex (3,1,9), true, (399751/1000000)⟩, ⟨areaIndex (3,1,7), true, (386049/1000000)⟩, ⟨areaIndex (3,5,1), true, (469651/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 75, [29, 386, 392, 23, 28], ⟨areaIndex (0,5,6), true, (82673/500000)⟩⟩, ⟨.polynomial 5, [408, 62, 16, 381, 338], ⟨areaIndex (2,3,5), true, (72041/500000)⟩⟩, ⟨.polynomial 76, [386, 97, 44, 10, 36], ⟨areaIndex (2,3,9), true, (122149/1000000)⟩⟩, ⟨.polynomial 78, [71, 360, 17, 361, 339], ⟨areaIndex (4,8,9), true, (50861/500000)⟩⟩, ⟨.polynomial 6, [382, 355, 16, 360, 325], ⟨areaIndex (2,4,7), true, (73191/500000)⟩⟩, ⟨.polynomial 79, [14, 356, 13, 361, 326], ⟨areaIndex (3,4,7), true, (589/4000)⟩⟩, ⟨.polynomial 9, [21, 353, 398, 371, 331], ⟨areaIndex (0,5,7), true, (97763/500000)⟩⟩, ⟨.polynomial 12, [14, 354, 372, 9, 332], ⟨areaIndex (5,1,7), true, (76011/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (5,1,7), true, (76011/500000)⟩, ⟨areaIndex (0,5,7), true, (97763/500000)⟩, ⟨areaIndex (3,4,7), true, (589/4000)⟩, ⟨areaIndex (2,4,7), true, (73191/500000)⟩, ⟨areaIndex (4,8,9), true, (50861/500000)⟩, ⟨areaIndex (2,3,9), true, (122149/1000000)⟩, ⟨areaIndex (2,3,5), true, (72041/500000)⟩, ⟨areaIndex (0,5,6), true, (82673/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 13, [15, 354, 373, 358, 236], ⟨areaIndex (3,5,9), true, (37911/250000)⟩⟩, ⟨.polynomial 80, [106, 359, 14, 11, 59], ⟨areaIndex (1,8,9), true, (33877/125000)⟩⟩, ⟨.polynomial 15, [65, 71, 402, 390, 339], ⟨areaIndex (0,3,8), true, (18783/125000)⟩⟩, ⟨.polynomial 81, [391, 13, 101, 72, 340], ⟨areaIndex (3,1,8), true, (129293/1000000)⟩⟩, ⟨.polynomial 82, [22, 358, 50, 362, 329], ⟨areaIndex (2,5,9), true, (138649/1000000)⟩⟩, ⟨.polynomial 83, [55, 27, 383, 29, 10, 410, 357], ⟨areaIndex (3,6,9), true, (128489/1000000)⟩⟩, ⟨.polynomial 84, [18, 97, 19, 411, 22, 404, 65], ⟨areaIndex (0,6,9), true, (41867/250000)⟩⟩, ⟨.polynomial 85, [5, 412, 11, 405, 19, 401, 32], ⟨areaIndex (4,1,8), true, (52121/250000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (4,1,8), true, (52121/250000)⟩, ⟨areaIndex (0,6,9), true, (41867/250000)⟩, ⟨areaIndex (3,6,9), true, (128489/1000000)⟩, ⟨areaIndex (2,5,9), true, (138649/1000000)⟩, ⟨areaIndex (3,1,8), true, (129293/1000000)⟩, ⟨areaIndex (0,3,8), true, (18783/125000)⟩, ⟨areaIndex (1,8,9), true, (33877/125000)⟩, ⟨areaIndex (3,5,9), true, (37911/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 18, [40, 71, 386, 408, 3, 402, 349], ⟨areaIndex (2,5,6), true, (108417/1000000)⟩⟩, ⟨.polynomial 19, [78, 48, 409, 59, 6, 0, 356], ⟨areaIndex (2,6,8), true, (80377/500000)⟩⟩, ⟨.polynomial 86, [27, 388, 22, 60, 26, 392, 341], ⟨areaIndex (2,4,6), true, (21321/125000)⟩⟩, ⟨.polynomial 22, [80, 37, 411, 16, 8, 6, 358], ⟨areaIndex (2,8,9), true, (73739/250000)⟩⟩, ⟨.polynomial 24, [417, 0, 406, 32, 88, 390, 361], ⟨areaIndex (4,6,8), true, (86969/500000)⟩⟩, ⟨.polynomial 25, [44, 1, 34, 391, 407, 59, 362], ⟨areaIndex (6,7,8), true, (34189/250000)⟩⟩, ⟨.polynomial 101, [427, 8, 410, 64, 40, 385, 350], ⟨areaIndex (0,3,6), true, (100157/1000000)⟩⟩, ⟨.polynomial 30, [100, 7, 370, 401, 34, 379, 345], ⟨areaIndex (2,7,8), true, (87661/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,7,8), true, (87661/500000)⟩, ⟨areaIndex (0,3,6), true, (100157/1000000)⟩, ⟨areaIndex (6,7,8), true, (34189/250000)⟩, ⟨areaIndex (4,6,8), true, (86969/500000)⟩, ⟨areaIndex (2,8,9), true, (73739/250000)⟩, ⟨areaIndex (2,4,6), true, (21321/125000)⟩, ⟨areaIndex (2,6,8), true, (80377/500000)⟩, ⟨areaIndex (2,5,6), true, (108417/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 32, [389, 8, 371, 33, 85, 380, 346], ⟨areaIndex (3,7,8), true, (8731/50000)⟩⟩, ⟨.polynomial 33, [390, 29, 371, 34, 16, 381, 347], ⟨areaIndex (3,7,9), true, (168683/1000000)⟩⟩, ⟨.polynomial 88, [433, 27, 406, 25, 15, 9, 59], ⟨areaIndex (0,2,8), true, (20821/125000)⟩⟩, ⟨.polynomial 89, [411, 19, 405, 392, 410, 386, 78], ⟨areaIndex (2,5,7), true, (97687/1000000)⟩⟩, ⟨.polynomial 34, [28, 375, 384, 420, 47, 386, 348], ⟨areaIndex (0,4,7), true, (53259/500000)⟩⟩, ⟨.polynomial 35, [387, 48, 421, 385, 97, 21, 365], ⟨areaIndex (1,7,8), true, (92587/500000)⟩⟩, ⟨.polynomial 90, [41, 15, 422, 400, 3, 54, 373], ⟨areaIndex (6,8,9), true, (206959/1000000)⟩⟩, ⟨.polynomial 91, [62, 30, 14], ⟨areaIndex (0,2,5), true, (102539/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,2,5), true, (102539/250000)⟩, ⟨areaIndex (6,8,9), true, (206959/1000000)⟩, ⟨areaIndex (1,7,8), true, (92587/500000)⟩, ⟨areaIndex (0,4,7), true, (53259/500000)⟩, ⟨areaIndex (2,5,7), true, (97687/1000000)⟩, ⟨areaIndex (0,2,8), true, (20821/125000)⟩, ⟨areaIndex (3,7,9), true, (168683/1000000)⟩, ⟨areaIndex (3,7,8), true, (8731/50000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 102, [9, 429, 79], ⟨areaIndex (0,3,4), true, (410109/1000000)⟩⟩, ⟨.polynomial 103, [10, 32, 73], ⟨areaIndex (0,3,5), true, (92247/200000)⟩⟩, ⟨.polynomial 104, [11, 57, 80], ⟨areaIndex (0,3,7), true, (369063/1000000)⟩⟩, ⟨.polynomial 38, [12, 20, 21], ⟨areaIndex (0,3,9), true, (198057/500000)⟩⟩, ⟨.polynomial 40, [433, 422, 15], ⟨areaIndex (0,4,8), true, (179969/500000)⟩⟩, ⟨.polynomial 42, [60, 423, 15], ⟨areaIndex (0,7,8), true, (83701/250000)⟩⟩, ⟨.polynomial 92, [424, 23, 7], ⟨areaIndex (0,8,9), true, (467427/1000000)⟩⟩, ⟨.polynomial 43, [34, 77, 390], ⟨areaIndex (2,4,9), true, (409/1000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,4,9), true, (409/1000)⟩, ⟨areaIndex (0,8,9), true, (467427/1000000)⟩, ⟨areaIndex (0,7,8), true, (83701/250000)⟩, ⟨areaIndex (0,4,8), true, (179969/500000)⟩, ⟨areaIndex (0,3,9), true, (198057/500000)⟩, ⟨areaIndex (0,3,7), true, (369063/1000000)⟩, ⟨areaIndex (0,3,5), true, (92247/200000)⟩, ⟨areaIndex (0,3,4), true, (410109/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 44, [12, 16, 387], ⟨areaIndex (2,5,8), true, (366009/1000000)⟩⟩, ⟨.polynomial 46, [35, 406, 400], ⟨areaIndex (3,4,5), true, (1333/4000)⟩⟩, ⟨.polynomial 47, [36, 16, 393], ⟨areaIndex (3,4,9), true, (408933/1000000)⟩⟩, ⟨.polynomial 48, [408, 18, 390], ⟨areaIndex (3,5,8), true, (18031/50000)⟩⟩, ⟨.polynomial 49, [407, 30, 92], ⟨areaIndex (3,1,9), true, (80777/200000)⟩⟩, ⟨.polynomial 50, [404, 401, 37], ⟨areaIndex (4,5,1), true, (169011/500000)⟩⟩, ⟨.polynomial 52, [38, 393, 16], ⟨areaIndex (5,1,8), true, (107549/250000)⟩⟩, ⟨.polynomial 53, [92, 394, 25], ⟨areaIndex (5,6,8), true, (42567/125000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (5,6,8), true, (42567/125000)⟩, ⟨areaIndex (5,1,8), true, (107549/250000)⟩, ⟨areaIndex (4,5,1), true, (169011/500000)⟩, ⟨areaIndex (3,1,9), true, (80777/200000)⟩, ⟨areaIndex (3,5,8), true, (18031/50000)⟩, ⟨areaIndex (3,4,9), true, (408933/1000000)⟩, ⟨areaIndex (3,4,5), true, (1333/4000)⟩, ⟨areaIndex (2,5,8), true, (366009/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 54, [11, 392], ⟨areaIndex (2,4,8), true, (29291/250000)⟩⟩, ⟨.polynomial 94, [3, 81], ⟨areaIndex (5,1,6), true, (183359/1000000)⟩⟩, ⟨.polynomial 95, [53, 371], ⟨areaIndex (4,1,6), true, (77467/500000)⟩⟩, ⟨.polynomial 105, [84, 94], ⟨areaIndex (2,3,5), false, (302397/500000)⟩⟩, ⟨.polynomial 56, [6], ⟨areaIndex (3,4,1), false, (330989/500000)⟩⟩, ⟨.polynomial 56, [62], ⟨areaIndex (4,5,1), false, (268967/500000)⟩⟩, ⟨.polynomial 57, [12], ⟨areaIndex (3,5,1), false, (2667/4000)⟩⟩, ⟨.polynomial 57, [62], ⟨areaIndex (3,4,5), false, (530349/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,4,5), false, (530349/1000000)⟩, ⟨areaIndex (3,5,1), false, (2667/4000)⟩, ⟨areaIndex (4,5,1), false, (268967/500000)⟩, ⟨areaIndex (3,4,1), false, (330989/500000)⟩, ⟨areaIndex (2,3,5), false, (302397/500000)⟩, ⟨areaIndex (4,1,6), true, (77467/500000)⟩, ⟨areaIndex (5,1,6), true, (183359/1000000)⟩, ⟨areaIndex (2,4,8), true, (29291/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [400, 37, 453, 87, 444, 66, 60], ⟨areaIndex (1,6,9), true, (186497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 2,3, true⟩, [309, 96, 80, 88, 402, 83], ⟨areaIndex (2,3,6), false, (366887/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [399, 428, 43, 89, 25, 442, 15], ⟨areaIndex (3,4,6), true, (110803/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [400, 429, 44, 90, 24, 100, 33], ⟨areaIndex (3,6,7), true, (2621/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [401, 430, 45, 91, 53, 32, 406], ⟨areaIndex (5,6,7), true, (22257/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [401, 2, 458, 38, 80, 67, 417], ⟨areaIndex (1,6,7), true, (130759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [396, 14, 448, 61, 469, 60, 442], ⟨areaIndex (2,3,6), true, (1969/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, true⟩, [397, 410, 25, 56, 406, 405], ⟨areaIndex (0,2,7), false, (145791/250000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,2,7), false, (145791/250000)⟩, ⟨areaIndex (2,3,6), true, (1969/20000)⟩, ⟨areaIndex (1,6,7), true, (130759/1000000)⟩, ⟨areaIndex (5,6,7), true, (22257/200000)⟩, ⟨areaIndex (3,6,7), true, (2621/15625)⟩, ⟨areaIndex (3,4,6), true, (110803/500000)⟩, ⟨areaIndex (2,3,6), false, (366887/1000000)⟩, ⟨areaIndex (1,6,9), true, (186497/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [398, 411, 26, 57, 471, 62, 444], ⟨areaIndex (2,3,7), true, (5631/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [93, 43, 451, 88, 58, 457], ⟨areaIndex (0,5,6), true, (41357/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [394, 9, 436, 440, 64, 73, 57], ⟨areaIndex (3,5,6), true, (99137/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [11, 426, 432, 61, 4, 48, 50], ⟨areaIndex (2,6,7), true, (113863/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [12, 427, 433, 62, 65, 28, 55], ⟨areaIndex (2,7,9), true, (177031/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [13, 428, 434, 63, 16, 14], ⟨areaIndex (3,1,7), false, (109799/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [14, 429, 435, 64, 25, 74, 420], ⟨areaIndex (1,7,9), true, (197529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [15, 430, 436, 65, 57, 74, 95], ⟨areaIndex (6,7,9), true, (74963/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (6,7,9), true, (74963/500000)⟩, ⟨areaIndex (1,7,9), true, (197529/1000000)⟩, ⟨areaIndex (3,1,7), false, (109799/200000)⟩, ⟨areaIndex (2,7,9), true, (177031/1000000)⟩, ⟨areaIndex (2,6,7), true, (113863/1000000)⟩, ⟨areaIndex (3,5,6), true, (99137/500000)⟩, ⟨areaIndex (0,5,6), true, (41357/250000)⟩, ⟨areaIndex (2,3,7), true, (5631/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [19, 21, 435, 13, 19], ⟨areaIndex (3,4,6), false, (103511/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [20, 22, 436, 14, 31, 18], ⟨areaIndex (3,5,6), false, (92553/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [21, 23, 437, 15, 18, 20], ⟨areaIndex (4,5,6), false, (230293/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [20, 25, 438, 8, 482, 43, 480], ⟨areaIndex (0,2,6), true, (137237/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [21, 26, 439, 9, 402, 433, 397], ⟨areaIndex (4,6,9), false, (37489/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [402, 424, 52, 442, 43, 469], ⟨areaIndex (0,5,7), true, (12273/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [403, 425, 53, 443, 67, 412], ⟨areaIndex (0,7,8), false, (274889/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [404, 426, 54, 444, 43, 470, 40], ⟨areaIndex (0,7,9), true, (208169/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,7,9), true, (208169/1000000)⟩, ⟨areaIndex (0,7,8), false, (274889/500000)⟩, ⟨areaIndex (0,5,7), true, (12273/62500)⟩, ⟨areaIndex (4,6,9), false, (37489/62500)⟩, ⟨areaIndex (0,2,6), true, (137237/1000000)⟩, ⟨areaIndex (4,5,6), false, (230293/500000)⟩, ⟨areaIndex (3,5,6), false, (92553/250000)⟩, ⟨areaIndex (3,4,6), false, (103511/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,3, true⟩, [405, 427, 55, 445, 28, 411], ⟨areaIndex (2,3,7), false, (455889/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [406, 428, 56, 446, 88, 34], ⟨areaIndex (5,1,7), true, (152957/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [12, 20, 22, 445, 73, 432, 428], ⟨areaIndex (5,6,9), true, (106967/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [8, 22, 437, 442, 34, 42, 65], ⟨areaIndex (2,7,8), true, (176211/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [405, 13, 435, 440, 481, 474, 69], ⟨areaIndex (0,6,7), true, (105663/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [406, 14, 436, 441, 463, 45], ⟨areaIndex (2,4,7), true, (14661/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [407, 15, 437, 442, 95, 43], ⟨areaIndex (3,4,7), true, (148119/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [408, 16, 438, 443, 33, 437], ⟨areaIndex (5,1,7), false, (339161/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (5,1,7), false, (339161/1000000)⟩, ⟨areaIndex (3,4,7), true, (148119/1000000)⟩, ⟨areaIndex (2,4,7), true, (14661/100000)⟩, ⟨areaIndex (0,6,7), true, (105663/1000000)⟩, ⟨areaIndex (2,7,8), true, (176211/1000000)⟩, ⟨areaIndex (5,6,9), true, (106967/1000000)⟩, ⟨areaIndex (5,1,7), true, (152957/1000000)⟩, ⟨areaIndex (2,3,7), false, (455889/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 16, 439, 442, 88, 478, 476], ⟨areaIndex (0,1,7), true, (13011/125000)⟩⟩, ⟨.polynomial 59, [13, 4, 21], ⟨areaIndex (0,2,7), true, (356763/1000000)⟩⟩, ⟨.polynomial 60, [14, 75, 460], ⟨areaIndex (0,2,9), true, (79541/200000)⟩⟩, ⟨.polynomial 60, [432, 15, 461], ⟨areaIndex (0,6,9), false, (334139/1000000)⟩⟩, ⟨.polynomial 61, [69, 489, 33], ⟨areaIndex (0,3,4), true, (414763/1000000)⟩⟩, ⟨.polynomial 106, [70, 27, 26], ⟨areaIndex (0,3,5), true, (463859/1000000)⟩⟩, ⟨.polynomial 64, [65, 14, 445], ⟨areaIndex (0,4,9), true, (407687/1000000)⟩⟩, ⟨.polynomial 65, [10, 481, 73], ⟨areaIndex (0,7,8), true, (335419/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,7,8), true, (335419/1000000)⟩, ⟨areaIndex (0,4,9), true, (407687/1000000)⟩, ⟨areaIndex (0,3,5), true, (463859/1000000)⟩, ⟨areaIndex (0,3,4), true, (414763/1000000)⟩, ⟨areaIndex (0,6,9), false, (334139/1000000)⟩, ⟨areaIndex (0,2,9), true, (79541/200000)⟩, ⟨areaIndex (0,2,7), true, (356763/1000000)⟩, ⟨areaIndex (0,1,7), true, (13011/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 66, [10, 27, 447], ⟨areaIndex (2,4,9), true, (416641/1000000)⟩⟩, ⟨.polynomial 67, [69, 13, 444], ⟨areaIndex (2,5,8), true, (183449/500000)⟩⟩, ⟨.polynomial 68, [472, 468, 41], ⟨areaIndex (2,1,9), true, (372497/1000000)⟩⟩, ⟨.polynomial 0, [12, 464, 458], ⟨areaIndex (3,4,5), true, (334119/1000000)⟩⟩, ⟨.polynomial 107, [41, 463, 49], ⟨areaIndex (3,4,1), true, (23477/50000)⟩⟩, ⟨.polynomial 69, [14, 75, 452], ⟨areaIndex (3,4,9), true, (204901/500000)⟩⟩, ⟨.polynomial 97, [35, 465, 52], ⟨areaIndex (3,5,1), true, (474633/1000000)⟩⟩, ⟨.polynomial 70, [466, 43, 41], ⟨areaIndex (3,1,7), true, (391503/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,1,7), true, (391503/1000000)⟩, ⟨areaIndex (3,5,1), true, (474633/1000000)⟩, ⟨areaIndex (3,4,9), true, (204901/500000)⟩, ⟨areaIndex (3,4,1), true, (23477/50000)⟩, ⟨areaIndex (3,4,5), true, (334119/1000000)⟩, ⟨areaIndex (2,1,9), true, (372497/1000000)⟩, ⟨areaIndex (2,5,8), true, (183449/500000)⟩, ⟨areaIndex (2,4,9), true, (416641/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 71, [467, 90, 47], ⟨areaIndex (3,1,9), true, (203993/500000)⟩⟩, ⟨.polynomial 1, [464, 461, 23], ⟨areaIndex (4,5,1), true, (338957/1000000)⟩⟩, ⟨.polynomial 2, [462, 457, 35], ⟨areaIndex (4,1,9), true, (383529/1000000)⟩⟩, ⟨.polynomial 72, [461, 458, 35], ⟨areaIndex (4,6,9), true, (167963/500000)⟩⟩, ⟨.polynomial 73, [26, 455, 78], ⟨areaIndex (5,1,8), true, (431131/1000000)⟩⟩, ⟨.polynomial 74, [48, 456, 87], ⟨areaIndex (5,6,8), true, (341041/1000000)⟩⟩, ⟨.polynomial 98, [507, 498, 15, 500, 18], ⟨areaIndex (0,4,1), true, (69677/500000)⟩⟩, ⟨.polynomial 75, [33, 497, 503, 26, 32], ⟨areaIndex (0,5,6), true, (83299/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,5,6), true, (83299/500000)⟩, ⟨areaIndex (0,4,1), true, (69677/500000)⟩, ⟨areaIndex (5,6,8), true, (341041/1000000)⟩, ⟨areaIndex (5,1,8), true, (431131/1000000)⟩, ⟨areaIndex (4,6,9), true, (167963/500000)⟩, ⟨areaIndex (4,1,9), true, (383529/1000000)⟩, ⟨areaIndex (4,5,1), true, (338957/1000000)⟩, ⟨areaIndex (3,1,9), true, (203993/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 5, [519, 68, 18, 492, 449], ⟨areaIndex (2,3,5), true, (73097/500000)⟩⟩, ⟨.polynomial 76, [497, 99, 50, 11, 40], ⟨areaIndex (2,3,9), true, (126301/1000000)⟩⟩, ⟨.polynomial 78, [77, 471, 19, 472, 450], ⟨areaIndex (4,8,9), true, (51731/500000)⟩⟩, ⟨.polynomial 6, [493, 466, 18, 471, 436], ⟨areaIndex (2,4,7), true, (147909/1000000)⟩⟩, ⟨.polynomial 79, [15, 467, 14, 472, 437], ⟨areaIndex (3,4,7), true, (74769/500000)⟩⟩, ⟨.polynomial 9, [23, 464, 509, 482, 442], ⟨areaIndex (0,5,7), true, (98407/500000)⟩⟩, ⟨.polynomial 12, [15, 465, 483, 9, 443], ⟨areaIndex (5,1,7), true, (153963/1000000)⟩⟩, ⟨.polynomial 13, [16, 465, 484, 469, 31], ⟨areaIndex (3,5,9), true, (2432/15625)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (3,5,9), true, (2432/15625)⟩, ⟨areaIndex (5,1,7), true, (153963/1000000)⟩, ⟨areaIndex (0,5,7), true, (98407/500000)⟩, ⟨areaIndex (3,4,7), true, (74769/500000)⟩, ⟨areaIndex (2,4,7), true, (147909/1000000)⟩, ⟨areaIndex (4,8,9), true, (51731/500000)⟩, ⟨areaIndex (2,3,9), true, (126301/1000000)⟩, ⟨areaIndex (2,3,5), true, (73097/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 80, [108, 470, 15, 11, 65], ⟨areaIndex (1,8,9), true, (70461/250000)⟩⟩, ⟨.polynomial 15, [94, 77, 513, 501, 450], ⟨areaIndex (0,3,8), true, (30761/200000)⟩⟩, ⟨.polynomial 82, [23, 468, 53, 472, 439], ⟨areaIndex (2,5,9), true, (8851/62500)⟩⟩, ⟨.polynomial 83, [60, 28, 493, 30, 9, 520, 467], ⟨areaIndex (3,6,9), true, (26219/200000)⟩⟩, ⟨.polynomial 84, [17, 101, 19, 521, 22, 514, 71], ⟨areaIndex (0,6,9), true, (172917/1000000)⟩⟩, ⟨.polynomial 85, [4, 522, 10, 515, 18, 511, 33], ⟨areaIndex (4,1,8), true, (213987/1000000)⟩⟩, ⟨.polynomial 18, [43, 99, 496, 518, 3, 512, 459], ⟨areaIndex (2,5,6), true, (27399/250000)⟩⟩, ⟨.polynomial 108, [27, 501, 21, 64, 26, 0, 72], ⟨areaIndex (2,4,6), true, (21729/125000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,4,6), true, (21729/125000)⟩, ⟨areaIndex (2,5,6), true, (27399/250000)⟩, ⟨areaIndex (4,1,8), true, (213987/1000000)⟩, ⟨areaIndex (0,6,9), true, (172917/1000000)⟩, ⟨areaIndex (3,6,9), true, (26219/200000)⟩, ⟨areaIndex (2,5,9), true, (8851/62500)⟩, ⟨areaIndex (0,3,8), true, (30761/200000)⟩, ⟨areaIndex (1,8,9), true, (70461/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 22, [84, 37, 520, 14, 6, 5, 467], ⟨areaIndex (2,8,9), true, (61087/200000)⟩⟩, ⟨.polynomial 24, [526, 0, 515, 32, 92, 499, 470], ⟨areaIndex (4,6,8), true, (89149/500000)⟩⟩, ⟨.polynomial 25, [45, 1, 34, 500, 516, 61, 471], ⟨areaIndex (6,7,8), true, (141627/1000000)⟩⟩, ⟨.polynomial 101, [536, 7, 519, 68, 40, 494, 459], ⟨areaIndex (0,3,6), true, (51019/500000)⟩⟩, ⟨.polynomial 30, [104, 6, 479, 510, 34, 488, 78], ⟨areaIndex (2,7,8), true, (180627/1000000)⟩⟩, ⟨.polynomial 32, [498, 7, 480, 32, 89, 489, 79], ⟨areaIndex (3,7,8), true, (36103/200000)⟩⟩, ⟨.polynomial 33, [499, 27, 480, 33, 14, 490, 80], ⟨areaIndex (3,7,9), true, (17439/100000)⟩⟩, ⟨.polynomial 88, [542, 25, 515, 23, 13, 8, 61], ⟨areaIndex (0,2,8), true, (86527/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,2,8), true, (86527/500000)⟩, ⟨areaIndex (3,7,9), true, (17439/100000)⟩, ⟨areaIndex (3,7,8), true, (36103/200000)⟩, ⟨areaIndex (2,7,8), true, (180627/1000000)⟩, ⟨areaIndex (0,3,6), true, (51019/500000)⟩, ⟨areaIndex (6,7,8), true, (141627/1000000)⟩, ⟨areaIndex (4,6,8), true, (89149/500000)⟩, ⟨areaIndex (2,8,9), true, (61087/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 89, [520, 17, 514, 501, 519, 495, 83], ⟨areaIndex (2,5,7), true, (98353/1000000)⟩⟩, ⟨.polynomial 34, [26, 484, 493, 529, 48, 495, 457], ⟨areaIndex (0,4,7), true, (171/1600)⟩⟩, ⟨.polynomial 35, [496, 49, 530, 494, 101, 19, 474], ⟨areaIndex (1,7,8), true, (187883/1000000)⟩⟩, ⟨.polynomial 90, [41, 14, 531, 509, 3, 56, 482], ⟨areaIndex (6,8,9), true, (26539/125000)⟩⟩, ⟨.polynomial 102, [8, 537, 81], ⟨areaIndex (0,3,4), true, (104161/250000)⟩⟩, ⟨.polynomial 103, [9, 29, 74], ⟨areaIndex (0,3,5), true, (46691/100000)⟩⟩, ⟨.polynomial 104, [10, 57, 82], ⟨areaIndex (0,3,7), true, (75089/200000)⟩⟩, ⟨.polynomial 38, [11, 18, 19], ⟨areaIndex (0,3,9), true, (8121/20000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,3,9), true, (8121/20000)⟩, ⟨areaIndex (0,3,7), true, (75089/200000)⟩, ⟨areaIndex (0,3,5), true, (46691/100000)⟩, ⟨areaIndex (0,3,4), true, (104161/250000)⟩, ⟨areaIndex (6,8,9), true, (26539/125000)⟩, ⟨areaIndex (1,7,8), true, (187883/1000000)⟩, ⟨areaIndex (0,4,7), true, (171/1600)⟩, ⟨areaIndex (2,5,7), true, (98353/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 40, [541, 530, 14], ⟨areaIndex (0,4,8), true, (182149/500000)⟩⟩, ⟨.polynomial 42, [60, 531, 14], ⟨areaIndex (0,7,8), true, (34029/100000)⟩⟩, ⟨.polynomial 92, [532, 21, 6], ⟨areaIndex (0,8,9), true, (478229/1000000)⟩⟩, ⟨.polynomial 43, [31, 78, 498], ⟨areaIndex (2,4,9), true, (20897/50000)⟩⟩, ⟨.polynomial 44, [11, 15, 495], ⟨areaIndex (2,5,8), true, (18599/50000)⟩⟩, ⟨.polynomial 46, [32, 514, 508], ⟨areaIndex (3,4,5), true, (167769/500000)⟩⟩, ⟨.polynomial 47, [33, 15, 501], ⟨areaIndex (3,4,9), true, (13029/31250)⟩⟩, ⟨.polynomial 48, [516, 17, 498], ⟨areaIndex (3,5,8), true, (73303/200000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (3,5,8), true, (73303/200000)⟩, ⟨areaIndex (3,4,9), true, (13029/31250)⟩, ⟨areaIndex (3,4,5), true, (167769/500000)⟩, ⟨areaIndex (2,5,8), true, (18599/50000)⟩, ⟨areaIndex (2,4,9), true, (20897/50000)⟩, ⟨areaIndex (0,8,9), true, (478229/1000000)⟩, ⟨areaIndex (0,7,8), true, (34029/100000)⟩, ⟨areaIndex (0,4,8), true, (182149/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 49, [515, 28, 95], ⟨areaIndex (3,1,9), true, (12831/31250)⟩⟩, ⟨.polynomial 50, [512, 509, 34], ⟨areaIndex (4,5,1), true, (339963/1000000)⟩⟩, ⟨.polynomial 52, [35, 501, 15], ⟨areaIndex (5,1,8), true, (217423/500000)⟩⟩, ⟨.polynomial 53, [94, 502, 24], ⟨areaIndex (5,6,8), true, (43239/125000)⟩⟩, ⟨.polynomial 94, [2, 81], ⟨areaIndex (5,1,6), true, (186901/1000000)⟩⟩, ⟨.polynomial 95, [49, 478], ⟨areaIndex (4,1,6), true, (78173/500000)⟩⟩, ⟨.polynomial 105, [84, 100], ⟨areaIndex (2,3,5), false, (577229/1000000)⟩⟩, ⟨.polynomial 56, [5], ⟨areaIndex (3,4,1), false, (660037/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (3,4,1), false, (660037/1000000)⟩, ⟨areaIndex (2,3,5), false, (577229/1000000)⟩, ⟨areaIndex (4,1,6), true, (78173/500000)⟩, ⟨areaIndex (5,1,6), true, (186901/1000000)⟩, ⟨areaIndex (5,6,8), true, (43239/125000)⟩, ⟨areaIndex (5,1,8), true, (217423/500000)⟩, ⟨areaIndex (4,5,1), true, (339963/1000000)⟩, ⟨areaIndex (3,1,9), true, (12831/31250)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 56, [59], ⟨areaIndex (4,5,1), false, (26523/50000)⟩⟩, ⟨.polynomial 57, [11], ⟨areaIndex (3,5,1), false, (332231/500000)⟩⟩, ⟨.polynomial 57, [59], ⟨areaIndex (3,4,5), false, (525367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [507, 35, 560, 87, 551, 64, 56], ⟨areaIndex (1,6,9), true, (37691/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 2,3, true⟩, [100, 96, 79, 88, 509, 83], ⟨areaIndex (2,3,6), false, (4463/12500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [506, 535, 40, 89, 24, 549, 14], ⟨areaIndex (3,4,6), true, (225099/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [507, 536, 41, 90, 24, 53, 46], ⟨areaIndex (3,5,6), true, (201341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [508, 537, 42, 91, 24, 102, 32], ⟨areaIndex (3,6,7), true, (170949/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,6,7), true, (170949/1000000)⟩, ⟨areaIndex (3,5,6), true, (201341/1000000)⟩, ⟨areaIndex (3,4,6), true, (225099/1000000)⟩, ⟨areaIndex (2,3,6), false, (4463/12500)⟩, ⟨areaIndex (1,6,9), true, (37691/200000)⟩, ⟨areaIndex (3,4,5), false, (525367/1000000)⟩, ⟨areaIndex (3,5,1), false, (332231/500000)⟩, ⟨areaIndex (4,5,1), false, (26523/50000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [509, 538, 43, 92, 50, 31, 514], ⟨areaIndex (5,6,7), true, (55873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [509, 3, 566, 37, 80, 65, 525], ⟨areaIndex (1,6,7), true, (16473/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [504, 14, 556, 58, 577, 57, 550], ⟨areaIndex (2,3,6), true, (3947/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, true⟩, [505, 518, 25, 53, 514, 513], ⟨areaIndex (0,2,7), false, (116589/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [506, 519, 26, 54, 579, 59, 552], ⟨areaIndex (2,3,7), true, (56883/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [94, 42, 559, 88, 55, 565], ⟨areaIndex (0,5,6), true, (83337/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [11, 533, 539, 57, 3, 46, 47], ⟨areaIndex (2,6,7), true, (115087/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [12, 534, 540, 58, 61, 27, 52], ⟨areaIndex (2,7,9), true, (36457/200000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,7,9), true, (36457/200000)⟩, ⟨areaIndex (2,6,7), true, (115087/1000000)⟩, ⟨areaIndex (0,5,6), true, (83337/500000)⟩, ⟨areaIndex (2,3,7), true, (56883/500000)⟩, ⟨areaIndex (0,2,7), false, (116589/200000)⟩, ⟨areaIndex (2,3,6), true, (3947/40000)⟩, ⟨areaIndex (1,6,7), true, (16473/125000)⟩, ⟨areaIndex (5,6,7), true, (55873/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [13, 535, 541, 59, 16, 14], ⟨areaIndex (3,1,7), false, (546057/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [14, 536, 542, 60, 24, 70, 527], ⟨areaIndex (1,7,9), true, (200649/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [15, 537, 543, 61, 54, 70, 95], ⟨areaIndex (6,7,9), true, (18971/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [19, 21, 542, 13, 19], ⟨areaIndex (3,4,6), false, (410691/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [20, 22, 543, 14, 30, 18], ⟨areaIndex (3,5,6), false, (366167/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [21, 23, 544, 15, 18, 20], ⟨areaIndex (4,5,6), false, (28407/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [20, 25, 545, 15, 508, 539, 503], ⟨areaIndex (4,6,9), false, (597971/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [508, 530, 49, 548, 41, 575], ⟨areaIndex (0,5,7), true, (197333/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,5,7), true, (197333/1000000)⟩, ⟨areaIndex (4,6,9), false, (597971/1000000)⟩, ⟨areaIndex (4,5,6), false, (28407/62500)⟩, ⟨areaIndex (3,5,6), false, (366167/1000000)⟩, ⟨areaIndex (3,4,6), false, (410691/1000000)⟩, ⟨areaIndex (6,7,9), true, (18971/125000)⟩, ⟨areaIndex (1,7,9), true, (200649/1000000)⟩, ⟨areaIndex (3,1,7), false, (546057/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [509, 531, 50, 549, 62, 518], ⟨areaIndex (0,7,8), false, (68647/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [510, 532, 51, 550, 41, 576, 38], ⟨areaIndex (0,7,9), true, (105847/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,3, true⟩, [511, 533, 52, 551, 27, 517], ⟨areaIndex (2,3,7), false, (87539/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [512, 534, 53, 552, 84, 32], ⟨areaIndex (5,1,7), true, (77297/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [11, 18, 20, 551, 595, 593, 98], ⟨areaIndex (0,2,6), true, (137921/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [12, 19, 21, 552, 69, 539, 535], ⟨areaIndex (5,6,9), true, (108119/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [511, 12, 541, 546, 587, 580, 65], ⟨areaIndex (0,6,7), true, (10659/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [512, 13, 542, 547, 569, 43], ⟨areaIndex (2,4,7), true, (14813/100000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,4,7), true, (14813/100000)⟩, ⟨areaIndex (0,6,7), true, (10659/100000)⟩, ⟨areaIndex (5,6,9), true, (108119/1000000)⟩, ⟨areaIndex (0,2,6), true, (137921/1000000)⟩, ⟨areaIndex (5,1,7), true, (77297/500000)⟩, ⟨areaIndex (2,3,7), false, (87539/200000)⟩, ⟨areaIndex (0,7,9), true, (105847/500000)⟩, ⟨areaIndex (0,7,8), false, (68647/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [513, 14, 543, 548, 91, 41], ⟨areaIndex (3,4,7), true, (150749/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [514, 15, 544, 549, 32, 543], ⟨areaIndex (5,1,7), false, (334229/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 15, 545, 548, 83, 584, 582], ⟨areaIndex (0,1,7), true, (26191/250000)⟩⟩, ⟨.polynomial 59, [6, 4, 20], ⟨areaIndex (0,2,7), true, (179799/500000)⟩⟩, ⟨.polynomial 60, [7, 71, 566], ⟨areaIndex (0,2,9), true, (201919/500000)⟩⟩, ⟨.polynomial 60, [538, 8, 567], ⟨areaIndex (0,6,9), false, (66691/200000)⟩⟩, ⟨.polynomial 61, [66, 595, 32], ⟨areaIndex (0,3,4), true, (420137/1000000)⟩⟩, ⟨.polynomial 106, [67, 25, 32], ⟨areaIndex (0,3,5), true, (470053/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (0,3,5), true, (470053/1000000)⟩, ⟨areaIndex (0,3,4), true, (420137/1000000)⟩, ⟨areaIndex (0,6,9), false, (66691/200000)⟩, ⟨areaIndex (0,2,9), true, (201919/500000)⟩, ⟨areaIndex (0,2,7), true, (179799/500000)⟩, ⟨areaIndex (0,1,7), true, (26191/250000)⟩, ⟨areaIndex (5,1,7), false, (334229/1000000)⟩, ⟨areaIndex (3,4,7), true, (150749/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 64, [62, 14, 551], ⟨areaIndex (0,4,9), true, (411569/1000000)⟩⟩, ⟨.polynomial 65, [10, 587, 70], ⟨areaIndex (0,7,8), true, (341217/1000000)⟩⟩, ⟨.polynomial 66, [10, 26, 553], ⟨areaIndex (2,4,9), true, (84683/200000)⟩⟩, ⟨.polynomial 68, [577, 573, 39], ⟨areaIndex (2,1,9), true, (74891/200000)⟩⟩, ⟨.polynomial 0, [11, 569, 563], ⟨areaIndex (3,4,5), true, (336749/1000000)⟩⟩, ⟨.polynomial 107, [39, 568, 47], ⟨areaIndex (3,4,1), true, (94889/200000)⟩⟩, ⟨.polynomial 69, [13, 71, 557], ⟨areaIndex (3,4,9), true, (418139/1000000)⟩⟩, ⟨.polynomial 97, [40, 570, 50], ⟨areaIndex (3,5,1), true, (240621/500000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,5,1), true, (240621/500000)⟩, ⟨areaIndex (3,4,9), true, (418139/1000000)⟩, ⟨areaIndex (3,4,1), true, (94889/200000)⟩, ⟨areaIndex (3,4,5), true, (336749/1000000)⟩, ⟨areaIndex (2,1,9), true, (74891/200000)⟩, ⟨areaIndex (2,4,9), true, (84683/200000)⟩, ⟨areaIndex (0,7,8), true, (341217/1000000)⟩, ⟨areaIndex (0,4,9), true, (411569/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 70, [571, 40, 38], ⟨areaIndex (3,1,7), true, (395733/1000000)⟩⟩, ⟨.polynomial 71, [572, 85, 45], ⟨areaIndex (3,1,9), true, (8251/20000)⟩⟩, ⟨.polynomial 1, [569, 566, 22], ⟨areaIndex (4,5,1), true, (170297/500000)⟩⟩, ⟨.polynomial 2, [567, 562, 33], ⟨areaIndex (4,1,9), true, (386649/1000000)⟩⟩, ⟨.polynomial 72, [566, 563, 33], ⟨areaIndex (4,6,9), true, (42221/125000)⟩⟩, ⟨.polynomial 73, [25, 560, 74], ⟨areaIndex (5,1,8), true, (435477/1000000)⟩⟩, ⟨.polynomial 74, [45, 561, 83], ⟨areaIndex (5,6,8), true, (346373/1000000)⟩⟩, ⟨.polynomial 98, [612, 603, 14, 605, 17], ⟨areaIndex (0,4,1), true, (140723/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,4,1), true, (140723/1000000)⟩, ⟨areaIndex (5,6,8), true, (346373/1000000)⟩, ⟨areaIndex (5,1,8), true, (435477/1000000)⟩, ⟨areaIndex (4,6,9), true, (42221/125000)⟩, ⟨areaIndex (4,1,9), true, (386649/1000000)⟩, ⟨areaIndex (4,5,1), true, (170297/500000)⟩, ⟨areaIndex (3,1,9), true, (8251/20000)⟩, ⟨areaIndex (3,1,7), true, (395733/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 75, [32, 602, 608, 25, 31], ⟨areaIndex (0,5,6), true, (42029/250000)⟩⟩, ⟨.polynomial 5, [624, 65, 17, 597, 554], ⟨areaIndex (2,3,5), true, (148337/1000000)⟩⟩, ⟨.polynomial 76, [602, 94, 47, 11, 38], ⟨areaIndex (2,3,9), true, (2603/20000)⟩⟩, ⟨.polynomial 77, [602, 67, 599, 11, 60], ⟨areaIndex (3,1,8), true, (68293/500000)⟩⟩, ⟨.polynomial 6, [598, 571, 17, 576, 541], ⟨areaIndex (2,4,7), true, (149061/1000000)⟩⟩, ⟨.polynomial 79, [15, 572, 14, 577, 542], ⟨areaIndex (3,4,7), true, (15179/100000)⟩⟩, ⟨.polynomial 109, [580, 9, 579, 92, 40], ⟨areaIndex (4,8,9), true, (52797/500000)⟩⟩, ⟨.polynomial 9, [23, 570, 615, 588, 548], ⟨areaIndex (0,5,7), true, (197867/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,5,7), true, (197867/1000000)⟩, ⟨areaIndex (4,8,9), true, (52797/500000)⟩, ⟨areaIndex (3,4,7), true, (15179/100000)⟩, ⟨areaIndex (2,4,7), true, (149061/1000000)⟩, ⟨areaIndex (3,1,8), true, (68293/500000)⟩, ⟨areaIndex (2,3,9), true, (2603/20000)⟩, ⟨areaIndex (2,3,5), true, (148337/1000000)⟩, ⟨areaIndex (0,5,6), true, (42029/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 12, [16, 571, 589, 10, 549], ⟨areaIndex (5,1,7), true, (6233/40000)⟩⟩, ⟨.polynomial 13, [17, 571, 590, 575, 31], ⟨areaIndex (3,5,9), true, (19973/125000)⟩⟩, ⟨.polynomial 80, [6, 576, 16, 12, 64], ⟨areaIndex (1,8,9), true, (57899/200000)⟩⟩, ⟨.polynomial 15, [91, 75, 619, 607, 556], ⟨areaIndex (0,3,8), true, (157951/1000000)⟩⟩, ⟨.polynomial 82, [24, 574, 52, 578, 545], ⟨areaIndex (2,5,9), true, (5739/40000)⟩⟩, ⟨.polynomial 83, [58, 28, 599, 30, 10, 626, 573], ⟨areaIndex (3,6,9), true, (66513/500000)⟩⟩, ⟨.polynomial 84, [18, 98, 20, 627, 23, 620, 70], ⟨areaIndex (0,6,9), true, (88409/500000)⟩⟩, ⟨.polynomial 85, [4, 628, 8, 621, 19, 617, 33], ⟨areaIndex (4,1,8), true, (8721/40000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (4,1,8), true, (8721/40000)⟩, ⟨areaIndex (0,6,9), true, (88409/500000)⟩, ⟨areaIndex (3,6,9), true, (66513/500000)⟩, ⟨areaIndex (2,5,9), true, (5739/40000)⟩, ⟨areaIndex (0,3,8), true, (157951/1000000)⟩, ⟨areaIndex (1,8,9), true, (57899/200000)⟩, ⟨areaIndex (3,5,9), true, (19973/125000)⟩, ⟨areaIndex (5,1,7), true, (6233/40000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 18, [42, 96, 602, 624, 3, 618, 565], ⟨areaIndex (2,5,6), true, (110819/1000000)⟩⟩, ⟨.polynomial 108, [28, 607, 22, 62, 27, 0, 71], ⟨areaIndex (2,4,6), true, (176839/1000000)⟩⟩, ⟨.polynomial 22, [82, 37, 626, 15, 6, 5, 573], ⟨areaIndex (2,8,9), true, (315273/1000000)⟩⟩, ⟨.polynomial 24, [632, 0, 621, 32, 90, 605, 576], ⟨areaIndex (4,6,8), true, (90877/500000)⟩⟩, ⟨.polynomial 25, [45, 1, 34, 606, 622, 60, 577], ⟨areaIndex (6,7,8), true, (9113/62500)⟩⟩, ⟨.polynomial 101, [642, 7, 625, 66, 40, 600, 565], ⟨areaIndex (0,3,6), true, (51693/500000)⟩⟩, ⟨.polynomial 30, [101, 6, 585, 616, 89, 594, 77], ⟨areaIndex (2,7,8), true, (185081/1000000)⟩⟩, ⟨.polynomial 32, [604, 7, 586, 33, 87, 595, 78], ⟨areaIndex (3,7,8), true, (9283/50000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,7,8), true, (9283/50000)⟩, ⟨areaIndex (2,7,8), true, (185081/1000000)⟩, ⟨areaIndex (0,3,6), true, (51693/500000)⟩, ⟨areaIndex (6,7,8), true, (9113/62500)⟩, ⟨areaIndex (4,6,8), true, (90877/500000)⟩, ⟨areaIndex (2,8,9), true, (315273/1000000)⟩, ⟨areaIndex (2,4,6), true, (176839/1000000)⟩, ⟨areaIndex (2,5,6), true, (110819/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 33, [605, 28, 586, 34, 14, 596, 79], ⟨areaIndex (3,7,9), true, (178979/1000000)⟩⟩, ⟨.polynomial 88, [648, 26, 621, 24, 13, 8, 60], ⟨areaIndex (0,2,8), true, (89237/500000)⟩⟩, ⟨.polynomial 89, [626, 17, 620, 607, 625, 601, 82], ⟨areaIndex (2,5,7), true, (19781/200000)⟩⟩, ⟨.polynomial 34, [27, 590, 599, 635, 48, 601, 563], ⟨areaIndex (0,4,7), true, (107109/1000000)⟩⟩, ⟨.polynomial 35, [602, 49, 636, 600, 99, 19, 580], ⟨areaIndex (1,7,8), true, (18993/100000)⟩⟩, ⟨.polynomial 90, [96, 14, 637, 615, 3, 55, 588], ⟨areaIndex (6,8,9), true, (216827/1000000)⟩⟩, ⟨.polynomial 102, [8, 643, 80], ⟨areaIndex (0,3,4), true, (84297/200000)⟩⟩, ⟨.polynomial 103, [9, 30, 80], ⟨areaIndex (0,3,5), true, (472843/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (0,3,5), true, (472843/1000000)⟩, ⟨areaIndex (0,3,4), true, (84297/200000)⟩, ⟨areaIndex (6,8,9), true, (216827/1000000)⟩, ⟨areaIndex (1,7,8), true, (18993/100000)⟩, ⟨areaIndex (0,4,7), true, (107109/1000000)⟩, ⟨areaIndex (2,5,7), true, (19781/200000)⟩, ⟨areaIndex (0,2,8), true, (89237/500000)⟩, ⟨areaIndex (3,7,9), true, (178979/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 104, [10, 57, 80], ⟨areaIndex (0,3,7), true, (15237/40000)⟩⟩, ⟨.polynomial 38, [11, 18, 19], ⟨areaIndex (0,3,9), true, (41323/100000)⟩⟩, ⟨.polynomial 40, [647, 636, 14], ⟨areaIndex (0,4,8), true, (183877/500000)⟩⟩, ⟨.polynomial 42, [60, 637, 14], ⟨areaIndex (0,7,8), true, (172699/500000)⟩⟩, ⟨.polynomial 92, [638, 21, 6], ⟨areaIndex (0,8,9), true, (97329/200000)⟩⟩, ⟨.polynomial 43, [32, 77, 604], ⟨areaIndex (2,4,9), true, (212173/500000)⟩⟩, ⟨.polynomial 44, [11, 15, 601], ⟨areaIndex (2,5,8), true, (188493/500000)⟩⟩, ⟨.polynomial 46, [33, 620, 614], ⟨areaIndex (3,4,5), true, (33779/100000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (3,4,5), true, (33779/100000)⟩, ⟨areaIndex (2,5,8), true, (188493/500000)⟩, ⟨areaIndex (2,4,9), true, (212173/500000)⟩, ⟨areaIndex (0,8,9), true, (97329/200000)⟩, ⟨areaIndex (0,7,8), true, (172699/500000)⟩, ⟨areaIndex (0,4,8), true, (183877/500000)⟩, ⟨areaIndex (0,3,9), true, (41323/100000)⟩, ⟨areaIndex (0,3,7), true, (15237/40000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 110, [96, 46, 577], ⟨areaIndex (3,4,9), false, (794363/1000000)⟩⟩, ⟨.polynomial 47, [35, 16, 608], ⟨areaIndex (3,4,9), true, (423769/1000000)⟩⟩, ⟨.polynomial 48, [623, 18, 605], ⟨areaIndex (3,5,8), true, (18583/50000)⟩⟩, ⟨.polynomial 49, [622, 29, 95], ⟨areaIndex (3,1,9), true, (414481/1000000)⟩⟩, ⟨.polynomial 50, [619, 616, 35], ⟨areaIndex (4,5,1), true, (13673/40000)⟩⟩, ⟨.polynomial 52, [36, 608, 16], ⟨areaIndex (5,1,8), true, (87751/200000)⟩⟩, ⟨.polynomial 53, [93, 609, 25], ⟨areaIndex (5,6,8), true, (175277/500000)⟩⟩, ⟨.polynomial 94, [2, 81], ⟨areaIndex (5,1,6), true, (94977/500000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (5,1,6), true, (94977/500000)⟩, ⟨areaIndex (5,6,8), true, (175277/500000)⟩, ⟨areaIndex (5,1,8), true, (87751/200000)⟩, ⟨areaIndex (4,5,1), true, (13673/40000)⟩, ⟨areaIndex (3,1,9), true, (414481/1000000)⟩, ⟨areaIndex (3,5,8), true, (18583/50000)⟩, ⟨areaIndex (3,4,9), true, (423769/1000000)⟩, ⟨areaIndex (3,4,9), false, (794363/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 95, [51, 585], ⟨areaIndex (4,1,6), true, (157203/1000000)⟩⟩, ⟨.polynomial 105, [84, 100], ⟨areaIndex (2,3,5), false, (7031/12500)⟩⟩, ⟨.polynomial 56, [5], ⟨areaIndex (3,4,1), false, (26327/40000)⟩⟩, ⟨.polynomial 56, [61], ⟨areaIndex (4,5,1), false, (105111/200000)⟩⟩, ⟨.polynomial 57, [12], ⟨areaIndex (3,5,1), false, (66221/100000)⟩⟩, ⟨.polynomial 57, [61], ⟨areaIndex (3,4,5), false, (259379/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [614, 36, 667, 81, 658, 66, 58], ⟨areaIndex (1,6,9), true, (189631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 2,3, true⟩, [99, 96, 80, 82, 616, 84], ⟨areaIndex (2,3,6), false, (86207/250000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,3,6), false, (86207/250000)⟩, ⟨areaIndex (1,6,9), true, (189631/1000000)⟩, ⟨areaIndex (3,4,5), false, (259379/500000)⟩, ⟨areaIndex (3,5,1), false, (66221/100000)⟩, ⟨areaIndex (4,5,1), false, (105111/200000)⟩, ⟨areaIndex (3,4,1), false, (26327/40000)⟩, ⟨areaIndex (2,3,5), false, (7031/12500)⟩, ⟨areaIndex (4,1,6), true, (157203/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [613, 642, 41, 83, 25, 656, 14], ⟨areaIndex (3,4,6), true, (227961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [614, 643, 42, 84, 25, 55, 47], ⟨areaIndex (3,5,6), true, (204607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [615, 644, 43, 85, 25, 101, 33], ⟨areaIndex (3,6,7), true, (86863/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [616, 645, 44, 86, 51, 32, 621], ⟨areaIndex (5,6,7), true, (11213/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [616, 3, 673, 38, 81, 67, 632], ⟨areaIndex (1,6,7), true, (66263/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [611, 14, 663, 60, 684, 59, 657], ⟨areaIndex (2,3,6), true, (12363/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, true⟩, [612, 625, 26, 54, 621, 620], ⟨areaIndex (0,2,7), false, (291383/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [613, 626, 27, 55, 686, 61, 659], ⟨areaIndex (2,3,7), true, (114927/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (2,3,7), true, (114927/1000000)⟩, ⟨areaIndex (0,2,7), false, (291383/500000)⟩, ⟨areaIndex (2,3,6), true, (12363/125000)⟩, ⟨areaIndex (1,6,7), true, (66263/500000)⟩, ⟨areaIndex (5,6,7), true, (11213/100000)⟩, ⟨areaIndex (3,6,7), true, (86863/500000)⟩, ⟨areaIndex (3,5,6), true, (204607/1000000)⟩, ⟨areaIndex (3,4,6), true, (227961/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [95, 43, 666, 89, 56, 672], ⟨areaIndex (0,5,6), true, (84103/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [11, 640, 646, 59, 3, 47, 48], ⟨areaIndex (2,6,7), true, (58181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [12, 641, 647, 60, 63, 28, 53], ⟨areaIndex (2,7,9), true, (18679/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [13, 642, 648, 61, 16, 14], ⟨areaIndex (3,1,7), false, (54277/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [14, 643, 649, 62, 24, 72, 634], ⟨areaIndex (1,7,9), true, (203277/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [15, 644, 650, 63, 55, 72, 95], ⟨areaIndex (6,7,9), true, (76877/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [19, 21, 649, 13, 19], ⟨areaIndex (3,4,6), false, (101993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [20, 22, 650, 14, 31, 18], ⟨areaIndex (3,5,6), false, (45343/125000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (3,5,6), false, (45343/125000)⟩, ⟨areaIndex (3,4,6), false, (101993/250000)⟩, ⟨areaIndex (6,7,9), true, (76877/500000)⟩, ⟨areaIndex (1,7,9), true, (203277/1000000)⟩, ⟨areaIndex (3,1,7), false, (54277/100000)⟩, ⟨areaIndex (2,7,9), true, (18679/100000)⟩, ⟨areaIndex (2,6,7), true, (58181/500000)⟩, ⟨areaIndex (0,5,6), true, (84103/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [21, 23, 651, 15, 18, 20], ⟨areaIndex (4,5,6), false, (449671/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [20, 25, 652, 15, 32, 646, 610], ⟨areaIndex (4,6,9), false, (148319/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [615, 637, 50, 655, 40, 681, 37], ⟨areaIndex (0,7,9), true, (42869/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,3, true⟩, [616, 638, 51, 656, 25, 622], ⟨areaIndex (2,3,7), false, (10699/25000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [617, 639, 52, 657, 84, 30], ⟨areaIndex (5,1,7), true, (78191/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [9, 16, 18, 656, 700, 698, 97], ⟨areaIndex (0,2,6), true, (138679/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [10, 17, 19, 657, 68, 644, 640], ⟨areaIndex (5,6,9), true, (54653/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [616, 10, 646, 651, 692, 685, 64], ⟨areaIndex (0,6,7), true, (107253/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (0,6,7), true, (107253/1000000)⟩, ⟨areaIndex (5,6,9), true, (54653/500000)⟩, ⟨areaIndex (0,2,6), true, (138679/1000000)⟩, ⟨areaIndex (5,1,7), true, (78191/500000)⟩, ⟨areaIndex (2,3,7), false, (10699/25000)⟩, ⟨areaIndex (0,7,9), true, (42869/200000)⟩, ⟨areaIndex (4,6,9), false, (148319/250000)⟩, ⟨areaIndex (4,5,6), false, (449671/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [617, 11, 647, 652, 674, 42], ⟨areaIndex (2,4,7), true, (149219/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [618, 12, 648, 653, 91, 39], ⟨areaIndex (3,4,7), true, (152747/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [619, 13, 649, 654, 30, 648], ⟨areaIndex (5,1,7), false, (20687/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 13, 650, 653, 83, 689, 687], ⟨areaIndex (0,1,7), true, (105367/1000000)⟩⟩, ⟨.polynomial 59, [6, 4, 18], ⟨areaIndex (0,2,7), true, (181147/500000)⟩⟩, ⟨.polynomial 60, [7, 70, 671], ⟨areaIndex (0,2,9), true, (408497/1000000)⟩⟩, ⟨.polynomial 60, [643, 8, 672], ⟨areaIndex (0,6,9), false, (332697/1000000)⟩⟩, ⟨.polynomial 61, [65, 700, 30], ⟨areaIndex (0,3,4), true, (424347/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (0,3,4), true, (424347/1000000)⟩, ⟨areaIndex (0,6,9), false, (332697/1000000)⟩, ⟨areaIndex (0,2,9), true, (408497/1000000)⟩, ⟨areaIndex (0,2,7), true, (181147/500000)⟩, ⟨areaIndex (0,1,7), true, (105367/1000000)⟩, ⟨areaIndex (5,1,7), false, (20687/62500)⟩, ⟨areaIndex (3,4,7), true, (152747/1000000)⟩, ⟨areaIndex (2,4,7), true, (149219/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 106, [66, 23, 30], ⟨areaIndex (0,3,5), true, (476199/1000000)⟩⟩, ⟨.polynomial 64, [61, 14, 656], ⟨areaIndex (0,4,9), true, (207227/500000)⟩⟩, ⟨.polynomial 65, [10, 692, 69], ⟨areaIndex (0,7,8), true, (346061/1000000)⟩⟩, ⟨.polynomial 66, [10, 24, 658], ⟨areaIndex (2,4,9), true, (429009/1000000)⟩⟩, ⟨.polynomial 68, [682, 678, 37], ⟨areaIndex (2,1,9), true, (375631/1000000)⟩⟩, ⟨.polynomial 0, [11, 674, 668], ⟨areaIndex (3,4,5), true, (338747/1000000)⟩⟩, ⟨.polynomial 107, [37, 673, 45], ⟨areaIndex (3,4,1), true, (119541/250000)⟩⟩, ⟨.polynomial 69, [13, 70, 662], ⟨areaIndex (3,4,9), true, (212363/500000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (3,4,9), true, (212363/500000)⟩, ⟨areaIndex (3,4,1), true, (119541/250000)⟩, ⟨areaIndex (3,4,5), true, (338747/1000000)⟩, ⟨areaIndex (2,1,9), true, (375631/1000000)⟩, ⟨areaIndex (2,4,9), true, (429009/1000000)⟩, ⟨areaIndex (0,7,8), true, (346061/1000000)⟩, ⟨areaIndex (0,4,9), true, (207227/500000)⟩, ⟨areaIndex (0,3,5), true, (476199/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 97, [38, 675, 48], ⟨areaIndex (3,5,1), true, (487561/1000000)⟩⟩, ⟨.polynomial 70, [676, 38, 36], ⟨areaIndex (3,1,7), true, (99813/250000)⟩⟩, ⟨.polynomial 71, [677, 84, 43], ⟨areaIndex (3,1,9), true, (415657/1000000)⟩⟩, ⟨.polynomial 1, [674, 671, 22], ⟨areaIndex (4,5,1), true, (171191/500000)⟩⟩, ⟨.polynomial 2, [672, 667, 31], ⟨areaIndex (4,1,9), true, (389277/1000000)⟩⟩, ⟨.polynomial 72, [671, 668, 31], ⟨areaIndex (4,6,9), true, (169877/500000)⟩⟩, ⟨.polynomial 73, [25, 665, 73], ⟨areaIndex (5,1,8), true, (27457/62500)⟩⟩, ⟨.polynomial 74, [43, 666, 82], ⟨areaIndex (5,6,8), true, (175469/500000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (5,6,8), true, (175469/500000)⟩, ⟨areaIndex (5,1,8), true, (27457/62500)⟩, ⟨areaIndex (4,6,9), true, (169877/500000)⟩, ⟨areaIndex (4,1,9), true, (389277/1000000)⟩, ⟨areaIndex (4,5,1), true, (171191/500000)⟩, ⟨areaIndex (3,1,9), true, (415657/1000000)⟩, ⟨areaIndex (3,1,7), true, (99813/250000)⟩, ⟨areaIndex (3,5,1), true, (487561/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 98, [717, 708, 14, 710, 17], ⟨areaIndex (0,4,1), true, (2837/20000)⟩⟩, ⟨.polynomial 5, [728, 62, 16, 701, 658], ⟨areaIndex (2,3,5), true, (7517/50000)⟩⟩, ⟨.polynomial 76, [706, 92, 44, 10, 35], ⟨areaIndex (2,3,9), true, (133289/1000000)⟩⟩, ⟨.polynomial 77, [706, 64, 703, 10, 57], ⟨areaIndex (3,1,8), true, (71031/500000)⟩⟩, ⟨.polynomial 6, [702, 675, 16, 680, 645], ⟨areaIndex (2,4,7), true, (37503/250000)⟩⟩, ⟨.polynomial 79, [14, 676, 13, 681, 646], ⟨areaIndex (3,4,7), true, (76771/500000)⟩⟩, ⟨.polynomial 109, [684, 8, 683, 90, 37], ⟨areaIndex (4,8,9), true, (107857/1000000)⟩⟩, ⟨.polynomial 9, [22, 674, 719, 692, 652], ⟨areaIndex (0,5,7), true, (3108/15625)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,5,7), true, (3108/15625)⟩, ⟨areaIndex (4,8,9), true, (107857/1000000)⟩, ⟨areaIndex (3,4,7), true, (76771/500000)⟩, ⟨areaIndex (2,4,7), true, (37503/250000)⟩, ⟨areaIndex (3,1,8), true, (71031/500000)⟩, ⟨areaIndex (2,3,9), true, (133289/1000000)⟩, ⟨areaIndex (2,3,5), true, (7517/50000)⟩, ⟨areaIndex (0,4,1), true, (2837/20000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 12, [15, 675, 693, 9, 653], ⟨areaIndex (5,1,7), true, (157551/1000000)⟩⟩, ⟨.polynomial 13, [16, 675, 694, 679, 30], ⟨areaIndex (3,5,9), true, (81561/500000)⟩⟩, ⟨.polynomial 80, [6, 680, 15, 11, 61], ⟨areaIndex (1,8,9), true, (295699/1000000)⟩⟩, ⟨.polynomial 15, [89, 72, 723, 711, 660], ⟨areaIndex (0,3,8), true, (161537/1000000)⟩⟩, ⟨.polynomial 82, [23, 678, 49, 682, 649], ⟨areaIndex (2,5,9), true, (144939/1000000)⟩⟩, ⟨.polynomial 83, [55, 27, 703, 29, 10, 730, 677], ⟨areaIndex (3,6,9), true, (134567/1000000)⟩⟩, ⟨.polynomial 111, [24, 724, 18, 96, 21, 731, 67], ⟨areaIndex (0,5,6), true, (85269/500000)⟩⟩, ⟨.polynomial 84, [18, 97, 20, 732, 23, 725, 68], ⟨areaIndex (0,6,9), true, (179893/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,6,9), true, (179893/1000000)⟩, ⟨areaIndex (0,5,6), true, (85269/500000)⟩, ⟨areaIndex (3,6,9), true, (134567/1000000)⟩, ⟨areaIndex (2,5,9), true, (144939/1000000)⟩, ⟨areaIndex (0,3,8), true, (161537/1000000)⟩, ⟨areaIndex (1,8,9), true, (295699/1000000)⟩, ⟨areaIndex (3,5,9), true, (81561/500000)⟩, ⟨areaIndex (5,1,7), true, (157551/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 85, [5, 733, 9, 726, 19, 722, 33], ⟨areaIndex (4,1,8), true, (221623/1000000)⟩⟩, ⟨.polynomial 18, [42, 95, 707, 729, 4, 723, 670], ⟨areaIndex (2,5,6), true, (11189/100000)⟩⟩, ⟨.polynomial 108, [28, 712, 22, 60, 27, 0, 69], ⟨areaIndex (2,4,6), true, (89751/500000)⟩⟩, ⟨.polynomial 22, [80, 37, 731, 16, 7, 6, 678], ⟨areaIndex (2,8,9), true, (323413/1000000)⟩⟩, ⟨.polynomial 24, [737, 0, 726, 32, 89, 710, 681], ⟨areaIndex (4,6,8), true, (184587/1000000)⟩⟩, ⟨.polynomial 25, [45, 1, 34, 711, 727, 58, 682], ⟨areaIndex (6,7,8), true, (74633/500000)⟩⟩, ⟨.polynomial 112, [23, 19, 18, 9, 83, 33, 73], ⟨areaIndex (2,8,9), true, (330337/1000000)⟩⟩, ⟨.polynomial 113, [699, 84, 695, 30, 6, 708, 73], ⟨areaIndex (1,7,8), true, (193767/1000000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (1,7,8), true, (193767/1000000)⟩, ⟨areaIndex (2,8,9), true, (330337/1000000)⟩, ⟨areaIndex (6,7,8), true, (74633/500000)⟩, ⟨areaIndex (4,6,8), true, (184587/1000000)⟩, ⟨areaIndex (2,8,9), true, (323413/1000000)⟩, ⟨areaIndex (2,4,6), true, (89751/500000)⟩, ⟨areaIndex (2,5,6), true, (11189/100000)⟩, ⟨areaIndex (4,1,8), true, (221623/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 101, [749, 10, 732, 66, 42, 707, 672], ⟨areaIndex (0,3,6), true, (6527/62500)⟩⟩, ⟨.polynomial 32, [710, 8, 692, 34, 86, 701, 77], ⟨areaIndex (3,7,8), true, (94799/500000)⟩⟩, ⟨.polynomial 33, [711, 29, 692, 35, 16, 702, 78], ⟨areaIndex (3,7,9), true, (45591/250000)⟩⟩, ⟨.polynomial 88, [754, 27, 727, 12, 15, 9, 59], ⟨areaIndex (0,2,8), true, (91761/500000)⟩⟩, ⟨.polynomial 89, [732, 19, 726, 713, 731, 707, 81], ⟨areaIndex (2,5,7), true, (99429/1000000)⟩⟩, ⟨.polynomial 34, [28, 696, 705, 741, 49, 707, 669], ⟨areaIndex (0,4,7), true, (53653/500000)⟩⟩, ⟨.polynomial 90, [95, 14, 742, 720, 2, 55, 693], ⟨areaIndex (6,8,9), true, (220897/1000000)⟩⟩, ⟨.polynomial 102, [6, 748, 78], ⟨areaIndex (0,3,4), true, (425393/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (0,3,4), true, (425393/1000000)⟩, ⟨areaIndex (6,8,9), true, (220897/1000000)⟩, ⟨areaIndex (0,4,7), true, (53653/500000)⟩, ⟨areaIndex (2,5,7), true, (99429/1000000)⟩, ⟨areaIndex (0,2,8), true, (91761/500000)⟩, ⟨areaIndex (3,7,9), true, (45591/250000)⟩, ⟨areaIndex (3,7,8), true, (94799/500000)⟩, ⟨areaIndex (0,3,6), true, (6527/62500)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 103, [7, 17, 78], ⟨areaIndex (0,3,5), true, (479577/1000000)⟩⟩, ⟨.polynomial 104, [8, 57, 78], ⟨areaIndex (0,3,7), true, (385411/1000000)⟩⟩, ⟨.polynomial 38, [9, 18, 20], ⟨areaIndex (0,3,9), true, (104723/250000)⟩⟩, ⟨.polynomial 40, [752, 741, 14], ⟨areaIndex (0,4,8), true, (370587/1000000)⟩⟩, ⟨.polynomial 42, [60, 742, 14], ⟨areaIndex (0,7,8), true, (349519/1000000)⟩⟩, ⟨.polynomial 92, [743, 21, 6], ⟨areaIndex (0,8,9), true, (49379/100000)⟩⟩, ⟨.polynomial 43, [33, 75, 709], ⟨areaIndex (2,4,9), true, (214901/500000)⟩⟩, ⟨.polynomial 46, [33, 724, 718], ⟨areaIndex (3,4,5), true, (169771/500000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (3,4,5), true, (169771/500000)⟩, ⟨areaIndex (2,4,9), true, (214901/500000)⟩, ⟨areaIndex (0,8,9), true, (49379/100000)⟩, ⟨areaIndex (0,7,8), true, (349519/1000000)⟩, ⟨areaIndex (0,4,8), true, (370587/1000000)⟩, ⟨areaIndex (0,3,9), true, (104723/250000)⟩, ⟨areaIndex (0,3,7), true, (385411/1000000)⟩, ⟨areaIndex (0,3,5), true, (479577/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 110, [93, 45, 681], ⟨areaIndex (3,4,9), false, (394697/500000)⟩⟩, ⟨.polynomial 47, [35, 14, 712], ⟨areaIndex (3,4,9), true, (214453/500000)⟩⟩, ⟨.polynomial 48, [727, 16, 709], ⟨areaIndex (3,5,8), true, (187799/500000)⟩⟩, ⟨.polynomial 49, [726, 29, 92], ⟨areaIndex (3,1,9), true, (208599/500000)⟩⟩, ⟨.polynomial 50, [723, 720, 35], ⟨areaIndex (4,5,1), true, (343551/1000000)⟩⟩, ⟨.polynomial 52, [36, 712, 21], ⟨areaIndex (5,1,8), true, (222159/500000)⟩⟩, ⟨.polynomial 53, [90, 713, 24], ⟨areaIndex (5,6,8), true, (88599/250000)⟩⟩, ⟨.polynomial 94, [2, 78], ⟨areaIndex (5,1,6), true, (192539/1000000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (5,1,6), true, (192539/1000000)⟩, ⟨areaIndex (5,6,8), true, (88599/250000)⟩, ⟨areaIndex (5,1,8), true, (222159/500000)⟩, ⟨areaIndex (4,5,1), true, (343551/1000000)⟩, ⟨areaIndex (3,1,9), true, (208599/500000)⟩, ⟨areaIndex (3,5,8), true, (187799/500000)⟩, ⟨areaIndex (3,4,9), true, (214453/500000)⟩, ⟨areaIndex (3,4,9), false, (394697/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 95, [50, 689], ⟨areaIndex (4,1,6), true, (9883/62500)⟩⟩, ⟨.polynomial 105, [81, 97], ⟨areaIndex (2,3,5), false, (136797/250000)⟩⟩, ⟨.polynomial 56, [5], ⟨areaIndex (3,4,1), false, (656449/1000000)⟩⟩, ⟨.polynomial 56, [60], ⟨areaIndex (4,5,1), false, (130459/250000)⟩⟩, ⟨.polynomial 57, [12], ⟨areaIndex (3,5,1), false, (330229/500000)⟩⟩, ⟨.polynomial 57, [60], ⟨areaIndex (3,4,5), false, (512439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [718, 35, 771, 80, 762, 65, 57], ⟨areaIndex (1,6,9), true, (2383/12500)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 2,3, true⟩, [96, 93, 79, 81, 720, 83], ⟨areaIndex (2,3,6), false, (338159/1000000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (2,3,6), false, (338159/1000000)⟩, ⟨areaIndex (1,6,9), true, (2383/12500)⟩, ⟨areaIndex (3,4,5), false, (512439/1000000)⟩, ⟨areaIndex (3,5,1), false, (330229/500000)⟩, ⟨areaIndex (4,5,1), false, (130459/250000)⟩, ⟨areaIndex (3,4,1), false, (656449/1000000)⟩, ⟨areaIndex (2,3,5), false, (136797/250000)⟩, ⟨areaIndex (4,1,6), true, (9883/62500)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [717, 746, 40, 82, 24, 760, 14], ⟨areaIndex (3,4,6), true, (28789/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [718, 747, 41, 83, 24, 55, 47], ⟨areaIndex (3,5,6), true, (207733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [719, 748, 42, 84, 24, 98, 31], ⟨areaIndex (3,6,7), true, (176069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [720, 749, 43, 85, 51, 30, 725], ⟨areaIndex (5,6,7), true, (112501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [720, 3, 777, 35, 80, 66, 736], ⟨areaIndex (1,6,7), true, (133159/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [715, 14, 767, 46, 788, 59, 761], ⟨areaIndex (2,3,6), true, (99117/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, true⟩, [716, 729, 25, 54, 725, 724], ⟨areaIndex (0,2,7), false, (582589/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [717, 730, 26, 55, 790, 61, 763], ⟨areaIndex (2,3,7), true, (14499/125000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (2,3,7), true, (14499/125000)⟩, ⟨areaIndex (0,2,7), false, (582589/1000000)⟩, ⟨areaIndex (2,3,6), true, (99117/1000000)⟩, ⟨areaIndex (1,6,7), true, (133159/1000000)⟩, ⟨areaIndex (5,6,7), true, (112501/1000000)⟩, ⟨areaIndex (3,6,7), true, (176069/1000000)⟩, ⟨areaIndex (3,5,6), true, (207733/1000000)⟩, ⟨areaIndex (3,4,6), true, (28789/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 743, 749, 58, 2, 45, 46], ⟨areaIndex (2,6,7), true, (29383/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [11, 744, 750, 59, 62, 26, 52], ⟨areaIndex (2,7,9), true, (2978/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [12, 745, 751, 60, 15, 13], ⟨areaIndex (3,1,7), false, (134967/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [13, 746, 752, 61, 23, 70, 737], ⟨areaIndex (1,7,9), true, (102803/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [14, 747, 753, 62, 54, 70, 93], ⟨areaIndex (6,7,9), true, (155713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [18, 20, 752, 12, 18], ⟨areaIndex (3,4,6), false, (405321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [19, 21, 753, 13, 30, 17], ⟨areaIndex (3,5,6), false, (359693/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 23, 754, 13, 17, 19], ⟨areaIndex (4,5,6), false, (445617/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (4,5,6), false, (445617/1000000)⟩, ⟨areaIndex (3,5,6), false, (359693/1000000)⟩, ⟨areaIndex (3,4,6), false, (405321/1000000)⟩, ⟨areaIndex (6,7,9), true, (155713/1000000)⟩, ⟨areaIndex (1,7,9), true, (102803/500000)⟩, ⟨areaIndex (3,1,7), false, (134967/250000)⟩, ⟨areaIndex (2,7,9), true, (2978/15625)⟩, ⟨areaIndex (2,6,7), true, (29383/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [19, 24, 755, 14, 31, 749, 713], ⟨areaIndex (4,6,9), false, (117773/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [718, 740, 47, 758, 38, 784, 35], ⟨areaIndex (0,7,9), true, (108261/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,3, true⟩, [719, 741, 48, 759, 24, 725], ⟨areaIndex (2,3,7), false, (417867/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [720, 742, 49, 760, 82, 29], ⟨areaIndex (5,1,7), true, (79201/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [9, 15, 17, 759, 803, 801, 95], ⟨areaIndex (0,2,6), true, (139389/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [10, 16, 18, 760, 67, 747, 743], ⟨areaIndex (5,6,9), true, (22059/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [719, 10, 749, 754, 795, 788, 62], ⟨areaIndex (0,6,7), true, (1684/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [720, 11, 750, 755, 777, 40], ⟨areaIndex (2,4,7), true, (150147/1000000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (2,4,7), true, (150147/1000000)⟩, ⟨areaIndex (0,6,7), true, (1684/15625)⟩, ⟨areaIndex (5,6,9), true, (22059/200000)⟩, ⟨areaIndex (0,2,6), true, (139389/1000000)⟩, ⟨areaIndex (5,1,7), true, (79201/500000)⟩, ⟨areaIndex (2,3,7), false, (417867/1000000)⟩, ⟨areaIndex (0,7,9), true, (108261/500000)⟩, ⟨areaIndex (4,6,9), false, (117773/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [721, 12, 751, 756, 89, 38], ⟨areaIndex (3,4,7), true, (154253/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [722, 13, 752, 757, 29, 751], ⟨areaIndex (5,1,7), false, (164269/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 13, 753, 756, 81, 792, 790], ⟨areaIndex (0,1,7), true, (105917/1000000)⟩⟩, ⟨.polynomial 59, [6, 4, 18], ⟨areaIndex (0,2,7), true, (364697/1000000)⟩⟩, ⟨.polynomial 60, [7, 68, 774], ⟨areaIndex (0,2,9), true, (206141/500000)⟩⟩, ⟨.polynomial 60, [746, 8, 775], ⟨areaIndex (0,6,9), false, (331987/1000000)⟩⟩, ⟨.polynomial 61, [61, 803, 29], ⟨areaIndex (0,3,4), true, (13367/31250)⟩⟩, ⟨.polynomial 106, [62, 72, 29], ⟨areaIndex (0,3,5), true, (482703/1000000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (0,3,5), true, (482703/1000000)⟩, ⟨areaIndex (0,3,4), true, (13367/31250)⟩, ⟨areaIndex (0,6,9), false, (331987/1000000)⟩, ⟨areaIndex (0,2,9), true, (206141/500000)⟩, ⟨areaIndex (0,2,7), true, (364697/1000000)⟩, ⟨areaIndex (0,1,7), true, (105917/1000000)⟩, ⟨areaIndex (5,1,7), false, (164269/500000)⟩, ⟨areaIndex (3,4,7), true, (154253/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 64, [58, 14, 759], ⟨areaIndex (0,4,9), true, (104207/250000)⟩⟩, ⟨.polynomial 65, [10, 795, 67], ⟨areaIndex (0,7,8), true, (175021/500000)⟩⟩, ⟨.polynomial 66, [10, 24, 761], ⟨areaIndex (2,4,9), true, (433739/1000000)⟩⟩, ⟨.polynomial 68, [785, 781, 36], ⟨areaIndex (2,1,9), true, (1177/3125)⟩⟩, ⟨.polynomial 0, [11, 777, 771], ⟨areaIndex (3,4,5), true, (340253/1000000)⟩⟩, ⟨.polynomial 107, [36, 776, 44], ⟨areaIndex (3,4,1), true, (3009/6250)⟩⟩, ⟨.polynomial 69, [13, 67, 765], ⟨areaIndex (3,4,9), true, (429617/1000000)⟩⟩, ⟨.polynomial 97, [37, 778, 47], ⟨areaIndex (3,5,1), true, (61659/125000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (3,5,1), true, (61659/125000)⟩, ⟨areaIndex (3,4,9), true, (429617/1000000)⟩, ⟨areaIndex (3,4,1), true, (3009/6250)⟩, ⟨areaIndex (3,4,5), true, (340253/1000000)⟩, ⟨areaIndex (2,1,9), true, (1177/3125)⟩, ⟨areaIndex (2,4,9), true, (433739/1000000)⟩, ⟨areaIndex (0,7,8), true, (175021/500000)⟩, ⟨areaIndex (0,4,9), true, (104207/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 70, [779, 37, 35], ⟨areaIndex (3,1,7), true, (100557/250000)⟩⟩, ⟨.polynomial 71, [780, 83, 42], ⟨areaIndex (3,1,9), true, (418207/1000000)⟩⟩, ⟨.polynomial 1, [777, 774, 22], ⟨areaIndex (4,5,1), true, (172201/500000)⟩⟩, ⟨.polynomial 2, [775, 770, 31], ⟨areaIndex (4,1,9), true, (195803/500000)⟩⟩, ⟨.polynomial 72, [774, 771, 31], ⟨areaIndex (4,6,9), true, (341713/1000000)⟩⟩, ⟨.polynomial 73, [25, 768, 77], ⟨areaIndex (5,1,8), true, (445169/1000000)⟩⟩, ⟨.polynomial 74, [42, 769, 80], ⟨areaIndex (5,6,8), true, (354767/1000000)⟩⟩, ⟨.polynomial 98, [820, 811, 14, 813, 17], ⟨areaIndex (0,4,1), true, (71409/500000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (0,4,1), true, (71409/500000)⟩, ⟨areaIndex (5,6,8), true, (354767/1000000)⟩, ⟨areaIndex (5,1,8), true, (445169/1000000)⟩, ⟨areaIndex (4,6,9), true, (341713/1000000)⟩, ⟨areaIndex (4,1,9), true, (195803/500000)⟩, ⟨areaIndex (4,5,1), true, (172201/500000)⟩, ⟨areaIndex (3,1,9), true, (418207/1000000)⟩, ⟨areaIndex (3,1,7), true, (100557/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 5, [831, 61, 16, 804, 761], ⟨areaIndex (2,3,5), true, (152191/1000000)⟩⟩, ⟨.polynomial 76, [809, 91, 43, 10, 35], ⟨areaIndex (2,3,9), true, (67967/500000)⟩⟩, ⟨.polynomial 77, [809, 63, 806, 10, 56], ⟨areaIndex (3,1,8), true, (147673/1000000)⟩⟩, ⟨.polynomial 6, [805, 778, 16, 783, 748], ⟨areaIndex (2,4,7), true, (150817/1000000)⟩⟩, ⟨.polynomial 79, [14, 779, 13, 784, 749], ⟨areaIndex (3,4,7), true, (154931/1000000)⟩⟩, ⟨.polynomial 109, [787, 8, 786, 88, 37], ⟨areaIndex (4,8,9), true, (54919/500000)⟩⟩, ⟨.polynomial 9, [22, 777, 822, 795, 755], ⟨areaIndex (0,5,7), true, (200017/1000000)⟩⟩, ⟨.polynomial 12, [15, 778, 796, 9, 756], ⟨areaIndex (5,1,7), true, (159517/1000000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (5,1,7), true, (159517/1000000)⟩, ⟨areaIndex (0,5,7), true, (200017/1000000)⟩, ⟨areaIndex (4,8,9), true, (54919/500000)⟩, ⟨areaIndex (3,4,7), true, (154931/1000000)⟩, ⟨areaIndex (2,4,7), true, (150817/1000000)⟩, ⟨areaIndex (3,1,8), true, (147673/1000000)⟩, ⟨areaIndex (2,3,9), true, (67967/500000)⟩, ⟨areaIndex (2,3,5), true, (152191/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 13, [16, 778, 797, 782, 30], ⟨areaIndex (3,5,9), true, (165957/1000000)⟩⟩, ⟨.polynomial 80, [6, 783, 15, 11, 60], ⟨areaIndex (1,8,9), true, (151339/500000)⟩⟩, ⟨.polynomial 15, [86, 71, 826, 814, 763], ⟨areaIndex (0,3,8), true, (20593/125000)⟩⟩, ⟨.polynomial 82, [23, 781, 49, 785, 752], ⟨areaIndex (2,5,9), true, (146179/1000000)⟩⟩, ⟨.polynomial 83, [54, 27, 806, 29, 10, 833, 780], ⟨areaIndex (3,6,9), true, (2717/20000)⟩⟩, ⟨.polynomial 111, [24, 827, 18, 92, 21, 834, 66], ⟨areaIndex (0,5,6), true, (43219/250000)⟩⟩, ⟨.polynomial 84, [18, 93, 20, 835, 23, 828, 67], ⟨areaIndex (0,6,9), true, (182411/1000000)⟩⟩, ⟨.polynomial 85, [5, 836, 9, 829, 19, 825, 33], ⟨areaIndex (4,1,8), true, (225259/1000000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (4,1,8), true, (225259/1000000)⟩, ⟨areaIndex (0,6,9), true, (182411/1000000)⟩, ⟨areaIndex (0,5,6), true, (43219/250000)⟩, ⟨areaIndex (3,6,9), true, (2717/20000)⟩, ⟨areaIndex (2,5,9), true, (146179/1000000)⟩, ⟨areaIndex (0,3,8), true, (20593/125000)⟩, ⟨areaIndex (1,8,9), true, (151339/500000)⟩, ⟨areaIndex (3,5,9), true, (165957/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 18, [42, 92, 810, 832, 4, 826, 773], ⟨areaIndex (2,5,6), true, (3527/31250)⟩⟩, ⟨.polynomial 108, [28, 815, 22, 59, 27, 0, 68], ⟨areaIndex (2,4,6), true, (181869/1000000)⟩⟩, ⟨.polynomial 24, [839, 99, 828, 31, 86, 812, 783], ⟨areaIndex (4,6,8), true, (93487/500000)⟩⟩, ⟨.polynomial 25, [44, 100, 33, 813, 829, 57, 784], ⟨areaIndex (6,7,8), true, (15217/100000)⟩⟩, ⟨.polynomial 112, [22, 18, 17, 8, 81, 32, 71], ⟨areaIndex (2,8,9), true, (677/2000)⟩⟩, ⟨.polynomial 113, [801, 82, 797, 29, 5, 810, 71], ⟨areaIndex (1,7,8), true, (24821/125000)⟩⟩, ⟨.polynomial 101, [851, 9, 834, 64, 41, 809, 774], ⟨areaIndex (0,3,6), true, (105291/1000000)⟩⟩, ⟨.polynomial 32, [812, 7, 794, 33, 84, 803, 75], ⟨areaIndex (3,7,8), true, (192883/1000000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (3,7,8), true, (192883/1000000)⟩, ⟨areaIndex (0,3,6), true, (105291/1000000)⟩, ⟨areaIndex (1,7,8), true, (24821/125000)⟩, ⟨areaIndex (2,8,9), true, (677/2000)⟩, ⟨areaIndex (6,7,8), true, (15217/100000)⟩, ⟨areaIndex (4,6,8), true, (93487/500000)⟩, ⟨areaIndex (2,4,6), true, (181869/1000000)⟩, ⟨areaIndex (2,5,6), true, (3527/31250)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 33, [813, 28, 794, 34, 15, 804, 76], ⟨areaIndex (3,7,9), true, (185167/1000000)⟩⟩, ⟨.polynomial 88, [856, 26, 829, 11, 14, 8, 58], ⟨areaIndex (0,2,8), true, (188117/1000000)⟩⟩, ⟨.polynomial 89, [834, 18, 828, 815, 833, 809, 79], ⟨areaIndex (2,5,7), true, (99969/1000000)⟩⟩, ⟨.polynomial 34, [27, 798, 807, 843, 48, 809, 771], ⟨areaIndex (0,4,7), true, (107479/1000000)⟩⟩, ⟨.polynomial 114, [30, 15, 25, 54, 89, 77, 79], ⟨areaIndex (6,8,9), true, (224643/1000000)⟩⟩, ⟨.polynomial 102, [6, 850, 76], ⟨areaIndex (0,3,4), true, (428603/1000000)⟩⟩, ⟨.polynomial 103, [7, 16, 76], ⟨areaIndex (0,3,5), true, (4859/10000)⟩⟩, ⟨.polynomial 104, [8, 56, 76], ⟨areaIndex (0,3,7), true, (24321/62500)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (0,3,7), true, (24321/62500)⟩, ⟨areaIndex (0,3,5), true, (4859/10000)⟩, ⟨areaIndex (0,3,4), true, (428603/1000000)⟩, ⟨areaIndex (6,8,9), true, (224643/1000000)⟩, ⟨areaIndex (0,4,7), true, (107479/1000000)⟩, ⟨areaIndex (2,5,7), true, (99969/1000000)⟩, ⟨areaIndex (0,2,8), true, (188117/1000000)⟩, ⟨areaIndex (3,7,9), true, (185167/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 38, [9, 17, 19], ⟨areaIndex (0,3,9), true, (6618/15625)⟩⟩, ⟨.polynomial 40, [854, 843, 14], ⟨areaIndex (0,4,8), true, (186487/500000)⟩⟩, ⟨.polynomial 42, [59, 844, 14], ⟨areaIndex (0,7,8), true, (176473/500000)⟩⟩, ⟨.polynomial 92, [845, 20, 6], ⟨areaIndex (0,8,9), true, (250027/500000)⟩⟩, ⟨.polynomial 43, [32, 74, 811], ⟨areaIndex (2,4,9), true, (434409/1000000)⟩⟩, ⟨.polynomial 46, [32, 826, 820], ⟨areaIndex (3,4,5), true, (340931/1000000)⟩⟩, ⟨.polynomial 110, [91, 44, 783], ⟨areaIndex (3,4,9), false, (392559/500000)⟩⟩, ⟨.polynomial 47, [34, 14, 814], ⟨areaIndex (3,4,9), true, (216549/500000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (3,4,9), true, (216549/500000)⟩, ⟨areaIndex (3,4,9), false, (392559/500000)⟩, ⟨areaIndex (3,4,5), true, (340931/1000000)⟩, ⟨areaIndex (2,4,9), true, (434409/1000000)⟩, ⟨areaIndex (0,8,9), true, (250027/500000)⟩, ⟨areaIndex (0,7,8), true, (176473/500000)⟩, ⟨areaIndex (0,4,8), true, (186487/500000)⟩, ⟨areaIndex (0,3,9), true, (6618/15625)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 48, [829, 16, 811], ⟨areaIndex (3,5,8), true, (378883/1000000)⟩⟩, ⟨.polynomial 49, [828, 28, 90], ⟨areaIndex (3,1,9), true, (41949/100000)⟩⟩, ⟨.polynomial 50, [825, 822, 34], ⟨areaIndex (4,5,1), true, (345517/1000000)⟩⟩, ⟨.polynomial 52, [35, 814, 21], ⟨areaIndex (5,1,8), true, (90217/200000)⟩⟩, ⟨.polynomial 53, [88, 815, 24], ⟨areaIndex (5,6,8), true, (357671/1000000)⟩⟩, ⟨.polynomial 94, [2, 77], ⟨areaIndex (5,1,6), true, (19501/100000)⟩⟩, ⟨.polynomial 95, [49, 791], ⟨areaIndex (4,1,6), true, (159039/1000000)⟩⟩, ⟨.polynomial 105, [80, 95], ⟨areaIndex (2,3,5), false, (268651/500000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (2,3,5), false, (268651/500000)⟩, ⟨areaIndex (4,1,6), true, (159039/1000000)⟩, ⟨areaIndex (5,1,6), true, (19501/100000)⟩, ⟨areaIndex (5,6,8), true, (357671/1000000)⟩, ⟨areaIndex (5,1,8), true, (90217/200000)⟩, ⟨areaIndex (4,5,1), true, (345517/1000000)⟩, ⟨areaIndex (3,1,9), true, (41949/100000)⟩, ⟨areaIndex (3,5,8), true, (378883/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 56, [5], ⟨areaIndex (3,4,1), false, (654483/1000000)⟩⟩, ⟨.polynomial 56, [59], ⟨areaIndex (4,5,1), false, (3241/6250)⟩⟩, ⟨.polynomial 57, [12], ⟨areaIndex (3,5,1), false, (659069/1000000)⟩⟩, ⟨.polynomial 57, [59], ⟨areaIndex (3,4,5), false, (63341/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [820, 34, 873, 79, 864, 64, 56], ⟨areaIndex (1,6,9), true, (2993/15625)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 2,3, true⟩, [94, 92, 78, 80, 822, 82], ⟨areaIndex (2,3,6), false, (331447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [819, 848, 39, 81, 24, 862, 14], ⟨areaIndex (3,4,6), true, (232299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [820, 849, 40, 82, 24, 54, 46], ⟨areaIndex (3,5,6), true, (10529/50000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (3,5,6), true, (10529/50000)⟩, ⟨areaIndex (3,4,6), true, (232299/1000000)⟩, ⟨areaIndex (2,3,6), false, (331447/1000000)⟩, ⟨areaIndex (1,6,9), true, (2993/15625)⟩, ⟨areaIndex (3,4,5), false, (63341/125000)⟩, ⟨areaIndex (3,5,1), false, (659069/1000000)⟩, ⟨areaIndex (4,5,1), false, (3241/6250)⟩, ⟨areaIndex (3,4,1), false, (654483/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [821, 850, 41, 83, 24, 96, 31], ⟨areaIndex (3,6,7), true, (89043/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [822, 851, 42, 84, 50, 30, 827], ⟨areaIndex (5,6,7), true, (112887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [822, 3, 879, 35, 79, 65, 838], ⟨areaIndex (1,6,7), true, (133709/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [817, 14, 869, 45, 890, 58, 863], ⟨areaIndex (2,3,6), true, (19863/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [818, 831, 25, 53, 891, 59, 864], ⟨areaIndex (2,3,7), true, (116967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [9, 844, 850, 56, 1, 43, 44], ⟨areaIndex (2,6,7), true, (7413/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [10, 845, 851, 57, 60, 25, 50], ⟨areaIndex (2,7,9), true, (38769/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 846, 852, 58, 14, 12], ⟨areaIndex (3,1,7), false, (537269/1000000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (3,1,7), false, (537269/1000000)⟩, ⟨areaIndex (2,7,9), true, (38769/200000)⟩, ⟨areaIndex (2,6,7), true, (7413/62500)⟩, ⟨areaIndex (2,3,7), true, (116967/1000000)⟩, ⟨areaIndex (2,3,6), true, (19863/200000)⟩, ⟨areaIndex (1,6,7), true, (133709/1000000)⟩, ⟨areaIndex (5,6,7), true, (112887/1000000)⟩, ⟨areaIndex (3,6,7), true, (89043/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [12, 847, 853, 59, 22, 68, 838], ⟨areaIndex (1,7,9), true, (51931/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [13, 848, 854, 60, 52, 68, 91], ⟨areaIndex (6,7,9), true, (157457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [17, 19, 853, 11, 17], ⟨areaIndex (3,4,6), false, (100611/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [18, 20, 854, 12, 29, 16], ⟨areaIndex (3,5,6), false, (356819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 22, 855, 12, 16, 18], ⟨areaIndex (4,5,6), false, (441887/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [18, 23, 856, 13, 30, 850, 814], ⟨areaIndex (4,6,9), false, (9142/15625)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [819, 841, 46, 859, 37, 885, 34], ⟨areaIndex (0,7,9), true, (218379/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [820, 842, 47, 860, 79, 27], ⟨areaIndex (5,1,7), true, (160523/1000000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (5,1,7), true, (160523/1000000)⟩, ⟨areaIndex (0,7,9), true, (218379/1000000)⟩, ⟨areaIndex (4,6,9), false, (9142/15625)⟩, ⟨areaIndex (4,5,6), false, (441887/1000000)⟩, ⟨areaIndex (3,5,6), false, (356819/1000000)⟩, ⟨areaIndex (3,4,6), false, (100611/250000)⟩, ⟨areaIndex (6,7,9), true, (157457/1000000)⟩, ⟨areaIndex (1,7,9), true, (51931/250000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [8, 13, 15, 859, 903, 901, 92], ⟨areaIndex (0,2,6), true, (14003/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [9, 14, 16, 860, 64, 847, 843], ⟨areaIndex (5,6,9), true, (27789/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [819, 9, 849, 854, 895, 888, 59], ⟨areaIndex (0,6,7), true, (27051/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [820, 10, 850, 855, 877, 38], ⟨areaIndex (2,4,7), true, (150931/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [821, 11, 851, 856, 86, 36], ⟨areaIndex (3,4,7), true, (155523/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [822, 12, 852, 857, 27, 851], ⟨areaIndex (5,1,7), false, (40797/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 12, 853, 856, 78, 892, 890], ⟨areaIndex (0,1,7), true, (53203/500000)⟩⟩, ⟨.polynomial 59, [6, 4, 17], ⟨areaIndex (0,2,7), true, (183421/500000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (0,2,7), true, (183421/500000)⟩, ⟨areaIndex (0,1,7), true, (53203/500000)⟩, ⟨areaIndex (5,1,7), false, (40797/125000)⟩, ⟨areaIndex (3,4,7), true, (155523/1000000)⟩, ⟨areaIndex (2,4,7), true, (150931/1000000)⟩, ⟨areaIndex (0,6,7), true, (27051/250000)⟩, ⟨areaIndex (5,6,9), true, (27789/250000)⟩, ⟨areaIndex (0,2,6), true, (14003/100000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 60, [7, 65, 874], ⟨areaIndex (0,2,9), true, (415441/1000000)⟩⟩, ⟨.polynomial 60, [846, 8, 875], ⟨areaIndex (0,6,9), false, (165673/500000)⟩⟩, ⟨.polynomial 61, [59, 903, 27], ⟨areaIndex (0,3,4), true, (43059/100000)⟩⟩, ⟨.polynomial 106, [60, 69, 27], ⟨areaIndex (0,3,5), true, (488747/1000000)⟩⟩, ⟨.polynomial 64, [56, 13, 859], ⟨areaIndex (0,4,9), true, (209429/500000)⟩⟩, ⟨.polynomial 65, [10, 895, 65], ⟨areaIndex (0,7,8), true, (176687/500000)⟩⟩, ⟨.polynomial 66, [10, 23, 861], ⟨areaIndex (2,4,9), true, (27361/62500)⟩⟩, ⟨.polynomial 68, [885, 881, 34], ⟨areaIndex (2,1,9), true, (23597/62500)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (2,1,9), true, (23597/62500)⟩, ⟨areaIndex (2,4,9), true, (27361/62500)⟩, ⟨areaIndex (0,7,8), true, (176687/500000)⟩, ⟨areaIndex (0,4,9), true, (209429/500000)⟩, ⟨areaIndex (0,3,5), true, (488747/1000000)⟩, ⟨areaIndex (0,3,4), true, (43059/100000)⟩, ⟨areaIndex (0,6,9), false, (165673/500000)⟩, ⟨areaIndex (0,2,9), true, (415441/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 0, [11, 877, 871], ⟨areaIndex (3,4,5), true, (341523/1000000)⟩⟩, ⟨.polynomial 107, [34, 876, 42], ⟨areaIndex (3,4,1), true, (242169/500000)⟩⟩, ⟨.polynomial 69, [13, 65, 865], ⟨areaIndex (3,4,9), true, (43369/100000)⟩⟩, ⟨.polynomial 97, [35, 878, 45], ⟨areaIndex (3,5,1), true, (49859/100000)⟩⟩, ⟨.polynomial 70, [879, 35, 33], ⟨areaIndex (3,1,7), true, (80959/200000)⟩⟩, ⟨.polynomial 71, [880, 80, 40], ⟨areaIndex (3,1,9), true, (210201/500000)⟩⟩, ⟨.polynomial 1, [877, 874, 22], ⟨areaIndex (4,5,1), true, (346523/1000000)⟩⟩, ⟨.polynomial 2, [875, 870, 30], ⟨areaIndex (4,1,9), true, (98431/250000)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (4,1,9), true, (98431/250000)⟩, ⟨areaIndex (4,5,1), true, (346523/1000000)⟩, ⟨areaIndex (3,1,9), true, (210201/500000)⟩, ⟨areaIndex (3,1,7), true, (80959/200000)⟩, ⟨areaIndex (3,5,1), true, (49859/100000)⟩, ⟨areaIndex (3,4,9), true, (43369/100000)⟩, ⟨areaIndex (3,4,1), true, (242169/500000)⟩, ⟨areaIndex (3,4,5), true, (341523/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 72, [874, 871, 30], ⟨areaIndex (4,6,9), true, (343457/1000000)⟩⟩, ⟨.polynomial 73, [25, 868, 75], ⟨areaIndex (5,1,8), true, (452091/1000000)⟩⟩, ⟨.polynomial 98, [919, 910, 13, 912, 16], ⟨areaIndex (0,4,1), true, (8979/62500)⟩⟩, ⟨.polynomial 5, [930, 58, 15, 903, 860], ⟨areaIndex (2,3,5), true, (30769/200000)⟩⟩, ⟨.polynomial 76, [908, 87, 40, 9, 33], ⟨areaIndex (2,3,9), true, (138419/1000000)⟩⟩, ⟨.polynomial 77, [908, 60, 905, 9, 53], ⟨areaIndex (3,1,8), true, (151879/1000000)⟩⟩, ⟨.polynomial 6, [904, 877, 15, 882, 847], ⟨areaIndex (2,4,7), true, (151503/1000000)⟩⟩, ⟨.polynomial 79, [13, 878, 12, 883, 848], ⟨areaIndex (3,4,7), true, (39029/250000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (3,4,7), true, (39029/250000)⟩, ⟨areaIndex (2,4,7), true, (151503/1000000)⟩, ⟨areaIndex (3,1,8), true, (151879/1000000)⟩, ⟨areaIndex (2,3,9), true, (138419/1000000)⟩, ⟨areaIndex (2,3,5), true, (30769/200000)⟩, ⟨areaIndex (0,4,1), true, (8979/62500)⟩, ⟨areaIndex (5,1,8), true, (452091/1000000)⟩, ⟨areaIndex (4,6,9), true, (343457/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 109, [886, 7, 885, 85, 35], ⟨areaIndex (4,8,9), true, (22327/200000)⟩⟩, ⟨.polynomial 9, [21, 876, 921, 894, 854], ⟨areaIndex (0,5,7), true, (40209/200000)⟩⟩, ⟨.polynomial 12, [14, 877, 895, 8, 855], ⟨areaIndex (5,1,7), true, (80799/500000)⟩⟩, ⟨.polynomial 13, [15, 877, 896, 881, 29], ⟨areaIndex (3,5,9), true, (42143/250000)⟩⟩, ⟨.polynomial 80, [6, 882, 14, 10, 57], ⟨areaIndex (1,8,9), true, (309807/1000000)⟩⟩, ⟨.polynomial 82, [21, 879, 46, 883, 850], ⟨areaIndex (2,5,9), true, (36813/250000)⟩⟩, ⟨.polynomial 83, [50, 25, 904, 27, 9, 931, 878], ⟨areaIndex (3,6,9), true, (6849/50000)⟩⟩, ⟨.polynomial 111, [22, 925, 16, 88, 19, 932, 62], ⟨areaIndex (0,5,6), true, (43781/250000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (0,5,6), true, (43781/250000)⟩, ⟨areaIndex (3,6,9), true, (6849/50000)⟩, ⟨areaIndex (2,5,9), true, (36813/250000)⟩, ⟨areaIndex (1,8,9), true, (309807/1000000)⟩, ⟨areaIndex (3,5,9), true, (42143/250000)⟩, ⟨areaIndex (5,1,7), true, (80799/500000)⟩, ⟨areaIndex (0,5,7), true, (40209/200000)⟩, ⟨areaIndex (4,8,9), true, (22327/200000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 84, [16, 89, 18, 933, 21, 926, 63], ⟨areaIndex (0,6,9), true, (2886/15625)⟩⟩, ⟨.polynomial 85, [4, 934, 8, 927, 17, 923, 31], ⟨areaIndex (4,1,8), true, (45759/200000)⟩⟩, ⟨.polynomial 18, [40, 88, 908, 930, 4, 924, 871], ⟨areaIndex (2,5,6), true, (22749/200000)⟩⟩, ⟨.polynomial 108, [26, 913, 20, 55, 25, 0, 64], ⟨areaIndex (2,4,6), true, (91999/500000)⟩⟩, ⟨.polynomial 24, [937, 95, 926, 29, 82, 910, 881], ⟨areaIndex (4,6,8), true, (189377/1000000)⟩⟩, ⟨.polynomial 25, [42, 96, 31, 911, 927, 54, 882], ⟨areaIndex (6,7,8), true, (155071/1000000)⟩⟩, ⟨.polynomial 112, [20, 17, 16, 8, 77, 30, 67], ⟨areaIndex (2,8,9), true, (43241/125000)⟩⟩, ⟨.polynomial 113, [899, 78, 895, 27, 5, 908, 67], ⟨areaIndex (1,7,8), true, (203033/1000000)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (1,7,8), true, (203033/1000000)⟩, ⟨areaIndex (2,8,9), true, (43241/125000)⟩, ⟨areaIndex (6,7,8), true, (155071/1000000)⟩, ⟨areaIndex (4,6,8), true, (189377/1000000)⟩, ⟨areaIndex (2,4,6), true, (91999/500000)⟩, ⟨areaIndex (2,5,6), true, (22749/200000)⟩, ⟨areaIndex (4,1,8), true, (45759/200000)⟩, ⟨areaIndex (0,6,9), true, (2886/15625)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 101, [949, 9, 932, 60, 39, 907, 872], ⟨areaIndex (0,3,6), true, (106021/1000000)⟩⟩, ⟨.polynomial 32, [910, 7, 892, 31, 80, 901, 71], ⟨areaIndex (3,7,8), true, (39169/200000)⟩⟩, ⟨.polynomial 33, [911, 26, 892, 32, 14, 902, 72], ⟨areaIndex (3,7,9), true, (93853/500000)⟩⟩, ⟨.polynomial 89, [931, 16, 925, 912, 930, 906, 74], ⟨areaIndex (2,5,7), true, (20113/200000)⟩⟩, ⟨.polynomial 34, [25, 895, 904, 940, 45, 906, 868], ⟨areaIndex (0,4,7), true, (107631/1000000)⟩⟩, ⟨.polynomial 114, [27, 14, 23, 51, 84, 72, 74], ⟨areaIndex (6,8,9), true, (45939/200000)⟩⟩, ⟨.polynomial 102, [5, 947, 71], ⟨areaIndex (0,3,4), true, (10783/25000)⟩⟩, ⟨.polynomial 103, [6, 15, 71], ⟨areaIndex (0,3,5), true, (19669/40000)⟩⟩]
def state108 : List Endpoint := [⟨areaIndex (0,3,5), true, (19669/40000)⟩, ⟨areaIndex (0,3,4), true, (10783/25000)⟩, ⟨areaIndex (6,8,9), true, (45939/200000)⟩, ⟨areaIndex (0,4,7), true, (107631/1000000)⟩, ⟨areaIndex (2,5,7), true, (20113/200000)⟩, ⟨areaIndex (3,7,9), true, (93853/500000)⟩, ⟨areaIndex (3,7,8), true, (39169/200000)⟩, ⟨areaIndex (0,3,6), true, (106021/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 104, [7, 53, 71], ⟨areaIndex (0,3,7), true, (392311/1000000)⟩⟩, ⟨.polynomial 38, [8, 16, 18], ⟨areaIndex (0,3,9), true, (85541/200000)⟩⟩, ⟨.polynomial 40, [951, 940, 13], ⟨areaIndex (0,4,8), true, (375377/1000000)⟩⟩, ⟨.polynomial 42, [56, 941, 13], ⟨areaIndex (0,7,8), true, (14251/40000)⟩⟩, ⟨.polynomial 92, [942, 19, 6], ⟨areaIndex (0,8,9), true, (507399/1000000)⟩⟩, ⟨.polynomial 43, [30, 70, 908], ⟨areaIndex (2,4,9), true, (109587/250000)⟩⟩, ⟨.polynomial 46, [30, 923, 917], ⟨areaIndex (3,4,5), true, (85529/250000)⟩⟩, ⟨.polynomial 110, [86, 41, 880], ⟨areaIndex (3,4,9), false, (780957/1000000)⟩⟩]
def state109 : List Endpoint := [⟨areaIndex (3,4,9), false, (780957/1000000)⟩, ⟨areaIndex (3,4,5), true, (85529/250000)⟩, ⟨areaIndex (2,4,9), true, (109587/250000)⟩, ⟨areaIndex (0,8,9), true, (507399/1000000)⟩, ⟨areaIndex (0,7,8), true, (14251/40000)⟩, ⟨areaIndex (0,4,8), true, (375377/1000000)⟩, ⟨areaIndex (0,3,9), true, (85541/200000)⟩, ⟨areaIndex (0,3,7), true, (392311/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 47, [32, 13, 911], ⟨areaIndex (3,4,9), true, (218411/500000)⟩⟩, ⟨.polynomial 48, [926, 15, 908], ⟨areaIndex (3,5,8), true, (76369/200000)⟩⟩, ⟨.polynomial 49, [925, 27, 85], ⟨areaIndex (3,1,9), true, (105383/250000)⟩⟩, ⟨.polynomial 50, [922, 919, 32], ⟨areaIndex (4,5,1), true, (173799/500000)⟩⟩, ⟨.polynomial 52, [33, 911, 20], ⟨areaIndex (5,1,8), true, (457631/1000000)⟩⟩, ⟨.polynomial 53, [83, 912, 23], ⟨areaIndex (5,6,8), true, (180479/500000)⟩⟩, ⟨.polynomial 94, [2, 73], ⟨areaIndex (5,1,6), true, (49363/250000)⟩⟩, ⟨.polynomial 95, [46, 888], ⟨areaIndex (4,1,6), true, (159851/1000000)⟩⟩]
def state110 : List Endpoint := [⟨areaIndex (4,1,6), true, (159851/1000000)⟩, ⟨areaIndex (5,1,6), true, (49363/250000)⟩, ⟨areaIndex (5,6,8), true, (180479/500000)⟩, ⟨areaIndex (5,1,8), true, (457631/1000000)⟩, ⟨areaIndex (4,5,1), true, (173799/500000)⟩, ⟨areaIndex (3,1,9), true, (105383/250000)⟩, ⟨areaIndex (3,5,8), true, (76369/200000)⟩, ⟨areaIndex (3,4,9), true, (218411/500000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 105, [76, 90], ⟨areaIndex (2,3,5), false, (105567/200000)⟩⟩, ⟨.polynomial 56, [5], ⟨areaIndex (3,4,1), false, (326201/500000)⟩⟩, ⟨.polynomial 56, [56], ⟨areaIndex (4,5,1), false, (257831/500000)⟩⟩, ⟨.polynomial 57, [12], ⟨areaIndex (3,5,1), false, (164471/250000)⟩⟩, ⟨.polynomial 57, [56], ⟨areaIndex (3,4,5), false, (50141/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [917, 33, 970, 76, 961, 61, 53], ⟨areaIndex (1,6,9), true, (96191/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [915, 944, 37, 77, 23, 958, 13], ⟨areaIndex (3,4,6), true, (234057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [916, 945, 38, 78, 23, 51, 43], ⟨areaIndex (3,5,6), true, (26647/125000)⟩⟩]
def state111 : List Endpoint := [⟨areaIndex (3,5,6), true, (26647/125000)⟩, ⟨areaIndex (3,4,6), true, (234057/1000000)⟩, ⟨areaIndex (1,6,9), true, (96191/500000)⟩, ⟨areaIndex (3,4,5), false, (50141/100000)⟩, ⟨areaIndex (3,5,1), false, (164471/250000)⟩, ⟨areaIndex (4,5,1), false, (257831/500000)⟩, ⟨areaIndex (3,4,1), false, (326201/500000)⟩, ⟨areaIndex (2,3,5), false, (105567/200000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [917, 946, 39, 79, 23, 91, 29], ⟨areaIndex (3,6,7), true, (17989/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [918, 947, 40, 80, 47, 29, 923], ⟨areaIndex (5,6,7), true, (113279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [918, 3, 975, 33, 75, 61, 934], ⟨areaIndex (1,6,7), true, (134191/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [913, 13, 965, 43, 986, 55, 959], ⟨areaIndex (2,3,6), true, (99491/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [914, 927, 24, 50, 987, 56, 960], ⟨areaIndex (2,3,7), true, (117869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [8, 940, 946, 53, 1, 41, 42], ⟨areaIndex (2,6,7), true, (119603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [9, 941, 947, 54, 57, 24, 48], ⟨areaIndex (2,7,9), true, (196799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [10, 942, 948, 55, 13, 11], ⟨areaIndex (3,1,7), false, (106969/200000)⟩⟩]
def state112 : List Endpoint := [⟨areaIndex (3,1,7), false, (106969/200000)⟩, ⟨areaIndex (2,7,9), true, (196799/1000000)⟩, ⟨areaIndex (2,6,7), true, (119603/1000000)⟩, ⟨areaIndex (2,3,7), true, (117869/1000000)⟩, ⟨areaIndex (2,3,6), true, (99491/1000000)⟩, ⟨areaIndex (1,6,7), true, (134191/1000000)⟩, ⟨areaIndex (5,6,7), true, (113279/1000000)⟩, ⟨areaIndex (3,6,7), true, (17989/100000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 943, 949, 56, 21, 64, 934], ⟨areaIndex (1,7,9), true, (13107/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 944, 950, 57, 50, 64, 87], ⟨areaIndex (6,7,9), true, (19879/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 18, 949, 11, 16], ⟨areaIndex (3,4,6), false, (399551/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 20, 950, 11, 14, 16], ⟨areaIndex (4,5,6), false, (43849/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [16, 21, 951, 12, 28, 945, 909], ⟨areaIndex (4,6,9), false, (581563/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [914, 936, 43, 954, 35, 980, 32], ⟨areaIndex (0,7,9), true, (220333/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [915, 937, 44, 955, 74, 25], ⟨areaIndex (5,1,7), true, (162539/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 12, 14, 954, 998, 996, 87], ⟨areaIndex (0,2,6), true, (17577/125000)⟩⟩]
def state113 : List Endpoint := [⟨areaIndex (0,2,6), true, (17577/125000)⟩, ⟨areaIndex (5,1,7), true, (162539/1000000)⟩, ⟨areaIndex (0,7,9), true, (220333/1000000)⟩, ⟨areaIndex (4,6,9), false, (581563/1000000)⟩, ⟨areaIndex (4,5,6), false, (43849/100000)⟩, ⟨areaIndex (3,4,6), false, (399551/1000000)⟩, ⟨areaIndex (6,7,9), true, (19879/125000)⟩, ⟨areaIndex (1,7,9), true, (13107/62500)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [913, 7, 943, 948, 989, 982, 55], ⟨areaIndex (0,6,7), true, (54297/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [914, 8, 944, 949, 971, 35], ⟨areaIndex (2,4,7), true, (379/2500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [915, 9, 945, 950, 80, 33], ⟨areaIndex (3,4,7), true, (156649/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [916, 10, 946, 951, 24, 945], ⟨areaIndex (5,1,7), false, (20279/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [7, 10, 947, 950, 73, 986, 984], ⟨areaIndex (0,1,7), true, (53427/500000)⟩⟩, ⟨.polynomial 59, [5, 4, 15], ⟨areaIndex (0,2,7), true, (368813/1000000)⟩⟩, ⟨.polynomial 60, [6, 61, 968], ⟨areaIndex (0,2,9), true, (5229/12500)⟩⟩, ⟨.polynomial 60, [940, 7, 969], ⟨areaIndex (0,6,9), false, (8269/25000)⟩⟩]
def state114 : List Endpoint := [⟨areaIndex (0,6,9), false, (8269/25000)⟩, ⟨areaIndex (0,2,9), true, (5229/12500)⟩, ⟨areaIndex (0,2,7), true, (368813/1000000)⟩, ⟨areaIndex (0,1,7), true, (53427/500000)⟩, ⟨areaIndex (5,1,7), false, (20279/62500)⟩, ⟨areaIndex (3,4,7), true, (156649/1000000)⟩, ⟨areaIndex (2,4,7), true, (379/2500)⟩, ⟨areaIndex (0,6,7), true, (54297/500000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 61, [55, 997, 25], ⟨areaIndex (0,3,4), true, (216539/500000)⟩⟩, ⟨.polynomial 106, [56, 65, 25], ⟨areaIndex (0,3,5), true, (494321/1000000)⟩⟩, ⟨.polynomial 64, [53, 12, 953], ⟨areaIndex (0,4,9), true, (105241/250000)⟩⟩, ⟨.polynomial 65, [10, 989, 61], ⟨areaIndex (0,7,8), true, (71333/200000)⟩⟩, ⟨.polynomial 66, [10, 21, 955], ⟨areaIndex (2,4,9), true, (441399/1000000)⟩⟩, ⟨.polynomial 68, [979, 975, 31], ⟨areaIndex (2,1,9), true, (189191/500000)⟩⟩, ⟨.polynomial 0, [11, 971, 965], ⟨areaIndex (3,4,5), true, (342649/1000000)⟩⟩, ⟨.polynomial 107, [32, 970, 39], ⟨areaIndex (3,4,1), true, (121727/250000)⟩⟩]
def state115 : List Endpoint := [⟨areaIndex (3,4,1), true, (121727/250000)⟩, ⟨areaIndex (3,4,5), true, (342649/1000000)⟩, ⟨areaIndex (2,1,9), true, (189191/500000)⟩, ⟨areaIndex (2,4,9), true, (441399/1000000)⟩, ⟨areaIndex (0,7,8), true, (71333/200000)⟩, ⟨areaIndex (0,4,9), true, (105241/250000)⟩, ⟨areaIndex (0,3,5), true, (494321/1000000)⟩, ⟨areaIndex (0,3,4), true, (216539/500000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 69, [13, 61, 959], ⟨areaIndex (3,4,9), true, (87471/200000)⟩⟩, ⟨.polynomial 97, [33, 972, 42], ⟨areaIndex (3,5,1), true, (125907/250000)⟩⟩, ⟨.polynomial 70, [973, 33, 31], ⟨areaIndex (3,1,7), true, (407081/1000000)⟩⟩, ⟨.polynomial 71, [974, 76, 37], ⟨areaIndex (3,1,9), true, (211181/500000)⟩⟩, ⟨.polynomial 1, [971, 968, 21], ⟨areaIndex (4,5,1), true, (348539/1000000)⟩⟩, ⟨.polynomial 2, [969, 964, 28], ⟨areaIndex (4,1,9), true, (6183/15625)⟩⟩, ⟨.polynomial 72, [968, 965, 28], ⟨areaIndex (4,6,9), true, (43129/125000)⟩⟩, ⟨.polynomial 73, [24, 962, 71], ⟨areaIndex (5,1,8), true, (114643/250000)⟩⟩]
def state116 : List Endpoint := [⟨areaIndex (5,1,8), true, (114643/250000)⟩, ⟨areaIndex (4,6,9), true, (43129/125000)⟩, ⟨areaIndex (4,1,9), true, (6183/15625)⟩, ⟨areaIndex (4,5,1), true, (348539/1000000)⟩, ⟨areaIndex (3,1,9), true, (211181/500000)⟩, ⟨areaIndex (3,1,7), true, (407081/1000000)⟩, ⟨areaIndex (3,5,1), true, (125907/250000)⟩, ⟨areaIndex (3,4,9), true, (87471/200000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 115, [1023, 983, 15, 996, 953], ⟨areaIndex (2,3,4), true, (46641/500000)⟩⟩, ⟨.polynomial 5, [1024, 55, 15, 997, 954], ⟨areaIndex (2,3,5), true, (155359/1000000)⟩⟩, ⟨.polynomial 76, [1, 83, 38, 9, 31], ⟨areaIndex (2,3,9), true, (35221/250000)⟩⟩, ⟨.polynomial 77, [1002, 57, 999, 9, 50], ⟨areaIndex (3,1,8), true, (39003/250000)⟩⟩, ⟨.polynomial 79, [12, 971, 11, 976, 941], ⟨areaIndex (3,4,7), true, (157177/1000000)⟩⟩, ⟨.polynomial 109, [979, 6, 978, 80, 33], ⟨areaIndex (4,8,9), true, (113343/1000000)⟩⟩, ⟨.polynomial 12, [12, 969, 987, 6, 947], ⟨areaIndex (5,1,7), true, (40889/250000)⟩⟩, ⟨.polynomial 13, [13, 969, 988, 973, 27], ⟨areaIndex (3,5,9), true, (171009/1000000)⟩⟩]
def state117 : List Endpoint := [⟨areaIndex (3,5,9), true, (171009/1000000)⟩, ⟨areaIndex (5,1,7), true, (40889/250000)⟩, ⟨areaIndex (4,8,9), true, (113343/1000000)⟩, ⟨areaIndex (3,4,7), true, (157177/1000000)⟩, ⟨areaIndex (3,1,8), true, (39003/250000)⟩, ⟨areaIndex (2,3,9), true, (35221/250000)⟩, ⟨areaIndex (2,3,5), true, (155359/1000000)⟩, ⟨areaIndex (2,3,4), true, (46641/500000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 80, [4, 974, 12, 8, 52], ⟨areaIndex (1,8,9), true, (316457/1000000)⟩⟩, ⟨.polynomial 82, [19, 971, 42, 975, 942], ⟨areaIndex (2,5,9), true, (148227/1000000)⟩⟩, ⟨.polynomial 83, [46, 23, 996, 25, 7, 1023, 970], ⟨areaIndex (3,6,9), true, (69029/500000)⟩⟩, ⟨.polynomial 111, [20, 1017, 14, 82, 17, 1024, 57], ⟨areaIndex (0,5,6), true, (177277/1000000)⟩⟩, ⟨.polynomial 84, [14, 83, 16, 1025, 19, 1018, 58], ⟨areaIndex (0,6,9), true, (186859/1000000)⟩⟩, ⟨.polynomial 85, [4, 1026, 7, 1019, 15, 1015, 29], ⟨areaIndex (4,1,8), true, (232109/1000000)⟩⟩, ⟨.polynomial 24, [1027, 87, 1016, 25, 75, 1000, 971], ⟨areaIndex (4,6,8), true, (95797/500000)⟩⟩, ⟨.polynomial 25, [38, 88, 27, 1001, 1017, 48, 972], ⟨areaIndex (6,7,8), true, (157763/1000000)⟩⟩]
def state118 : List Endpoint := [⟨areaIndex (6,7,8), true, (157763/1000000)⟩, ⟨areaIndex (4,6,8), true, (95797/500000)⟩, ⟨areaIndex (4,1,8), true, (232109/1000000)⟩, ⟨areaIndex (0,6,9), true, (186859/1000000)⟩, ⟨areaIndex (0,5,6), true, (177277/1000000)⟩, ⟨areaIndex (3,6,9), true, (69029/500000)⟩, ⟨areaIndex (2,5,9), true, (148227/1000000)⟩, ⟨areaIndex (1,8,9), true, (316457/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 101, [1037, 5, 1020, 52, 33, 995, 960], ⟨areaIndex (0,3,6), true, (106693/1000000)⟩⟩, ⟨.polynomial 32, [998, 3, 980, 25, 71, 989, 62], ⟨areaIndex (3,7,8), true, (198541/1000000)⟩⟩, ⟨.polynomial 33, [999, 20, 980, 26, 10, 990, 63], ⟨areaIndex (3,7,9), true, (95011/500000)⟩⟩, ⟨.polynomial 116, [43, 6, 1005], ⟨areaIndex (0,2,9), true, (16819/40000)⟩⟩, ⟨.polynomial 102, [3, 1033, 61], ⟨areaIndex (0,3,4), true, (347/800)⟩⟩, ⟨.polynomial 104, [4, 44, 60], ⟨areaIndex (0,3,7), true, (395177/1000000)⟩⟩, ⟨.polynomial 40, [1035, 1024, 7], ⟨areaIndex (0,4,8), true, (188797/500000)⟩⟩, ⟨.polynomial 46, [18, 1004, 998], ⟨areaIndex (3,4,5), true, (343177/1000000)⟩⟩]
def state119 : List Endpoint := [⟨areaIndex (3,4,5), true, (343177/1000000)⟩, ⟨areaIndex (0,4,8), true, (188797/500000)⟩, ⟨areaIndex (0,3,7), true, (395177/1000000)⟩, ⟨areaIndex (0,3,4), true, (347/800)⟩, ⟨areaIndex (0,2,9), true, (16819/40000)⟩, ⟨areaIndex (3,7,9), true, (95011/500000)⟩, ⟨areaIndex (3,7,8), true, (198541/1000000)⟩, ⟨areaIndex (0,3,6), true, (106693/1000000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 47, [19, 5, 991], ⟨areaIndex (3,4,9), true, (440199/1000000)⟩⟩, ⟨.polynomial 48, [1006, 7, 988], ⟨areaIndex (3,5,8), true, (384541/1000000)⟩⟩, ⟨.polynomial 49, [1005, 15, 68], ⟨areaIndex (3,1,9), true, (5293/12500)⟩⟩, ⟨.polynomial 50, [1002, 999, 20], ⟨areaIndex (4,5,1), true, (87389/250000)⟩⟩, ⟨.polynomial 53, [66, 991, 12], ⟨areaIndex (5,6,8), true, (182021/500000)⟩⟩, ⟨.polynomial 56, [1], ⟨areaIndex (3,4,1), false, (162611/250000)⟩⟩, ⟨.polynomial 57, [6], ⟨areaIndex (3,5,1), false, (656823/1000000)⟩⟩, ⟨.polynomial 57, [37], ⟨areaIndex (3,4,5), false, (124093/250000)⟩⟩]
def state120 : List Endpoint := [⟨areaIndex (3,4,5), false, (124093/250000)⟩, ⟨areaIndex (3,5,1), false, (656823/1000000)⟩, ⟨areaIndex (3,4,1), false, (162611/250000)⟩, ⟨areaIndex (5,6,8), true, (182021/500000)⟩, ⟨areaIndex (4,5,1), true, (87389/250000)⟩, ⟨areaIndex (3,1,9), true, (5293/12500)⟩, ⟨areaIndex (3,5,8), true, (384541/1000000)⟩, ⟨areaIndex (3,4,9), true, (440199/1000000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [989, 1018, 19, 56, 11, 31, 7], ⟨areaIndex (3,4,6), true, (235821/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [990, 1019, 20, 57, 11, 68, 14], ⟨areaIndex (3,6,7), true, (90771/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [990, 1, 1047, 17, 53, 39, 1006], ⟨areaIndex (1,6,7), true, (134629/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [985, 6, 1037, 23, 1058, 33, 1031], ⟨areaIndex (2,3,6), true, (99653/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [4, 1011, 1017, 31, 6, 5], ⟨areaIndex (3,1,7), false, (266283/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [5, 1012, 1018, 32, 10, 39, 1003], ⟨areaIndex (1,7,9), true, (211627/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 3, 4, 1017, 1061, 1059, 56], ⟨areaIndex (0,2,6), true, (35291/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [976, 1, 1006, 1011, 1052, 1045, 26], ⟨areaIndex (0,6,7), true, (108961/1000000)⟩⟩]
def state121 : List Endpoint := [⟨areaIndex (0,6,7), true, (108961/1000000)⟩, ⟨areaIndex (0,2,6), true, (35291/250000)⟩, ⟨areaIndex (1,7,9), true, (211627/1000000)⟩, ⟨areaIndex (3,1,7), false, (266283/500000)⟩, ⟨areaIndex (2,3,6), true, (99653/1000000)⟩, ⟨areaIndex (1,6,7), true, (134629/1000000)⟩, ⟨areaIndex (3,6,7), true, (90771/500000)⟩, ⟨areaIndex (3,4,6), true, (235821/1000000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-16819/40000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-188797/500000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-189191/500000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-384541/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-6183/15625),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-108961/1000000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor20 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
def factor22 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-99653/1000000),[])]
def factor24 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
namespace CoordinateRelation25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor26 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-148227/1000000),[])]
def factor27 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-440199/1000000),[])]
def factor28 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-171009/1000000),[])]
def factor29 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-35291/250000),[])]
def factor30 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-407081/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,9), true, (16819/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((16819/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (188797/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((188797/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,9), true, (189191/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((189191/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,8), true, (384541/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((384541/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (6183/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((6183/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,7), true, (108961/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((108961/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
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
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (99653/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((99653/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation25.terms (by simpa [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (2,5,9), true, (148227/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((148227/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,9), true, (440199/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((440199/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,9), true, (171009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((171009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,6), true, (35291/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((35291/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,7), true, (407081/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((407081/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((109751/500000),(411117/1000000)), ((156801/500000),(9671/25000)), ((613973/1000000),(26093/40000)), ((56939/100000),(687211/1000000)), ((148171/250000),(619943/1000000)), ((533257/1000000),(313227/500000)), ((14283/62500),(431881/1000000)), ((2477/8000),(401811/1000000)), ((156033/250000),(189307/250000)), ((121661/200000),(647093/1000000)), ((486761/500000),1), ((248923/1000000),(309617/1000000)), ((185489/500000),(24727/62500)), ((240643/250000),1)]

def box0 : Box := [((137411/1000000),(550643/1000000)), ((115203/500000),(550643/1000000)), ((226423/500000),(11694/15625)), ((493717/1000000),(827849/1000000)), ((113281/250000),(827849/1000000)), ((113281/250000),(843977/1000000)), ((25991/200000),(5957/12500)), ((221347/1000000),(122087/200000)), ((532939/1000000),(833687/1000000)), ((545989/1000000),(52239/62500)), ((83743/100000),1), ((155663/1000000),(90051/200000)), ((170479/1000000),(31657/55000)), ((416939/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(137411/1000000)⟩, ⟨1,1,true,(115203/500000)⟩, ⟨2,3,true,(493717/1000000)⟩, ⟨2,11,false,(90051/200000)⟩, ⟨3,11,true,(155663/1000000)⟩, ⟨4,12,true,(170479/1000000)⟩, ⟨5,2,false,(11694/15625)⟩, ⟨5,10,true,(83743/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((137411/1000000),(550643/1000000)), ((115203/500000),(550643/1000000)), ((226423/500000),(11694/15625)), ((493717/1000000),(827849/1000000)), ((113281/250000),(827849/1000000)), ((113281/250000),(754241/1000000)), ((15077/100000),(472637/1000000)), ((116581/500000),(300601/500000)), ((546003/1000000),(833687/1000000)), ((567757/1000000),(52239/62500)), ((83743/100000),1), ((155663/1000000),(90051/200000)), ((170479/1000000),(31657/55000)), ((213939/250000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(754241/1000000)⟩, ⟨6,13,true,(213939/250000)⟩, ⟨7,6,true,(15077/100000)⟩, ⟨8,7,false,(300601/500000)⟩, ⟨9,9,true,(567757/1000000)⟩, ⟨10,7,true,(116581/500000)⟩, ⟨11,6,false,(472637/1000000)⟩, ⟨12,8,true,(546003/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((137411/1000000),(550643/1000000)), ((115203/500000),(550643/1000000)), ((113281/250000),(11694/15625)), ((493717/1000000),(11694/15625)), ((113281/250000),(11694/15625)), ((493717/1000000),(754241/1000000)), ((15077/100000),(472637/1000000)), ((116581/500000),(588661/1000000)), ((546003/1000000),(805833/1000000)), ((567757/1000000),(816161/1000000)), ((83743/100000),1), ((155663/1000000),(90051/200000)), ((170479/1000000),(31657/55000)), ((213939/250000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(816161/1000000)⟩, ⟨14,8,false,(805833/1000000)⟩, ⟨15,7,false,(588661/1000000)⟩, ⟨16,3,false,(754241/1000000)⟩, ⟨16,5,true,(493717/1000000)⟩, ⟨17,2,true,(113281/250000)⟩, ⟨17,4,false,(11694/15625)⟩, ⟨18,3,false,(11694/15625)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((179533/1000000),(502951/1000000)), ((131763/500000),(502951/1000000)), ((113281/250000),(11694/15625)), ((533257/1000000),(11694/15625)), ((493717/1000000),(11694/15625)), ((493717/1000000),(754241/1000000)), ((15077/100000),(472637/1000000)), ((116581/500000),(556519/1000000)), ((546003/1000000),(805833/1000000)), ((567757/1000000),(816161/1000000)), ((83743/100000),1), ((155663/1000000),(185411/500000)), ((170479/1000000),(31657/55000)), ((213939/250000),1)]
def cutGroup3 : List Cut := [⟨18,4,true,(493717/1000000)⟩, ⟨19,1,false,(502951/1000000)⟩, ⟨20,0,false,(502951/1000000)⟩, ⟨21,7,false,(556519/1000000)⟩, ⟨0,0,true,(179533/1000000)⟩, ⟨1,1,true,(131763/500000)⟩, ⟨2,3,true,(533257/1000000)⟩, ⟨2,11,false,(185411/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((179533/1000000),(502951/1000000)), ((131763/500000),(248811/500000)), ((6429/12500),(687211/1000000)), ((533257/1000000),(11694/15625)), ((493717/1000000),(11694/15625)), ((493717/1000000),(350309/500000)), ((15077/100000),(472637/1000000)), ((116581/500000),(556519/1000000)), ((546003/1000000),(805833/1000000)), ((567757/1000000),(816161/1000000)), ((44561/50000),1), ((47949/250000),(185411/500000)), ((256107/1000000),(31657/55000)), ((179911/200000),1)]
def cutGroup4 : List Cut := [⟨3,1,false,(248811/500000)⟩, ⟨3,2,true,(6429/12500)⟩, ⟨3,11,true,(47949/250000)⟩, ⟨4,12,true,(256107/1000000)⟩, ⟨5,2,false,(687211/1000000)⟩, ⟨5,10,true,(44561/50000)⟩, ⟨6,5,false,(350309/500000)⟩, ⟨6,13,true,(179911/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((179533/1000000),(502951/1000000)), ((131763/500000),(248811/500000)), ((6429/12500),(687211/1000000)), ((533257/1000000),(11694/15625)), ((493717/1000000),(11694/15625)), ((493717/1000000),(350309/500000)), ((178473/1000000),(431881/1000000)), ((274721/1000000),(556519/1000000)), ((73813/125000),(805833/1000000)), ((121661/200000),(816161/1000000)), ((44561/50000),1), ((47949/250000),(185411/500000)), ((256107/1000000),(273301/500000)), ((179911/200000),1)]
def cutGroup5 : List Cut := [⟨22,12,false,(22589/40000)⟩, ⟨23,7,true,(47041/200000)⟩, ⟨7,6,true,(178473/1000000)⟩, ⟨24,12,false,(273301/500000)⟩, ⟨9,9,true,(121661/200000)⟩, ⟨10,7,true,(274721/1000000)⟩, ⟨11,6,false,(431881/1000000)⟩, ⟨12,8,true,(73813/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((179533/1000000),(502951/1000000)), ((131763/500000),(248811/500000)), ((6429/12500),(687211/1000000)), ((533257/1000000),(687211/1000000)), ((533257/1000000),(687211/1000000)), ((533257/1000000),(350309/500000)), ((178473/1000000),(431881/1000000)), ((274721/1000000),(515963/1000000)), ((73813/125000),(189307/250000)), ((121661/200000),(385261/500000)), ((44561/50000),1), ((47949/250000),(185411/500000)), ((256107/1000000),(273301/500000)), ((179911/200000),1)]
def cutGroup6 : List Cut := [⟨13,9,false,(385261/500000)⟩, ⟨14,8,false,(189307/250000)⟩, ⟨15,7,false,(515963/1000000)⟩, ⟨16,3,false,(350309/500000)⟩, ⟨16,5,true,(533257/1000000)⟩, ⟨17,4,false,(687211/1000000)⟩, ⟨18,3,false,(687211/1000000)⟩, ⟨18,4,true,(533257/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((109751/500000),(229341/500000)), ((156801/500000),(229341/500000)), ((533257/1000000),(687211/1000000)), ((56939/100000),(687211/1000000)), ((533257/1000000),(687211/1000000)), ((533257/1000000),(350309/500000)), ((178473/1000000),(431881/1000000)), ((274721/1000000),(515963/1000000)), ((73813/125000),(189307/250000)), ((121661/200000),(385261/500000)), ((44561/50000),1), ((47949/250000),(309617/1000000)), ((284619/1000000),(273301/500000)), ((179911/200000),1)]
def cutGroup7 : List Cut := [⟨19,1,false,(229341/500000)⟩, ⟨20,0,false,(229341/500000)⟩, ⟨25,2,true,(533257/1000000)⟩, ⟨0,0,true,(109751/500000)⟩, ⟨1,1,true,(156801/500000)⟩, ⟨1,12,true,(284619/1000000)⟩, ⟨2,3,true,(56939/100000)⟩, ⟨2,11,false,(309617/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((109751/500000),(229341/500000)), ((156801/500000),(9671/25000)), ((613973/1000000),(26093/40000)), ((56939/100000),(687211/1000000)), ((533257/1000000),(619943/1000000)), ((533257/1000000),(350309/500000)), ((178473/1000000),(431881/1000000)), ((274721/1000000),(515963/1000000)), ((73813/125000),(189307/250000)), ((121661/200000),(385261/500000)), ((486761/500000),1), ((248923/1000000),(309617/1000000)), ((185489/500000),(67373/125000)), ((179911/200000),1)]
def cutGroup8 : List Cut := [⟨3,1,false,(9671/25000)⟩, ⟨3,2,true,(613973/1000000)⟩, ⟨3,11,true,(248923/1000000)⟩, ⟨26,12,false,(67373/125000)⟩, ⟨4,12,true,(185489/500000)⟩, ⟨5,2,false,(26093/40000)⟩, ⟨5,4,false,(619943/1000000)⟩, ⟨5,10,true,(486761/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((109751/500000),(229341/500000)), ((156801/500000),(9671/25000)), ((613973/1000000),(26093/40000)), ((56939/100000),(687211/1000000)), ((570231/1000000),(619943/1000000)), ((533257/1000000),(313227/500000)), ((178473/1000000),(431881/1000000)), ((274721/1000000),(515963/1000000)), ((73813/125000),(189307/250000)), ((121661/200000),(385261/500000)), ((486761/500000),1), ((248923/1000000),(309617/1000000)), ((185489/500000),(42069/100000)), ((240643/250000),1)]
def cutGroup9 : List Cut := [⟨27,12,false,(107029/200000)⟩, ⟨28,12,false,(452187/1000000)⟩, ⟨6,5,false,(126619/200000)⟩, ⟨6,13,true,(942373/1000000)⟩, ⟨22,4,true,(570231/1000000)⟩, ⟨22,5,false,(313227/500000)⟩, ⟨22,12,false,(42069/100000)⟩, ⟨22,13,true,(240643/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((109751/500000),(411117/1000000)), ((156801/500000),(9671/25000)), ((613973/1000000),(26093/40000)), ((56939/100000),(687211/1000000)), ((148171/250000),(619943/1000000)), ((533257/1000000),(313227/500000)), ((14283/62500),(431881/1000000)), ((2477/8000),(515963/1000000)), ((73813/125000),(189307/250000)), ((121661/200000),(647093/1000000)), ((486761/500000),1), ((248923/1000000),(309617/1000000)), ((185489/500000),(24727/62500)), ((240643/250000),1)]
def cutGroup10 : List Cut := [⟨29,7,true,(277139/1000000)⟩, ⟨23,7,true,(147101/500000)⟩, ⟨7,0,false,(411117/1000000)⟩, ⟨7,6,true,(14283/62500)⟩, ⟨30,7,true,(2477/8000)⟩, ⟨24,4,true,(148171/250000)⟩, ⟨24,9,false,(647093/1000000)⟩, ⟨24,12,false,(24727/62500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨31,8,true,(156033/250000)⟩, ⟨8,7,false,(401811/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hbox hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor9.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor9 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hEQS hFQR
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
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  exact coordinate_false p hbox hs hstate121


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hEQS hFQR
  exact Stage1.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpmmmp
