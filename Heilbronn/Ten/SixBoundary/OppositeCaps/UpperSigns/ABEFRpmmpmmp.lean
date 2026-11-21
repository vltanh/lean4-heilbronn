module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmpm

/-! The scalar contradiction of the AB/EF route Rpmmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpmmp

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,0) false, Bracket.fact (7,3,9) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,9) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  have hf11 : SFact.Holds W (Bracket.fact (7,2,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 2) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 1) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,2,9) false
    exact h
  let tb12 := (Bracket.fact (7,2,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,2,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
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
  have hf16 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,9) false
    exact h
  let tb17 := (Bracket.fact (7,8,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb18 := (Bracket.fact (7,8,1) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (6,9,0) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (7,9,0) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb21 := (Bracket.fact (0,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,9), false, (1329069793/2761000000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (93/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,9), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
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
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (4,6,0,1,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := earSupportTerms (5,9,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (1,9,5,4,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (4,5,1,9)
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 0 7 2 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (0,6,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 6 9 0 2 3 7
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (5,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,2,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,0,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨2,0,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.six 3 9 0 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.six 5 7 0 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.six 5 7 2 3 4 6
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.six 1 6 3 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C98

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C22.terms (by
      have h := p.upper_area.1
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.2
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C24.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C25.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C26.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 9 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 9 5 4 3 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7] true (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,8,3,2) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [40, 22, 39, 24, 2], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 1, [41, 22, 40, 24, 3], ⟨areaIndex (2,4,9), true, (125403/500000)⟩⟩, ⟨.polynomial 2, [35, 24, 34, 26, 4], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 3, [36, 24, 35, 26, 5], ⟨areaIndex (3,4,9), true, (125403/500000)⟩⟩, ⟨.polynomial 4, [66, 28, 60, 34, 11], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩, ⟨.polynomial 5, [36, 29, 35, 31, 12], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 6, [45, 24, 41, 32, 15], ⟨areaIndex (4,1,9), true, (17471/125000)⟩⟩, ⟨.polynomial 7, [40, 58, 33, 67, 38, 61, 13], ⟨areaIndex (0,5,6), true, (104239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,5,6), true, (104239/1000000)⟩, ⟨areaIndex (4,1,9), true, (17471/125000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (0,5,7), true, (22731/200000)⟩, ⟨areaIndex (3,4,9), true, (125403/500000)⟩, ⟨areaIndex (3,4,7), true, (22731/200000)⟩, ⟨areaIndex (2,4,9), true, (125403/500000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [40, 42, 1, 52, 4, 45, 11], ⟨areaIndex (2,4,6), true, (54923/500000)⟩⟩, ⟨.polynomial 9, [35, 43, 27, 0, 32, 46, 9], ⟨areaIndex (2,5,6), true, (107907/1000000)⟩⟩, ⟨.polynomial 10, [65, 44, 61, 8, 64, 45, 23], ⟨areaIndex (4,1,6), true, (10063/100000)⟩⟩, ⟨.polynomial 11, [43, 45, 0, 52, 40, 9, 19], ⟨areaIndex (3,4,6), true, (125359/1000000)⟩⟩, ⟨.polynomial 12, [52, 41, 37, 57, 2, 44, 17], ⟨areaIndex (2,4,6), true, (111457/1000000)⟩⟩, ⟨.polynomial 13, [75, 32, 65, 10, 70, 37, 17], ⟨areaIndex (0,4,7), true, (20183/200000)⟩⟩, ⟨.polynomial 14, [45, 33, 32, 11, 42, 38, 18], ⟨areaIndex (4,1,7), true, (20183/200000)⟩⟩, ⟨.polynomial 15, [48, 31, 46, 34, 47, 32, 17], ⟨areaIndex (3,7,9), true, (18223/100000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,7,9), true, (18223/100000)⟩, ⟨areaIndex (4,1,7), true, (20183/200000)⟩, ⟨areaIndex (0,4,7), true, (20183/200000)⟩, ⟨areaIndex (2,4,6), true, (111457/1000000)⟩, ⟨areaIndex (3,4,6), true, (125359/1000000)⟩, ⟨areaIndex (4,1,6), true, (10063/100000)⟩, ⟨areaIndex (2,5,6), true, (107907/1000000)⟩, ⟨areaIndex (2,4,6), true, (54923/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [76, 70, 4], ⟨areaIndex (0,3,4), true, (311359/1000000)⟩⟩, ⟨.polynomial 17, [3, 12, 41], ⟨areaIndex (0,4,5), true, (30757/100000)⟩⟩, ⟨.polynomial 18, [17, 56, 42], ⟨areaIndex (2,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 19, [16, 49, 43], ⟨areaIndex (3,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 20, [44, 5, 14], ⟨areaIndex (4,5,1), true, (30757/100000)⟩⟩, ⟨.polynomial 21, [46, 23], ⟨areaIndex (4,1,6), true, (122023/1000000)⟩⟩, ⟨.polynomial 22, [1], ⟨areaIndex (3,4,1), false, (69243/100000)⟩⟩, ⟨.polynomial 23, [3], ⟨areaIndex (3,5,1), false, (140069/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,5,1), false, (140069/200000)⟩, ⟨areaIndex (3,4,1), false, (69243/100000)⟩, ⟨areaIndex (4,1,6), true, (122023/1000000)⟩, ⟨areaIndex (4,5,1), true, (30757/100000)⟩, ⟨areaIndex (3,4,5), true, (59931/200000)⟩, ⟨areaIndex (2,4,5), true, (59931/200000)⟩, ⟨areaIndex (0,4,5), true, (30757/100000)⟩, ⟨areaIndex (0,3,4), true, (311359/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩, ⟨.polynomial 25, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.polynomial 26, [], ⟨areaIndex (5,1,9), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [42, 14, 81, 91, 77, 63, 12], ⟨areaIndex (1,6,7), true, (3723/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [43, 15, 82, 92, 77, 63, 21], ⟨areaIndex (1,6,9), true, (124373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [43, 19, 21, 93, 12, 75, 9], ⟨areaIndex (3,4,6), true, (155001/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [43, 64, 77, 94, 89, 73, 14], ⟨areaIndex (3,6,7), true, (13747/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [43, 1, 85, 91, 84, 62, 10], ⟨areaIndex (5,1,6), true, (19187/125000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (5,1,6), true, (19187/125000)⟩, ⟨areaIndex (3,6,7), true, (13747/100000)⟩, ⟨areaIndex (3,4,6), true, (155001/1000000)⟩, ⟨areaIndex (1,6,9), true, (124373/1000000)⟩, ⟨areaIndex (1,6,7), true, (3723/31250)⟩, ⟨areaIndex (5,1,9), false, (249/1000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (0,2,3), false, (249/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [43, 56, 27, 18, 47, 46], ⟨areaIndex (0,2,7), false, (597/1000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, false⟩, [41, 4, 67, 70, 32, 18, 52], ⟨areaIndex (4,6,7), true, (49371/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [41, 58, 64, 31, 96, 16], ⟨areaIndex (0,5,7), true, (118271/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [42, 59, 65, 32, 12, 11], ⟨areaIndex (3,1,7), false, (146477/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [43, 60, 66, 33, 67, 15], ⟨areaIndex (5,1,7), true, (118271/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 9, 6, 66, 103, 102, 100], ⟨areaIndex (0,2,6), true, (122523/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [41, 9, 65, 67, 68, 1, 55], ⟨areaIndex (5,6,7), true, (48203/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [41, 2, 24, 63, 20, 78], ⟨areaIndex (2,4,7), true, (121113/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,4,7), true, (121113/1000000)⟩, ⟨areaIndex (5,6,7), true, (48203/500000)⟩, ⟨areaIndex (0,2,6), true, (122523/1000000)⟩, ⟨areaIndex (5,1,7), true, (118271/1000000)⟩, ⟨areaIndex (3,1,7), false, (146477/250000)⟩, ⟨areaIndex (0,5,7), true, (118271/1000000)⟩, ⟨areaIndex (4,6,7), true, (49371/500000)⟩, ⟨areaIndex (0,2,7), false, (597/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [42, 3, 25, 64, 20, 72], ⟨areaIndex (3,4,7), true, (121113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [42, 58, 60, 65, 95, 33, 88], ⟨areaIndex (0,6,7), true, (95171/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [43, 59, 61, 66, 44, 60], ⟨areaIndex (5,1,7), false, (335213/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [44, 60, 62, 67, 21, 11, 14], ⟨areaIndex (1,6,7), true, (128557/1000000)⟩⟩, ⟨.polynomial 27, [67, 18], ⟨areaIndex (5,8,9), true, (241439/1000000)⟩⟩, ⟨.polynomial 28, [73, 22], ⟨areaIndex (4,1,9), true, (174551/1000000)⟩⟩, ⟨.polynomial 29, [106, 4, 15], ⟨areaIndex (0,3,7), true, (325641/1000000)⟩⟩, ⟨.polynomial 30, [33, 12, 71], ⟨areaIndex (0,4,5), true, (156093/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,4,5), true, (156093/500000)⟩, ⟨areaIndex (0,3,7), true, (325641/1000000)⟩, ⟨areaIndex (4,1,9), true, (174551/1000000)⟩, ⟨areaIndex (5,8,9), true, (241439/1000000)⟩, ⟨areaIndex (1,6,7), true, (128557/1000000)⟩, ⟨areaIndex (5,1,7), false, (335213/1000000)⟩, ⟨areaIndex (0,6,7), true, (95171/1000000)⟩, ⟨areaIndex (3,4,7), true, (121113/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [8, 86, 72], ⟨areaIndex (2,4,5), true, (307113/1000000)⟩⟩, ⟨.polynomial 32, [86, 83, 20], ⟨areaIndex (2,1,9), true, (310373/1000000)⟩⟩, ⟨.polynomial 33, [9, 80, 74], ⟨areaIndex (3,4,5), true, (307113/1000000)⟩⟩, ⟨.polynomial 34, [80, 20, 7], ⟨areaIndex (3,1,7), true, (359027/1000000)⟩⟩, ⟨.polynomial 35, [81, 79, 23], ⟨areaIndex (3,1,9), true, (310373/1000000)⟩⟩, ⟨.polynomial 36, [77, 38, 16], ⟨areaIndex (4,5,1), true, (156093/500000)⟩⟩, ⟨.polynomial 37, [78, 20, 15], ⟨areaIndex (4,5,6), true, (72037/250000)⟩⟩, ⟨.polynomial 38, [101, 86, 100, 4, 32], ⟨areaIndex (2,3,5), true, (98251/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,5), true, (98251/1000000)⟩, ⟨areaIndex (4,5,6), true, (72037/250000)⟩, ⟨areaIndex (4,5,1), true, (156093/500000)⟩, ⟨areaIndex (3,1,9), true, (310373/1000000)⟩, ⟨areaIndex (3,1,7), true, (359027/1000000)⟩, ⟨areaIndex (3,4,5), true, (307113/1000000)⟩, ⟨areaIndex (2,1,9), true, (310373/1000000)⟩, ⟨areaIndex (2,4,5), true, (307113/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [7, 41, 95, 80, 58], ⟨areaIndex (2,4,7), true, (6121/50000)⟩⟩, ⟨.polynomial 3, [6, 11, 89, 80, 59], ⟨areaIndex (3,4,9), true, (149431/500000)⟩⟩, ⟨.polynomial 4, [120, 82, 10, 88, 65], ⟨areaIndex (0,5,7), true, (119017/1000000)⟩⟩, ⟨.polynomial 39, [11, 77, 112, 82, 61], ⟨areaIndex (0,5,9), true, (95521/1000000)⟩⟩, ⟨.polynomial 5, [91, 84, 90, 6, 67], ⟨areaIndex (5,1,7), true, (119017/1000000)⟩⟩, ⟨.polynomial 40, [10, 79, 92, 84, 63], ⟨areaIndex (3,5,9), true, (63837/250000)⟩⟩, ⟨.polynomial 41, [94, 80, 9, 8, 38], ⟨areaIndex (4,1,9), true, (194711/1000000)⟩⟩, ⟨.polynomial 42, [93, 48, 11, 87, 20], ⟨areaIndex (3,4,7), true, (31901/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,7), true, (31901/250000)⟩, ⟨areaIndex (4,1,9), true, (194711/1000000)⟩, ⟨areaIndex (3,5,9), true, (63837/250000)⟩, ⟨areaIndex (5,1,7), true, (119017/1000000)⟩, ⟨areaIndex (0,5,9), true, (95521/1000000)⟩, ⟨areaIndex (0,5,7), true, (119017/1000000)⟩, ⟨areaIndex (3,4,9), true, (149431/500000)⟩, ⟨areaIndex (2,4,7), true, (6121/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 7, [13, 115, 10, 124, 95, 118, 41], ⟨areaIndex (0,5,6), true, (140181/1000000)⟩⟩, ⟨.polynomial 43, [83, 125, 12, 0, 3, 116, 41], ⟨areaIndex (0,6,9), true, (108381/1000000)⟩⟩, ⟨.polynomial 44, [15, 103, 12, 110, 98, 56, 42], ⟨areaIndex (2,4,6), true, (14763/100000)⟩⟩, ⟨.polynomial 9, [13, 101, 85, 0, 90, 104, 67], ⟨areaIndex (2,5,6), true, (59687/500000)⟩⟩, ⟨.polynomial 45, [20, 15, 91, 129, 8, 100, 44], ⟨areaIndex (0,4,9), true, (233287/1000000)⟩⟩, ⟨.polynomial 12, [20, 98, 14, 114, 1, 101, 45], ⟨areaIndex (2,4,6), true, (151387/1000000)⟩⟩, ⟨.polynomial 46, [88, 6, 7, 100, 93, 18, 72], ⟨areaIndex (3,7,9), true, (56527/250000)⟩⟩, ⟨.polynomial 14, [102, 90, 89, 7, 18, 95, 75], ⟨areaIndex (4,1,7), true, (6657/62500)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,1,7), true, (6657/62500)⟩, ⟨areaIndex (3,7,9), true, (56527/250000)⟩, ⟨areaIndex (2,4,6), true, (151387/1000000)⟩, ⟨areaIndex (0,4,9), true, (233287/1000000)⟩, ⟨areaIndex (2,5,6), true, (59687/500000)⟩, ⟨areaIndex (2,4,6), true, (14763/100000)⟩, ⟨areaIndex (0,6,9), true, (108381/1000000)⟩, ⟨areaIndex (0,5,6), true, (140181/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [34, 7, 4], ⟨areaIndex (0,2,5), true, (191039/500000)⟩⟩, ⟨.polynomial 48, [133, 7, 100], ⟨areaIndex (0,3,9), true, (294381/1000000)⟩⟩, ⟨.polynomial 18, [17, 112, 98], ⟨areaIndex (2,4,5), true, (15421/50000)⟩⟩, ⟨.polynomial 49, [7, 112, 43], ⟨areaIndex (2,5,1), true, (36587/100000)⟩⟩, ⟨.polynomial 19, [12, 106, 100], ⟨areaIndex (3,4,5), true, (78401/250000)⟩⟩, ⟨.polynomial 50, [53, 24, 50], ⟨areaIndex (3,5,9), false, (159743/250000)⟩⟩, ⟨.polynomial 20, [102, 6, 17], ⟨areaIndex (4,5,1), true, (318529/1000000)⟩⟩, ⟨.polynomial 51, [81, 102, 52], ⟨areaIndex (4,1,9), false, (272791/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,1,9), false, (272791/500000)⟩, ⟨areaIndex (4,5,1), true, (318529/1000000)⟩, ⟨areaIndex (3,5,9), false, (159743/250000)⟩, ⟨areaIndex (3,4,5), true, (78401/250000)⟩, ⟨areaIndex (2,5,1), true, (36587/100000)⟩, ⟨areaIndex (2,4,5), true, (15421/50000)⟩, ⟨areaIndex (0,3,9), true, (294381/1000000)⟩, ⟨areaIndex (0,2,5), true, (191039/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [54], ⟨areaIndex (0,5,8), true, (99/200)⟩⟩, ⟨.polynomial 21, [26, 83], ⟨areaIndex (4,1,6), true, (15753/125000)⟩⟩, ⟨.polynomial 53, [7, 56], ⟨areaIndex (2,5,8), true, (4667/20000)⟩⟩, ⟨.polynomial 22, [4], ⟨areaIndex (3,4,1), false, (681471/1000000)⟩⟩, ⟨.polynomial 23, [7], ⟨areaIndex (3,5,1), false, (171599/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [100, 15, 139, 47, 138, 9, 6], ⟨areaIndex (5,1,6), true, (6793/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [101, 16, 140, 48, 135, 36, 23], ⟨areaIndex (1,6,9), true, (70179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [100, 121, 21, 49, 149, 31, 25], ⟨areaIndex (3,5,6), true, (23049/125000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,5,6), true, (23049/125000)⟩, ⟨areaIndex (1,6,9), true, (70179/500000)⟩, ⟨areaIndex (5,1,6), true, (6793/40000)⟩, ⟨areaIndex (3,5,1), false, (171599/250000)⟩, ⟨areaIndex (3,4,1), false, (681471/1000000)⟩, ⟨areaIndex (2,5,8), true, (4667/20000)⟩, ⟨areaIndex (4,1,6), true, (15753/125000)⟩, ⟨areaIndex (0,5,8), true, (99/200)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [101, 122, 22, 50, 41, 131, 17], ⟨areaIndex (3,6,7), true, (158923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [102, 123, 23, 51, 30, 127, 106], ⟨areaIndex (5,6,7), true, (97203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [103, 124, 24, 52, 9, 7, 45], ⟨areaIndex (5,6,8), true, (69337/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [101, 0, 139, 26, 157, 35, 133], ⟨areaIndex (2,3,6), true, (93557/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [100, 5, 126, 129, 138, 124, 34], ⟨areaIndex (3,4,6), true, (179811/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,5, false⟩, [101, 6, 127, 130, 18, 14, 116], ⟨areaIndex (4,5,6), true, (292561/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, false⟩, [102, 7, 128, 131, 37, 22, 113], ⟨areaIndex (4,6,7), true, (102357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [102, 119, 125, 31, 21, 26, 35], ⟨areaIndex (0,7,9), true, (149911/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,7,9), true, (149911/1000000)⟩, ⟨areaIndex (4,6,7), true, (102357/1000000)⟩, ⟨areaIndex (4,5,6), true, (292561/1000000)⟩, ⟨areaIndex (3,4,6), true, (179811/1000000)⟩, ⟨areaIndex (2,3,6), true, (93557/1000000)⟩, ⟨areaIndex (5,6,8), true, (69337/250000)⟩, ⟨areaIndex (5,6,7), true, (97203/1000000)⟩, ⟨areaIndex (3,6,7), true, (158923/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [103, 120, 126, 32, 127, 17], ⟨areaIndex (5,1,7), true, (60021/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [104, 121, 127, 33, 44, 34, 115], ⟨areaIndex (1,7,9), true, (36139/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 16, 127, 5, 105, 100], ⟨areaIndex (4,5,6), false, (497033/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [14, 13, 128, 11, 165, 26, 164], ⟨areaIndex (0,2,6), true, (132167/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [102, 3, 28, 124, 25, 139], ⟨areaIndex (2,4,7), true, (125649/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [103, 4, 29, 125, 17, 16], ⟨areaIndex (3,1,7), false, (8976/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [3, 12, 7, 126, 148, 46, 10], ⟨areaIndex (2,3,7), true, (18837/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [104, 120, 122, 127, 157, 38, 37], ⟨areaIndex (0,6,7), true, (52543/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,6,7), true, (52543/500000)⟩, ⟨areaIndex (2,3,7), true, (18837/200000)⟩, ⟨areaIndex (3,1,7), false, (8976/15625)⟩, ⟨areaIndex (2,4,7), true, (125649/1000000)⟩, ⟨areaIndex (0,2,6), true, (132167/1000000)⟩, ⟨areaIndex (4,5,6), false, (497033/1000000)⟩, ⟨areaIndex (1,7,9), true, (36139/250000)⟩, ⟨areaIndex (5,1,7), true, (60021/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [105, 121, 123, 128, 22, 18, 17], ⟨areaIndex (1,6,7), true, (27451/200000)⟩⟩, ⟨.polynomial 54, [165, 159, 12], ⟨areaIndex (0,3,4), true, (365811/1000000)⟩⟩, ⟨.polynomial 29, [166, 2, 17], ⟨areaIndex (0,3,7), true, (357009/1000000)⟩⟩, ⟨.polynomial 31, [6, 145, 131], ⟨areaIndex (2,4,5), true, (311649/1000000)⟩⟩, ⟨.polynomial 32, [145, 142, 21], ⟨areaIndex (2,1,9), true, (163179/500000)⟩⟩, ⟨.polynomial 55, [21, 138, 23], ⟨areaIndex (3,5,1), true, (447217/1000000)⟩⟩, ⟨.polynomial 34, [139, 21, 5], ⟨areaIndex (3,1,7), true, (194589/500000)⟩⟩, ⟨.polynomial 35, [140, 138, 24], ⟨areaIndex (3,1,9), true, (163179/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,1,9), true, (163179/500000)⟩, ⟨areaIndex (3,1,7), true, (194589/500000)⟩, ⟨areaIndex (3,5,1), true, (447217/1000000)⟩, ⟨areaIndex (2,1,9), true, (163179/500000)⟩, ⟨areaIndex (2,4,5), true, (311649/1000000)⟩, ⟨areaIndex (0,3,7), true, (357009/1000000)⟩, ⟨areaIndex (0,3,4), true, (365811/1000000)⟩, ⟨areaIndex (1,6,7), true, (27451/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [136, 40, 15], ⟨areaIndex (4,5,1), true, (159777/500000)⟩⟩, ⟨.polynomial 38, [159, 3, 158, 36, 29], ⟨areaIndex (2,3,5), true, (25957/250000)⟩⟩, ⟨.polynomial 0, [6, 42, 153, 138, 116], ⟨areaIndex (2,4,7), true, (63123/500000)⟩⟩, ⟨.polynomial 5, [5, 139, 145, 2, 122], ⟨areaIndex (5,1,7), true, (123891/1000000)⟩⟩, ⟨.polynomial 40, [39, 134, 6, 139, 118], ⟨areaIndex (3,5,9), true, (33431/125000)⟩⟩, ⟨.polynomial 41, [149, 135, 5, 4, 32], ⟨areaIndex (4,1,9), true, (209441/1000000)⟩⟩, ⟨.polynomial 42, [148, 46, 7, 142, 75], ⟨areaIndex (3,4,7), true, (68761/500000)⟩⟩, ⟨.polynomial 7, [42, 170, 6, 179, 9, 173, 35], ⟨areaIndex (0,5,6), true, (73719/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,5,6), true, (73719/500000)⟩, ⟨areaIndex (3,4,7), true, (68761/500000)⟩, ⟨areaIndex (4,1,9), true, (209441/1000000)⟩, ⟨areaIndex (3,5,9), true, (33431/125000)⟩, ⟨areaIndex (5,1,7), true, (123891/1000000)⟩, ⟨areaIndex (2,4,7), true, (63123/500000)⟩, ⟨areaIndex (2,3,5), true, (25957/250000)⟩, ⟨areaIndex (4,5,1), true, (159777/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 56, [22, 180, 49, 171, 8, 16, 18], ⟨areaIndex (0,6,9), true, (119707/1000000)⟩⟩, ⟨.polynomial 57, [29, 25, 155, 14, 162, 17, 88], ⟨areaIndex (3,6,9), true, (95477/1000000)⟩⟩, ⟨.polynomial 44, [45, 159, 9, 30, 154, 54, 37], ⟨areaIndex (2,4,6), true, (79929/500000)⟩⟩, ⟨.polynomial 9, [10, 157, 141, 0, 146, 160, 43], ⟨areaIndex (2,5,6), true, (129279/1000000)⟩⟩, ⟨.polynomial 12, [16, 153, 30, 169, 0, 156, 39], ⟨areaIndex (2,4,6), true, (161801/1000000)⟩⟩, ⟨.polynomial 46, [143, 6, 7, 155, 148, 14, 127], ⟨areaIndex (3,7,9), true, (48941/200000)⟩⟩, ⟨.polynomial 14, [16, 145, 144, 7, 14, 150, 48], ⟨areaIndex (4,1,7), true, (66303/500000)⟩⟩, ⟨.polynomial 47, [27, 7, 3], ⟨areaIndex (0,2,5), true, (102221/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,2,5), true, (102221/250000)⟩, ⟨areaIndex (4,1,7), true, (66303/500000)⟩, ⟨areaIndex (3,7,9), true, (48941/200000)⟩, ⟨areaIndex (2,4,6), true, (161801/1000000)⟩, ⟨areaIndex (2,5,6), true, (129279/1000000)⟩, ⟨areaIndex (2,4,6), true, (79929/500000)⟩, ⟨areaIndex (3,6,9), true, (95477/1000000)⟩, ⟨areaIndex (0,6,9), true, (119707/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 58, [188, 8, 40], ⟨areaIndex (0,3,5), true, (42483/100000)⟩⟩, ⟨.polynomial 59, [9, 177, 38], ⟨areaIndex (0,5,8), true, (258893/500000)⟩⟩, ⟨.polynomial 18, [15, 168, 154], ⟨areaIndex (2,4,5), true, (156123/500000)⟩⟩, ⟨.polynomial 49, [7, 168, 45], ⟨areaIndex (2,5,1), true, (49013/125000)⟩⟩, ⟨.polynomial 19, [13, 162, 156], ⟨areaIndex (3,4,5), true, (161761/500000)⟩⟩, ⟨.polynomial 50, [48, 16, 106], ⟨areaIndex (3,1,9), false, (166987/250000)⟩⟩, ⟨.polynomial 50, [49, 22, 107], ⟨areaIndex (3,5,9), false, (304519/500000)⟩⟩, ⟨.polynomial 60, [164, 13, 48], ⟨areaIndex (3,1,9), true, (65767/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,1,9), true, (65767/200000)⟩, ⟨areaIndex (3,5,9), false, (304519/500000)⟩, ⟨areaIndex (3,1,9), false, (166987/250000)⟩, ⟨areaIndex (3,4,5), true, (161761/500000)⟩, ⟨areaIndex (2,5,1), true, (49013/125000)⟩, ⟨areaIndex (2,4,5), true, (156123/500000)⟩, ⟨areaIndex (0,5,8), true, (258893/500000)⟩, ⟨areaIndex (0,3,5), true, (42483/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 20, [160, 9, 20], ⟨areaIndex (4,5,1), true, (349497/1000000)⟩⟩, ⟨.polynomial 61, [37, 112], ⟨areaIndex (0,3,6), true, (99997/1000000)⟩⟩, ⟨.polynomial 21, [44, 140], ⟨areaIndex (4,1,6), true, (63977/500000)⟩⟩, ⟨.polynomial 53, [8, 113], ⟨areaIndex (2,5,8), true, (59061/250000)⟩⟩, ⟨.polynomial 22, [3], ⟨areaIndex (3,4,1), false, (650503/1000000)⟩⟩, ⟨.polynomial 23, [8], ⟨areaIndex (3,5,1), false, (338239/500000)⟩⟩, ⟨.polynomial 23, [32], ⟨areaIndex (3,4,5), false, (552783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [158, 18, 197, 43, 196, 11, 6], ⟨areaIndex (5,1,6), true, (36489/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,1,6), true, (36489/200000)⟩, ⟨areaIndex (3,4,5), false, (552783/1000000)⟩, ⟨areaIndex (3,5,1), false, (338239/500000)⟩, ⟨areaIndex (3,4,1), false, (650503/1000000)⟩, ⟨areaIndex (2,5,8), true, (59061/250000)⟩, ⟨areaIndex (4,1,6), true, (63977/500000)⟩, ⟨areaIndex (0,3,6), true, (99997/1000000)⟩, ⟨areaIndex (4,5,1), true, (349497/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [159, 19, 198, 44, 193, 35, 26], ⟨areaIndex (1,6,9), true, (36689/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [159, 21, 25, 45, 39, 191, 12], ⟨areaIndex (3,4,6), true, (188269/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [159, 180, 25, 46, 17, 32, 29], ⟨areaIndex (3,5,6), true, (38653/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [160, 181, 26, 47, 40, 44, 21], ⟨areaIndex (3,6,7), true, (171213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [161, 182, 27, 48, 18, 8, 103], ⟨areaIndex (5,6,8), true, (282927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [159, 0, 197, 29, 215, 35, 191], ⟨areaIndex (2,3,6), true, (23537/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [7, 174, 180, 31, 9, 8], ⟨areaIndex (3,1,7), false, (279149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [8, 175, 181, 32, 183, 153], ⟨areaIndex (4,1,7), false, (310507/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,1,7), false, (310507/1000000)⟩, ⟨areaIndex (3,1,7), false, (279149/500000)⟩, ⟨areaIndex (2,3,6), true, (23537/250000)⟩, ⟨areaIndex (5,6,8), true, (282927/1000000)⟩, ⟨areaIndex (3,6,7), true, (171213/1000000)⟩, ⟨areaIndex (3,5,6), true, (38653/200000)⟩, ⟨areaIndex (3,4,6), true, (188269/1000000)⟩, ⟨areaIndex (1,6,9), true, (36689/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [9, 176, 182, 33, 42, 15], ⟨areaIndex (5,1,7), true, (67019/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [10, 177, 183, 34, 17, 35, 171], ⟨areaIndex (1,7,9), true, (76133/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 15, 183, 8, 11, 156], ⟨areaIndex (4,5,6), false, (488809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [14, 16, 184, 9, 38, 178, 173], ⟨areaIndex (5,6,9), true, (30781/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [15, 17, 185, 10, 30, 175, 2], ⟨areaIndex (6,7,9), true, (139993/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 13, 186, 10, 223, 29, 222], ⟨areaIndex (0,2,6), true, (68213/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [7, 53, 10, 187, 16, 188], ⟨areaIndex (3,5,6), false, (47749/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,7, false⟩, [25, 14, 37, 188, 40, 32, 178], ⟨areaIndex (4,6,7), true, (108443/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,6,7), true, (108443/1000000)⟩, ⟨areaIndex (3,5,6), false, (47749/125000)⟩, ⟨areaIndex (0,2,6), true, (68213/500000)⟩, ⟨areaIndex (6,7,9), true, (139993/1000000)⟩, ⟨areaIndex (5,6,9), true, (30781/200000)⟩, ⟨areaIndex (4,5,6), false, (488809/1000000)⟩, ⟨areaIndex (1,7,9), true, (76133/500000)⟩, ⟨areaIndex (5,1,7), true, (67019/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [26, 15, 38, 189, 190, 7, 177], ⟨areaIndex (5,6,7), true, (49433/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [163, 8, 34, 185, 30, 200], ⟨areaIndex (2,4,7), true, (4391/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [164, 9, 35, 186, 29, 194], ⟨areaIndex (3,4,7), true, (14311/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [8, 2, 3, 187, 209, 49, 13], ⟨areaIndex (2,3,7), true, (4781/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [165, 181, 183, 188, 218, 44, 43], ⟨areaIndex (0,6,7), true, (108677/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [166, 182, 184, 189, 26, 21, 20], ⟨areaIndex (1,6,7), true, (71057/500000)⟩⟩, ⟨.polynomial 54, [28, 220, 20], ⟨areaIndex (0,3,4), true, (190633/500000)⟩⟩, ⟨.polynomial 29, [29, 2, 19], ⟨areaIndex (0,3,7), true, (379887/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,7), true, (379887/1000000)⟩, ⟨areaIndex (0,3,4), true, (190633/500000)⟩, ⟨areaIndex (1,6,7), true, (71057/500000)⟩, ⟨areaIndex (0,6,7), true, (108677/1000000)⟩, ⟨areaIndex (2,3,7), true, (4781/50000)⟩, ⟨areaIndex (3,4,7), true, (14311/100000)⟩, ⟨areaIndex (2,4,7), true, (4391/31250)⟩, ⟨areaIndex (5,6,7), true, (49433/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [48, 216, 19], ⟨areaIndex (0,5,8), true, (104673/200000)⟩⟩, ⟨.polynomial 31, [7, 207, 193], ⟨areaIndex (2,4,5), true, (20407/62500)⟩⟩, ⟨.polynomial 32, [207, 204, 25], ⟨areaIndex (2,1,9), true, (83189/250000)⟩⟩, ⟨.polynomial 33, [8, 201, 195], ⟨areaIndex (3,4,5), true, (32911/100000)⟩⟩, ⟨.polynomial 55, [25, 201, 28], ⟨areaIndex (3,5,1), true, (46871/100000)⟩⟩, ⟨.polynomial 34, [202, 25, 7], ⟨areaIndex (3,1,7), true, (406327/1000000)⟩⟩, ⟨.polynomial 35, [203, 52, 29], ⟨areaIndex (3,1,9), true, (335233/1000000)⟩⟩, ⟨.polynomial 36, [199, 48, 22], ⟨areaIndex (4,5,1), true, (89911/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,5,1), true, (89911/250000)⟩, ⟨areaIndex (3,1,9), true, (335233/1000000)⟩, ⟨areaIndex (3,1,7), true, (406327/1000000)⟩, ⟨areaIndex (3,5,1), true, (46871/100000)⟩, ⟨areaIndex (3,4,5), true, (32911/100000)⟩, ⟨areaIndex (2,1,9), true, (83189/250000)⟩, ⟨areaIndex (2,4,5), true, (20407/62500)⟩, ⟨areaIndex (0,5,8), true, (104673/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [200, 16, 15], ⟨areaIndex (4,5,6), true, (300309/1000000)⟩⟩, ⟨.polynomial 38, [223, 4, 222, 5, 36], ⟨areaIndex (2,3,5), true, (114061/1000000)⟩⟩, ⟨.polynomial 0, [8, 51, 217, 202, 180], ⟨areaIndex (2,4,7), true, (143799/1000000)⟩⟩, ⟨.polynomial 5, [6, 203, 209, 3, 36], ⟨areaIndex (5,1,7), true, (139361/1000000)⟩⟩, ⟨.polynomial 40, [8, 198, 7, 203, 182], ⟨areaIndex (3,5,9), true, (70093/250000)⟩⟩, ⟨.polynomial 63, [211, 204, 0, 205, 38], ⟨areaIndex (5,7,9), true, (23527/250000)⟩⟩, ⟨.polynomial 41, [214, 200, 7, 6, 40], ⟨areaIndex (4,1,9), true, (236571/1000000)⟩⟩, ⟨.polynomial 42, [213, 56, 9, 207, 140], ⟨areaIndex (3,4,7), true, (149519/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,7), true, (149519/1000000)⟩, ⟨areaIndex (4,1,9), true, (236571/1000000)⟩, ⟨areaIndex (5,7,9), true, (23527/250000)⟩, ⟨areaIndex (3,5,9), true, (70093/250000)⟩, ⟨areaIndex (5,1,7), true, (139361/1000000)⟩, ⟨areaIndex (2,4,7), true, (143799/1000000)⟩, ⟨areaIndex (2,3,5), true, (114061/1000000)⟩, ⟨areaIndex (4,5,6), true, (300309/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 7, [12, 235, 8, 46, 11, 238, 43], ⟨areaIndex (0,5,6), true, (84673/500000)⟩⟩, ⟨.polynomial 43, [203, 47, 10, 0, 4, 236, 43], ⟨areaIndex (0,6,9), true, (34053/250000)⟩⟩, ⟨.polynomial 44, [14, 223, 10, 36, 218, 62, 44], ⟨areaIndex (2,4,6), true, (88203/500000)⟩⟩, ⟨.polynomial 9, [11, 221, 205, 0, 210, 224, 107], ⟨areaIndex (2,5,6), true, (138933/1000000)⟩⟩, ⟨.polynomial 46, [206, 4, 5, 218, 211, 14, 190], ⟨areaIndex (3,7,9), true, (12967/50000)⟩⟩, ⟨.polynomial 14, [16, 208, 207, 5, 14, 213, 37], ⟨areaIndex (3,5,9), true, (285571/1000000)⟩⟩, ⟨.polynomial 14, [17, 209, 208, 6, 15, 214, 55], ⟨areaIndex (4,1,7), true, (145593/1000000)⟩⟩, ⟨.polynomial 64, [257, 42, 233, 6, 249, 3, 32], ⟨areaIndex (0,2,8), true, (28787/200000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,2,8), true, (28787/200000)⟩, ⟨areaIndex (4,1,7), true, (145593/1000000)⟩, ⟨areaIndex (3,5,9), true, (285571/1000000)⟩, ⟨areaIndex (3,7,9), true, (12967/50000)⟩, ⟨areaIndex (2,5,6), true, (138933/1000000)⟩, ⟨areaIndex (2,4,6), true, (88203/500000)⟩, ⟨areaIndex (0,6,9), true, (34053/250000)⟩, ⟨areaIndex (0,5,6), true, (84673/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [238, 12, 231, 222, 237, 216, 51], ⟨areaIndex (2,5,7), true, (93897/1000000)⟩⟩, ⟨.polynomial 66, [259, 36, 29, 7, 25, 227, 160], ⟨areaIndex (3,6,9), true, (102803/1000000)⟩⟩, ⟨.polynomial 67, [54, 8, 25, 228, 2, 38, 208], ⟨areaIndex (6,8,9), true, (149281/1000000)⟩⟩, ⟨.polynomial 47, [37, 10, 7], ⟨areaIndex (0,2,5), true, (88941/200000)⟩⟩, ⟨.polynomial 58, [58, 11, 49], ⟨areaIndex (0,3,5), true, (28913/62500)⟩⟩, ⟨.polynomial 59, [12, 245, 48], ⟨areaIndex (0,5,8), true, (545273/1000000)⟩⟩, ⟨.polynomial 68, [246, 12, 3], ⟨areaIndex (0,8,9), true, (378493/1000000)⟩⟩, ⟨.polynomial 18, [20, 6, 223], ⟨areaIndex (2,4,5), true, (41337/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,4,5), true, (41337/125000)⟩, ⟨areaIndex (0,8,9), true, (378493/1000000)⟩, ⟨areaIndex (0,5,8), true, (545273/1000000)⟩, ⟨areaIndex (0,3,5), true, (28913/62500)⟩, ⟨areaIndex (0,2,5), true, (88941/200000)⟩, ⟨areaIndex (6,8,9), true, (149281/1000000)⟩, ⟨areaIndex (3,6,9), true, (102803/1000000)⟩, ⟨areaIndex (2,5,7), true, (93897/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 19, [16, 230, 224], ⟨areaIndex (3,4,5), true, (335519/1000000)⟩⟩, ⟨.polynomial 50, [59, 11, 174], ⟨areaIndex (3,1,9), false, (639907/1000000)⟩⟩, ⟨.polynomial 50, [60, 27, 175], ⟨areaIndex (3,5,9), false, (118049/200000)⟩⟩, ⟨.polynomial 20, [227, 12, 23], ⟨areaIndex (4,5,1), true, (188977/500000)⟩⟩, ⟨.polynomial 69, [228, 223, 22], ⟨areaIndex (4,5,9), true, (70027/250000)⟩⟩, ⟨.polynomial 61, [47, 180], ⟨areaIndex (0,3,6), true, (103219/1000000)⟩⟩, ⟨.polynomial 70, [2, 51], ⟨areaIndex (5,1,6), true, (2467/12500)⟩⟩, ⟨.polynomial 21, [30, 209], ⟨areaIndex (4,1,6), true, (65671/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,1,6), true, (65671/500000)⟩, ⟨areaIndex (5,1,6), true, (2467/12500)⟩, ⟨areaIndex (0,3,6), true, (103219/1000000)⟩, ⟨areaIndex (4,5,9), true, (70027/250000)⟩, ⟨areaIndex (4,5,1), true, (188977/500000)⟩, ⟨areaIndex (3,5,9), false, (118049/200000)⟩, ⟨areaIndex (3,1,9), false, (639907/1000000)⟩, ⟨areaIndex (3,4,5), true, (335519/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 53, [8, 182], ⟨areaIndex (2,5,8), true, (62551/250000)⟩⟩, ⟨.polynomial 22, [5], ⟨areaIndex (3,4,1), false, (311023/500000)⟩⟩, ⟨.polynomial 23, [9], ⟨areaIndex (3,5,1), false, (664481/1000000)⟩⟩, ⟨.polynomial 23, [38], ⟨areaIndex (3,4,5), false, (53129/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [227, 25, 266, 54, 261, 41, 29], ⟨areaIndex (1,6,9), true, (153701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [227, 25, 28, 55, 46, 259, 12], ⟨areaIndex (3,4,6), true, (198993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [227, 248, 28, 56, 17, 36, 24], ⟨areaIndex (3,5,6), true, (211029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [228, 249, 29, 57, 47, 51, 26], ⟨areaIndex (3,6,7), true, (36071/200000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,6,7), true, (36071/200000)⟩, ⟨areaIndex (3,5,6), true, (211029/1000000)⟩, ⟨areaIndex (3,4,6), true, (198993/1000000)⟩, ⟨areaIndex (1,6,9), true, (153701/1000000)⟩, ⟨areaIndex (3,4,5), false, (53129/100000)⟩, ⟨areaIndex (3,5,1), false, (664481/1000000)⟩, ⟨areaIndex (3,4,1), false, (311023/500000)⟩, ⟨areaIndex (2,5,8), true, (62551/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [229, 250, 30, 58, 18, 7, 171], ⟨areaIndex (5,6,8), true, (58521/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [227, 0, 265, 32, 283, 39, 259], ⟨areaIndex (2,3,6), true, (47617/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, false⟩, [226, 5, 252, 255, 39, 27, 237], ⟨areaIndex (4,6,7), true, (57531/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,4, true⟩, [7, 243, 249, 35, 52, 230], ⟨areaIndex (0,4,7), false, (381699/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [8, 244, 250, 36, 10, 9], ⟨areaIndex (3,1,7), false, (540739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [9, 245, 251, 37, 253, 223], ⟨areaIndex (4,1,7), false, (37473/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [10, 246, 252, 38, 49, 18], ⟨areaIndex (5,1,7), true, (37051/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [11, 247, 253, 39, 33, 18], ⟨areaIndex (5,7,9), true, (99019/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (5,7,9), true, (99019/1000000)⟩, ⟨areaIndex (5,1,7), true, (37051/250000)⟩, ⟨areaIndex (4,1,7), false, (37473/125000)⟩, ⟨areaIndex (3,1,7), false, (540739/1000000)⟩, ⟨areaIndex (0,4,7), false, (381699/1000000)⟩, ⟨areaIndex (4,6,7), true, (57531/500000)⟩, ⟨areaIndex (2,3,6), true, (47617/500000)⟩, ⟨areaIndex (5,6,8), true, (58521/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [14, 16, 253, 10, 14], ⟨areaIndex (3,4,6), false, (49713/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [15, 17, 254, 11, 13, 227], ⟨areaIndex (4,5,6), false, (480177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [16, 18, 255, 12, 36, 21, 244], ⟨areaIndex (5,6,9), true, (80817/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [16, 20, 256, 12, 293, 31, 292], ⟨areaIndex (0,2,6), true, (8889/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 21, 257, 13, 17], ⟨areaIndex (5,1,6), false, (90113/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [27, 16, 35, 258, 259, 6, 5], ⟨areaIndex (5,6,7), true, (102743/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [232, 7, 39, 254, 30, 269], ⟨areaIndex (2,4,7), true, (4757/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [233, 8, 40, 255, 30, 263], ⟨areaIndex (3,4,7), true, (38361/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,4,7), true, (38361/250000)⟩, ⟨areaIndex (2,4,7), true, (4757/31250)⟩, ⟨areaIndex (5,6,7), true, (102743/1000000)⟩, ⟨areaIndex (5,1,6), false, (90113/250000)⟩, ⟨areaIndex (0,2,6), true, (8889/62500)⟩, ⟨areaIndex (5,6,9), true, (80817/500000)⟩, ⟨areaIndex (4,5,6), false, (480177/1000000)⟩, ⟨areaIndex (3,4,6), false, (49713/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [6, 2, 13, 256, 278, 54, 14], ⟨areaIndex (2,3,7), true, (98479/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [234, 9, 252, 257, 287, 48, 47], ⟨areaIndex (0,6,7), true, (58049/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [235, 10, 253, 258, 26, 27, 21], ⟨areaIndex (1,6,7), true, (2319/15625)⟩⟩, ⟨.polynomial 54, [29, 289, 21], ⟨areaIndex (0,3,4), true, (98803/250000)⟩⟩, ⟨.polynomial 71, [30, 51, 21], ⟨areaIndex (0,3,5), true, (241797/500000)⟩⟩, ⟨.polynomial 29, [31, 3, 21], ⟨areaIndex (0,3,7), true, (49959/125000)⟩⟩, ⟨.polynomial 62, [53, 286, 21], ⟨areaIndex (0,5,8), true, (554951/1000000)⟩⟩, ⟨.polynomial 31, [8, 46, 263], ⟨areaIndex (2,4,5), true, (339121/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,4,5), true, (339121/1000000)⟩, ⟨areaIndex (0,5,8), true, (554951/1000000)⟩, ⟨areaIndex (0,3,7), true, (49959/125000)⟩, ⟨areaIndex (0,3,5), true, (241797/500000)⟩, ⟨areaIndex (0,3,4), true, (98803/250000)⟩, ⟨areaIndex (1,6,7), true, (2319/15625)⟩, ⟨areaIndex (0,6,7), true, (58049/500000)⟩, ⟨areaIndex (2,3,7), true, (98479/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 72, [52, 277, 33], ⟨areaIndex (2,5,1), true, (429293/1000000)⟩⟩, ⟨.polynomial 32, [278, 275, 28], ⟨areaIndex (2,1,9), true, (339701/1000000)⟩⟩, ⟨.polynomial 33, [10, 272, 266], ⟨areaIndex (3,4,5), true, (84861/250000)⟩⟩, ⟨.polynomial 55, [28, 272, 36], ⟨areaIndex (3,5,1), true, (501389/1000000)⟩⟩, ⟨.polynomial 34, [273, 28, 9], ⟨areaIndex (3,1,7), true, (421771/1000000)⟩⟩, ⟨.polynomial 34, [24, 274, 10], ⟨areaIndex (3,6,7), false, (299323/1000000)⟩⟩, ⟨.polynomial 35, [275, 52, 33], ⟨areaIndex (3,1,9), true, (5461/15625)⟩⟩, ⟨.polynomial 36, [271, 56, 24], ⟨areaIndex (4,5,1), true, (386797/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,5,1), true, (386797/1000000)⟩, ⟨areaIndex (3,1,9), true, (5461/15625)⟩, ⟨areaIndex (3,6,7), false, (299323/1000000)⟩, ⟨areaIndex (3,1,7), true, (421771/1000000)⟩, ⟨areaIndex (3,5,1), true, (501389/1000000)⟩, ⟨areaIndex (3,4,5), true, (84861/250000)⟩, ⟨areaIndex (2,1,9), true, (339701/1000000)⟩, ⟨areaIndex (2,5,1), true, (429293/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 73, [272, 267, 24], ⟨areaIndex (4,5,9), true, (285019/1000000)⟩⟩, ⟨.polynomial 74, [295, 34, 31, 6, 24], ⟨areaIndex (2,3,5), true, (13063/100000)⟩⟩, ⟨.polynomial 75, [32, 61, 17, 56, 4], ⟨areaIndex (2,3,9), true, (23267/200000)⟩⟩, ⟨.polynomial 0, [11, 60, 290, 275, 253], ⟨areaIndex (2,4,7), true, (38589/250000)⟩⟩, ⟨.polynomial 76, [15, 270, 305, 62, 41], ⟨areaIndex (0,5,9), true, (107651/1000000)⟩⟩, ⟨.polynomial 5, [9, 277, 283, 5, 41], ⟨areaIndex (5,1,7), true, (155473/1000000)⟩⟩, ⟨.polynomial 40, [11, 272, 10, 5, 256], ⟨areaIndex (3,5,9), true, (97/320)⟩⟩, ⟨.polynomial 63, [285, 6, 0, 279, 43], ⟨areaIndex (5,7,9), true, (12869/125000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (5,7,9), true, (12869/125000)⟩, ⟨areaIndex (3,5,9), true, (97/320)⟩, ⟨areaIndex (5,1,7), true, (155473/1000000)⟩, ⟨areaIndex (0,5,9), true, (107651/1000000)⟩, ⟨areaIndex (2,4,7), true, (38589/250000)⟩, ⟨areaIndex (2,3,9), true, (23267/200000)⟩, ⟨areaIndex (2,3,5), true, (13063/100000)⟩, ⟨areaIndex (4,5,9), true, (285019/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 77, [309, 48, 307, 8, 27], ⟨areaIndex (0,4,1), true, (33421/250000)⟩⟩, ⟨.polynomial 41, [289, 275, 10, 9, 46], ⟨areaIndex (4,1,9), true, (4107/15625)⟩⟩, ⟨.polynomial 42, [288, 67, 13, 282, 215], ⟨areaIndex (3,4,7), true, (78703/500000)⟩⟩, ⟨.polynomial 7, [16, 310, 11, 53, 15, 313, 49], ⟨areaIndex (0,5,6), true, (189893/1000000)⟩⟩, ⟨.polynomial 43, [278, 54, 13, 0, 5, 311, 49], ⟨areaIndex (0,6,9), true, (156751/1000000)⟩⟩, ⟨.polynomial 78, [279, 307, 14, 21, 6, 300, 50], ⟨areaIndex (2,4,9), true, (384999/1000000)⟩⟩, ⟨.polynomial 44, [19, 299, 14, 44, 294, 74, 51], ⟨areaIndex (2,4,6), true, (191683/1000000)⟩⟩, ⟨.polynomial 9, [15, 297, 281, 0, 14, 300, 183], ⟨areaIndex (2,5,6), true, (18399/125000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,5,6), true, (18399/125000)⟩, ⟨areaIndex (2,4,6), true, (191683/1000000)⟩, ⟨areaIndex (2,4,9), true, (384999/1000000)⟩, ⟨areaIndex (0,6,9), true, (156751/1000000)⟩, ⟨areaIndex (0,5,6), true, (189893/1000000)⟩, ⟨areaIndex (3,4,7), true, (78703/500000)⟩, ⟨areaIndex (4,1,9), true, (4107/15625)⟩, ⟨areaIndex (0,4,1), true, (33421/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 10, [7, 298, 315, 2, 318, 22, 277], ⟨areaIndex (4,1,6), true, (138693/1000000)⟩⟩, ⟨.polynomial 46, [283, 6, 7, 295, 16, 20, 267], ⟨areaIndex (3,7,9), true, (276757/1000000)⟩⟩, ⟨.polynomial 79, [27, 285, 67, 290, 13, 286, 46], ⟨areaIndex (5,8,9), true, (12683/50000)⟩⟩, ⟨.polynomial 80, [26, 286, 285, 15, 25, 291, 45], ⟨areaIndex (2,5,9), true, (71611/250000)⟩⟩, ⟨.polynomial 14, [24, 287, 286, 9, 21, 292, 46], ⟨areaIndex (3,5,9), true, (312797/1000000)⟩⟩, ⟨.polynomial 14, [25, 288, 287, 10, 22, 293, 66], ⟨areaIndex (4,1,7), true, (158869/1000000)⟩⟩, ⟨.polynomial 65, [316, 16, 309, 300, 315, 294, 60], ⟨areaIndex (2,5,7), true, (100601/1000000)⟩⟩, ⟨.polynomial 81, [337, 44, 21, 10, 34, 305, 285], ⟨areaIndex (3,6,9), true, (116641/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,6,9), true, (116641/1000000)⟩, ⟨areaIndex (2,5,7), true, (100601/1000000)⟩, ⟨areaIndex (4,1,7), true, (158869/1000000)⟩, ⟨areaIndex (3,5,9), true, (312797/1000000)⟩, ⟨areaIndex (2,5,9), true, (71611/250000)⟩, ⟨areaIndex (5,8,9), true, (12683/50000)⟩, ⟨areaIndex (3,7,9), true, (276757/1000000)⟩, ⟨areaIndex (4,1,6), true, (138693/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 47, [44, 12, 8], ⟨areaIndex (0,2,5), true, (479309/1000000)⟩⟩, ⟨.polynomial 58, [67, 13, 58], ⟨areaIndex (0,3,5), true, (504141/1000000)⟩⟩, ⟨.polynomial 59, [14, 322, 57], ⟨areaIndex (0,5,8), true, (287749/500000)⟩⟩, ⟨.polynomial 18, [23, 4, 299], ⟨areaIndex (2,4,5), true, (347957/1000000)⟩⟩, ⟨.polynomial 19, [17, 306, 300], ⟨areaIndex (3,4,5), true, (171703/500000)⟩⟩, ⟨.polynomial 82, [63, 306, 12], ⟨areaIndex (3,4,1), true, (215343/500000)⟩⟩, ⟨.polynomial 50, [67, 9, 251], ⟨areaIndex (3,1,9), false, (150171/250000)⟩⟩, ⟨.polynomial 50, [68, 32, 252], ⟨areaIndex (3,5,9), false, (563977/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,5,9), false, (563977/1000000)⟩, ⟨areaIndex (3,1,9), false, (150171/250000)⟩, ⟨areaIndex (3,4,1), true, (215343/500000)⟩, ⟨areaIndex (3,4,5), true, (171703/500000)⟩, ⟨areaIndex (2,4,5), true, (347957/1000000)⟩, ⟨areaIndex (0,5,8), true, (287749/500000)⟩, ⟨areaIndex (0,3,5), true, (504141/1000000)⟩, ⟨areaIndex (0,2,5), true, (479309/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 20, [304, 10, 26], ⟨areaIndex (4,5,1), true, (203671/500000)⟩⟩, ⟨.polynomial 51, [283, 32, 254], ⟨areaIndex (4,1,9), false, (539563/1000000)⟩⟩, ⟨.polynomial 69, [306, 301, 26], ⟨areaIndex (4,5,9), true, (36119/125000)⟩⟩, ⟨.polynomial 61, [55, 258], ⟨areaIndex (0,3,6), true, (53803/500000)⟩⟩, ⟨.polynomial 70, [3, 58], ⟨areaIndex (5,1,6), true, (216143/1000000)⟩⟩, ⟨.polynomial 53, [9, 259], ⟨areaIndex (2,5,8), true, (263263/1000000)⟩⟩, ⟨.polynomial 22, [5], ⟨areaIndex (3,4,1), false, (296329/500000)⟩⟩, ⟨.polynomial 22, [9], ⟨areaIndex (4,5,1), false, (284657/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,5,1), false, (284657/500000)⟩, ⟨areaIndex (3,4,1), false, (296329/500000)⟩, ⟨areaIndex (2,5,8), true, (263263/1000000)⟩, ⟨areaIndex (5,1,6), true, (216143/1000000)⟩, ⟨areaIndex (0,3,6), true, (53803/500000)⟩, ⟨areaIndex (4,5,9), true, (36119/125000)⟩, ⟨areaIndex (4,1,9), false, (539563/1000000)⟩, ⟨areaIndex (4,5,1), true, (203671/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 23, [11], ⟨areaIndex (3,5,1), false, (328297/500000)⟩⟩, ⟨.polynomial 23, [45], ⟨areaIndex (3,4,5), false, (498611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [305, 27, 344, 62, 339, 48, 32], ⟨areaIndex (1,6,9), true, (8063/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [305, 27, 31, 63, 55, 337, 14], ⟨areaIndex (3,4,6), true, (104541/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, false⟩, [305, 326, 31, 64, 19, 24], ⟨areaIndex (2,5,6), true, (148223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [306, 327, 32, 65, 19, 43, 24], ⟨areaIndex (3,5,6), true, (235993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [307, 328, 33, 66, 56, 61, 28], ⟨areaIndex (3,6,7), true, (47799/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [308, 329, 34, 67, 20, 9, 28], ⟨areaIndex (5,6,8), true, (77069/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,6,8), true, (77069/250000)⟩, ⟨areaIndex (3,6,7), true, (47799/250000)⟩, ⟨areaIndex (3,5,6), true, (235993/1000000)⟩, ⟨areaIndex (2,5,6), true, (148223/1000000)⟩, ⟨areaIndex (3,4,6), true, (104541/500000)⟩, ⟨areaIndex (1,6,9), true, (8063/50000)⟩, ⟨areaIndex (3,4,5), false, (498611/1000000)⟩, ⟨areaIndex (3,5,1), false, (328297/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [306, 0, 344, 36, 362, 46, 338], ⟨areaIndex (2,3,6), true, (3031/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [7, 321, 327, 38, 10, 8], ⟨areaIndex (3,1,7), false, (522203/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [8, 322, 328, 39, 20, 10], ⟨areaIndex (4,1,7), false, (276609/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [9, 323, 329, 40, 55, 18], ⟨areaIndex (5,1,7), true, (84747/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [10, 324, 330, 41, 31, 17], ⟨areaIndex (5,7,9), true, (112237/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [14, 36, 330, 9, 14], ⟨areaIndex (3,4,6), false, (72193/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [15, 37, 331, 10, 12, 14], ⟨areaIndex (4,5,6), false, (57929/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [16, 38, 332, 11, 34, 20, 321], ⟨areaIndex (5,6,9), true, (35037/200000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (5,6,9), true, (35037/200000)⟩, ⟨areaIndex (4,5,6), false, (57929/125000)⟩, ⟨areaIndex (3,4,6), false, (72193/200000)⟩, ⟨areaIndex (5,7,9), true, (112237/1000000)⟩, ⟨areaIndex (5,1,7), true, (84747/500000)⟩, ⟨areaIndex (4,1,7), false, (276609/1000000)⟩, ⟨areaIndex (3,1,7), false, (522203/1000000)⟩, ⟨areaIndex (2,3,6), true, (3031/31250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 19, 333, 10, 370, 31, 369], ⟨areaIndex (0,2,6), true, (36929/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [16, 20, 334, 11, 18, 24], ⟨areaIndex (4,1,6), false, (47601/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 21, 335, 12, 17], ⟨areaIndex (5,1,6), false, (327601/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 1,7, false⟩, [18, 22, 336, 13, 9, 7], ⟨areaIndex (1,6,7), false, (236541/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [10, 73, 13, 337, 19, 338], ⟨areaIndex (3,5,6), false, (336487/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,7, false⟩, [30, 18, 37, 338, 50, 39, 328], ⟨areaIndex (4,6,7), true, (3077/25000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [31, 19, 38, 339, 340, 10, 9], ⟨areaIndex (5,6,7), true, (110831/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [23, 11, 41, 335, 35, 350], ⟨areaIndex (2,4,7), true, (166429/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,4,7), true, (166429/1000000)⟩, ⟨areaIndex (5,6,7), true, (110831/1000000)⟩, ⟨areaIndex (4,6,7), true, (3077/25000)⟩, ⟨areaIndex (3,5,6), false, (336487/1000000)⟩, ⟨areaIndex (1,6,7), false, (236541/1000000)⟩, ⟨areaIndex (5,1,6), false, (327601/1000000)⟩, ⟨areaIndex (4,1,6), false, (47601/200000)⟩, ⟨areaIndex (0,2,6), true, (36929/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [24, 12, 42, 336, 35, 34], ⟨areaIndex (3,4,7), true, (166183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,1, true⟩, [25, 13, 43, 337, 25], ⟨areaIndex (5,1,7), false, (63489/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [315, 13, 333, 338, 368, 54, 53], ⟨areaIndex (0,6,7), true, (31009/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [316, 14, 334, 339, 361, 65, 64], ⟨areaIndex (2,3,7), true, (52389/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [317, 15, 335, 340, 51, 31, 25], ⟨areaIndex (1,6,7), true, (2469/15625)⟩⟩, ⟨.polynomial 83, [12, 57, 24], ⟨areaIndex (0,2,5), true, (60729/125000)⟩⟩, ⟨.polynomial 71, [34, 58, 24], ⟨areaIndex (0,3,5), true, (133373/250000)⟩⟩, ⟨.polynomial 31, [7, 48, 343], ⟨areaIndex (2,4,5), true, (36003/100000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,4,5), true, (36003/100000)⟩, ⟨areaIndex (0,3,5), true, (133373/250000)⟩, ⟨areaIndex (0,2,5), true, (60729/125000)⟩, ⟨areaIndex (1,6,7), true, (2469/15625)⟩, ⟨areaIndex (2,3,7), true, (52389/500000)⟩, ⟨areaIndex (0,6,7), true, (31009/250000)⟩, ⟨areaIndex (5,1,7), false, (63489/200000)⟩, ⟨areaIndex (3,4,7), true, (166183/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 72, [27, 357, 35], ⟨areaIndex (2,5,1), true, (228683/500000)⟩⟩, ⟨.polynomial 32, [358, 355, 30], ⟨areaIndex (2,1,9), true, (17363/50000)⟩⟩, ⟨.polynomial 33, [9, 352, 346], ⟨areaIndex (3,4,5), true, (352183/1000000)⟩⟩, ⟨.polynomial 84, [31, 352, 58], ⟨areaIndex (3,4,1), true, (17631/40000)⟩⟩, ⟨.polynomial 55, [30, 353, 39], ⟨areaIndex (3,5,1), true, (34071/62500)⟩⟩, ⟨.polynomial 34, [354, 30, 8], ⟨areaIndex (3,1,7), true, (110553/250000)⟩⟩, ⟨.polynomial 34, [28, 355, 9], ⟨areaIndex (3,6,7), false, (271187/1000000)⟩⟩, ⟨.polynomial 35, [356, 55, 36], ⟨areaIndex (3,1,9), true, (370901/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,1,9), true, (370901/1000000)⟩, ⟨areaIndex (3,6,7), false, (271187/1000000)⟩, ⟨areaIndex (3,1,7), true, (110553/250000)⟩, ⟨areaIndex (3,5,1), true, (34071/62500)⟩, ⟨areaIndex (3,4,1), true, (17631/40000)⟩, ⟨areaIndex (3,4,5), true, (352183/1000000)⟩, ⟨areaIndex (2,1,9), true, (17363/50000)⟩, ⟨areaIndex (2,5,1), true, (228683/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 36, [352, 58, 28], ⟨areaIndex (4,5,1), true, (421363/1000000)⟩⟩, ⟨.polynomial 37, [353, 19, 18], ⟨areaIndex (4,5,6), true, (326911/1000000)⟩⟩, ⟨.polynomial 73, [354, 349, 29], ⟨areaIndex (4,5,9), true, (298237/1000000)⟩⟩, ⟨.polynomial 85, [13, 380, 396, 78, 344], ⟨areaIndex (0,5,1), true, (23973/250000)⟩⟩, ⟨.polynomial 86, [14, 366, 27, 64, 345], ⟨areaIndex (2,5,6), true, (15201/100000)⟩⟩, ⟨.polynomial 74, [379, 39, 36, 10, 31], ⟨areaIndex (2,3,5), true, (77717/500000)⟩⟩, ⟨.polynomial 75, [37, 68, 18, 62, 7], ⟨areaIndex (2,3,9), true, (2881/20000)⟩⟩, ⟨.polynomial 76, [16, 353, 3, 66, 46], ⟨areaIndex (0,5,9), true, (60623/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,5,9), true, (60623/500000)⟩, ⟨areaIndex (2,3,9), true, (2881/20000)⟩, ⟨areaIndex (2,3,5), true, (77717/500000)⟩, ⟨areaIndex (2,5,6), true, (15201/100000)⟩, ⟨areaIndex (0,5,1), true, (23973/250000)⟩, ⟨areaIndex (4,5,9), true, (298237/1000000)⟩, ⟨areaIndex (4,5,6), true, (326911/1000000)⟩, ⟨areaIndex (4,5,1), true, (421363/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 5, [11, 360, 366, 7, 46], ⟨areaIndex (5,1,7), true, (180269/1000000)⟩⟩, ⟨.polynomial 40, [14, 355, 12, 6, 49], ⟨areaIndex (3,5,9), true, (343101/1000000)⟩⟩, ⟨.polynomial 63, [368, 7, 0, 362, 48], ⟨areaIndex (5,7,9), true, (119621/1000000)⟩⟩, ⟨.polynomial 87, [400, 357, 388, 14, 60], ⟨areaIndex (0,5,1), true, (49399/500000)⟩⟩, ⟨.polynomial 77, [0, 75, 391, 11, 33], ⟨areaIndex (0,4,1), true, (40361/250000)⟩⟩, ⟨.polynomial 88, [0, 359, 390, 12, 59], ⟨areaIndex (0,5,1), true, (100453/1000000)⟩⟩, ⟨.polynomial 89, [393, 47, 27, 371, 34], ⟨areaIndex (0,3,6), true, (61969/500000)⟩⟩, ⟨.polynomial 90, [397, 58, 394, 13, 37], ⟨areaIndex (0,5,6), true, (212197/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,5,6), true, (212197/1000000)⟩, ⟨areaIndex (0,3,6), true, (61969/500000)⟩, ⟨areaIndex (0,5,1), true, (100453/1000000)⟩, ⟨areaIndex (0,4,1), true, (40361/250000)⟩, ⟨areaIndex (0,5,1), true, (49399/500000)⟩, ⟨areaIndex (5,7,9), true, (119621/1000000)⟩, ⟨areaIndex (3,5,9), true, (343101/1000000)⟩, ⟨areaIndex (5,1,7), true, (180269/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 91, [47, 59, 11, 373, 35], ⟨areaIndex (2,1,6), true, (26079/250000)⟩⟩, ⟨.polynomial 42, [375, 75, 19, 369, 31], ⟨areaIndex (3,4,7), true, (35219/200000)⟩⟩, ⟨.polynomial 92, [49, 10, 380, 27, 11, 2, 360], ⟨areaIndex (3,6,9), true, (2082/15625)⟩⟩, ⟨.polynomial 7, [24, 398, 18, 4, 22, 401, 60], ⟨areaIndex (0,5,6), true, (228923/1000000)⟩⟩, ⟨.polynomial 43, [366, 5, 20, 0, 10, 399, 59], ⟨areaIndex (0,6,9), true, (97733/500000)⟩⟩, ⟨.polynomial 78, [367, 395, 21, 29, 11, 388, 60], ⟨areaIndex (2,4,9), true, (219163/500000)⟩⟩, ⟨.polynomial 44, [27, 5, 21, 53, 26, 17, 61], ⟨areaIndex (2,4,6), true, (220241/1000000)⟩⟩, ⟨.polynomial 9, [22, 385, 369, 0, 20, 6, 69], ⟨areaIndex (2,5,6), true, (168247/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,5,6), true, (168247/1000000)⟩, ⟨areaIndex (2,4,6), true, (220241/1000000)⟩, ⟨areaIndex (2,4,9), true, (219163/500000)⟩, ⟨areaIndex (0,6,9), true, (97733/500000)⟩, ⟨areaIndex (0,5,6), true, (228923/1000000)⟩, ⟨areaIndex (3,6,9), true, (2082/15625)⟩, ⟨areaIndex (3,4,7), true, (35219/200000)⟩, ⟨areaIndex (2,1,6), true, (26079/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 10, [11, 386, 403, 2, 406, 30, 365], ⟨areaIndex (4,1,6), true, (19127/125000)⟩⟩, ⟨.polynomial 93, [11, 6, 404, 15, 5, 25, 46], ⟨areaIndex (0,3,9), true, (198719/500000)⟩⟩, ⟨.polynomial 13, [35, 373, 18, 8, 0, 378, 74], ⟨areaIndex (0,4,7), true, (23921/125000)⟩⟩, ⟨.polynomial 94, [21, 85, 34, 9, 400, 379, 66], ⟨areaIndex (2,4,7), true, (43361/250000)⟩⟩, ⟨.polynomial 14, [31, 375, 374, 10, 28, 380, 57], ⟨areaIndex (3,5,9), true, (36719/100000)⟩⟩, ⟨.polynomial 14, [32, 376, 375, 11, 29, 381, 77], ⟨areaIndex (4,1,7), true, (45023/250000)⟩⟩, ⟨.polynomial 95, [17, 47, 409, 382, 412, 21, 52], ⟨areaIndex (0,5,7), true, (90979/500000)⟩⟩, ⟨.polynomial 96, [405, 48, 8, 389, 62, 383, 57], ⟨areaIndex (2,5,7), true, (110287/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,5,7), true, (110287/1000000)⟩, ⟨areaIndex (0,5,7), true, (90979/500000)⟩, ⟨areaIndex (4,1,7), true, (45023/250000)⟩, ⟨areaIndex (3,5,9), true, (36719/100000)⟩, ⟨areaIndex (2,4,7), true, (43361/250000)⟩, ⟨areaIndex (0,4,7), true, (23921/125000)⟩, ⟨areaIndex (0,3,9), true, (198719/500000)⟩, ⟨areaIndex (4,1,6), true, (19127/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 97, [37, 69, 29, 389, 3, 7, 53], ⟨areaIndex (3,4,9), true, (429531/1000000)⟩⟩, ⟨.polynomial 81, [427, 57, 27, 12, 42, 395, 375], ⟨areaIndex (3,6,9), true, (139549/1000000)⟩⟩, ⟨.polynomial 16, [19, 416, 70], ⟨areaIndex (0,3,4), true, (21301/50000)⟩⟩, ⟨.polynomial 58, [20, 15, 69], ⟨areaIndex (0,3,5), true, (294427/500000)⟩⟩, ⟨.polynomial 17, [9, 5, 388], ⟨areaIndex (0,4,5), true, (233163/500000)⟩⟩, ⟨.polynomial 18, [9, 5, 389], ⟨areaIndex (2,4,5), true, (376731/1000000)⟩⟩, ⟨.polynomial 98, [21, 400, 75], ⟨areaIndex (2,1,9), true, (22411/62500)⟩⟩, ⟨.polynomial 19, [21, 397, 391], ⟨areaIndex (3,4,5), true, (72419/200000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,4,5), true, (72419/200000)⟩, ⟨areaIndex (2,1,9), true, (22411/62500)⟩, ⟨areaIndex (2,4,5), true, (376731/1000000)⟩, ⟨areaIndex (0,4,5), true, (233163/500000)⟩, ⟨areaIndex (0,3,5), true, (294427/500000)⟩, ⟨areaIndex (0,3,4), true, (21301/50000)⟩, ⟨areaIndex (3,6,9), true, (139549/1000000)⟩, ⟨areaIndex (3,4,9), true, (429531/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 82, [76, 397, 15], ⟨areaIndex (3,4,1), true, (227549/500000)⟩⟩, ⟨.polynomial 50, [80, 12, 342], ⟨areaIndex (3,1,9), false, (134601/250000)⟩⟩, ⟨.polynomial 20, [394, 12, 33], ⟨areaIndex (4,5,1), true, (453361/1000000)⟩⟩, ⟨.polynomial 69, [395, 390, 32], ⟨areaIndex (4,5,9), true, (305621/1000000)⟩⟩, ⟨.polynomial 70, [1, 69], ⟨areaIndex (5,1,6), true, (123991/500000)⟩⟩, ⟨.polynomial 22, [2], ⟨areaIndex (3,4,1), false, (546639/1000000)⟩⟩, ⟨.polynomial 22, [5], ⟨areaIndex (4,5,1), false, (272451/500000)⟩⟩, ⟨.polynomial 23, [7], ⟨areaIndex (3,5,1), false, (127581/200000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,5,1), false, (127581/200000)⟩, ⟨areaIndex (4,5,1), false, (272451/500000)⟩, ⟨areaIndex (3,4,1), false, (546639/1000000)⟩, ⟨areaIndex (5,1,6), true, (123991/500000)⟩, ⟨areaIndex (4,5,9), true, (305621/1000000)⟩, ⟨areaIndex (4,5,1), true, (453361/1000000)⟩, ⟨areaIndex (3,1,9), false, (134601/250000)⟩, ⟨areaIndex (3,4,1), true, (227549/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 23, [51], ⟨areaIndex (3,4,5), false, (28429/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [391, 25, 29, 72, 426, 10, 395], ⟨areaIndex (1,6,9), true, (18111/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [391, 412, 29, 73, 15, 424, 17], ⟨areaIndex (3,4,6), true, (116587/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [392, 413, 30, 74, 15, 45, 22], ⟨areaIndex (3,5,6), true, (4372/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [393, 414, 31, 75, 15, 14, 8], ⟨areaIndex (4,5,6), true, (71147/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [4, 405, 411, 35, 7, 5], ⟨areaIndex (3,1,7), false, (244411/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [5, 406, 412, 36, 57, 11], ⟨areaIndex (5,1,7), true, (204149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,6, false⟩, [6, 407, 413, 37, 3, 2], ⟨areaIndex (5,6,7), true, (129941/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (5,6,7), true, (129941/1000000)⟩, ⟨areaIndex (5,1,7), true, (204149/1000000)⟩, ⟨areaIndex (3,1,7), false, (244411/500000)⟩, ⟨areaIndex (4,5,6), true, (71147/200000)⟩, ⟨areaIndex (3,5,6), true, (4372/15625)⟩, ⟨areaIndex (3,4,6), true, (116587/500000)⟩, ⟨areaIndex (1,6,9), true, (18111/100000)⟩, ⟨areaIndex (3,4,5), false, (28429/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [10, 31, 413, 5, 7, 9], ⟨areaIndex (4,5,6), false, (213497/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [11, 32, 414, 6, 28, 13, 403], ⟨areaIndex (5,6,9), true, (8237/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 1,7, false⟩, [10, 13, 415, 6, 4, 3], ⟨areaIndex (1,6,7), false, (8669/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [17, 9, 25, 416, 19, 16, 15], ⟨areaIndex (4,5,6), true, (36291/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [13, 5, 30, 412, 0, 35], ⟨areaIndex (4,6,7), true, (73029/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [4, 5, 0, 413, 17, 3], ⟨areaIndex (5,7,9), true, (2154/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [391, 0, 409, 414, 37, 17, 12], ⟨areaIndex (1,6,7), true, (17679/100000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (1,6,7), true, (17679/100000)⟩, ⟨areaIndex (5,7,9), true, (2154/15625)⟩, ⟨areaIndex (4,6,7), true, (73029/500000)⟩, ⟨areaIndex (4,5,6), true, (36291/100000)⟩, ⟨areaIndex (1,6,7), false, (8669/50000)⟩, ⟨areaIndex (5,6,9), true, (8237/40000)⟩, ⟨areaIndex (4,5,6), false, (213497/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hEQS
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
  exact false_of_endpoints (index := areaIndex (1,6,7))
    (l := 0) (u := 4) (low := (17679/100000)) (high := (8669/50000))
    hstate48 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpmmp
