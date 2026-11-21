module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmpm

/-! The scalar contradiction of the AB/EF route Rpmmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpmmmm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,9) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,8) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) false] ++ base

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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf5 : SFact.Holds W (Bracket.fact (7,0,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 0) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (5,0,8)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,0,8) true
    change 0 < sarea (W 7) (W 0) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (7,0,8) true) :: tb5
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
  have hf8 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb9 := (Bracket.fact (3,6,9) false) :: tb8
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
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,2,8)) (sg := true) ht12 (by decide))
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
  have hf19 : SFact.Holds W (Bracket.fact (7,9,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 3) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,8)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,9,8) true
    change 0 < sarea (W 7) (W 9) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (7,9,8) true) :: tb19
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

def seeds : List Endpoint := [⟨areaIndex (1,8,9), false, (69/100)⟩, ⟨areaIndex (4,8,9), false, (44601930313/63001000000)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (4,5,8), false, (1329069793/2761000000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,8,9), true, (93/1000)⟩, ⟨areaIndex (5,8,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,8,9), true, (93/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,8,9), true, (93/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (93/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,8,9), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((44601930313/63001000000))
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
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1329069793/2761000000))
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
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 4 1 5 7 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 1 9 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (9,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (4,6,0,1,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (5,6,2,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,0,7,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 0 4 2 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 2 8 3 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 4 9 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 6 9 0 2 3 4
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (0,6,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (1,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 2 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.six 5 7 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.six 6 9 0 2 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨9,3,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 4 6 5 7 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨3,2,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C100

namespace C101
def rel : Relation := Relation.six 3 6 2 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C104

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,8,3,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 33, 30], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [5, 34, 24], ⟨areaIndex (4,7,8), false, (295373/1000000)⟩⟩, ⟨.polynomial 2, [4, 32, 27], ⟨areaIndex (1,7,9), false, (194791/500000)⟩⟩, ⟨.polynomial 3, [61, 33, 60, 36, 8], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 4, [50, 34, 49, 37, 9], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 5, [50, 37, 49, 40, 14], ⟨areaIndex (4,1,8), true, (125403/500000)⟩⟩, ⟨.polynomial 6, [48, 39, 47, 41, 15], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 7, [49, 29, 48, 31, 6], ⟨areaIndex (3,5,9), true, (30879/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,5,9), true, (30879/250000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,8), true, (125403/500000)⟩, ⟨areaIndex (3,4,7), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (1,7,9), false, (194791/500000)⟩, ⟨areaIndex (4,7,8), false, (295373/1000000)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 37, 78, 65, 18], ⟨areaIndex (0,4,1), true, (22731/200000)⟩⟩, ⟨.polynomial 9, [86, 32, 76, 42, 7], ⟨areaIndex (0,5,7), true, (58563/500000)⟩⟩, ⟨.polynomial 10, [56, 82, 45, 91, 52, 88, 18], ⟨areaIndex (0,5,6), true, (104239/1000000)⟩⟩, ⟨.polynomial 11, [56, 59, 40, 73, 54, 63, 17], ⟨areaIndex (2,4,6), true, (33103/250000)⟩⟩, ⟨.polynomial 12, [3, 60, 84, 68, 90, 62, 29], ⟨areaIndex (4,1,6), true, (108523/1000000)⟩⟩, ⟨.polynomial 13, [91, 60, 82, 69, 89, 61, 30], ⟨areaIndex (4,6,8), true, (21037/200000)⟩⟩, ⟨.polynomial 14, [59, 62, 1, 73, 54, 70, 24], ⟨areaIndex (3,4,6), true, (131189/1000000)⟩⟩, ⟨.polynomial 15, [92, 7, 40, 97, 90, 56, 24], ⟨areaIndex (0,7,9), true, (33403/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,7,9), true, (33403/250000)⟩, ⟨areaIndex (3,4,6), true, (131189/1000000)⟩, ⟨areaIndex (4,6,8), true, (21037/200000)⟩, ⟨areaIndex (4,1,6), true, (108523/1000000)⟩, ⟨areaIndex (2,4,6), true, (33103/250000)⟩, ⟨areaIndex (0,5,6), true, (104239/1000000)⟩, ⟨areaIndex (0,5,7), true, (58563/500000)⟩, ⟨areaIndex (0,4,1), true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [46, 8, 41, 58, 45, 57, 25], ⟨areaIndex (1,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 17, [71, 46, 39, 74, 70, 47, 22], ⟨areaIndex (2,7,9), true, (128681/1000000)⟩⟩, ⟨.polynomial 18, [59, 47, 40, 63, 10, 48, 23], ⟨areaIndex (3,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 19, [42, 48, 40, 49, 41, 13, 24], ⟨areaIndex (7,8,9), true, (10063/100000)⟩⟩, ⟨.polynomial 20, [8, 90, 98, 70, 103, 49, 39], ⟨areaIndex (1,6,9), true, (18611/200000)⟩⟩, ⟨.polynomial 21, [104, 99, 9], ⟨areaIndex (0,2,4), true, (79603/250000)⟩⟩, ⟨.polynomial 22, [103, 100, 7], ⟨areaIndex (0,3,4), true, (317189/1000000)⟩⟩, ⟨.polynomial 23, [101, 92, 9], ⟨areaIndex (0,4,8), true, (58237/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,8), true, (58237/200000)⟩, ⟨areaIndex (0,3,4), true, (317189/1000000)⟩, ⟨areaIndex (0,2,4), true, (79603/250000)⟩, ⟨areaIndex (1,6,9), true, (18611/200000)⟩, ⟨areaIndex (7,8,9), true, (10063/100000)⟩, ⟨areaIndex (3,7,9), true, (33403/250000)⟩, ⟨areaIndex (2,7,9), true, (128681/1000000)⟩, ⟨areaIndex (1,7,9), true, (33403/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [101, 8, 49], ⟨areaIndex (0,4,9), true, (79903/250000)⟩⟩, ⟨.polynomial 25, [21, 7, 50], ⟨areaIndex (2,4,9), true, (41917/125000)⟩⟩, ⟨.polynomial 26, [78, 74, 5], ⟨areaIndex (2,1,9), true, (55811/200000)⟩⟩, ⟨.polynomial 27, [22, 68, 60], ⟨areaIndex (3,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 28, [23, 9, 53], ⟨areaIndex (3,4,9), true, (340267/1000000)⟩⟩, ⟨.polynomial 29, [69, 67, 8], ⟨areaIndex (3,1,9), true, (55811/200000)⟩⟩, ⟨.polynomial 30, [63, 60, 23], ⟨areaIndex (4,5,1), true, (59931/200000)⟩⟩, ⟨.polynomial 31, [61, 56, 14], ⟨areaIndex (4,1,9), true, (79903/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,1,9), true, (79903/250000)⟩, ⟨areaIndex (4,5,1), true, (59931/200000)⟩, ⟨areaIndex (3,1,9), true, (55811/200000)⟩, ⟨areaIndex (3,4,9), true, (340267/1000000)⟩, ⟨areaIndex (3,4,5), true, (59931/200000)⟩, ⟨areaIndex (2,1,9), true, (55811/200000)⟩, ⟨areaIndex (2,4,9), true, (41917/125000)⟩, ⟨areaIndex (0,4,9), true, (79903/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [58, 57, 12], ⟨areaIndex (4,8,9), true, (28663/100000)⟩⟩, ⟨.polynomial 33, [9, 52], ⟨areaIndex (2,4,8), true, (1481/15625)⟩⟩, ⟨.polynomial 34, [100, 51], ⟨areaIndex (2,8,9), true, (122023/1000000)⟩⟩, ⟨.polynomial 35, [69, 40], ⟨areaIndex (4,1,6), true, (122023/1000000)⟩⟩, ⟨.polynomial 36, [70, 40], ⟨areaIndex (5,6,8), true, (36929/250000)⟩⟩, ⟨.polynomial 37, [6], ⟨areaIndex (3,4,1), false, (140069/200000)⟩⟩, ⟨.polynomial 38, [10], ⟨areaIndex (3,5,1), false, (140069/200000)⟩⟩, ⟨.polynomial 39, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (3,5,1), false, (140069/200000)⟩, ⟨areaIndex (3,4,1), false, (140069/200000)⟩, ⟨areaIndex (5,6,8), true, (36929/250000)⟩, ⟨areaIndex (4,1,6), true, (122023/1000000)⟩, ⟨areaIndex (2,8,9), true, (122023/1000000)⟩, ⟨areaIndex (2,4,8), true, (1481/15625)⟩, ⟨areaIndex (4,8,9), true, (28663/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [59, 28, 118, 123, 111, 91, 70], ⟨areaIndex (1,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [60, 29, 119, 124, 111, 14, 9], ⟨areaIndex (1,6,9), true, (7431/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [59, 90, 110, 125, 19, 107, 13], ⟨areaIndex (3,4,6), true, (6767/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [60, 91, 111, 126, 125, 107, 35], ⟨areaIndex (3,5,6), true, (151479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [61, 92, 112, 127, 124, 105, 25], ⟨areaIndex (3,6,7), true, (64807/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [62, 93, 113, 128, 21, 11, 12], ⟨areaIndex (4,6,8), true, (31503/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [62, 3, 124, 127, 120, 88, 15], ⟨areaIndex (5,1,6), true, (152619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,8, true⟩, [62, 3, 36, 128, 114, 84, 70], ⟨areaIndex (6,7,8), true, (25029/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (6,7,8), true, (25029/200000)⟩, ⟨areaIndex (5,1,6), true, (152619/1000000)⟩, ⟨areaIndex (4,6,8), true, (31503/200000)⟩, ⟨areaIndex (3,6,7), true, (64807/500000)⟩, ⟨areaIndex (3,5,6), true, (151479/1000000)⟩, ⟨areaIndex (3,4,6), true, (6767/40000)⟩, ⟨areaIndex (1,6,9), true, (7431/50000)⟩, ⟨areaIndex (1,6,7), true, (118069/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [62, 81, 38, 125, 67, 66], ⟨areaIndex (0,2,7), false, (597/1000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 7, 97, 101, 114, 94, 20], ⟨areaIndex (3,4,6), true, (186501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [59, 83, 91, 45, 12, 11], ⟨areaIndex (3,1,7), false, (587187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [60, 84, 92, 46, 93, 20], ⟨areaIndex (5,1,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [61, 85, 93, 47, 22, 20, 76], ⟨areaIndex (1,7,9), true, (39919/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 17, 93, 3, 138, 31, 137], ⟨areaIndex (0,2,6), true, (30733/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 18, 94, 4, 16], ⟨areaIndex (3,4,6), false, (242661/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [17, 19, 95, 5, 62, 57], ⟨areaIndex (4,6,9), false, (328819/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,6,9), false, (328819/500000)⟩, ⟨areaIndex (3,4,6), false, (242661/500000)⟩, ⟨areaIndex (0,2,6), true, (30733/250000)⟩, ⟨areaIndex (1,7,9), true, (39919/250000)⟩, ⟨areaIndex (5,1,7), true, (1828/15625)⟩, ⟨areaIndex (3,1,7), false, (587187/1000000)⟩, ⟨areaIndex (3,4,6), true, (186501/1000000)⟩, ⟨areaIndex (0,2,7), false, (597/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [5, 15, 11, 96, 48, 80, 78], ⟨areaIndex (5,6,9), true, (1549/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [62, 5, 87, 90, 135, 46, 129], ⟨areaIndex (0,6,7), true, (18963/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,8, true⟩, [62, 81, 84, 91, 71, 70], ⟨areaIndex (0,7,8), false, (683297/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [63, 82, 85, 92, 34, 132, 125], ⟨areaIndex (0,7,9), true, (34543/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [64, 83, 86, 93, 48, 115, 109], ⟨areaIndex (2,6,7), true, (50307/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [65, 84, 87, 94, 35, 114, 26], ⟨areaIndex (2,7,9), true, (5817/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [66, 85, 88, 95, 33, 54, 98], ⟨areaIndex (3,7,9), true, (73333/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [67, 86, 89, 96, 90, 6, 83], ⟨areaIndex (6,7,9), true, (3253/25000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (6,7,9), true, (3253/25000)⟩, ⟨areaIndex (3,7,9), true, (73333/500000)⟩, ⟨areaIndex (2,7,9), true, (5817/40000)⟩, ⟨areaIndex (2,6,7), true, (50307/500000)⟩, ⟨areaIndex (0,7,9), true, (34543/200000)⟩, ⟨areaIndex (0,7,8), false, (683297/1000000)⟩, ⟨areaIndex (0,6,7), true, (18963/200000)⟩, ⟨areaIndex (5,6,9), true, (1549/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,5, false⟩, [66, 11, 89, 94, 78, 138, 137], ⟨areaIndex (0,5,7), false, (436973/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [67, 12, 90, 95, 122, 39], ⟨areaIndex (2,4,7), true, (122757/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [68, 13, 91, 96, 111, 37], ⟨areaIndex (3,4,7), true, (61777/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [69, 14, 92, 97, 72, 91], ⟨areaIndex (5,1,7), false, (93639/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, true⟩, [70, 15, 93, 98, 71, 68], ⟨areaIndex (1,7,8), false, (621147/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [13, 5, 94, 97, 60, 141, 139], ⟨areaIndex (0,1,7), true, (48543/500000)⟩⟩, ⟨.polynomial 40, [16, 12, 9], ⟨areaIndex (0,2,7), true, (318361/1000000)⟩⟩, ⟨.polynomial 41, [152, 149, 21], ⟨areaIndex (0,3,4), true, (372501/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,4), true, (372501/1000000)⟩, ⟨areaIndex (0,2,7), true, (318361/1000000)⟩, ⟨areaIndex (0,1,7), true, (48543/500000)⟩, ⟨areaIndex (1,7,8), false, (621147/1000000)⟩, ⟨areaIndex (5,1,7), false, (93639/250000)⟩, ⟨areaIndex (3,4,7), true, (61777/500000)⟩, ⟨areaIndex (2,4,7), true, (122757/1000000)⟩, ⟨areaIndex (0,5,7), false, (436973/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [150, 141, 26], ⟨areaIndex (0,4,8), true, (68703/200000)⟩⟩, ⟨.polynomial 43, [150, 13, 98], ⟨areaIndex (0,4,9), true, (71743/200000)⟩⟩, ⟨.polynomial 44, [63, 143, 37], ⟨areaIndex (0,5,8), true, (68991/200000)⟩⟩, ⟨.polynomial 45, [17, 144, 27], ⟨areaIndex (0,7,8), true, (978/3125)⟩⟩, ⟨.polynomial 46, [10, 130, 109], ⟨areaIndex (2,4,5), true, (308757/1000000)⟩⟩, ⟨.polynomial 47, [11, 15, 102], ⟨areaIndex (2,4,9), true, (180591/500000)⟩⟩, ⟨.polynomial 48, [133, 130, 31], ⟨areaIndex (2,5,1), true, (338619/1000000)⟩⟩, ⟨.polynomial 49, [131, 18, 38], ⟨areaIndex (2,1,7), true, (311683/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,1,7), true, (311683/1000000)⟩, ⟨areaIndex (2,5,1), true, (338619/1000000)⟩, ⟨areaIndex (2,4,9), true, (180591/500000)⟩, ⟨areaIndex (2,4,5), true, (308757/1000000)⟩, ⟨areaIndex (0,7,8), true, (978/3125)⟩, ⟨areaIndex (0,5,8), true, (68991/200000)⟩, ⟨areaIndex (0,4,9), true, (71743/200000)⟩, ⟨areaIndex (0,4,8), true, (68703/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [132, 128, 38], ⟨areaIndex (2,1,9), true, (16731/50000)⟩⟩, ⟨.polynomial 51, [14, 122, 114], ⟨areaIndex (3,4,5), true, (154777/500000)⟩⟩, ⟨.polynomial 52, [15, 19, 107], ⟨areaIndex (3,4,9), true, (18161/50000)⟩⟩, ⟨.polynomial 53, [123, 38, 42], ⟨areaIndex (3,1,7), true, (340683/1000000)⟩⟩, ⟨.polynomial 54, [124, 122, 42], ⟨areaIndex (3,1,9), true, (16731/50000)⟩⟩, ⟨.polynomial 0, [118, 115, 33], ⟨areaIndex (4,5,1), true, (18937/62500)⟩⟩, ⟨.polynomial 2, [116, 111, 33], ⟨areaIndex (4,1,9), true, (86419/250000)⟩⟩, ⟨.polynomial 55, [115, 112, 23], ⟨areaIndex (4,6,9), true, (7903/25000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,6,9), true, (7903/25000)⟩, ⟨areaIndex (4,1,9), true, (86419/250000)⟩, ⟨areaIndex (4,5,1), true, (18937/62500)⟩, ⟨areaIndex (3,1,9), true, (16731/50000)⟩, ⟨areaIndex (3,1,7), true, (340683/1000000)⟩, ⟨areaIndex (3,4,9), true, (18161/50000)⟩, ⟨areaIndex (3,4,5), true, (154777/500000)⟩, ⟨areaIndex (2,1,9), true, (16731/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [153, 130, 151, 6, 50], ⟨areaIndex (2,3,5), true, (19493/200000)⟩⟩, ⟨.polynomial 57, [154, 121, 12, 133, 98], ⟨areaIndex (2,4,8), true, (94967/1000000)⟩⟩, ⟨.polynomial 58, [147, 115, 12, 120, 92], ⟨areaIndex (2,4,7), true, (126933/1000000)⟩⟩, ⟨.polynomial 5, [136, 123, 135, 5, 100], ⟨areaIndex (4,1,8), true, (254683/1000000)⟩⟩, ⟨.polynomial 59, [137, 117, 9, 122, 94], ⟨areaIndex (3,4,7), true, (127263/1000000)⟩⟩, ⟨.polynomial 60, [18, 115, 166, 116, 28], ⟨areaIndex (5,8,9), true, (11651/125000)⟩⟩, ⟨.polynomial 7, [136, 116, 135, 118, 26], ⟨areaIndex (3,5,9), true, (128471/1000000)⟩⟩, ⟨.polynomial 8, [179, 8, 165, 152, 105], ⟨areaIndex (0,4,1), true, (31107/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,1), true, (31107/250000)⟩, ⟨areaIndex (3,5,9), true, (128471/1000000)⟩, ⟨areaIndex (5,8,9), true, (11651/125000)⟩, ⟨areaIndex (3,4,7), true, (127263/1000000)⟩, ⟨areaIndex (4,1,8), true, (254683/1000000)⟩, ⟨areaIndex (2,4,7), true, (126933/1000000)⟩, ⟨areaIndex (2,4,8), true, (94967/1000000)⟩, ⟨areaIndex (2,3,5), true, (19493/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [15, 118, 34, 120, 93], ⟨areaIndex (2,5,9), true, (22919/200000)⟩⟩, ⟨.polynomial 62, [159, 23, 145, 25, 156, 175, 116], ⟨areaIndex (3,6,9), true, (111089/1000000)⟩⟩, ⟨.polynomial 63, [147, 24, 63, 176, 146, 25, 117], ⟨areaIndex (6,8,9), true, (55547/500000)⟩⟩, ⟨.polynomial 10, [17, 171, 13, 180, 141, 177, 61], ⟨areaIndex (0,5,6), true, (1377/10000)⟩⟩, ⟨.polynomial 64, [13, 181, 15, 178, 17, 172, 62], ⟨areaIndex (0,6,9), true, (13857/100000)⟩⟩, ⟨.polynomial 11, [146, 149, 14, 163, 18, 153, 107], ⟨areaIndex (2,4,6), true, (152751/1000000)⟩⟩, ⟨.polynomial 65, [14, 162, 4, 12, 19, 151, 47], ⟨areaIndex (2,8,9), true, (37979/250000)⟩⟩, ⟨.polynomial 19, [126, 16, 9, 133, 125, 11, 108], ⟨areaIndex (7,8,9), true, (112063/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (7,8,9), true, (112063/1000000)⟩, ⟨areaIndex (2,8,9), true, (37979/250000)⟩, ⟨areaIndex (2,4,6), true, (152751/1000000)⟩, ⟨areaIndex (0,6,9), true, (13857/100000)⟩, ⟨areaIndex (0,5,6), true, (1377/10000)⟩, ⟨areaIndex (6,8,9), true, (55547/500000)⟩, ⟨areaIndex (3,6,9), true, (111089/1000000)⟩, ⟨areaIndex (2,5,9), true, (22919/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [127, 30, 28, 135, 29, 129, 105], ⟨areaIndex (0,5,7), true, (33387/250000)⟩⟩, ⟨.polynomial 67, [147, 130, 21, 136, 146, 18, 112], ⟨areaIndex (5,1,7), true, (123077/1000000)⟩⟩, ⟨.polynomial 68, [191, 18, 171, 5, 34, 154, 125], ⟨areaIndex (3,6,9), true, (11149/100000)⟩⟩, ⟨.polynomial 21, [53, 185, 5], ⟨areaIndex (0,2,4), true, (368683/1000000)⟩⟩, ⟨.polynomial 69, [8, 177, 71], ⟨areaIndex (0,5,8), true, (23651/62500)⟩⟩, ⟨.polynomial 70, [178, 8, 10], ⟨areaIndex (0,8,9), true, (42833/125000)⟩⟩, ⟨.polynomial 71, [19, 164, 143], ⟨areaIndex (2,4,5), true, (312933/1000000)⟩⟩, ⟨.polynomial 25, [20, 49, 136], ⟨areaIndex (2,4,9), true, (182679/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,4,9), true, (182679/500000)⟩, ⟨areaIndex (2,4,5), true, (312933/1000000)⟩, ⟨areaIndex (0,8,9), true, (42833/125000)⟩, ⟨areaIndex (0,5,8), true, (23651/62500)⟩, ⟨areaIndex (0,2,4), true, (368683/1000000)⟩, ⟨areaIndex (3,6,9), true, (11149/100000)⟩, ⟨areaIndex (5,1,7), true, (123077/1000000)⟩, ⟨areaIndex (0,5,7), true, (33387/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [19, 153, 145], ⟨areaIndex (3,4,5), true, (313263/1000000)⟩⟩, ⟨.polynomial 28, [20, 50, 138], ⟨areaIndex (3,4,9), true, (366929/1000000)⟩⟩, ⟨.polynomial 29, [154, 7, 72], ⟨areaIndex (3,1,9), true, (35311/100000)⟩⟩, ⟨.polynomial 30, [148, 145, 9], ⟨areaIndex (4,5,1), true, (309077/1000000)⟩⟩, ⟨.polynomial 32, [142, 141, 12], ⟨areaIndex (4,8,9), true, (298063/1000000)⟩⟩, ⟨.polynomial 33, [44, 136], ⟨areaIndex (2,4,8), true, (55909/500000)⟩⟩, ⟨.polynomial 72, [64, 78], ⟨areaIndex (0,3,6), true, (9301/100000)⟩⟩, ⟨.polynomial 73, [48, 60], ⟨areaIndex (0,2,8), true, (26429/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,8), true, (26429/250000)⟩, ⟨areaIndex (0,3,6), true, (9301/100000)⟩, ⟨areaIndex (2,4,8), true, (55909/500000)⟩, ⟨areaIndex (4,8,9), true, (298063/1000000)⟩, ⟨areaIndex (4,5,1), true, (309077/1000000)⟩, ⟨areaIndex (3,1,9), true, (35311/100000)⟩, ⟨areaIndex (3,4,9), true, (366929/1000000)⟩, ⟨areaIndex (3,4,5), true, (313263/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [44, 71], ⟨areaIndex (2,7,8), true, (130323/1000000)⟩⟩, ⟨.polynomial 75, [33, 123], ⟨areaIndex (4,1,6), true, (138257/1000000)⟩⟩, ⟨.polynomial 76, [11, 126], ⟨areaIndex (2,5,8), true, (82841/500000)⟩⟩, ⟨.polynomial 77, [43, 54], ⟨areaIndex (2,1,8), true, (61217/500000)⟩⟩, ⟨.polynomial 37, [8], ⟨areaIndex (3,4,1), false, (690923/1000000)⟩⟩, ⟨.polynomial 38, [12], ⟨areaIndex (3,5,1), false, (686737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [145, 24, 204, 72, 200, 47, 10], ⟨areaIndex (5,1,6), true, (164601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [146, 25, 205, 73, 57, 47, 157], ⟨areaIndex (1,6,7), true, (123379/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,6,7), true, (123379/1000000)⟩, ⟨areaIndex (5,1,6), true, (164601/1000000)⟩, ⟨areaIndex (3,5,1), false, (686737/1000000)⟩, ⟨areaIndex (3,4,1), false, (690923/1000000)⟩, ⟨areaIndex (2,1,8), true, (61217/500000)⟩, ⟨areaIndex (2,5,8), true, (82841/500000)⟩, ⟨areaIndex (4,1,6), true, (138257/1000000)⟩, ⟨areaIndex (2,7,8), true, (130323/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [147, 26, 206, 74, 198, 47, 41], ⟨areaIndex (1,6,9), true, (170583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [146, 177, 28, 75, 57, 194, 15], ⟨areaIndex (3,4,6), true, (39333/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [147, 178, 29, 76, 212, 41, 35], ⟨areaIndex (3,5,6), true, (78457/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [148, 179, 30, 77, 58, 13, 14], ⟨areaIndex (4,6,8), true, (23629/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [149, 180, 31, 78, 27, 186, 154], ⟨areaIndex (5,6,7), true, (99551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [150, 181, 32, 79, 24, 10, 39], ⟨areaIndex (5,6,8), true, (78369/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [151, 182, 33, 80, 58, 13, 30], ⟨areaIndex (6,7,8), true, (148919/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [149, 168, 30, 212, 220, 200, 46], ⟨areaIndex (2,3,7), true, (93601/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,3,7), true, (93601/1000000)⟩, ⟨areaIndex (6,7,8), true, (148919/1000000)⟩, ⟨areaIndex (5,6,8), true, (78369/500000)⟩, ⟨areaIndex (5,6,7), true, (99551/1000000)⟩, ⟨areaIndex (4,6,8), true, (23629/125000)⟩, ⟨areaIndex (3,5,6), true, (78457/500000)⟩, ⟨areaIndex (3,4,6), true, (39333/200000)⟩, ⟨areaIndex (1,6,9), true, (170583/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [148, 2, 205, 36, 221, 47, 196], ⟨areaIndex (2,3,6), true, (93473/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [147, 8, 185, 189, 1, 53, 74], ⟨areaIndex (3,6,7), true, (142097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [147, 171, 179, 45, 13, 12], ⟨areaIndex (3,1,7), false, (289181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [148, 172, 180, 46, 24, 52, 163], ⟨areaIndex (1,7,9), true, (175853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 18, 180, 10, 225, 32, 224], ⟨areaIndex (0,2,6), true, (130107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [16, 19, 181, 11, 148, 143], ⟨areaIndex (4,6,9), false, (651281/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 15, 182, 11, 151, 147], ⟨areaIndex (4,5,6), false, (99527/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [4, 15, 5, 183, 48, 167, 165], ⟨areaIndex (5,6,9), true, (50283/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,6,9), true, (50283/500000)⟩, ⟨areaIndex (4,5,6), false, (99527/200000)⟩, ⟨areaIndex (4,6,9), false, (651281/1000000)⟩, ⟨areaIndex (0,2,6), true, (130107/1000000)⟩, ⟨areaIndex (1,7,9), true, (175853/1000000)⟩, ⟨areaIndex (3,1,7), false, (289181/500000)⟩, ⟨areaIndex (3,6,7), true, (142097/1000000)⟩, ⟨areaIndex (2,3,6), true, (93473/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [1, 11, 172, 177, 209, 55, 7], ⟨areaIndex (2,3,7), true, (46961/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [149, 168, 171, 178, 71, 218, 35], ⟨areaIndex (0,7,9), true, (192569/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [150, 169, 172, 179, 44, 201, 195], ⟨areaIndex (2,6,7), true, (104543/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [151, 170, 173, 180, 35, 50, 44], ⟨areaIndex (2,7,9), true, (42563/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [152, 171, 174, 181, 34, 53, 184], ⟨areaIndex (3,7,9), true, (6111/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [153, 172, 175, 182, 61, 5, 50], ⟨areaIndex (6,7,9), true, (36061/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [152, 10, 175, 180, 228, 222, 49], ⟨areaIndex (0,6,7), true, (100363/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [153, 11, 176, 181, 208, 39], ⟨areaIndex (2,4,7), true, (15951/125000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,4,7), true, (15951/125000)⟩, ⟨areaIndex (0,6,7), true, (100363/1000000)⟩, ⟨areaIndex (6,7,9), true, (36061/250000)⟩, ⟨areaIndex (3,7,9), true, (6111/40000)⟩, ⟨areaIndex (2,7,9), true, (42563/250000)⟩, ⟨areaIndex (2,6,7), true, (104543/1000000)⟩, ⟨areaIndex (0,7,9), true, (192569/1000000)⟩, ⟨areaIndex (2,3,7), true, (46961/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [154, 12, 177, 182, 197, 38], ⟨areaIndex (3,4,7), true, (63931/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 3, 178, 181, 57, 225, 223], ⟨areaIndex (0,1,7), true, (2499/25000)⟩⟩, ⟨.polynomial 40, [13, 3, 7], ⟨areaIndex (0,2,7), true, (335013/1000000)⟩⟩, ⟨.polynomial 78, [14, 54, 203], ⟨areaIndex (0,2,9), true, (361677/1000000)⟩⟩, ⟨.polynomial 41, [37, 234, 26], ⟨areaIndex (0,3,4), true, (15307/40000)⟩⟩, ⟨.polynomial 79, [38, 6, 19], ⟨areaIndex (0,3,7), true, (33547/100000)⟩⟩, ⟨.polynomial 42, [236, 227, 26], ⟨areaIndex (0,4,8), true, (46879/125000)⟩⟩, ⟨.polynomial 43, [236, 13, 184], ⟨areaIndex (0,4,9), true, (378569/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,4,9), true, (378569/1000000)⟩, ⟨areaIndex (0,4,8), true, (46879/125000)⟩, ⟨areaIndex (0,3,7), true, (33547/100000)⟩, ⟨areaIndex (0,3,4), true, (15307/40000)⟩, ⟨areaIndex (0,2,9), true, (361677/1000000)⟩, ⟨areaIndex (0,2,7), true, (335013/1000000)⟩, ⟨areaIndex (0,1,7), true, (2499/25000)⟩, ⟨areaIndex (3,4,7), true, (63931/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 44, [60, 229, 26], ⟨areaIndex (0,5,8), true, (193719/500000)⟩⟩, ⟨.polynomial 45, [10, 230, 26], ⟨areaIndex (0,7,8), true, (171141/500000)⟩⟩, ⟨.polynomial 47, [10, 14, 187], ⟨areaIndex (2,4,9), true, (19543/50000)⟩⟩, ⟨.polynomial 48, [218, 215, 36], ⟨areaIndex (2,5,1), true, (350601/1000000)⟩⟩, ⟨.polynomial 49, [216, 17, 36], ⟨areaIndex (2,1,7), true, (160461/500000)⟩⟩, ⟨.polynomial 50, [217, 213, 36], ⟨areaIndex (2,1,9), true, (356583/1000000)⟩⟩, ⟨.polynomial 51, [13, 207, 199], ⟨areaIndex (3,4,5), true, (156931/500000)⟩⟩, ⟨.polynomial 80, [37, 207, 45], ⟨areaIndex (3,4,1), true, (213961/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,4,1), true, (213961/500000)⟩, ⟨areaIndex (3,4,5), true, (156931/500000)⟩, ⟨areaIndex (2,1,9), true, (356583/1000000)⟩, ⟨areaIndex (2,1,7), true, (160461/500000)⟩, ⟨areaIndex (2,5,1), true, (350601/1000000)⟩, ⟨areaIndex (2,4,9), true, (19543/50000)⟩, ⟨areaIndex (0,7,8), true, (171141/500000)⟩, ⟨areaIndex (0,5,8), true, (193719/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 52, [15, 19, 193], ⟨areaIndex (3,4,9), true, (373637/1000000)⟩⟩, ⟨.polynomial 54, [209, 62, 40], ⟨areaIndex (3,1,9), true, (375073/1000000)⟩⟩, ⟨.polynomial 2, [200, 195, 30], ⟨areaIndex (4,1,9), true, (361853/1000000)⟩⟩, ⟨.polynomial 55, [199, 196, 21], ⟨areaIndex (4,6,9), true, (82561/250000)⟩⟩, ⟨.polynomial 81, [257, 9, 16, 237, 191], ⟨areaIndex (2,3,9), true, (25357/250000)⟩⟩, ⟨.polynomial 56, [238, 215, 236, 6, 48], ⟨areaIndex (2,3,5), true, (49687/500000)⟩⟩, ⟨.polynomial 82, [218, 4, 5, 213, 49], ⟨areaIndex (3,8,9), true, (50389/500000)⟩⟩, ⟨.polynomial 58, [232, 200, 12, 205, 177], ⟨areaIndex (2,4,7), true, (131729/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,4,7), true, (131729/1000000)⟩, ⟨areaIndex (3,8,9), true, (50389/500000)⟩, ⟨areaIndex (2,3,5), true, (49687/500000)⟩, ⟨areaIndex (2,3,9), true, (25357/250000)⟩, ⟨areaIndex (4,6,9), true, (82561/250000)⟩, ⟨areaIndex (4,1,9), true, (361853/1000000)⟩, ⟨areaIndex (3,1,9), true, (375073/1000000)⟩, ⟨areaIndex (3,4,9), true, (373637/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 5, [8, 208, 220, 60, 185], ⟨areaIndex (4,1,8), true, (64341/250000)⟩⟩, ⟨.polynomial 59, [9, 202, 8, 207, 179], ⟨areaIndex (3,4,7), true, (16189/125000)⟩⟩, ⟨.polynomial 60, [17, 200, 251, 201, 113], ⟨areaIndex (5,8,9), true, (409/4000)⟩⟩, ⟨.polynomial 8, [263, 8, 249, 236, 189], ⟨areaIndex (0,4,1), true, (63521/500000)⟩⟩, ⟨.polynomial 61, [14, 202, 32, 204, 177], ⟨areaIndex (2,5,9), true, (31441/250000)⟩⟩, ⟨.polynomial 62, [44, 21, 229, 24, 8, 259, 200], ⟨areaIndex (3,6,9), true, (29133/250000)⟩⟩, ⟨.polynomial 10, [15, 254, 66, 63, 224, 260, 57], ⟨areaIndex (0,5,6), true, (140981/1000000)⟩⟩, ⟨.polynomial 64, [12, 64, 13, 261, 14, 255, 58], ⟨areaIndex (0,6,9), true, (149489/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,6,9), true, (149489/1000000)⟩, ⟨areaIndex (0,5,6), true, (140981/1000000)⟩, ⟨areaIndex (3,6,9), true, (29133/250000)⟩, ⟨areaIndex (2,5,9), true, (31441/250000)⟩, ⟨areaIndex (0,4,1), true, (63521/500000)⟩, ⟨areaIndex (5,8,9), true, (409/4000)⟩, ⟨areaIndex (3,4,7), true, (16189/125000)⟩, ⟨areaIndex (4,1,8), true, (64341/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 11, [16, 232, 13, 47, 15, 236, 190], ⟨areaIndex (2,4,6), true, (31411/200000)⟩⟩, ⟨.polynomial 83, [14, 245, 15, 67, 16, 61, 60], ⟨areaIndex (2,8,9), true, (175617/1000000)⟩⟩, ⟨.polynomial 12, [6, 234, 258, 23, 264, 20, 203], ⟨areaIndex (4,1,6), true, (28259/200000)⟩⟩, ⟨.polynomial 19, [210, 16, 8, 217, 209, 10, 192], ⟨areaIndex (7,8,9), true, (116571/1000000)⟩⟩, ⟨.polynomial 84, [272, 213, 258, 12, 32, 218, 198], ⟨areaIndex (0,4,7), true, (23687/250000)⟩⟩, ⟨.polynomial 66, [212, 29, 27, 220, 28, 214, 190], ⟨areaIndex (0,5,7), true, (145589/1000000)⟩⟩, ⟨.polynomial 85, [22, 212, 19, 231, 20, 223, 197], ⟨areaIndex (5,1,7), true, (32267/250000)⟩⟩, ⟨.polynomial 86, [73, 7, 32, 239, 71, 19, 210], ⟨areaIndex (6,8,9), true, (12537/100000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (6,8,9), true, (12537/100000)⟩, ⟨areaIndex (5,1,7), true, (32267/250000)⟩, ⟨areaIndex (0,5,7), true, (145589/1000000)⟩, ⟨areaIndex (0,4,7), true, (23687/250000)⟩, ⟨areaIndex (7,8,9), true, (116571/1000000)⟩, ⟨areaIndex (4,1,6), true, (28259/200000)⟩, ⟨areaIndex (2,8,9), true, (175617/1000000)⟩, ⟨areaIndex (2,4,6), true, (31411/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [3, 46, 217], ⟨areaIndex (0,4,9), true, (380317/1000000)⟩⟩, ⟨.polynomial 69, [10, 262, 59], ⟨areaIndex (0,5,8), true, (390719/1000000)⟩⟩, ⟨.polynomial 70, [263, 10, 2], ⟨areaIndex (0,8,9), true, (367859/1000000)⟩⟩, ⟨.polynomial 71, [19, 249, 228], ⟨areaIndex (2,4,5), true, (317729/1000000)⟩⟩, ⟨.polynomial 25, [20, 48, 221], ⟨areaIndex (2,4,9), true, (394981/1000000)⟩⟩, ⟨.polynomial 27, [19, 238, 230], ⟨areaIndex (3,4,5), true, (39439/125000)⟩⟩, ⟨.polynomial 87, [68, 238, 11], ⟨areaIndex (3,4,1), true, (5387/12500)⟩⟩, ⟨.polynomial 28, [21, 50, 224], ⟨areaIndex (3,4,9), true, (375287/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,4,9), true, (375287/1000000)⟩, ⟨areaIndex (3,4,1), true, (5387/12500)⟩, ⟨areaIndex (3,4,5), true, (39439/125000)⟩, ⟨areaIndex (2,4,9), true, (394981/1000000)⟩, ⟨areaIndex (2,4,5), true, (317729/1000000)⟩, ⟨areaIndex (0,8,9), true, (367859/1000000)⟩, ⟨areaIndex (0,5,8), true, (390719/1000000)⟩, ⟨areaIndex (0,4,9), true, (380317/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 29, [240, 18, 71], ⟨areaIndex (3,1,9), true, (76023/200000)⟩⟩, ⟨.polynomial 30, [234, 231, 10], ⟨areaIndex (4,5,1), true, (78767/250000)⟩⟩, ⟨.polynomial 32, [228, 227, 14], ⟨areaIndex (4,8,9), true, (302571/1000000)⟩⟩, ⟨.polynomial 33, [44, 222], ⟨areaIndex (2,4,8), true, (122077/1000000)⟩⟩, ⟨.polynomial 72, [63, 164], ⟨areaIndex (0,3,6), true, (49219/500000)⟩⟩, ⟨.polynomial 73, [50, 146], ⟨areaIndex (0,2,8), true, (55623/500000)⟩⟩, ⟨.polynomial 74, [44, 157], ⟨areaIndex (2,7,8), true, (142533/1000000)⟩⟩, ⟨.polynomial 75, [35, 209], ⟨areaIndex (4,1,6), true, (28887/200000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,1,6), true, (28887/200000)⟩, ⟨areaIndex (2,7,8), true, (142533/1000000)⟩, ⟨areaIndex (0,2,8), true, (55623/500000)⟩, ⟨areaIndex (0,3,6), true, (49219/500000)⟩, ⟨areaIndex (2,4,8), true, (122077/1000000)⟩, ⟨areaIndex (4,8,9), true, (302571/1000000)⟩, ⟨areaIndex (4,5,1), true, (78767/250000)⟩, ⟨areaIndex (3,1,9), true, (76023/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 76, [12, 212], ⟨areaIndex (2,5,8), true, (168221/1000000)⟩⟩, ⟨.polynomial 77, [44, 140], ⟨areaIndex (2,1,8), true, (126063/1000000)⟩⟩, ⟨.polynomial 37, [8], ⟨areaIndex (3,4,1), false, (171233/250000)⟩⟩, ⟨.polynomial 37, [12], ⟨areaIndex (4,5,1), false, (7113/12500)⟩⟩, ⟨.polynomial 38, [14], ⟨areaIndex (3,5,1), false, (85561/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [232, 28, 291, 72, 287, 49, 11], ⟨areaIndex (5,1,6), true, (169593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [233, 29, 292, 73, 60, 49, 244], ⟨areaIndex (1,6,7), true, (15663/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [234, 30, 293, 74, 285, 49, 44], ⟨areaIndex (1,6,9), true, (179221/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,6,9), true, (179221/1000000)⟩, ⟨areaIndex (1,6,7), true, (15663/125000)⟩, ⟨areaIndex (5,1,6), true, (169593/1000000)⟩, ⟨areaIndex (3,5,1), false, (85561/125000)⟩, ⟨areaIndex (4,5,1), false, (7113/12500)⟩, ⟨areaIndex (3,4,1), false, (171233/250000)⟩, ⟨areaIndex (2,1,8), true, (126063/1000000)⟩, ⟨areaIndex (2,5,8), true, (168221/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [233, 264, 32, 75, 59, 281, 16], ⟨areaIndex (3,4,6), true, (203613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [234, 265, 33, 76, 59, 72, 68], ⟨areaIndex (3,6,7), true, (146253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [235, 266, 34, 77, 297, 278, 43], ⟨areaIndex (3,6,8), true, (47379/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [236, 267, 35, 78, 60, 15, 16], ⟨areaIndex (4,6,8), true, (50937/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [237, 268, 36, 79, 30, 274, 242], ⟨areaIndex (5,6,7), true, (101497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [238, 269, 37, 80, 27, 12, 42], ⟨areaIndex (5,6,8), true, (165993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [239, 270, 38, 81, 60, 15, 34], ⟨areaIndex (6,7,8), true, (159783/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [234, 31, 39, 292, 308, 283, 50], ⟨areaIndex (2,3,6), true, (46947/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,6), true, (46947/500000)⟩, ⟨areaIndex (6,7,8), true, (159783/1000000)⟩, ⟨areaIndex (5,6,8), true, (165993/1000000)⟩, ⟨areaIndex (5,6,7), true, (101497/1000000)⟩, ⟨areaIndex (4,6,8), true, (50937/250000)⟩, ⟨areaIndex (3,6,8), true, (47379/500000)⟩, ⟨areaIndex (3,6,7), true, (146253/1000000)⟩, ⟨areaIndex (3,4,6), true, (203613/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [233, 257, 265, 46, 13, 11], ⟨areaIndex (3,1,7), false, (143541/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [234, 258, 266, 47, 24, 54, 249], ⟨areaIndex (1,7,9), true, (18283/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 18, 266, 9, 15], ⟨areaIndex (3,4,6), false, (447497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [16, 19, 267, 10, 236, 15], ⟨areaIndex (4,5,6), false, (99097/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [17, 20, 268, 11, 235, 230], ⟨areaIndex (4,6,9), false, (8087/12500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 14, 11, 269, 314, 313, 74], ⟨areaIndex (0,2,6), true, (132199/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [5, 15, 12, 270, 135, 254, 252], ⟨areaIndex (5,6,9), true, (100741/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [3, 10, 259, 264, 296, 57, 7], ⟨areaIndex (2,3,7), true, (23591/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,3,7), true, (23591/250000)⟩, ⟨areaIndex (5,6,9), true, (100741/1000000)⟩, ⟨areaIndex (0,2,6), true, (132199/1000000)⟩, ⟨areaIndex (4,6,9), false, (8087/12500)⟩, ⟨areaIndex (4,5,6), false, (99097/200000)⟩, ⟨areaIndex (3,4,6), false, (447497/1000000)⟩, ⟨areaIndex (1,7,9), true, (18283/100000)⟩, ⟨areaIndex (3,1,7), false, (143541/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [236, 255, 258, 265, 39, 305, 37], ⟨areaIndex (0,7,9), true, (201611/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [237, 256, 259, 266, 48, 288, 282], ⟨areaIndex (2,6,7), true, (843/8000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [238, 257, 260, 267, 37, 53, 48], ⟨areaIndex (2,7,9), true, (187407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [239, 258, 261, 268, 35, 140, 60], ⟨areaIndex (3,7,9), true, (79581/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [240, 259, 262, 269, 64, 5, 44], ⟨areaIndex (6,7,9), true, (74919/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [239, 11, 262, 267, 315, 309, 53], ⟨areaIndex (0,6,7), true, (102127/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [240, 12, 263, 268, 295, 41], ⟨areaIndex (2,4,7), true, (66197/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [241, 13, 264, 269, 40, 39], ⟨areaIndex (3,4,7), true, (130269/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,4,7), true, (130269/1000000)⟩, ⟨areaIndex (2,4,7), true, (66197/500000)⟩, ⟨areaIndex (0,6,7), true, (102127/1000000)⟩, ⟨areaIndex (6,7,9), true, (74919/500000)⟩, ⟨areaIndex (3,7,9), true, (79581/500000)⟩, ⟨areaIndex (2,7,9), true, (187407/1000000)⟩, ⟨areaIndex (2,6,7), true, (843/8000)⟩, ⟨areaIndex (0,7,9), true, (201611/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 3, 265, 268, 60, 312, 310], ⟨areaIndex (0,1,7), true, (25221/250000)⟩⟩, ⟨.polynomial 40, [11, 3, 7], ⟨areaIndex (0,2,7), true, (339701/1000000)⟩⟩, ⟨.polynomial 78, [12, 58, 290], ⟨areaIndex (0,2,9), true, (11709/31250)⟩⟩, ⟨.polynomial 41, [38, 321, 26], ⟨areaIndex (0,3,4), true, (395051/1000000)⟩⟩, ⟨.polynomial 79, [39, 6, 26], ⟨areaIndex (0,3,7), true, (173409/500000)⟩⟩, ⟨.polynomial 42, [323, 314, 25], ⟨areaIndex (0,4,8), true, (97437/250000)⟩⟩, ⟨.polynomial 43, [57, 13, 271], ⟨areaIndex (0,4,9), true, (389359/1000000)⟩⟩, ⟨.polynomial 44, [64, 316, 25], ⟨areaIndex (0,5,8), true, (199987/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,5,8), true, (199987/500000)⟩, ⟨areaIndex (0,4,9), true, (389359/1000000)⟩, ⟨areaIndex (0,4,8), true, (97437/250000)⟩, ⟨areaIndex (0,3,7), true, (173409/500000)⟩, ⟨areaIndex (0,3,4), true, (395051/1000000)⟩, ⟨areaIndex (0,2,9), true, (11709/31250)⟩, ⟨areaIndex (0,2,7), true, (339701/1000000)⟩, ⟨areaIndex (0,1,7), true, (25221/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 45, [10, 317, 25], ⟨areaIndex (0,7,8), true, (35491/100000)⟩⟩, ⟨.polynomial 47, [10, 14, 274], ⟨areaIndex (2,4,9), true, (412801/1000000)⟩⟩, ⟨.polynomial 48, [305, 302, 36], ⟨areaIndex (2,5,1), true, (355593/1000000)⟩⟩, ⟨.polynomial 49, [303, 17, 36], ⟨areaIndex (2,1,7), true, (323679/1000000)⟩⟩, ⟨.polynomial 50, [304, 300, 36], ⟨areaIndex (2,1,9), true, (365221/1000000)⟩⟩, ⟨.polynomial 51, [13, 294, 286], ⟨areaIndex (3,4,5), true, (316269/1000000)⟩⟩, ⟨.polynomial 80, [37, 294, 46], ⟨areaIndex (3,4,1), true, (55131/125000)⟩⟩, ⟨.polynomial 52, [15, 19, 280], ⟨areaIndex (3,4,9), true, (382431/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,4,9), true, (382431/1000000)⟩, ⟨areaIndex (3,4,1), true, (55131/125000)⟩, ⟨areaIndex (3,4,5), true, (316269/1000000)⟩, ⟨areaIndex (2,1,9), true, (365221/1000000)⟩, ⟨areaIndex (2,1,7), true, (323679/1000000)⟩, ⟨areaIndex (2,5,1), true, (355593/1000000)⟩, ⟨areaIndex (2,4,9), true, (412801/1000000)⟩, ⟨areaIndex (0,7,8), true, (35491/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 54, [296, 74, 40], ⟨areaIndex (3,1,9), true, (388753/1000000)⟩⟩, ⟨.polynomial 2, [287, 282, 31], ⟨areaIndex (4,1,9), true, (36883/100000)⟩⟩, ⟨.polynomial 55, [286, 283, 21], ⟨areaIndex (4,6,9), true, (167919/500000)⟩⟩, ⟨.polynomial 81, [344, 9, 16, 324, 278], ⟨areaIndex (2,3,9), true, (106139/1000000)⟩⟩, ⟨.polynomial 56, [325, 302, 323, 6, 49], ⟨areaIndex (2,3,5), true, (10057/100000)⟩⟩, ⟨.polynomial 88, [305, 79, 5, 42, 34], ⟨areaIndex (3,8,9), true, (52599/500000)⟩⟩, ⟨.polynomial 58, [319, 287, 12, 292, 264], ⟨areaIndex (2,4,7), true, (67637/500000)⟩⟩, ⟨.polynomial 59, [8, 288, 7, 293, 265], ⟨areaIndex (3,4,7), true, (66527/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,4,7), true, (66527/500000)⟩, ⟨areaIndex (2,4,7), true, (67637/500000)⟩, ⟨areaIndex (3,8,9), true, (52599/500000)⟩, ⟨areaIndex (2,3,5), true, (10057/100000)⟩, ⟨areaIndex (2,3,9), true, (106139/1000000)⟩, ⟨areaIndex (4,6,9), true, (167919/500000)⟩, ⟨areaIndex (4,1,9), true, (36883/100000)⟩, ⟨areaIndex (3,1,9), true, (388753/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 60, [16, 286, 337, 287, 199], ⟨areaIndex (5,8,9), true, (52459/500000)⟩⟩, ⟨.polynomial 8, [349, 7, 335, 322, 275], ⟨areaIndex (0,4,1), true, (128169/1000000)⟩⟩, ⟨.polynomial 9, [77, 289, 17, 299, 201], ⟨areaIndex (4,7,8), true, (95699/1000000)⟩⟩, ⟨.polynomial 61, [14, 289, 32, 291, 264], ⟨areaIndex (2,5,9), true, (131921/1000000)⟩⟩, ⟨.polynomial 89, [11, 290, 32, 292, 265], ⟨areaIndex (3,5,9), true, (32699/250000)⟩⟩, ⟨.polynomial 62, [45, 22, 317, 25, 9, 347, 288], ⟨areaIndex (3,6,9), true, (60267/500000)⟩⟩, ⟨.polynomial 10, [16, 342, 68, 65, 312, 348, 59], ⟨areaIndex (0,5,6), true, (145851/1000000)⟩⟩, ⟨.polynomial 64, [13, 66, 14, 349, 15, 343, 60], ⟨areaIndex (0,6,9), true, (157719/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,6,9), true, (157719/1000000)⟩, ⟨areaIndex (0,5,6), true, (145851/1000000)⟩, ⟨areaIndex (3,6,9), true, (60267/500000)⟩, ⟨areaIndex (3,5,9), true, (32699/250000)⟩, ⟨areaIndex (2,5,9), true, (131921/1000000)⟩, ⟨areaIndex (4,7,8), true, (95699/1000000)⟩, ⟨areaIndex (0,4,1), true, (128169/1000000)⟩, ⟨areaIndex (5,8,9), true, (52459/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 11, [17, 320, 14, 48, 16, 324, 278], ⟨areaIndex (2,4,6), true, (8059/50000)⟩⟩, ⟨.polynomial 90, [19, 63, 71, 333, 315, 69, 62], ⟨areaIndex (2,5,8), true, (88317/500000)⟩⟩, ⟨.polynomial 83, [16, 334, 17, 70, 18, 64, 63], ⟨areaIndex (2,8,9), true, (37951/200000)⟩⟩, ⟨.polynomial 12, [9, 323, 347, 25, 353, 22, 292], ⟨areaIndex (4,1,6), true, (73209/500000)⟩⟩, ⟨.polynomial 91, [299, 17, 11, 304, 298, 56, 48], ⟨areaIndex (7,8,9), true, (12097/100000)⟩⟩, ⟨.polynomial 84, [361, 302, 347, 14, 34, 307, 287], ⟨areaIndex (0,4,7), true, (97423/1000000)⟩⟩, ⟨.polynomial 85, [23, 300, 20, 319, 21, 311, 285], ⟨areaIndex (5,1,7), true, (132811/1000000)⟩⟩, ⟨.polynomial 86, [75, 7, 33, 327, 73, 20, 298], ⟨areaIndex (6,8,9), true, (134581/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (6,8,9), true, (134581/1000000)⟩, ⟨areaIndex (5,1,7), true, (132811/1000000)⟩, ⟨areaIndex (0,4,7), true, (97423/1000000)⟩, ⟨areaIndex (7,8,9), true, (12097/100000)⟩, ⟨areaIndex (4,1,6), true, (73209/500000)⟩, ⟨areaIndex (2,8,9), true, (37951/200000)⟩, ⟨areaIndex (2,5,8), true, (88317/500000)⟩, ⟨areaIndex (2,4,6), true, (8059/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 24, [2, 47, 305], ⟨areaIndex (0,4,9), true, (196017/500000)⟩⟩, ⟨.polynomial 69, [10, 350, 59], ⟨areaIndex (0,5,8), true, (101211/250000)⟩⟩, ⟨.polynomial 70, [351, 10, 2], ⟨areaIndex (0,8,9), true, (3853/10000)⟩⟩, ⟨.polynomial 25, [20, 48, 308], ⟨areaIndex (2,4,9), true, (415681/1000000)⟩⟩, ⟨.polynomial 27, [20, 325, 317], ⟨areaIndex (3,4,5), true, (159527/500000)⟩⟩, ⟨.polynomial 87, [68, 325, 9], ⟨areaIndex (3,4,1), true, (443031/1000000)⟩⟩, ⟨.polynomial 28, [22, 50, 311], ⟨areaIndex (3,4,9), true, (6019/15625)⟩⟩, ⟨.polynomial 29, [327, 17, 71], ⟨areaIndex (3,1,9), true, (78551/200000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,1,9), true, (78551/200000)⟩, ⟨areaIndex (3,4,9), true, (6019/15625)⟩, ⟨areaIndex (3,4,1), true, (443031/1000000)⟩, ⟨areaIndex (3,4,5), true, (159527/500000)⟩, ⟨areaIndex (2,4,9), true, (415681/1000000)⟩, ⟨areaIndex (0,8,9), true, (3853/10000)⟩, ⟨areaIndex (0,5,8), true, (101211/250000)⟩, ⟨areaIndex (0,4,9), true, (196017/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 30, [321, 318, 9], ⟨areaIndex (4,5,1), true, (318811/1000000)⟩⟩, ⟨.polynomial 92, [322, 22, 312], ⟨areaIndex (4,5,8), true, (281699/1000000)⟩⟩, ⟨.polynomial 32, [23, 315, 13], ⟨areaIndex (4,8,9), true, (309669/1000000)⟩⟩, ⟨.polynomial 33, [45, 310], ⟨areaIndex (2,4,8), true, (31717/250000)⟩⟩, ⟨.polynomial 72, [62, 252], ⟨areaIndex (0,3,6), true, (100021/1000000)⟩⟩, ⟨.polynomial 73, [51, 234], ⟨areaIndex (0,2,8), true, (56401/500000)⟩⟩, ⟨.polynomial 74, [45, 245], ⟨areaIndex (2,7,8), true, (9237/62500)⟩⟩, ⟨.polynomial 75, [36, 297], ⟨areaIndex (4,1,6), true, (146881/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (4,1,6), true, (146881/1000000)⟩, ⟨areaIndex (2,7,8), true, (9237/62500)⟩, ⟨areaIndex (0,2,8), true, (56401/500000)⟩, ⟨areaIndex (0,3,6), true, (100021/1000000)⟩, ⟨areaIndex (2,4,8), true, (31717/250000)⟩, ⟨areaIndex (4,8,9), true, (309669/1000000)⟩, ⟨areaIndex (4,5,8), true, (281699/1000000)⟩, ⟨areaIndex (4,5,1), true, (318811/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 77, [44, 227], ⟨areaIndex (2,1,8), true, (63573/500000)⟩⟩, ⟨.polynomial 37, [8], ⟨areaIndex (3,4,1), false, (681189/1000000)⟩⟩, ⟨.polynomial 37, [12], ⟨areaIndex (4,5,1), false, (556969/1000000)⟩⟩, ⟨.polynomial 38, [14], ⟨areaIndex (3,5,1), false, (340473/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [319, 27, 378, 70, 374, 49, 11], ⟨areaIndex (5,1,6), true, (21457/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [320, 28, 379, 71, 60, 49, 331], ⟨areaIndex (1,6,7), true, (125933/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [321, 29, 380, 72, 372, 49, 44], ⟨areaIndex (1,6,9), true, (182537/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [320, 351, 31, 73, 59, 368, 16], ⟨areaIndex (3,4,6), true, (208919/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,4,6), true, (208919/1000000)⟩, ⟨areaIndex (1,6,9), true, (182537/1000000)⟩, ⟨areaIndex (1,6,7), true, (125933/1000000)⟩, ⟨areaIndex (5,1,6), true, (21457/125000)⟩, ⟨areaIndex (3,5,1), false, (340473/500000)⟩, ⟨areaIndex (4,5,1), false, (556969/1000000)⟩, ⟨areaIndex (3,4,1), false, (681189/1000000)⟩, ⟨areaIndex (2,1,8), true, (63573/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [321, 352, 32, 74, 386, 43, 35], ⟨areaIndex (3,5,6), true, (79919/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [322, 353, 33, 75, 60, 73, 69], ⟨areaIndex (3,6,7), true, (150037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [323, 354, 34, 76, 385, 366, 44], ⟨areaIndex (3,6,8), true, (95801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [324, 355, 35, 77, 61, 15, 16], ⟨areaIndex (4,6,8), true, (3302/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [325, 356, 36, 78, 26, 34, 43], ⟨areaIndex (5,6,8), true, (17303/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [326, 357, 37, 79, 60, 14, 32], ⟨areaIndex (6,7,8), true, (83059/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [321, 30, 38, 379, 395, 370, 50], ⟨areaIndex (2,3,6), true, (47197/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [320, 344, 352, 47, 13, 11], ⟨areaIndex (3,1,7), false, (57107/100000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,1,7), false, (57107/100000)⟩, ⟨areaIndex (2,3,6), true, (47197/500000)⟩, ⟨areaIndex (6,7,8), true, (83059/500000)⟩, ⟨areaIndex (5,6,8), true, (17303/100000)⟩, ⟨areaIndex (4,6,8), true, (3302/15625)⟩, ⟨areaIndex (3,6,8), true, (95801/1000000)⟩, ⟨areaIndex (3,6,7), true, (150037/1000000)⟩, ⟨areaIndex (3,5,6), true, (79919/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [321, 345, 353, 48, 24, 54, 336], ⟨areaIndex (1,7,9), true, (93/500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 17, 353, 9, 15], ⟨areaIndex (3,4,6), false, (110327/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [16, 18, 354, 10, 321, 316], ⟨areaIndex (4,6,9), false, (643849/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 13, 9, 355, 400, 399, 73], ⟨areaIndex (0,2,6), true, (5327/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [4, 14, 10, 356, 47, 340, 338], ⟨areaIndex (5,6,9), true, (50667/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [18, 38, 347, 350, 19, 17], ⟨areaIndex (3,1,7), false, (567407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [322, 341, 51, 351, 37, 391, 35], ⟨areaIndex (0,7,9), true, (51811/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [323, 342, 52, 352, 46, 374, 368], ⟨areaIndex (2,6,7), true, (26543/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,6,7), true, (26543/250000)⟩, ⟨areaIndex (0,7,9), true, (51811/250000)⟩, ⟨areaIndex (3,1,7), false, (567407/1000000)⟩, ⟨areaIndex (5,6,9), true, (50667/500000)⟩, ⟨areaIndex (0,2,6), true, (5327/40000)⟩, ⟨areaIndex (4,6,9), false, (643849/1000000)⟩, ⟨areaIndex (3,4,6), false, (110327/250000)⟩, ⟨areaIndex (1,7,9), true, (93/500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [324, 343, 53, 353, 36, 52, 45], ⟨areaIndex (2,7,9), true, (49479/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [325, 344, 54, 354, 34, 52, 59], ⟨areaIndex (3,7,9), true, (32877/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [326, 345, 55, 355, 63, 5, 42], ⟨areaIndex (6,7,9), true, (76531/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [325, 10, 348, 353, 401, 395, 51], ⟨areaIndex (0,6,7), true, (103457/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [326, 11, 349, 354, 389, 387, 64], ⟨areaIndex (2,3,7), true, (47561/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [327, 12, 350, 355, 382, 41], ⟨areaIndex (2,4,7), true, (135739/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [328, 13, 351, 356, 40, 39], ⟨areaIndex (3,4,7), true, (2091/15625)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [12, 4, 352, 355, 61, 399, 397], ⟨areaIndex (0,1,7), true, (1267/12500)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,1,7), true, (1267/12500)⟩, ⟨areaIndex (3,4,7), true, (2091/15625)⟩, ⟨areaIndex (2,4,7), true, (135739/1000000)⟩, ⟨areaIndex (2,3,7), true, (47561/500000)⟩, ⟨areaIndex (0,6,7), true, (103457/1000000)⟩, ⟨areaIndex (6,7,9), true, (76531/500000)⟩, ⟨areaIndex (3,7,9), true, (32877/200000)⟩, ⟨areaIndex (2,7,9), true, (49479/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 40, [12, 4, 8], ⟨areaIndex (0,2,7), true, (85701/250000)⟩⟩, ⟨.polynomial 78, [13, 57, 377], ⟨areaIndex (0,2,9), true, (191947/500000)⟩⟩, ⟨.polynomial 78, [347, 14, 378], ⟨areaIndex (0,6,9), false, (349407/1000000)⟩⟩, ⟨.polynomial 41, [38, 409, 27], ⟨areaIndex (0,3,4), true, (20097/50000)⟩⟩, ⟨.polynomial 79, [39, 8, 26], ⟨areaIndex (0,3,7), true, (70703/200000)⟩⟩, ⟨.polynomial 42, [411, 402, 25], ⟨areaIndex (0,4,8), true, (24833/62500)⟩⟩, ⟨.polynomial 43, [56, 15, 359], ⟨areaIndex (0,4,9), true, (397667/1000000)⟩⟩, ⟨.polynomial 44, [64, 404, 26], ⟨areaIndex (0,5,8), true, (411881/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,5,8), true, (411881/1000000)⟩, ⟨areaIndex (0,4,9), true, (397667/1000000)⟩, ⟨areaIndex (0,4,8), true, (24833/62500)⟩, ⟨areaIndex (0,3,7), true, (70703/200000)⟩, ⟨areaIndex (0,3,4), true, (20097/50000)⟩, ⟨areaIndex (0,6,9), false, (349407/1000000)⟩, ⟨areaIndex (0,2,9), true, (191947/500000)⟩, ⟨areaIndex (0,2,7), true, (85701/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 45, [12, 405, 26], ⟨areaIndex (0,7,8), true, (14503/40000)⟩⟩, ⟨.polynomial 47, [11, 16, 362], ⟨areaIndex (2,4,9), true, (85331/200000)⟩⟩, ⟨.polynomial 49, [390, 18, 36], ⟨areaIndex (2,1,7), true, (65021/200000)⟩⟩, ⟨.polynomial 50, [391, 387, 36], ⟨areaIndex (2,1,9), true, (368537/1000000)⟩⟩, ⟨.polynomial 51, [13, 381, 373], ⟨areaIndex (3,4,5), true, (19989/62500)⟩⟩, ⟨.polynomial 80, [37, 381, 45], ⟨areaIndex (3,4,1), true, (561/1250)⟩⟩, ⟨.polynomial 52, [15, 20, 367], ⟨areaIndex (3,4,9), true, (391209/1000000)⟩⟩, ⟨.polynomial 93, [38, 383, 42], ⟨areaIndex (3,5,1), true, (212247/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,5,1), true, (212247/500000)⟩, ⟨areaIndex (3,4,9), true, (391209/1000000)⟩, ⟨areaIndex (3,4,1), true, (561/1250)⟩, ⟨areaIndex (3,4,5), true, (19989/62500)⟩, ⟨areaIndex (2,1,9), true, (368537/1000000)⟩, ⟨areaIndex (2,1,7), true, (65021/200000)⟩, ⟨areaIndex (2,4,9), true, (85331/200000)⟩, ⟨areaIndex (0,7,8), true, (14503/40000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 54, [384, 74, 41], ⟨areaIndex (3,1,9), true, (396071/1000000)⟩⟩, ⟨.polynomial 2, [375, 370, 32], ⟨areaIndex (4,1,9), true, (93/250)⟩⟩, ⟨.polynomial 55, [374, 371, 23], ⟨areaIndex (4,6,9), true, (169531/500000)⟩⟩, ⟨.polynomial 94, [425, 417, 12, 419, 16], ⟨areaIndex (0,4,1), true, (65299/500000)⟩⟩, ⟨.polynomial 81, [433, 10, 18, 413, 367], ⟨areaIndex (2,3,9), true, (109247/1000000)⟩⟩, ⟨.polynomial 95, [414, 44, 38, 8, 35], ⟨areaIndex (2,3,5), true, (25523/250000)⟩⟩, ⟨.polynomial 88, [394, 80, 7, 43, 36], ⟨areaIndex (3,8,9), true, (55163/500000)⟩⟩, ⟨.polynomial 58, [408, 376, 13, 381, 353], ⟨areaIndex (2,4,7), true, (17189/125000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,4,7), true, (17189/125000)⟩, ⟨areaIndex (3,8,9), true, (55163/500000)⟩, ⟨areaIndex (2,3,5), true, (25523/250000)⟩, ⟨areaIndex (2,3,9), true, (109247/1000000)⟩, ⟨areaIndex (0,4,1), true, (65299/500000)⟩, ⟨areaIndex (4,6,9), true, (169531/500000)⟩, ⟨areaIndex (4,1,9), true, (93/250)⟩, ⟨areaIndex (3,1,9), true, (396071/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 5, [10, 62, 396, 63, 361], ⟨areaIndex (4,1,8), true, (135581/500000)⟩⟩, ⟨.polynomial 59, [11, 378, 10, 383, 355], ⟨areaIndex (3,4,7), true, (33931/250000)⟩⟩, ⟨.polynomial 60, [18, 376, 427, 377, 289], ⟨areaIndex (5,8,9), true, (26863/250000)⟩⟩, ⟨.polynomial 9, [77, 378, 18, 388, 290], ⟨areaIndex (4,7,8), true, (979/10000)⟩⟩, ⟨.polynomial 61, [16, 378, 35, 380, 353], ⟨areaIndex (2,5,9), true, (67611/500000)⟩⟩, ⟨.polynomial 89, [12, 379, 35, 381, 354], ⟨areaIndex (3,5,9), true, (13379/100000)⟩⟩, ⟨.polynomial 62, [47, 23, 406, 26, 9, 436, 377], ⟨areaIndex (3,6,9), true, (123301/1000000)⟩⟩, ⟨.polynomial 10, [18, 431, 70, 66, 15, 437, 61], ⟨areaIndex (0,5,6), true, (14843/100000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,5,6), true, (14843/100000)⟩, ⟨areaIndex (3,6,9), true, (123301/1000000)⟩, ⟨areaIndex (3,5,9), true, (13379/100000)⟩, ⟨areaIndex (2,5,9), true, (67611/500000)⟩, ⟨areaIndex (4,7,8), true, (979/10000)⟩, ⟨areaIndex (5,8,9), true, (26863/250000)⟩, ⟨areaIndex (3,4,7), true, (33931/250000)⟩, ⟨areaIndex (4,1,8), true, (135581/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 64, [14, 67, 15, 438, 17, 432, 62], ⟨areaIndex (0,6,9), true, (81053/500000)⟩⟩, ⟨.polynomial 11, [19, 409, 15, 50, 18, 413, 367], ⟨areaIndex (2,4,6), true, (164109/1000000)⟩⟩, ⟨.polynomial 96, [73, 410, 386, 0, 393, 414, 364], ⟨areaIndex (2,5,6), true, (46527/500000)⟩⟩, ⟨.polynomial 90, [22, 66, 74, 423, 19, 71, 65], ⟨areaIndex (2,5,8), true, (182281/1000000)⟩⟩, ⟨.polynomial 83, [18, 424, 19, 72, 21, 67, 66], ⟨areaIndex (2,8,9), true, (98787/500000)⟩⟩, ⟨.polynomial 12, [17, 413, 437, 27, 443, 25, 382], ⟨areaIndex (4,1,6), true, (29917/200000)⟩⟩, ⟨.polynomial 19, [389, 20, 11, 396, 388, 13, 67], ⟨areaIndex (7,8,9), true, (125333/1000000)⟩⟩, ⟨.polynomial 84, [451, 392, 437, 15, 37, 397, 377], ⟨areaIndex (0,4,7), true, (99273/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,4,7), true, (99273/1000000)⟩, ⟨areaIndex (7,8,9), true, (125333/1000000)⟩, ⟨areaIndex (4,1,6), true, (29917/200000)⟩, ⟨areaIndex (2,8,9), true, (98787/500000)⟩, ⟨areaIndex (2,5,8), true, (182281/1000000)⟩, ⟨areaIndex (2,5,6), true, (46527/500000)⟩, ⟨areaIndex (2,4,6), true, (164109/1000000)⟩, ⟨areaIndex (0,6,9), true, (81053/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 85, [26, 390, 22, 409, 23, 401, 375], ⟨areaIndex (5,1,7), true, (8427/62500)⟩⟩, ⟨.polynomial 86, [77, 8, 35, 417, 75, 22, 388], ⟨areaIndex (6,8,9), true, (138789/1000000)⟩⟩, ⟨.polynomial 24, [2, 51, 395], ⟨areaIndex (0,4,9), true, (399517/1000000)⟩⟩, ⟨.polynomial 69, [11, 440, 62], ⟨areaIndex (0,5,8), true, (20723/50000)⟩⟩, ⟨.polynomial 70, [441, 11, 2], ⟨areaIndex (0,8,9), true, (78779/200000)⟩⟩, ⟨.polynomial 25, [21, 52, 398], ⟨areaIndex (2,4,9), true, (107107/250000)⟩⟩, ⟨.polynomial 97, [11, 426, 73], ⟨areaIndex (2,5,1), true, (35771/100000)⟩⟩, ⟨.polynomial 27, [21, 416, 408], ⟨areaIndex (3,4,5), true, (80431/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,4,5), true, (80431/250000)⟩, ⟨areaIndex (2,5,1), true, (35771/100000)⟩, ⟨areaIndex (2,4,9), true, (107107/250000)⟩, ⟨areaIndex (0,8,9), true, (78779/200000)⟩, ⟨areaIndex (0,5,8), true, (20723/50000)⟩, ⟨areaIndex (0,4,9), true, (399517/1000000)⟩, ⟨areaIndex (6,8,9), true, (138789/1000000)⟩, ⟨areaIndex (5,1,7), true, (8427/62500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 87, [72, 416, 10], ⟨areaIndex (3,4,1), true, (28219/62500)⟩⟩, ⟨.polynomial 28, [23, 55, 402], ⟨areaIndex (3,4,9), true, (393109/1000000)⟩⟩, ⟨.polynomial 29, [418, 19, 75], ⟨areaIndex (3,1,9), true, (199419/500000)⟩⟩, ⟨.polynomial 30, [412, 409, 10], ⟨areaIndex (4,5,1), true, (5013/15625)⟩⟩, ⟨.polynomial 92, [413, 24, 403], ⟨areaIndex (4,5,8), true, (2839/10000)⟩⟩, ⟨.polynomial 32, [25, 406, 14], ⟨areaIndex (4,8,9), true, (316233/1000000)⟩⟩, ⟨.polynomial 33, [48, 401], ⟨areaIndex (2,4,8), true, (25867/200000)⟩⟩, ⟨.polynomial 72, [67, 343], ⟨areaIndex (0,3,6), true, (100759/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,3,6), true, (100759/1000000)⟩, ⟨areaIndex (2,4,8), true, (25867/200000)⟩, ⟨areaIndex (4,8,9), true, (316233/1000000)⟩, ⟨areaIndex (4,5,8), true, (2839/10000)⟩, ⟨areaIndex (4,5,1), true, (5013/15625)⟩, ⟨areaIndex (3,1,9), true, (199419/500000)⟩, ⟨areaIndex (3,4,9), true, (393109/1000000)⟩, ⟨areaIndex (3,4,1), true, (28219/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [55, 325], ⟨areaIndex (0,2,8), true, (113833/1000000)⟩⟩, ⟨.polynomial 74, [48, 336], ⟨areaIndex (2,7,8), true, (18873/125000)⟩⟩, ⟨.polynomial 77, [47, 317], ⟨areaIndex (2,1,8), true, (127707/1000000)⟩⟩, ⟨.polynomial 37, [7], ⟨areaIndex (3,4,1), false, (10612/15625)⟩⟩, ⟨.polynomial 37, [11], ⟨areaIndex (4,5,1), false, (34281/62500)⟩⟩, ⟨.polynomial 38, [13], ⟨areaIndex (3,5,1), false, (169569/250000)⟩⟩, ⟨.polynomial 38, [46], ⟨areaIndex (3,4,5), false, (287753/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [410, 29, 469, 75, 465, 16, 11], ⟨areaIndex (5,1,6), true, (172651/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (5,1,6), true, (172651/1000000)⟩, ⟨areaIndex (3,4,5), false, (287753/500000)⟩, ⟨areaIndex (3,5,1), false, (169569/250000)⟩, ⟨areaIndex (4,5,1), false, (34281/62500)⟩, ⟨areaIndex (3,4,1), false, (10612/15625)⟩, ⟨areaIndex (2,1,8), true, (127707/1000000)⟩, ⟨areaIndex (2,7,8), true, (18873/125000)⟩, ⟨areaIndex (0,2,8), true, (113833/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [411, 30, 470, 76, 64, 53, 422], ⟨areaIndex (1,6,7), true, (1973/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [412, 31, 471, 77, 463, 53, 47], ⟨areaIndex (1,6,9), true, (91993/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [411, 442, 33, 78, 62, 459, 16], ⟨areaIndex (3,4,6), true, (106177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [412, 443, 34, 79, 477, 45, 37], ⟨areaIndex (3,5,6), true, (80753/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [413, 444, 35, 80, 63, 71, 74], ⟨areaIndex (3,6,7), true, (152897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [414, 445, 36, 81, 476, 457, 46], ⟨areaIndex (3,6,8), true, (6063/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [415, 446, 37, 82, 64, 15, 16], ⟨areaIndex (4,6,8), true, (215879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [416, 447, 38, 83, 27, 35, 44], ⟨areaIndex (5,6,8), true, (178131/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (5,6,8), true, (178131/1000000)⟩, ⟨areaIndex (4,6,8), true, (215879/1000000)⟩, ⟨areaIndex (3,6,8), true, (6063/62500)⟩, ⟨areaIndex (3,6,7), true, (152897/1000000)⟩, ⟨areaIndex (3,5,6), true, (80753/500000)⟩, ⟨areaIndex (3,4,6), true, (106177/500000)⟩, ⟨areaIndex (1,6,9), true, (91993/500000)⟩, ⟨areaIndex (1,6,7), true, (1973/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [417, 448, 39, 84, 63, 14, 33], ⟨areaIndex (6,7,8), true, (170889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [412, 31, 40, 470, 486, 461, 52], ⟨areaIndex (2,3,6), true, (94723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 435, 443, 48, 23, 56, 426], ⟨areaIndex (1,7,9), true, (46877/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 37, 443, 8, 15], ⟨areaIndex (3,4,6), false, (436583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [16, 38, 444, 9, 411, 406], ⟨areaIndex (4,6,9), false, (641933/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [412, 430, 83, 51, 3, 43, 453], ⟨areaIndex (2,6,7), true, (107117/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [88, 13, 9, 446, 491, 490, 77], ⟨areaIndex (0,2,6), true, (133943/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [89, 14, 10, 447, 49, 431, 429], ⟨areaIndex (5,6,9), true, (102077/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (5,6,9), true, (102077/1000000)⟩, ⟨areaIndex (0,2,6), true, (133943/1000000)⟩, ⟨areaIndex (2,6,7), true, (107117/1000000)⟩, ⟨areaIndex (4,6,9), false, (641933/1000000)⟩, ⟨areaIndex (3,4,6), false, (436583/1000000)⟩, ⟨areaIndex (1,7,9), true, (46877/250000)⟩, ⟨areaIndex (2,3,6), true, (94723/1000000)⟩, ⟨areaIndex (6,7,8), true, (170889/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [19, 39, 438, 441, 20, 18], ⟨areaIndex (3,1,7), false, (563861/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [413, 432, 53, 442, 38, 482, 36], ⟨areaIndex (0,7,9), true, (4207/20000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [414, 433, 54, 443, 36, 53, 45], ⟨areaIndex (2,7,9), true, (101957/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [415, 434, 55, 444, 33, 53, 60], ⟨areaIndex (3,7,9), true, (169731/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [416, 435, 56, 445, 65, 4, 42], ⟨areaIndex (6,7,9), true, (77477/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [415, 10, 438, 443, 491, 485, 52], ⟨areaIndex (0,6,7), true, (20833/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [416, 11, 439, 444, 479, 477, 65], ⟨areaIndex (2,3,7), true, (153/1600)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [417, 12, 440, 445, 472, 41], ⟨areaIndex (2,4,7), true, (137799/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,4,7), true, (137799/1000000)⟩, ⟨areaIndex (2,3,7), true, (153/1600)⟩, ⟨areaIndex (0,6,7), true, (20833/200000)⟩, ⟨areaIndex (6,7,9), true, (77477/500000)⟩, ⟨areaIndex (3,7,9), true, (169731/1000000)⟩, ⟨areaIndex (2,7,9), true, (101957/500000)⟩, ⟨areaIndex (0,7,9), true, (4207/20000)⟩, ⟨areaIndex (3,1,7), false, (563861/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [418, 13, 441, 446, 39, 38], ⟨areaIndex (3,4,7), true, (34117/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [12, 4, 442, 445, 69, 489, 487], ⟨areaIndex (0,1,7), true, (4083/40000)⟩⟩, ⟨.polynomial 40, [11, 4, 12], ⟨areaIndex (0,2,7), true, (13809/40000)⟩⟩, ⟨.polynomial 78, [12, 58, 467], ⟨areaIndex (0,2,9), true, (389049/1000000)⟩⟩, ⟨.polynomial 78, [437, 13, 468], ⟨areaIndex (0,6,9), false, (348639/1000000)⟩⟩, ⟨.polynomial 41, [37, 499, 26], ⟨areaIndex (0,3,4), true, (406113/1000000)⟩⟩, ⟨.polynomial 79, [38, 8, 25], ⟨areaIndex (0,3,7), true, (357821/1000000)⟩⟩, ⟨.polynomial 42, [501, 492, 24], ⟨areaIndex (0,4,8), true, (401879/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,4,8), true, (401879/1000000)⟩, ⟨areaIndex (0,3,7), true, (357821/1000000)⟩, ⟨areaIndex (0,3,4), true, (406113/1000000)⟩, ⟨areaIndex (0,6,9), false, (348639/1000000)⟩, ⟨areaIndex (0,2,9), true, (389049/1000000)⟩, ⟨areaIndex (0,2,7), true, (13809/40000)⟩, ⟨areaIndex (0,1,7), true, (4083/40000)⟩, ⟨areaIndex (3,4,7), true, (34117/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 43, [56, 14, 449], ⟨areaIndex (0,4,9), true, (402623/1000000)⟩⟩, ⟨.polynomial 44, [65, 494, 25], ⟨areaIndex (0,5,8), true, (419561/1000000)⟩⟩, ⟨.polynomial 45, [12, 495, 25], ⟨areaIndex (0,7,8), true, (184027/500000)⟩⟩, ⟨.polynomial 47, [11, 16, 452], ⟨areaIndex (2,4,9), true, (434713/1000000)⟩⟩, ⟨.polynomial 49, [480, 22, 35], ⟨areaIndex (2,1,7), true, (326389/1000000)⟩⟩, ⟨.polynomial 50, [481, 477, 35], ⟨areaIndex (2,1,9), true, (184993/500000)⟩⟩, ⟨.polynomial 51, [13, 471, 463], ⟨areaIndex (3,4,5), true, (80617/250000)⟩⟩, ⟨.polynomial 80, [36, 471, 65], ⟨areaIndex (3,4,1), true, (454939/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (3,4,1), true, (454939/1000000)⟩, ⟨areaIndex (3,4,5), true, (80617/250000)⟩, ⟨areaIndex (2,1,9), true, (184993/500000)⟩, ⟨areaIndex (2,1,7), true, (326389/1000000)⟩, ⟨areaIndex (2,4,9), true, (434713/1000000)⟩, ⟨areaIndex (0,7,8), true, (184027/500000)⟩, ⟨areaIndex (0,5,8), true, (419561/1000000)⟩, ⟨areaIndex (0,4,9), true, (402623/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 52, [15, 20, 457], ⟨areaIndex (3,4,9), true, (399199/1000000)⟩⟩, ⟨.polynomial 93, [37, 473, 41], ⟨areaIndex (3,5,1), true, (427157/1000000)⟩⟩, ⟨.polynomial 54, [474, 75, 40], ⟨areaIndex (3,1,9), true, (400287/1000000)⟩⟩, ⟨.polynomial 2, [465, 460, 32], ⟨areaIndex (4,1,9), true, (93377/250000)⟩⟩, ⟨.polynomial 55, [464, 461, 23], ⟨areaIndex (4,6,9), true, (170477/500000)⟩⟩, ⟨.polynomial 94, [515, 507, 12, 509, 16], ⟨areaIndex (0,4,1), true, (8263/62500)⟩⟩, ⟨.polynomial 95, [503, 42, 36, 7, 34], ⟨areaIndex (2,3,5), true, (104367/1000000)⟩⟩, ⟨.polynomial 98, [504, 80, 37, 6, 35], ⟨areaIndex (2,3,9), true, (112877/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,3,9), true, (112877/1000000)⟩, ⟨areaIndex (2,3,5), true, (104367/1000000)⟩, ⟨areaIndex (0,4,1), true, (8263/62500)⟩, ⟨areaIndex (4,6,9), true, (170477/500000)⟩, ⟨areaIndex (4,1,9), true, (93377/250000)⟩, ⟨areaIndex (3,1,9), true, (400287/1000000)⟩, ⟨areaIndex (3,5,1), true, (427157/1000000)⟩, ⟨areaIndex (3,4,9), true, (399199/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 88, [484, 81, 7, 42, 36], ⟨areaIndex (3,8,9), true, (57483/500000)⟩⟩, ⟨.polynomial 58, [498, 466, 13, 471, 443], ⟨areaIndex (2,4,7), true, (69407/500000)⟩⟩, ⟨.polynomial 5, [10, 61, 486, 62, 51], ⟨areaIndex (4,1,8), true, (276269/1000000)⟩⟩, ⟨.polynomial 59, [11, 468, 10, 473, 445], ⟨areaIndex (3,4,7), true, (138007/1000000)⟩⟩, ⟨.polynomial 60, [18, 466, 517, 467, 379], ⟨areaIndex (5,8,9), true, (109087/1000000)⟩⟩, ⟨.polynomial 9, [77, 468, 18, 478, 380], ⟨areaIndex (4,7,8), true, (4973/50000)⟩⟩, ⟨.polynomial 61, [16, 468, 35, 470, 443], ⟨areaIndex (2,5,9), true, (136999/1000000)⟩⟩, ⟨.polynomial 89, [12, 469, 35, 471, 444], ⟨areaIndex (3,5,9), true, (136073/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (3,5,9), true, (136073/1000000)⟩, ⟨areaIndex (2,5,9), true, (136999/1000000)⟩, ⟨areaIndex (4,7,8), true, (4973/50000)⟩, ⟨areaIndex (5,8,9), true, (109087/1000000)⟩, ⟨areaIndex (3,4,7), true, (138007/1000000)⟩, ⟨areaIndex (4,1,8), true, (276269/1000000)⟩, ⟨areaIndex (2,4,7), true, (69407/500000)⟩, ⟨areaIndex (3,8,9), true, (57483/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 62, [46, 23, 496, 26, 8, 526, 467], ⟨areaIndex (3,6,9), true, (62611/500000)⟩⟩, ⟨.polynomial 10, [18, 521, 69, 65, 15, 527, 61], ⟨areaIndex (0,5,6), true, (30049/200000)⟩⟩, ⟨.polynomial 64, [14, 66, 15, 528, 17, 522, 62], ⟨areaIndex (0,6,9), true, (164887/1000000)⟩⟩, ⟨.polynomial 11, [19, 499, 15, 49, 18, 503, 457], ⟨areaIndex (2,4,6), true, (83199/500000)⟩⟩, ⟨.polynomial 96, [72, 500, 476, 0, 483, 504, 454], ⟨areaIndex (2,5,6), true, (93751/1000000)⟩⟩, ⟨.polynomial 90, [22, 66, 73, 513, 19, 70, 65], ⟨areaIndex (2,5,8), true, (185911/1000000)⟩⟩, ⟨.polynomial 83, [18, 514, 19, 71, 21, 67, 66], ⟨areaIndex (2,8,9), true, (40487/200000)⟩⟩, ⟨.polynomial 12, [17, 503, 527, 27, 533, 25, 472], ⟨areaIndex (4,1,6), true, (151381/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (4,1,6), true, (151381/1000000)⟩, ⟨areaIndex (2,8,9), true, (40487/200000)⟩, ⟨areaIndex (2,5,8), true, (185911/1000000)⟩, ⟨areaIndex (2,5,6), true, (93751/1000000)⟩, ⟨areaIndex (2,4,6), true, (83199/500000)⟩, ⟨areaIndex (0,6,9), true, (164887/1000000)⟩, ⟨areaIndex (0,5,6), true, (30049/200000)⟩, ⟨areaIndex (3,6,9), true, (62611/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 19, [479, 20, 11, 486, 478, 13, 67], ⟨areaIndex (7,8,9), true, (32167/250000)⟩⟩, ⟨.polynomial 84, [541, 482, 527, 15, 37, 487, 467], ⟨areaIndex (0,4,7), true, (25079/250000)⟩⟩, ⟨.polynomial 85, [26, 480, 22, 499, 23, 491, 465], ⟨areaIndex (5,1,7), true, (136147/1000000)⟩⟩, ⟨.polynomial 86, [76, 8, 35, 507, 74, 22, 478], ⟨areaIndex (6,8,9), true, (70661/500000)⟩⟩, ⟨.polynomial 24, [2, 50, 485], ⟨areaIndex (0,4,9), true, (201833/500000)⟩⟩, ⟨.polynomial 69, [11, 530, 61], ⟨areaIndex (0,5,8), true, (6584/15625)⟩⟩, ⟨.polynomial 70, [531, 11, 2], ⟨areaIndex (0,8,9), true, (399209/1000000)⟩⟩, ⟨.polynomial 25, [21, 52, 488], ⟨areaIndex (2,4,9), true, (27233/62500)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,4,9), true, (27233/62500)⟩, ⟨areaIndex (0,8,9), true, (399209/1000000)⟩, ⟨areaIndex (0,5,8), true, (6584/15625)⟩, ⟨areaIndex (0,4,9), true, (201833/500000)⟩, ⟨areaIndex (6,8,9), true, (70661/500000)⟩, ⟨areaIndex (5,1,7), true, (136147/1000000)⟩, ⟨areaIndex (0,4,7), true, (25079/250000)⟩, ⟨areaIndex (7,8,9), true, (32167/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 97, [11, 516, 72], ⟨areaIndex (2,5,1), true, (179701/500000)⟩⟩, ⟨.polynomial 27, [21, 506, 498], ⟨areaIndex (3,4,5), true, (324007/1000000)⟩⟩, ⟨.polynomial 87, [71, 506, 10], ⟨areaIndex (3,4,1), true, (91347/200000)⟩⟩, ⟨.polynomial 28, [23, 55, 492], ⟨areaIndex (3,4,9), true, (200369/500000)⟩⟩, ⟨.polynomial 29, [508, 19, 74], ⟨areaIndex (3,1,9), true, (12569/31250)⟩⟩, ⟨.polynomial 30, [502, 499, 10], ⟨areaIndex (4,5,1), true, (322147/1000000)⟩⟩, ⟨.polynomial 92, [503, 24, 493], ⟨areaIndex (4,5,8), true, (14273/50000)⟩⟩, ⟨.polynomial 32, [25, 496, 14], ⟨areaIndex (4,8,9), true, (40141/125000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (4,8,9), true, (40141/125000)⟩, ⟨areaIndex (4,5,8), true, (14273/50000)⟩, ⟨areaIndex (4,5,1), true, (322147/1000000)⟩, ⟨areaIndex (3,1,9), true, (12569/31250)⟩, ⟨areaIndex (3,4,9), true, (200369/500000)⟩, ⟨areaIndex (3,4,1), true, (91347/200000)⟩, ⟨areaIndex (3,4,5), true, (324007/1000000)⟩, ⟨areaIndex (2,5,1), true, (179701/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 33, [48, 491], ⟨areaIndex (2,4,8), true, (2044/15625)⟩⟩, ⟨.polynomial 72, [66, 433], ⟨areaIndex (0,3,6), true, (101341/1000000)⟩⟩, ⟨.polynomial 73, [55, 415], ⟨areaIndex (0,2,8), true, (114637/1000000)⟩⟩, ⟨.polynomial 74, [48, 426], ⟨areaIndex (2,7,8), true, (30653/200000)⟩⟩, ⟨.polynomial 77, [47, 407], ⟨areaIndex (2,1,8), true, (128211/1000000)⟩⟩, ⟨.polynomial 37, [7], ⟨areaIndex (3,4,1), false, (677853/1000000)⟩⟩, ⟨.polynomial 37, [11], ⟨areaIndex (4,5,1), false, (108653/200000)⟩⟩, ⟨.polynomial 38, [13], ⟨areaIndex (3,5,1), false, (675993/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (3,5,1), false, (675993/1000000)⟩, ⟨areaIndex (4,5,1), false, (108653/200000)⟩, ⟨areaIndex (3,4,1), false, (677853/1000000)⟩, ⟨areaIndex (2,1,8), true, (128211/1000000)⟩, ⟨areaIndex (2,7,8), true, (30653/200000)⟩, ⟨areaIndex (0,2,8), true, (114637/1000000)⟩, ⟨areaIndex (0,3,6), true, (101341/1000000)⟩, ⟨areaIndex (2,4,8), true, (2044/15625)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 38, [46], ⟨areaIndex (3,4,5), false, (572843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [500, 29, 559, 74, 555, 16, 11], ⟨areaIndex (5,1,6), true, (43347/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [501, 30, 560, 75, 64, 53, 512], ⟨areaIndex (1,6,7), true, (25329/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [502, 31, 561, 76, 553, 53, 47], ⟨areaIndex (1,6,9), true, (36957/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [501, 532, 33, 77, 62, 549, 16], ⟨areaIndex (3,4,6), true, (53801/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [502, 533, 34, 78, 567, 46, 37], ⟨areaIndex (3,5,6), true, (163457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [503, 534, 35, 79, 63, 71, 74], ⟨areaIndex (3,6,7), true, (77617/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [504, 535, 36, 80, 566, 547, 46], ⟨areaIndex (3,6,8), true, (98111/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,6,8), true, (98111/1000000)⟩, ⟨areaIndex (3,6,7), true, (77617/500000)⟩, ⟨areaIndex (3,5,6), true, (163457/1000000)⟩, ⟨areaIndex (3,4,6), true, (53801/250000)⟩, ⟨areaIndex (1,6,9), true, (36957/200000)⟩, ⟨areaIndex (1,6,7), true, (25329/200000)⟩, ⟨areaIndex (5,1,6), true, (43347/250000)⟩, ⟨areaIndex (3,4,5), false, (572843/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [505, 536, 37, 81, 64, 15, 16], ⟨areaIndex (4,6,8), true, (2189/10000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [506, 537, 38, 82, 27, 35, 44], ⟨areaIndex (5,6,8), true, (181553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [507, 538, 39, 83, 63, 14, 33], ⟨areaIndex (6,7,8), true, (174393/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [502, 31, 40, 560, 576, 551, 51], ⟨areaIndex (2,3,6), true, (95109/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 525, 533, 48, 23, 56, 516], ⟨areaIndex (1,7,9), true, (188739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 37, 533, 8, 15], ⟨areaIndex (3,4,6), false, (6773/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [16, 38, 534, 9, 501, 496], ⟨areaIndex (4,6,9), false, (640441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [502, 520, 83, 51, 3, 43, 543], ⟨areaIndex (2,6,7), true, (27019/250000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,6,7), true, (27019/250000)⟩, ⟨areaIndex (4,6,9), false, (640441/1000000)⟩, ⟨areaIndex (3,4,6), false, (6773/15625)⟩, ⟨areaIndex (1,7,9), true, (188739/1000000)⟩, ⟨areaIndex (2,3,6), true, (95109/1000000)⟩, ⟨areaIndex (6,7,8), true, (174393/1000000)⟩, ⟨areaIndex (5,6,8), true, (181553/1000000)⟩, ⟨areaIndex (4,6,8), true, (2189/10000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [87, 13, 9, 536, 581, 580, 77], ⟨areaIndex (0,2,6), true, (673/5000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [88, 14, 10, 537, 49, 521, 519], ⟨areaIndex (5,6,9), true, (51337/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [19, 39, 528, 531, 20, 18], ⟨areaIndex (3,1,7), false, (112299/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [503, 522, 53, 532, 38, 572, 36], ⟨areaIndex (0,7,9), true, (106089/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [504, 523, 54, 533, 36, 53, 45], ⟨areaIndex (2,7,9), true, (103677/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [505, 524, 55, 534, 33, 53, 60], ⟨areaIndex (3,7,9), true, (174537/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [506, 525, 56, 535, 65, 4, 42], ⟨areaIndex (6,7,9), true, (6247/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [505, 10, 528, 533, 581, 575, 52], ⟨areaIndex (0,6,7), true, (20923/200000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,6,7), true, (20923/200000)⟩, ⟨areaIndex (6,7,9), true, (6247/40000)⟩, ⟨areaIndex (3,7,9), true, (174537/1000000)⟩, ⟨areaIndex (2,7,9), true, (103677/500000)⟩, ⟨areaIndex (0,7,9), true, (106089/500000)⟩, ⟨areaIndex (3,1,7), false, (112299/200000)⟩, ⟨areaIndex (5,6,9), true, (51337/500000)⟩, ⟨areaIndex (0,2,6), true, (673/5000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [506, 11, 529, 534, 569, 567, 64], ⟨areaIndex (2,3,7), true, (96211/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [507, 12, 530, 535, 562, 41], ⟨areaIndex (2,4,7), true, (69489/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [508, 13, 531, 536, 39, 38], ⟨areaIndex (3,4,7), true, (69273/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [509, 14, 532, 537, 28, 531], ⟨areaIndex (5,1,7), false, (176341/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [13, 5, 533, 536, 70, 580, 578], ⟨areaIndex (0,1,7), true, (102561/1000000)⟩⟩, ⟨.polynomial 40, [12, 5, 13], ⟨areaIndex (0,2,7), true, (347291/1000000)⟩⟩, ⟨.polynomial 78, [13, 59, 558], ⟨areaIndex (0,2,9), true, (392487/1000000)⟩⟩, ⟨.polynomial 78, [528, 14, 559], ⟨areaIndex (0,6,9), false, (173991/500000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,6,9), false, (173991/500000)⟩, ⟨areaIndex (0,2,9), true, (392487/1000000)⟩, ⟨areaIndex (0,2,7), true, (347291/1000000)⟩, ⟨areaIndex (0,1,7), true, (102561/1000000)⟩, ⟨areaIndex (5,1,7), false, (176341/500000)⟩, ⟨areaIndex (3,4,7), true, (69273/500000)⟩, ⟨areaIndex (2,4,7), true, (69489/500000)⟩, ⟨areaIndex (2,3,7), true, (96211/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 41, [38, 590, 27], ⟨areaIndex (0,3,4), true, (81909/200000)⟩⟩, ⟨.polynomial 79, [39, 9, 26], ⟨areaIndex (0,3,7), true, (36119/100000)⟩⟩, ⟨.polynomial 42, [592, 583, 25], ⟨areaIndex (0,4,8), true, (4049/10000)⟩⟩, ⟨.polynomial 43, [57, 15, 540], ⟨areaIndex (0,4,9), true, (202747/500000)⟩⟩, ⟨.polynomial 44, [66, 585, 26], ⟨areaIndex (0,5,8), true, (212399/500000)⟩⟩, ⟨.polynomial 45, [13, 586, 26], ⟨areaIndex (0,7,8), true, (46501/125000)⟩⟩, ⟨.polynomial 47, [12, 17, 543], ⟨areaIndex (2,4,9), true, (109833/250000)⟩⟩, ⟨.polynomial 49, [571, 23, 36], ⟨areaIndex (2,1,7), true, (327721/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,1,7), true, (327721/1000000)⟩, ⟨areaIndex (2,4,9), true, (109833/250000)⟩, ⟨areaIndex (0,7,8), true, (46501/125000)⟩, ⟨areaIndex (0,5,8), true, (212399/500000)⟩, ⟨areaIndex (0,4,9), true, (202747/500000)⟩, ⟨areaIndex (0,4,8), true, (4049/10000)⟩, ⟨areaIndex (0,3,7), true, (36119/100000)⟩, ⟨areaIndex (0,3,4), true, (81909/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 50, [572, 568, 36], ⟨areaIndex (2,1,9), true, (74157/200000)⟩⟩, ⟨.polynomial 51, [14, 562, 554], ⟨areaIndex (3,4,5), true, (162273/500000)⟩⟩, ⟨.polynomial 80, [37, 562, 66], ⟨areaIndex (3,4,1), true, (91917/200000)⟩⟩, ⟨.polynomial 52, [16, 21, 548], ⟨areaIndex (3,4,9), true, (406083/1000000)⟩⟩, ⟨.polynomial 93, [38, 564, 42], ⟨areaIndex (3,5,1), true, (85969/200000)⟩⟩, ⟨.polynomial 54, [565, 76, 41], ⟨areaIndex (3,1,9), true, (403007/1000000)⟩⟩, ⟨.polynomial 2, [556, 551, 33], ⟨areaIndex (4,1,9), true, (374739/1000000)⟩⟩, ⟨.polynomial 55, [555, 552, 24], ⟨areaIndex (4,6,9), true, (13687/40000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (4,6,9), true, (13687/40000)⟩, ⟨areaIndex (4,1,9), true, (374739/1000000)⟩, ⟨areaIndex (3,1,9), true, (403007/1000000)⟩, ⟨areaIndex (3,5,1), true, (85969/200000)⟩, ⟨areaIndex (3,4,9), true, (406083/1000000)⟩, ⟨areaIndex (3,4,1), true, (91917/200000)⟩, ⟨areaIndex (3,4,5), true, (162273/500000)⟩, ⟨areaIndex (2,1,9), true, (74157/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 94, [606, 598, 12, 600, 16], ⟨areaIndex (0,4,1), true, (5329/40000)⟩⟩, ⟨.polynomial 95, [594, 43, 37, 7, 35], ⟨areaIndex (2,3,5), true, (53139/500000)⟩⟩, ⟨.polynomial 98, [595, 81, 38, 6, 36], ⟨areaIndex (2,3,9), true, (23193/200000)⟩⟩, ⟨.polynomial 88, [575, 82, 7, 43, 37], ⟨areaIndex (3,8,9), true, (118777/1000000)⟩⟩, ⟨.polynomial 58, [589, 557, 13, 562, 534], ⟨areaIndex (2,4,7), true, (3489/25000)⟩⟩, ⟨.polynomial 5, [10, 62, 577, 63, 52], ⟨areaIndex (4,1,8), true, (281321/1000000)⟩⟩, ⟨.polynomial 59, [11, 559, 10, 564, 536], ⟨areaIndex (3,4,7), true, (13987/100000)⟩⟩, ⟨.polynomial 60, [18, 557, 608, 558, 470], ⟨areaIndex (5,8,9), true, (110201/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (5,8,9), true, (110201/1000000)⟩, ⟨areaIndex (3,4,7), true, (13987/100000)⟩, ⟨areaIndex (4,1,8), true, (281321/1000000)⟩, ⟨areaIndex (2,4,7), true, (3489/25000)⟩, ⟨areaIndex (3,8,9), true, (118777/1000000)⟩, ⟨areaIndex (2,3,9), true, (23193/200000)⟩, ⟨areaIndex (2,3,5), true, (53139/500000)⟩, ⟨areaIndex (0,4,1), true, (5329/40000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 7, [11, 558, 577, 560, 28], ⟨areaIndex (3,5,9), true, (13787/100000)⟩⟩, ⟨.polynomial 9, [79, 560, 19, 570, 472], ⟨areaIndex (4,7,8), true, (100523/1000000)⟩⟩, ⟨.polynomial 61, [17, 560, 37, 562, 535], ⟨areaIndex (2,5,9), true, (138011/1000000)⟩⟩, ⟨.polynomial 62, [47, 23, 587, 26, 8, 617, 558], ⟨areaIndex (3,6,9), true, (63361/500000)⟩⟩, ⟨.polynomial 10, [18, 612, 70, 66, 15, 618, 62], ⟨areaIndex (0,5,6), true, (75831/500000)⟩⟩, ⟨.polynomial 64, [14, 67, 15, 619, 17, 613, 63], ⟨areaIndex (0,6,9), true, (16703/100000)⟩⟩, ⟨.polynomial 11, [19, 590, 15, 50, 18, 594, 548], ⟨areaIndex (2,4,6), true, (16833/100000)⟩⟩, ⟨.polynomial 96, [73, 591, 567, 0, 574, 595, 545], ⟨areaIndex (2,5,6), true, (3771/40000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (2,5,6), true, (3771/40000)⟩, ⟨areaIndex (2,4,6), true, (16833/100000)⟩, ⟨areaIndex (0,6,9), true, (16703/100000)⟩, ⟨areaIndex (0,5,6), true, (75831/500000)⟩, ⟨areaIndex (3,6,9), true, (63361/500000)⟩, ⟨areaIndex (2,5,9), true, (138011/1000000)⟩, ⟨areaIndex (4,7,8), true, (100523/1000000)⟩, ⟨areaIndex (3,5,9), true, (13787/100000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 90, [22, 67, 74, 604, 19, 71, 66], ⟨areaIndex (2,5,8), true, (188537/1000000)⟩⟩, ⟨.polynomial 12, [16, 593, 617, 26, 623, 24, 562], ⟨areaIndex (4,1,6), true, (152421/1000000)⟩⟩, ⟨.polynomial 99, [73, 6, 74, 54, 27, 58, 52], ⟨areaIndex (2,8,9), true, (208139/1000000)⟩⟩, ⟨.polynomial 19, [570, 20, 11, 577, 569, 13, 68], ⟨areaIndex (7,8,9), true, (65587/500000)⟩⟩, ⟨.polynomial 84, [632, 573, 618, 15, 37, 578, 558], ⟨areaIndex (0,4,7), true, (1578/15625)⟩⟩, ⟨.polynomial 100, [572, 30, 73, 580, 4, 574, 550], ⟨areaIndex (2,5,7), true, (25653/250000)⟩⟩, ⟨.polynomial 85, [27, 572, 23, 591, 24, 583, 557], ⟨areaIndex (5,1,7), true, (137099/1000000)⟩⟩, ⟨.polynomial 86, [78, 9, 36, 599, 76, 23, 570], ⟨areaIndex (6,8,9), true, (143089/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (6,8,9), true, (143089/1000000)⟩, ⟨areaIndex (5,1,7), true, (137099/1000000)⟩, ⟨areaIndex (2,5,7), true, (25653/250000)⟩, ⟨areaIndex (0,4,7), true, (1578/15625)⟩, ⟨areaIndex (7,8,9), true, (65587/500000)⟩, ⟨areaIndex (2,8,9), true, (208139/1000000)⟩, ⟨areaIndex (4,1,6), true, (152421/1000000)⟩, ⟨areaIndex (2,5,8), true, (188537/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 24, [3, 52, 577], ⟨areaIndex (0,4,9), true, (40617/100000)⟩⟩, ⟨.polynomial 69, [12, 622, 63], ⟨areaIndex (0,5,8), true, (85243/200000)⟩⟩, ⟨.polynomial 70, [623, 12, 2], ⟨areaIndex (0,8,9), true, (403119/1000000)⟩⟩, ⟨.polynomial 25, [22, 54, 580], ⟨areaIndex (2,4,9), true, (219957/500000)⟩⟩, ⟨.polynomial 97, [12, 608, 74], ⟨areaIndex (2,5,1), true, (360663/1000000)⟩⟩, ⟨.polynomial 27, [22, 598, 590], ⟨areaIndex (3,4,5), true, (32587/100000)⟩⟩, ⟨.polynomial 87, [73, 598, 12], ⟨areaIndex (3,4,1), true, (737/1600)⟩⟩, ⟨.polynomial 28, [24, 57, 584], ⟨areaIndex (3,4,9), true, (407407/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,4,9), true, (407407/1000000)⟩, ⟨areaIndex (3,4,1), true, (737/1600)⟩, ⟨areaIndex (3,4,5), true, (32587/100000)⟩, ⟨areaIndex (2,5,1), true, (360663/1000000)⟩, ⟨areaIndex (2,4,9), true, (219957/500000)⟩, ⟨areaIndex (0,8,9), true, (403119/1000000)⟩, ⟨areaIndex (0,5,8), true, (85243/200000)⟩, ⟨areaIndex (0,4,9), true, (40617/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 29, [600, 20, 76], ⟨areaIndex (3,1,9), true, (404507/1000000)⟩⟩, ⟨.polynomial 30, [594, 591, 10], ⟨areaIndex (4,5,1), true, (323099/1000000)⟩⟩, ⟨.polynomial 92, [595, 24, 585], ⟨areaIndex (4,5,8), true, (286523/1000000)⟩⟩, ⟨.polynomial 32, [25, 588, 15], ⟨areaIndex (4,8,9), true, (324697/1000000)⟩⟩, ⟨.polynomial 33, [49, 583], ⟨areaIndex (2,4,8), true, (659/5000)⟩⟩, ⟨.polynomial 72, [68, 525], ⟨areaIndex (0,3,6), true, (50919/500000)⟩⟩, ⟨.polynomial 73, [56, 507], ⟨areaIndex (0,2,8), true, (115323/1000000)⟩⟩, ⟨.polynomial 74, [49, 518], ⟨areaIndex (2,7,8), true, (4841/31250)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (2,7,8), true, (4841/31250)⟩, ⟨areaIndex (0,2,8), true, (115323/1000000)⟩, ⟨areaIndex (0,3,6), true, (50919/500000)⟩, ⟨areaIndex (2,4,8), true, (659/5000)⟩, ⟨areaIndex (4,8,9), true, (324697/1000000)⟩, ⟨areaIndex (4,5,8), true, (286523/1000000)⟩, ⟨areaIndex (4,5,1), true, (323099/1000000)⟩, ⟨areaIndex (3,1,9), true, (404507/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 37, [6], ⟨areaIndex (3,4,1), false, (676901/1000000)⟩⟩, ⟨.polynomial 37, [10], ⟨areaIndex (4,5,1), false, (863/1600)⟩⟩, ⟨.polynomial 38, [12], ⟨areaIndex (3,5,1), false, (67413/100000)⟩⟩, ⟨.polynomial 38, [46], ⟨areaIndex (3,4,5), false, (114031/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [591, 29, 650, 75, 646, 15, 10], ⟨areaIndex (5,1,6), true, (86981/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [592, 30, 651, 76, 64, 53, 603], ⟨areaIndex (1,6,7), true, (15871/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [593, 31, 652, 77, 644, 53, 47], ⟨areaIndex (1,6,9), true, (927/5000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [592, 623, 33, 78, 62, 640, 15], ⟨areaIndex (3,4,6), true, (21767/100000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (3,4,6), true, (21767/100000)⟩, ⟨areaIndex (1,6,9), true, (927/5000)⟩, ⟨areaIndex (1,6,7), true, (15871/125000)⟩, ⟨areaIndex (5,1,6), true, (86981/500000)⟩, ⟨areaIndex (3,4,5), false, (114031/200000)⟩, ⟨areaIndex (3,5,1), false, (67413/100000)⟩, ⟨areaIndex (4,5,1), false, (863/1600)⟩, ⟨areaIndex (3,4,1), false, (676901/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [593, 624, 34, 79, 658, 46, 39], ⟨areaIndex (3,5,6), true, (165069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [594, 625, 35, 80, 63, 72, 75], ⟨areaIndex (3,6,7), true, (157341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [595, 626, 36, 81, 657, 638, 46], ⟨areaIndex (3,6,8), true, (99027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [596, 627, 37, 82, 64, 14, 15], ⟨areaIndex (4,6,8), true, (44207/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [597, 628, 38, 83, 26, 35, 44], ⟨areaIndex (5,6,8), true, (183993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [598, 629, 39, 84, 63, 13, 33], ⟨areaIndex (6,7,8), true, (7079/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [593, 30, 40, 651, 667, 642, 51], ⟨areaIndex (2,3,6), true, (23859/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 616, 624, 48, 22, 56, 607], ⟨areaIndex (1,7,9), true, (94883/500000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (1,7,9), true, (94883/500000)⟩, ⟨areaIndex (2,3,6), true, (23859/250000)⟩, ⟨areaIndex (6,7,8), true, (7079/40000)⟩, ⟨areaIndex (5,6,8), true, (183993/1000000)⟩, ⟨areaIndex (4,6,8), true, (44207/200000)⟩, ⟨areaIndex (3,6,8), true, (99027/1000000)⟩, ⟨areaIndex (3,6,7), true, (157341/1000000)⟩, ⟨areaIndex (3,5,6), true, (165069/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 38, 624, 8, 15], ⟨areaIndex (3,4,6), false, (10787/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [16, 39, 625, 9, 592, 587], ⟨areaIndex (4,6,9), false, (639201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [593, 611, 84, 51, 3, 43, 634], ⟨areaIndex (2,6,7), true, (54467/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [88, 13, 9, 627, 672, 671, 77], ⟨areaIndex (0,2,6), true, (67559/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [89, 14, 10, 628, 51, 612, 610], ⟨areaIndex (5,6,9), true, (51573/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,5, false⟩, [19, 38, 619, 622, 603, 663], ⟨areaIndex (0,5,7), false, (436023/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [20, 39, 620, 623, 21, 19], ⟨areaIndex (3,1,7), false, (559711/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [595, 614, 53, 624, 38, 664, 36], ⟨areaIndex (0,7,9), true, (213417/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,7,9), true, (213417/1000000)⟩, ⟨areaIndex (3,1,7), false, (559711/1000000)⟩, ⟨areaIndex (0,5,7), false, (436023/1000000)⟩, ⟨areaIndex (5,6,9), true, (51573/500000)⟩, ⟨areaIndex (0,2,6), true, (67559/500000)⟩, ⟨areaIndex (2,6,7), true, (54467/500000)⟩, ⟨areaIndex (4,6,9), false, (639201/1000000)⟩, ⟨areaIndex (3,4,6), false, (10787/25000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [596, 615, 54, 625, 36, 53, 45], ⟨areaIndex (2,7,9), true, (104943/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [597, 616, 55, 626, 33, 56, 61], ⟨areaIndex (3,7,9), true, (89263/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [598, 617, 56, 627, 66, 5, 42], ⟨areaIndex (6,7,9), true, (78521/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [597, 11, 620, 625, 673, 667, 53], ⟨areaIndex (0,6,7), true, (104961/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [598, 12, 621, 626, 661, 659, 65], ⟨areaIndex (2,3,7), true, (9671/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [599, 13, 622, 627, 654, 41], ⟨areaIndex (2,4,7), true, (27931/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [600, 14, 623, 628, 39, 38], ⟨areaIndex (3,4,7), true, (35063/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [601, 15, 624, 629, 29, 623], ⟨areaIndex (5,1,7), false, (350049/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (5,1,7), false, (350049/1000000)⟩, ⟨areaIndex (3,4,7), true, (35063/250000)⟩, ⟨areaIndex (2,4,7), true, (27931/200000)⟩, ⟨areaIndex (2,3,7), true, (9671/100000)⟩, ⟨areaIndex (0,6,7), true, (104961/1000000)⟩, ⟨areaIndex (6,7,9), true, (78521/500000)⟩, ⟨areaIndex (3,7,9), true, (89263/500000)⟩, ⟨areaIndex (2,7,9), true, (104943/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [14, 5, 625, 628, 71, 672, 670], ⟨areaIndex (0,1,7), true, (51441/500000)⟩⟩, ⟨.polynomial 40, [13, 5, 14], ⟨areaIndex (0,2,7), true, (349013/1000000)⟩⟩, ⟨.polynomial 78, [14, 60, 650], ⟨areaIndex (0,2,9), true, (98787/250000)⟩⟩, ⟨.polynomial 78, [620, 15, 651], ⟨areaIndex (0,6,9), false, (43433/125000)⟩⟩, ⟨.polynomial 41, [38, 682, 28], ⟨areaIndex (0,3,4), true, (103127/250000)⟩⟩, ⟨.polynomial 79, [39, 9, 27], ⟨areaIndex (0,3,7), true, (18207/50000)⟩⟩, ⟨.polynomial 42, [684, 675, 26], ⟨areaIndex (0,4,8), true, (81407/200000)⟩⟩, ⟨.polynomial 43, [58, 15, 632], ⟨areaIndex (0,4,9), true, (407409/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (0,4,9), true, (407409/1000000)⟩, ⟨areaIndex (0,4,8), true, (81407/200000)⟩, ⟨areaIndex (0,3,7), true, (18207/50000)⟩, ⟨areaIndex (0,3,4), true, (103127/250000)⟩, ⟨areaIndex (0,6,9), false, (43433/125000)⟩, ⟨areaIndex (0,2,9), true, (98787/250000)⟩, ⟨areaIndex (0,2,7), true, (349013/1000000)⟩, ⟨areaIndex (0,1,7), true, (51441/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 44, [67, 677, 27], ⟨areaIndex (0,5,8), true, (85731/200000)⟩⟩, ⟨.polynomial 45, [13, 678, 27], ⟨areaIndex (0,7,8), true, (46867/125000)⟩⟩, ⟨.polynomial 46, [12, 60, 643], ⟨areaIndex (2,4,5), true, (335267/1000000)⟩⟩, ⟨.polynomial 47, [13, 18, 636], ⟨areaIndex (2,4,9), true, (442541/1000000)⟩⟩, ⟨.polynomial 49, [664, 25, 38], ⟨areaIndex (2,1,7), true, (164451/500000)⟩⟩, ⟨.polynomial 50, [665, 661, 38], ⟨areaIndex (2,1,9), true, (1857/5000)⟩⟩, ⟨.polynomial 51, [15, 655, 647], ⟨areaIndex (3,4,5), true, (81563/250000)⟩⟩, ⟨.polynomial 80, [39, 655, 69], ⟨areaIndex (3,4,1), true, (463091/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (3,4,1), true, (463091/1000000)⟩, ⟨areaIndex (3,4,5), true, (81563/250000)⟩, ⟨areaIndex (2,1,9), true, (1857/5000)⟩, ⟨areaIndex (2,1,7), true, (164451/500000)⟩, ⟨areaIndex (2,4,9), true, (442541/1000000)⟩, ⟨areaIndex (2,4,5), true, (335267/1000000)⟩, ⟨areaIndex (0,7,8), true, (46867/125000)⟩, ⟨areaIndex (0,5,8), true, (85731/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 52, [17, 22, 641], ⟨areaIndex (3,4,9), true, (205889/500000)⟩⟩, ⟨.polynomial 93, [40, 657, 44], ⟨areaIndex (3,5,1), true, (432031/1000000)⟩⟩, ⟨.polynomial 54, [658, 78, 43], ⟨areaIndex (3,1,9), true, (202561/500000)⟩⟩, ⟨.polynomial 2, [649, 644, 35], ⟨areaIndex (4,1,9), true, (187883/500000)⟩⟩, ⟨.polynomial 55, [648, 645, 25], ⟨areaIndex (4,6,9), true, (171521/500000)⟩⟩, ⟨.polynomial 94, [699, 691, 13, 693, 17], ⟨areaIndex (0,4,1), true, (8371/62500)⟩⟩, ⟨.polynomial 95, [687, 45, 39, 7, 37], ⟨areaIndex (2,3,5), true, (107739/1000000)⟩⟩, ⟨.polynomial 98, [688, 83, 40, 6, 38], ⟨areaIndex (2,3,9), true, (118391/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (2,3,9), true, (118391/1000000)⟩, ⟨areaIndex (2,3,5), true, (107739/1000000)⟩, ⟨areaIndex (0,4,1), true, (8371/62500)⟩, ⟨areaIndex (4,6,9), true, (171521/500000)⟩, ⟨areaIndex (4,1,9), true, (187883/500000)⟩, ⟨areaIndex (3,1,9), true, (202561/500000)⟩, ⟨areaIndex (3,5,1), true, (432031/1000000)⟩, ⟨areaIndex (3,4,9), true, (205889/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 88, [668, 84, 7, 45, 39], ⟨areaIndex (3,8,9), true, (60909/500000)⟩⟩, ⟨.polynomial 58, [682, 650, 13, 655, 627], ⟨areaIndex (2,4,7), true, (140079/1000000)⟩⟩, ⟨.polynomial 5, [10, 63, 670, 64, 54], ⟨areaIndex (4,1,8), true, (285421/1000000)⟩⟩, ⟨.polynomial 59, [11, 652, 10, 657, 629], ⟨areaIndex (3,4,7), true, (141357/1000000)⟩⟩, ⟨.polynomial 60, [19, 650, 701, 651, 38], ⟨areaIndex (5,8,9), true, (3477/31250)⟩⟩, ⟨.polynomial 7, [11, 651, 670, 653, 29], ⟨areaIndex (3,5,9), true, (4359/31250)⟩⟩, ⟨.polynomial 9, [81, 653, 20, 663, 40], ⟨areaIndex (4,7,8), true, (101511/1000000)⟩⟩, ⟨.polynomial 61, [17, 653, 38, 655, 628], ⟨areaIndex (2,5,9), true, (138763/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,5,9), true, (138763/1000000)⟩, ⟨areaIndex (4,7,8), true, (101511/1000000)⟩, ⟨areaIndex (3,5,9), true, (4359/31250)⟩, ⟨areaIndex (5,8,9), true, (3477/31250)⟩, ⟨areaIndex (3,4,7), true, (141357/1000000)⟩, ⟨areaIndex (4,1,8), true, (285421/1000000)⟩, ⟨areaIndex (2,4,7), true, (140079/1000000)⟩, ⟨areaIndex (3,8,9), true, (60909/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 62, [49, 24, 680, 27, 8, 710, 651], ⟨areaIndex (3,6,9), true, (25581/200000)⟩⟩, ⟨.polynomial 10, [18, 705, 71, 67, 15, 711, 64], ⟨areaIndex (0,5,6), true, (15279/100000)⟩⟩, ⟨.polynomial 64, [14, 68, 15, 712, 17, 706, 65], ⟨areaIndex (0,6,9), true, (168767/1000000)⟩⟩, ⟨.polynomial 11, [19, 683, 15, 52, 18, 687, 641], ⟨areaIndex (2,4,6), true, (16989/100000)⟩⟩, ⟨.polynomial 96, [74, 684, 660, 0, 667, 688, 638], ⟨areaIndex (2,5,6), true, (94681/1000000)⟩⟩, ⟨.polynomial 12, [15, 685, 709, 25, 715, 23, 654], ⟨areaIndex (4,1,6), true, (153153/1000000)⟩⟩, ⟨.polynomial 101, [27, 59, 75, 55, 73, 61, 53], ⟨areaIndex (2,5,8), true, (190741/1000000)⟩⟩, ⟨.polynomial 99, [74, 6, 75, 56, 27, 60, 54], ⟨areaIndex (2,8,9), true, (53113/250000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (2,8,9), true, (53113/250000)⟩, ⟨areaIndex (2,5,8), true, (190741/1000000)⟩, ⟨areaIndex (4,1,6), true, (153153/1000000)⟩, ⟨areaIndex (2,5,6), true, (94681/1000000)⟩, ⟨areaIndex (2,4,6), true, (16989/100000)⟩, ⟨areaIndex (0,6,9), true, (168767/1000000)⟩, ⟨areaIndex (0,5,6), true, (15279/100000)⟩, ⟨areaIndex (3,6,9), true, (25581/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 19, [663, 20, 11, 670, 662, 13, 70], ⟨areaIndex (7,8,9), true, (133187/1000000)⟩⟩, ⟨.polynomial 84, [725, 666, 711, 15, 38, 671, 651], ⟨areaIndex (0,4,7), true, (50753/500000)⟩⟩, ⟨.polynomial 100, [665, 30, 74, 673, 3, 667, 643], ⟨areaIndex (2,5,7), true, (5177/50000)⟩⟩, ⟨.polynomial 85, [27, 665, 23, 684, 24, 676, 650], ⟨areaIndex (5,1,7), true, (34459/250000)⟩⟩, ⟨.polynomial 86, [79, 9, 37, 692, 77, 23, 663], ⟨areaIndex (6,8,9), true, (9027/62500)⟩⟩, ⟨.polynomial 24, [3, 53, 670], ⟨areaIndex (0,4,9), true, (407923/1000000)⟩⟩, ⟨.polynomial 69, [12, 715, 65], ⟨areaIndex (0,5,8), true, (429783/1000000)⟩⟩, ⟨.polynomial 70, [716, 12, 2], ⟨areaIndex (0,8,9), true, (406199/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,8,9), true, (406199/1000000)⟩, ⟨areaIndex (0,5,8), true, (429783/1000000)⟩, ⟨areaIndex (0,4,9), true, (407923/1000000)⟩, ⟨areaIndex (6,8,9), true, (9027/62500)⟩, ⟨areaIndex (5,1,7), true, (34459/250000)⟩, ⟨areaIndex (2,5,7), true, (5177/50000)⟩, ⟨areaIndex (0,4,7), true, (50753/500000)⟩, ⟨areaIndex (7,8,9), true, (133187/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 25, [22, 55, 673], ⟨areaIndex (2,4,9), true, (88593/200000)⟩⟩, ⟨.polynomial 97, [12, 701, 76], ⟨areaIndex (2,5,1), true, (361643/1000000)⟩⟩, ⟨.polynomial 27, [22, 691, 683], ⟨areaIndex (3,4,5), true, (327357/1000000)⟩⟩, ⟨.polynomial 87, [75, 691, 13], ⟨areaIndex (3,4,1), true, (463823/1000000)⟩⟩, ⟨.polynomial 28, [24, 58, 677], ⟨areaIndex (3,4,9), true, (412883/1000000)⟩⟩, ⟨.polynomial 29, [693, 20, 78], ⟨areaIndex (3,1,9), true, (81261/200000)⟩⟩, ⟨.polynomial 30, [687, 684, 10], ⟨areaIndex (4,5,1), true, (80959/250000)⟩⟩, ⟨.polynomial 92, [688, 24, 678], ⟨areaIndex (4,5,8), true, (287511/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (4,5,8), true, (287511/1000000)⟩, ⟨areaIndex (4,5,1), true, (80959/250000)⟩, ⟨areaIndex (3,1,9), true, (81261/200000)⟩, ⟨areaIndex (3,4,9), true, (412883/1000000)⟩, ⟨areaIndex (3,4,1), true, (463823/1000000)⟩, ⟨areaIndex (3,4,5), true, (327357/1000000)⟩, ⟨areaIndex (2,5,1), true, (361643/1000000)⟩, ⟨areaIndex (2,4,9), true, (88593/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 32, [25, 681, 15], ⟨areaIndex (4,8,9), true, (163849/500000)⟩⟩, ⟨.polynomial 33, [50, 676], ⟨areaIndex (2,4,8), true, (26499/200000)⟩⟩, ⟨.polynomial 72, [70, 618], ⟨areaIndex (0,3,6), true, (10223/100000)⟩⟩, ⟨.polynomial 74, [49, 610], ⟨areaIndex (2,7,8), true, (156131/1000000)⟩⟩, ⟨.polynomial 37, [5], ⟨areaIndex (3,4,1), false, (169041/250000)⟩⟩, ⟨.polynomial 37, [9], ⟨areaIndex (4,5,1), false, (536177/1000000)⟩⟩, ⟨.polynomial 38, [11], ⟨areaIndex (3,5,1), false, (672643/1000000)⟩⟩, ⟨.polynomial 38, [45], ⟨areaIndex (3,4,5), false, (567969/1000000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (3,4,5), false, (567969/1000000)⟩, ⟨areaIndex (3,5,1), false, (672643/1000000)⟩, ⟨areaIndex (4,5,1), false, (536177/1000000)⟩, ⟨areaIndex (3,4,1), false, (169041/250000)⟩, ⟨areaIndex (2,7,8), true, (156131/1000000)⟩, ⟨areaIndex (0,3,6), true, (10223/100000)⟩, ⟨areaIndex (2,4,8), true, (26499/200000)⟩, ⟨areaIndex (4,8,9), true, (163849/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [683, 28, 742, 76, 738, 14, 9], ⟨areaIndex (5,1,6), true, (174411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [684, 29, 743, 77, 64, 52, 695], ⟨areaIndex (1,6,7), true, (31807/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [685, 30, 744, 78, 736, 52, 46], ⟨areaIndex (1,6,9), true, (37179/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [684, 715, 32, 79, 62, 732, 14], ⟨areaIndex (3,4,6), true, (219717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [685, 716, 33, 80, 750, 45, 38], ⟨areaIndex (3,5,6), true, (166359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [686, 717, 34, 81, 63, 72, 75], ⟨areaIndex (3,6,7), true, (79563/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [687, 718, 35, 82, 749, 730, 45], ⟨areaIndex (3,6,8), true, (19953/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [688, 719, 36, 83, 64, 13, 14], ⟨areaIndex (4,6,8), true, (222677/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (4,6,8), true, (222677/1000000)⟩, ⟨areaIndex (3,6,8), true, (19953/200000)⟩, ⟨areaIndex (3,6,7), true, (79563/500000)⟩, ⟨areaIndex (3,5,6), true, (166359/1000000)⟩, ⟨areaIndex (3,4,6), true, (219717/1000000)⟩, ⟨areaIndex (1,6,9), true, (37179/200000)⟩, ⟨areaIndex (1,6,7), true, (31807/250000)⟩, ⟨areaIndex (5,1,6), true, (174411/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [689, 720, 37, 84, 25, 33, 43], ⟨areaIndex (5,6,8), true, (11627/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [690, 721, 38, 85, 63, 13, 32], ⟨areaIndex (6,7,8), true, (7159/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [685, 29, 39, 743, 759, 734, 50], ⟨areaIndex (2,3,6), true, (47847/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 708, 716, 47, 21, 55, 699], ⟨areaIndex (1,7,9), true, (190601/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 38, 716, 8, 15], ⟨areaIndex (3,4,6), false, (430011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [16, 39, 717, 9, 684, 679], ⟨areaIndex (4,6,9), false, (79773/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [685, 703, 84, 50, 3, 42, 726], ⟨areaIndex (2,6,7), true, (109653/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [88, 13, 9, 719, 764, 763, 77], ⟨areaIndex (0,2,6), true, (67769/500000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (0,2,6), true, (67769/500000)⟩, ⟨areaIndex (2,6,7), true, (109653/1000000)⟩, ⟨areaIndex (4,6,9), false, (79773/125000)⟩, ⟨areaIndex (3,4,6), false, (430011/1000000)⟩, ⟨areaIndex (1,7,9), true, (190601/1000000)⟩, ⟨areaIndex (2,3,6), true, (47847/500000)⟩, ⟨areaIndex (6,7,8), true, (7159/40000)⟩, ⟨areaIndex (5,6,8), true, (11627/62500)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [89, 14, 10, 720, 50, 704, 702], ⟨areaIndex (5,6,9), true, (103567/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,5, false⟩, [19, 37, 711, 714, 695, 755], ⟨areaIndex (0,5,7), false, (108627/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [20, 38, 712, 715, 21, 19], ⟨areaIndex (3,1,7), false, (558273/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [687, 706, 52, 716, 37, 756, 35], ⟨areaIndex (0,7,9), true, (214351/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [688, 707, 53, 717, 35, 52, 44], ⟨areaIndex (2,7,9), true, (21177/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [689, 708, 54, 718, 32, 55, 60], ⟨areaIndex (3,7,9), true, (181777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [690, 709, 55, 719, 65, 5, 41], ⟨areaIndex (6,7,9), true, (157727/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [689, 11, 712, 717, 765, 759, 52], ⟨areaIndex (0,6,7), true, (52621/500000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (0,6,7), true, (52621/500000)⟩, ⟨areaIndex (6,7,9), true, (157727/1000000)⟩, ⟨areaIndex (3,7,9), true, (181777/1000000)⟩, ⟨areaIndex (2,7,9), true, (21177/100000)⟩, ⟨areaIndex (0,7,9), true, (214351/1000000)⟩, ⟨areaIndex (3,1,7), false, (558273/1000000)⟩, ⟨areaIndex (0,5,7), false, (108627/250000)⟩, ⟨areaIndex (5,6,9), true, (103567/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [690, 12, 713, 718, 753, 751, 64], ⟨areaIndex (2,3,7), true, (48551/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [691, 13, 714, 719, 746, 40], ⟨areaIndex (2,4,7), true, (140147/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [692, 14, 715, 720, 38, 37], ⟨areaIndex (3,4,7), true, (70827/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [693, 15, 716, 721, 29, 715], ⟨areaIndex (5,1,7), false, (69577/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [14, 5, 717, 720, 70, 764, 762], ⟨areaIndex (0,1,7), true, (103117/1000000)⟩⟩, ⟨.polynomial 40, [13, 5, 14], ⟨areaIndex (0,2,7), true, (350433/1000000)⟩⟩, ⟨.polynomial 78, [14, 59, 742], ⟨areaIndex (0,2,9), true, (79461/200000)⟩⟩, ⟨.polynomial 78, [712, 15, 743], ⟨areaIndex (0,6,9), false, (86761/250000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (0,6,9), false, (86761/250000)⟩, ⟨areaIndex (0,2,9), true, (79461/200000)⟩, ⟨areaIndex (0,2,7), true, (350433/1000000)⟩, ⟨areaIndex (0,1,7), true, (103117/1000000)⟩, ⟨areaIndex (5,1,7), false, (69577/200000)⟩, ⟨areaIndex (3,4,7), true, (70827/500000)⟩, ⟨areaIndex (2,4,7), true, (140147/1000000)⟩, ⟨areaIndex (2,3,7), true, (48551/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 41, [37, 774, 28], ⟨areaIndex (0,3,4), true, (414947/1000000)⟩⟩, ⟨.polynomial 79, [38, 9, 27], ⟨areaIndex (0,3,7), true, (183299/500000)⟩⟩, ⟨.polynomial 42, [776, 767, 26], ⟨areaIndex (0,4,8), true, (408677/1000000)⟩⟩, ⟨.polynomial 43, [57, 15, 724], ⟨areaIndex (0,4,9), true, (408857/1000000)⟩⟩, ⟨.polynomial 44, [66, 769, 27], ⟨areaIndex (0,5,8), true, (215911/500000)⟩⟩, ⟨.polynomial 45, [13, 770, 27], ⟨areaIndex (0,7,8), true, (377217/1000000)⟩⟩, ⟨.polynomial 46, [12, 59, 735], ⟨areaIndex (2,4,5), true, (336687/1000000)⟩⟩, ⟨.polynomial 47, [13, 18, 728], ⟨areaIndex (2,4,9), true, (444917/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (2,4,9), true, (444917/1000000)⟩, ⟨areaIndex (2,4,5), true, (336687/1000000)⟩, ⟨areaIndex (0,7,8), true, (377217/1000000)⟩, ⟨areaIndex (0,5,8), true, (215911/500000)⟩, ⟨areaIndex (0,4,9), true, (408857/1000000)⟩, ⟨areaIndex (0,4,8), true, (408677/1000000)⟩, ⟨areaIndex (0,3,7), true, (183299/500000)⟩, ⟨areaIndex (0,3,4), true, (414947/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 49, [756, 25, 38], ⟨areaIndex (2,1,7), true, (329881/1000000)⟩⟩, ⟨.polynomial 50, [757, 753, 38], ⟨areaIndex (2,1,9), true, (74379/200000)⟩⟩, ⟨.polynomial 51, [15, 747, 739], ⟨areaIndex (3,4,5), true, (163827/500000)⟩⟩, ⟨.polynomial 80, [39, 747, 69], ⟨areaIndex (3,4,1), true, (46587/100000)⟩⟩, ⟨.polynomial 52, [17, 22, 733], ⟨areaIndex (3,4,9), true, (416431/1000000)⟩⟩, ⟨.polynomial 93, [40, 749, 44], ⟨areaIndex (3,5,1), true, (43377/100000)⟩⟩, ⟨.polynomial 54, [750, 77, 43], ⟨areaIndex (3,1,9), true, (1017/2500)⟩⟩, ⟨.polynomial 2, [741, 736, 35], ⟨areaIndex (4,1,9), true, (376601/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (4,1,9), true, (376601/1000000)⟩, ⟨areaIndex (3,1,9), true, (1017/2500)⟩, ⟨areaIndex (3,5,1), true, (43377/100000)⟩, ⟨areaIndex (3,4,9), true, (416431/1000000)⟩, ⟨areaIndex (3,4,1), true, (46587/100000)⟩, ⟨areaIndex (3,4,5), true, (163827/500000)⟩, ⟨areaIndex (2,1,9), true, (74379/200000)⟩, ⟨areaIndex (2,1,7), true, (329881/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 55, [740, 737, 25], ⟨areaIndex (4,6,9), true, (343727/1000000)⟩⟩, ⟨.polynomial 94, [791, 783, 13, 785, 17], ⟨areaIndex (0,4,1), true, (67243/500000)⟩⟩, ⟨.polynomial 95, [779, 45, 39, 7, 37], ⟨areaIndex (2,3,5), true, (54447/500000)⟩⟩, ⟨.polynomial 98, [780, 82, 40, 6, 38], ⟨areaIndex (2,3,9), true, (60167/500000)⟩⟩, ⟨.polynomial 88, [760, 83, 7, 45, 39], ⟨areaIndex (3,8,9), true, (31069/250000)⟩⟩, ⟨.polynomial 58, [774, 742, 13, 747, 719], ⟨areaIndex (2,4,7), true, (140463/1000000)⟩⟩, ⟨.polynomial 5, [10, 62, 762, 63, 54], ⟨areaIndex (4,1,8), true, (72213/250000)⟩⟩, ⟨.polynomial 59, [11, 744, 10, 749, 721], ⟨areaIndex (3,4,7), true, (71279/500000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (3,4,7), true, (71279/500000)⟩, ⟨areaIndex (4,1,8), true, (72213/250000)⟩, ⟨areaIndex (2,4,7), true, (140463/1000000)⟩, ⟨areaIndex (3,8,9), true, (31069/250000)⟩, ⟨areaIndex (2,3,9), true, (60167/500000)⟩, ⟨areaIndex (2,3,5), true, (54447/500000)⟩, ⟨areaIndex (0,4,1), true, (67243/500000)⟩, ⟨areaIndex (4,6,9), true, (343727/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 60, [19, 742, 793, 743, 38], ⟨areaIndex (5,8,9), true, (11233/100000)⟩⟩, ⟨.polynomial 7, [11, 743, 762, 745, 29], ⟨areaIndex (3,5,9), true, (140821/1000000)⟩⟩, ⟨.polynomial 102, [51, 9, 89, 50, 45], ⟨areaIndex (6,8,9), true, (7299/50000)⟩⟩, ⟨.polynomial 9, [81, 746, 21, 756, 41], ⟨areaIndex (4,7,8), true, (102463/1000000)⟩⟩, ⟨.polynomial 61, [18, 746, 39, 748, 721], ⟨areaIndex (2,5,9), true, (13933/100000)⟩⟩, ⟨.polynomial 62, [50, 25, 773, 28, 9, 803, 744], ⟨areaIndex (3,6,9), true, (128849/1000000)⟩⟩, ⟨.polynomial 10, [19, 798, 71, 67, 16, 804, 65], ⟨areaIndex (0,5,6), true, (153687/1000000)⟩⟩, ⟨.polynomial 64, [15, 68, 16, 805, 18, 799, 66], ⟨areaIndex (0,6,9), true, (85083/500000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (0,6,9), true, (85083/500000)⟩, ⟨areaIndex (0,5,6), true, (153687/1000000)⟩, ⟨areaIndex (3,6,9), true, (128849/1000000)⟩, ⟨areaIndex (2,5,9), true, (13933/100000)⟩, ⟨areaIndex (4,7,8), true, (102463/1000000)⟩, ⟨areaIndex (6,8,9), true, (7299/50000)⟩, ⟨areaIndex (3,5,9), true, (140821/1000000)⟩, ⟨areaIndex (5,8,9), true, (11233/100000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 11, [20, 776, 16, 53, 19, 780, 734], ⟨areaIndex (2,4,6), true, (42787/250000)⟩⟩, ⟨.polynomial 96, [74, 777, 753, 0, 760, 781, 731], ⟨areaIndex (2,5,6), true, (95003/1000000)⟩⟩, ⟨.polynomial 12, [16, 778, 802, 26, 808, 24, 747], ⟨areaIndex (4,1,6), true, (76853/500000)⟩⟩, ⟨.polynomial 101, [28, 60, 75, 56, 73, 62, 54], ⟨areaIndex (2,5,8), true, (96677/500000)⟩⟩, ⟨.polynomial 99, [74, 6, 75, 57, 28, 61, 55], ⟨areaIndex (2,8,9), true, (215849/1000000)⟩⟩, ⟨.polynomial 19, [756, 21, 12, 763, 755, 14, 71], ⟨areaIndex (7,8,9), true, (67453/500000)⟩⟩, ⟨.polynomial 84, [818, 759, 804, 16, 39, 764, 744], ⟨areaIndex (0,4,7), true, (25479/250000)⟩⟩, ⟨.polynomial 85, [27, 757, 23, 776, 24, 768, 742], ⟨areaIndex (5,1,7), true, (69211/500000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (5,1,7), true, (69211/500000)⟩, ⟨areaIndex (0,4,7), true, (25479/250000)⟩, ⟨areaIndex (7,8,9), true, (67453/500000)⟩, ⟨areaIndex (2,8,9), true, (215849/1000000)⟩, ⟨areaIndex (2,5,8), true, (96677/500000)⟩, ⟨areaIndex (4,1,6), true, (76853/500000)⟩, ⟨areaIndex (2,5,6), true, (95003/1000000)⟩, ⟨areaIndex (2,4,6), true, (42787/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 69, [9, 805, 63], ⟨areaIndex (0,5,8), true, (432719/1000000)⟩⟩, ⟨.polynomial 25, [19, 52, 762], ⟨areaIndex (2,4,9), true, (445233/1000000)⟩⟩, ⟨.polynomial 97, [8, 790, 73], ⟨areaIndex (2,5,1), true, (181207/500000)⟩⟩, ⟨.polynomial 87, [71, 779, 8], ⟨areaIndex (3,4,1), true, (466423/1000000)⟩⟩, ⟨.polynomial 28, [20, 54, 765], ⟨areaIndex (3,4,9), true, (83467/200000)⟩⟩, ⟨.polynomial 29, [781, 15, 74], ⟨areaIndex (3,1,9), true, (6371/15625)⟩⟩, ⟨.polynomial 30, [775, 772, 6], ⟨areaIndex (4,5,1), true, (162211/500000)⟩⟩, ⟨.polynomial 92, [776, 19, 766], ⟨areaIndex (4,5,8), true, (288463/1000000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (4,5,8), true, (288463/1000000)⟩, ⟨areaIndex (4,5,1), true, (162211/500000)⟩, ⟨areaIndex (3,1,9), true, (6371/15625)⟩, ⟨areaIndex (3,4,9), true, (83467/200000)⟩, ⟨areaIndex (3,4,1), true, (466423/1000000)⟩, ⟨areaIndex (2,5,1), true, (181207/500000)⟩, ⟨areaIndex (2,4,9), true, (445233/1000000)⟩, ⟨areaIndex (0,5,8), true, (432719/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 32, [20, 769, 10], ⟨areaIndex (4,8,9), true, (330369/1000000)⟩⟩, ⟨.polynomial 33, [46, 764], ⟨areaIndex (2,4,8), true, (133029/1000000)⟩⟩, ⟨.polynomial 72, [66, 706], ⟨areaIndex (0,3,6), true, (102547/1000000)⟩⟩, ⟨.polynomial 74, [45, 698], ⟨areaIndex (2,7,8), true, (157081/1000000)⟩⟩, ⟨.polynomial 37, [5], ⟨areaIndex (3,4,1), false, (337789/500000)⟩⟩, ⟨.polynomial 37, [9], ⟨areaIndex (4,5,1), false, (533577/1000000)⟩⟩, ⟨.polynomial 38, [40], ⟨areaIndex (3,4,5), false, (56623/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [770, 22, 829, 71, 825, 12, 8], ⟨areaIndex (5,1,6), true, (17477/100000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (5,1,6), true, (17477/100000)⟩, ⟨areaIndex (3,4,5), false, (56623/100000)⟩, ⟨areaIndex (4,5,1), false, (533577/1000000)⟩, ⟨areaIndex (3,4,1), false, (337789/500000)⟩, ⟨areaIndex (2,7,8), true, (157081/1000000)⟩, ⟨areaIndex (0,3,6), true, (102547/1000000)⟩, ⟨areaIndex (2,4,8), true, (133029/1000000)⟩, ⟨areaIndex (4,8,9), true, (330369/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [771, 23, 830, 72, 59, 47, 782], ⟨areaIndex (1,6,7), true, (31859/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [772, 24, 831, 73, 823, 47, 41], ⟨areaIndex (1,6,9), true, (93149/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [771, 802, 26, 74, 57, 819, 13], ⟨areaIndex (3,4,6), true, (221393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [772, 803, 27, 75, 837, 40, 33], ⟨areaIndex (3,5,6), true, (167393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [773, 804, 28, 76, 58, 67, 70], ⟨areaIndex (3,6,7), true, (32117/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [774, 805, 29, 77, 58, 11, 12], ⟨areaIndex (4,6,8), true, (56009/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [775, 806, 30, 78, 21, 26, 37], ⟨areaIndex (5,6,8), true, (188051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [776, 807, 31, 79, 57, 11, 25], ⟨areaIndex (6,7,8), true, (180613/1000000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (6,7,8), true, (180613/1000000)⟩, ⟨areaIndex (5,6,8), true, (188051/1000000)⟩, ⟨areaIndex (4,6,8), true, (56009/250000)⟩, ⟨areaIndex (3,6,7), true, (32117/200000)⟩, ⟨areaIndex (3,5,6), true, (167393/1000000)⟩, ⟨areaIndex (3,4,6), true, (221393/1000000)⟩, ⟨areaIndex (1,6,9), true, (93149/500000)⟩, ⟨areaIndex (1,6,7), true, (31859/250000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [771, 37, 32, 829, 845, 820, 44], ⟨areaIndex (2,3,6), true, (959/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [10, 794, 802, 41, 19, 49, 785], ⟨areaIndex (1,7,9), true, (95637/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [79, 9, 5, 802, 847, 846, 68], ⟨areaIndex (0,2,6), true, (33971/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,5, false⟩, [13, 27, 793, 796, 777, 837], ⟨areaIndex (0,5,7), false, (433263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [768, 787, 40, 797, 26, 39, 31], ⟨areaIndex (2,7,9), true, (53303/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [769, 788, 41, 798, 24, 43, 48], ⟨areaIndex (3,7,9), true, (36883/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [768, 4, 791, 796, 844, 838, 38], ⟨areaIndex (0,6,7), true, (26367/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [769, 5, 792, 797, 27, 26], ⟨areaIndex (3,4,7), true, (142793/1000000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (3,4,7), true, (142793/1000000)⟩, ⟨areaIndex (0,6,7), true, (26367/250000)⟩, ⟨areaIndex (3,7,9), true, (36883/200000)⟩, ⟨areaIndex (2,7,9), true, (53303/250000)⟩, ⟨areaIndex (0,5,7), false, (433263/1000000)⟩, ⟨areaIndex (0,2,6), true, (33971/250000)⟩, ⟨areaIndex (1,7,9), true, (95637/500000)⟩, ⟨areaIndex (2,3,6), true, (959/10000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 42, [846, 837, 10], ⟨areaIndex (0,4,8), true, (102509/250000)⟩⟩, ⟨.polynomial 44, [42, 838, 10], ⟨areaIndex (0,5,8), true, (217369/500000)⟩⟩, ⟨.polynomial 45, [3, 839, 10], ⟨areaIndex (0,7,8), true, (379081/1000000)⟩⟩, ⟨.polynomial 50, [823, 819, 17], ⟨areaIndex (2,1,9), true, (186149/500000)⟩⟩, ⟨.polynomial 51, [4, 813, 805], ⟨areaIndex (3,4,5), true, (328793/1000000)⟩⟩, ⟨.polynomial 80, [18, 813, 42], ⟨areaIndex (3,4,1), true, (468099/1000000)⟩⟩, ⟨.polynomial 52, [6, 8, 799], ⟨areaIndex (3,4,9), true, (26263/62500)⟩⟩, ⟨.polynomial 93, [19, 815, 23], ⟨areaIndex (3,5,1), true, (435163/1000000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (3,5,1), true, (435163/1000000)⟩, ⟨areaIndex (3,4,9), true, (26263/62500)⟩, ⟨areaIndex (3,4,1), true, (468099/1000000)⟩, ⟨areaIndex (3,4,5), true, (328793/1000000)⟩, ⟨areaIndex (2,1,9), true, (186149/500000)⟩, ⟨areaIndex (0,7,8), true, (379081/1000000)⟩, ⟨areaIndex (0,5,8), true, (217369/500000)⟩, ⟨areaIndex (0,4,8), true, (102509/250000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 54, [816, 50, 22], ⟨areaIndex (3,1,9), true, (408147/1000000)⟩⟩, ⟨.polynomial 2, [807, 802, 15], ⟨areaIndex (4,1,9), true, (188637/500000)⟩⟩, ⟨.polynomial 5, [4, 34, 822, 35, 27], ⟨areaIndex (4,1,8), true, (58351/200000)⟩⟩, ⟨.polynomial 60, [9, 801, 852, 802, 15], ⟨areaIndex (5,8,9), true, (113279/1000000)⟩⟩, ⟨.polynomial 9, [45, 803, 9, 813, 16], ⟨areaIndex (4,7,8), true, (51623/500000)⟩⟩, ⟨.polynomial 61, [9, 803, 16, 805, 778], ⟨areaIndex (2,5,9), true, (139771/1000000)⟩⟩, ⟨.polynomial 10, [9, 854, 39, 35, 6, 860, 33], ⟨areaIndex (0,5,6), true, (15441/100000)⟩⟩, ⟨.polynomial 64, [5, 36, 6, 861, 8, 855, 34], ⟨areaIndex (0,6,9), true, (85649/500000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (0,6,9), true, (85649/500000)⟩, ⟨areaIndex (0,5,6), true, (15441/100000)⟩, ⟨areaIndex (2,5,9), true, (139771/1000000)⟩, ⟨areaIndex (4,7,8), true, (51623/500000)⟩, ⟨areaIndex (5,8,9), true, (113279/1000000)⟩, ⟨areaIndex (4,1,8), true, (58351/200000)⟩, ⟨areaIndex (4,1,9), true, (188637/500000)⟩, ⟨areaIndex (3,1,9), true, (408147/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 11, [10, 832, 6, 23, 9, 836, 790], ⟨areaIndex (2,4,6), true, (172163/1000000)⟩⟩, ⟨.polynomial 96, [42, 833, 809, 0, 816, 837, 787], ⟨areaIndex (2,5,6), true, (47631/500000)⟩⟩, ⟨.polynomial 19, [809, 8, 6, 816, 808, 7, 36], ⟨areaIndex (7,8,9), true, (4261/31250)⟩⟩, ⟨.polynomial 21, [24, 865, 2], ⟨areaIndex (0,2,4), true, (401047/1000000)⟩⟩, ⟨.polynomial 103, [25, 5, 2], ⟨areaIndex (0,2,5), true, (96389/250000)⟩⟩, ⟨.polynomial 104, [26, 5, 837], ⟨areaIndex (0,2,9), true, (200091/500000)⟩⟩, ⟨.polynomial 92, [823, 9, 813], ⟨areaIndex (4,5,8), true, (144623/500000)⟩⟩, ⟨.polynomial 32, [10, 816, 4], ⟨areaIndex (4,8,9), true, (166299/500000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (4,8,9), true, (166299/500000)⟩, ⟨areaIndex (4,5,8), true, (144623/500000)⟩, ⟨areaIndex (0,2,9), true, (200091/500000)⟩, ⟨areaIndex (0,2,5), true, (96389/250000)⟩, ⟨areaIndex (0,2,4), true, (401047/1000000)⟩, ⟨areaIndex (7,8,9), true, (4261/31250)⟩, ⟨areaIndex (2,5,6), true, (47631/500000)⟩, ⟨areaIndex (2,4,6), true, (172163/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 2,5, false⟩, [809, 840, 8, 29, 3, 10], ⟨areaIndex (2,5,6), true, (95293/1000000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (2,5,6), true, (95293/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-200091/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-102509/250000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((355377/500000),[]), (1,[3, 10])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-188637/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
def factor17 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor18 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation19
def factor19 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
namespace CoordinateRelation21
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-186149/500000),[])]
def factor25 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-166299/500000),[])]
def factor26 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor28 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-95293/1000000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
def factor30 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-401047/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,9), true, (200091/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((200091/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (102509/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((102509/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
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
  · have he := hb (⟨areaIndex (4,5,8), true, (144623/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((144623/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (188637/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((188637/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation21.terms (by simpa [CoordinateRelation21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,9), true, (186149/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((186149/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,8,9), true, (166299/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((166299/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (95293/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((95293/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (0,2,4), true, (401047/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((401047/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((261569/1000000),(24681/62500)), ((192057/500000),(24681/62500)), ((270127/500000),(802831/1000000)), ((279911/500000),(61477/100000)), ((270127/500000),(61477/100000)), ((270127/500000),(359909/500000)), ((39447/250000),(385417/1000000)), ((22663/100000),(123407/250000)), ((689021/1000000),(220/251)), ((309363/500000),(377459/500000)), ((75963/100000),(249453/250000)), ((74713/500000),(204253/1000000)), ((408281/1000000),(424803/1000000)), ((491739/500000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((16231/100000),(31657/55000)), ((23343/55000),(437691/500000)), ((506847/1000000),(220/251)), ((23343/55000),(734773/1000000)), ((23343/55000),(220/251)), ((31/251),(241291/500000)), ((43301/200000),(627797/1000000)), ((372203/1000000),(220/251)), ((258709/500000),(220/251)), ((123207/200000),1), ((65109/500000),(466459/1000000)), ((31/251),(31657/55000)), ((139053/200000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(16231/100000)⟩, ⟨0,13,true,(139053/200000)⟩, ⟨1,3,true,(506847/1000000)⟩, ⟨1,11,false,(466459/1000000)⟩, ⟨2,11,true,(65109/500000)⟩, ⟨3,2,false,(437691/500000)⟩, ⟨3,10,true,(123207/200000)⟩, ⟨4,4,false,(734773/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((16231/100000),(31657/55000)), ((23343/55000),(437691/500000)), ((506847/1000000),(220/251)), ((23343/55000),(734773/1000000)), ((23343/55000),(389939/500000)), ((141687/1000000),(30129/62500)), ((13591/62500),(627797/1000000)), ((372203/1000000),(220/251)), ((274049/500000),(220/251)), ((123207/200000),1), ((65109/500000),(114089/250000)), ((31/251),(286599/500000)), ((25371/31250),1)]
def cutGroup1 : List Cut := [⟨4,11,false,(114089/250000)⟩, ⟨5,5,false,(389939/500000)⟩, ⟨5,13,true,(25371/31250)⟩, ⟨6,12,false,(286599/500000)⟩, ⟨7,6,true,(141687/1000000)⟩, ⟨8,9,true,(274049/500000)⟩, ⟨9,7,true,(13591/62500)⟩, ⟨10,6,false,(30129/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((16231/100000),(31657/55000)), ((23343/55000),(437691/500000)), ((506847/1000000),(734773/1000000)), ((506847/1000000),(734773/1000000)), ((506847/1000000),(389939/500000)), ((141687/1000000),(30129/62500)), ((13591/62500),(627641/1000000)), ((282573/500000),(220/251)), ((274049/500000),(105819/125000)), ((123207/200000),1), ((65109/500000),(114089/250000)), ((31/251),(286599/500000)), ((25371/31250),1)]
def cutGroup2 : List Cut := [⟨11,8,true,(258709/500000)⟩, ⟨12,9,false,(105819/125000)⟩, ⟨13,8,true,(282573/500000)⟩, ⟨14,7,false,(627641/1000000)⟩, ⟨15,3,false,(389939/500000)⟩, ⟨15,5,true,(506847/1000000)⟩, ⟨16,3,false,(734773/1000000)⟩, ⟨16,4,true,(506847/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((130421/1000000),(246861/500000)), ((63251/250000),(246861/500000)), ((506847/1000000),(437691/500000)), ((270127/500000),(734773/1000000)), ((506847/1000000),(734773/1000000)), ((506847/1000000),(389939/500000)), ((141687/1000000),(30129/62500)), ((13591/62500),(22027/40000)), ((282573/500000),(220/251)), ((274049/500000),(105819/125000)), ((123207/200000),1), ((65109/500000),(114089/250000)), ((31/251),(275551/500000)), ((25371/31250),1)]
def cutGroup3 : List Cut := [⟨17,1,false,(246861/500000)⟩, ⟨18,0,false,(246861/500000)⟩, ⟨19,7,false,(22027/40000)⟩, ⟨20,12,false,(275551/500000)⟩, ⟨21,2,true,(506847/1000000)⟩, ⟨22,0,true,(130421/1000000)⟩, ⟨0,1,true,(63251/250000)⟩, ⟨1,3,true,(270127/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((130421/1000000),(246861/500000)), ((63251/250000),(246861/500000)), ((539389/1000000),(5257/6250)), ((270127/500000),(734773/1000000)), ((506847/1000000),(61477/100000)), ((506847/1000000),(389939/500000)), ((141687/1000000),(30129/62500)), ((13591/62500),(22027/40000)), ((282573/500000),(220/251)), ((274049/500000),(105819/125000)), ((75963/100000),1), ((74713/500000),(324737/1000000)), ((127077/500000),(275551/500000)), ((25371/31250),1)]
def cutGroup4 : List Cut := [⟨1,11,false,(324737/1000000)⟩, ⟨23,12,true,(35799/250000)⟩, ⟨2,2,true,(539389/1000000)⟩, ⟨2,11,true,(74713/500000)⟩, ⟨24,12,true,(127077/500000)⟩, ⟨3,2,false,(5257/6250)⟩, ⟨3,10,true,(75963/100000)⟩, ⟨4,4,false,(61477/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((130421/1000000),(246861/500000)), ((63251/250000),(246861/500000)), ((539389/1000000),(5257/6250)), ((270127/500000),(734773/1000000)), ((506847/1000000),(61477/100000)), ((506847/1000000),(359909/500000)), ((39447/250000),(30129/62500)), ((226283/1000000),(22027/40000)), ((282573/500000),(220/251)), ((274049/500000),(105819/125000)), ((75963/100000),(249453/250000)), ((74713/500000),(11101/40000)), ((127077/500000),(106547/250000)), ((892611/1000000),1)]
def cutGroup5 : List Cut := [⟨4,10,false,(249453/250000)⟩, ⟨4,11,false,(11101/40000)⟩, ⟨25,12,false,(135177/250000)⟩, ⟨5,5,false,(359909/500000)⟩, ⟨5,13,true,(892611/1000000)⟩, ⟨6,12,false,(106547/250000)⟩, ⟨7,6,true,(39447/250000)⟩, ⟨26,7,true,(226283/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((130421/1000000),(246861/500000)), ((63251/250000),(246861/500000)), ((539389/1000000),(5257/6250)), ((270127/500000),(734773/1000000)), ((506847/1000000),(61477/100000)), ((506847/1000000),(359909/500000)), ((39447/250000),(385417/1000000)), ((22663/100000),(22027/40000)), ((689021/1000000),(220/251)), ((309363/500000),(377459/500000)), ((75963/100000),(249453/250000)), ((74713/500000),(11101/40000)), ((127077/500000),(106547/250000)), ((892611/1000000),1)]
def cutGroup6 : List Cut := [⟨27,9,false,(817809/1000000)⟩, ⟨8,9,true,(309363/500000)⟩, ⟨9,7,true,(22663/100000)⟩, ⟨28,6,false,(7267/15625)⟩, ⟨10,6,false,(385417/1000000)⟩, ⟨11,8,true,(24231/40000)⟩, ⟨12,9,false,(377459/500000)⟩, ⟨13,8,true,(689021/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((130421/1000000),(24681/62500)), ((63251/250000),(24681/62500)), ((539389/1000000),(802831/1000000)), ((270127/500000),(61477/100000)), ((270127/500000),(61477/100000)), ((270127/500000),(359909/500000)), ((39447/250000),(385417/1000000)), ((22663/100000),(123407/250000)), ((689021/1000000),(220/251)), ((309363/500000),(377459/500000)), ((75963/100000),(249453/250000)), ((74713/500000),(11101/40000)), ((127077/500000),(106547/250000)), ((892611/1000000),1)]
def cutGroup7 : List Cut := [⟨14,7,false,(123407/250000)⟩, ⟨15,3,false,(359909/500000)⟩, ⟨15,5,true,(270127/500000)⟩, ⟨16,3,false,(61477/100000)⟩, ⟨16,4,true,(270127/500000)⟩, ⟨17,1,false,(24681/62500)⟩, ⟨18,0,false,(24681/62500)⟩, ⟨29,2,false,(802831/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((261569/1000000),(24681/62500)), ((192057/500000),(24681/62500)), ((270127/500000),(802831/1000000)), ((279911/500000),(61477/100000)), ((270127/500000),(61477/100000)), ((270127/500000),(359909/500000)), ((39447/250000),(385417/1000000)), ((22663/100000),(123407/250000)), ((689021/1000000),(220/251)), ((309363/500000),(377459/500000)), ((75963/100000),(249453/250000)), ((74713/500000),(11101/40000)), ((408281/1000000),(424803/1000000)), ((491739/500000),1)]
def cutGroup8 : List Cut := [⟨20,12,false,(424803/1000000)⟩, ⟨21,2,true,(270127/500000)⟩, ⟨22,0,true,(21143/125000)⟩, ⟨30,0,true,(261569/1000000)⟩, ⟨0,1,true,(192057/500000)⟩, ⟨0,12,true,(408281/1000000)⟩, ⟨0,13,true,(491739/500000)⟩, ⟨1,3,true,(279911/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨1,11,false,(204253/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hbox hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor2.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor2 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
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
  exact coordinate_false p hbox hs hstate99


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpmmmm
