module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmppm

/-! The scalar contradiction of the AB/EF route Rpmppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmppmmp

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

def facts : List SFact := [Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (7,3,9) false, Bracket.fact (7,2,9) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 1 7 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((319901/5500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (3,5,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((167145011826921/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((167145011826921/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (5,6,8) true) :: tb4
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
  have hf6 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (1,6,8) true) :: tb6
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
  have hf12 : SFact.Holds W (Bracket.fact (7,3,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 3) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 2) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 3 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,4,9)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,3,9) false
    exact h
  let tb13 := (Bracket.fact (7,3,9) false) :: tb12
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
  have hf14 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb15 := (Bracket.fact (4,6,0) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb16 := (Bracket.fact (6,8,2) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,9,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (6,9,0) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb18 := (Bracket.fact (7,8,0) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb19 := (Bracket.fact (7,8,2) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,8,9) false
    exact h
  let tb20 := (Bracket.fact (7,8,9) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb21 := (Bracket.fact (7,8,1) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (7,9,0) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,9), false, (1329069793/2761000000)⟩, ⟨areaIndex (4,5,8), false, (1329069793/2761000000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,8), false, (31657/55000)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (19290539353/94909375000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (279/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,8), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,9), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1329069793/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 5 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (19290539353/94909375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-19290539353/94909375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 1 false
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
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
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
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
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
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.supportPent (5,9,0,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (5,0,2,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := earSupportTerms (1,9,5,4,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,5,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,0,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 2 8 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 2 9 0 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (4,5,1,9)
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (5,1,0,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,3,7,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 6 8 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.supportPent (5,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,2,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨2,0,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.six 1 6 3 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C98

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,0,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.2
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C26.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 0 2 8 4 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 9 5 4 3 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel false (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 36, 30], ⟨areaIndex (3,4,7), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [74, 39, 70, 41, 15], ⟨areaIndex (3,5,8), true, (17471/125000)⟩⟩, ⟨.polynomial 2, [52, 29, 51, 32, 5], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 3, [43, 30, 42, 33, 6], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 4, [44, 30, 43, 32, 7], ⟨areaIndex (3,4,9), true, (125403/500000)⟩⟩, ⟨.polynomial 5, [44, 30, 43, 32, 4], ⟨areaIndex (4,1,8), true, (30879/250000)⟩⟩, ⟨.polynomial 6, [79, 36, 73, 42, 15], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩, ⟨.polynomial 7, [44, 37, 43, 39, 16], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (0,5,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,8), true, (30879/250000)⟩, ⟨areaIndex (3,4,9), true, (125403/500000)⟩, ⟨areaIndex (3,4,7), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (3,5,8), true, (17471/125000)⟩, ⟨areaIndex (3,4,7), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [48, 30, 45, 36, 11], ⟨areaIndex (3,5,9), true, (125403/500000)⟩⟩, ⟨.polynomial 9, [58, 31, 52, 41, 20], ⟨areaIndex (4,1,9), true, (17471/125000)⟩⟩, ⟨.polynomial 10, [50, 72, 42, 81, 47, 75, 18], ⟨areaIndex (0,5,6), true, (104239/1000000)⟩⟩, ⟨.polynomial 11, [50, 52, 1, 64, 6, 57, 15], ⟨areaIndex (2,4,6), true, (54923/500000)⟩⟩, ⟨.polynomial 12, [44, 53, 34, 0, 40, 58, 12], ⟨areaIndex (2,5,6), true, (107907/1000000)⟩⟩, ⟨.polynomial 13, [53, 87, 80, 64, 86, 61, 27], ⟨areaIndex (2,5,8), true, (85341/500000)⟩⟩, ⟨.polynomial 14, [41, 12, 39, 51, 8, 50, 23], ⟨areaIndex (1,7,8), true, (22223/200000)⟩⟩, ⟨.polynomial 15, [65, 50, 46, 69, 2, 54, 22], ⟨areaIndex (2,4,6), true, (111457/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,4,6), true, (111457/1000000)⟩, ⟨areaIndex (1,7,8), true, (22223/200000)⟩, ⟨areaIndex (2,5,8), true, (85341/500000)⟩, ⟨areaIndex (2,5,6), true, (107907/1000000)⟩, ⟨areaIndex (2,4,6), true, (54923/500000)⟩, ⟨areaIndex (0,5,6), true, (104239/1000000)⟩, ⟨areaIndex (4,1,9), true, (17471/125000)⟩, ⟨areaIndex (3,5,9), true, (125403/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [89, 40, 79, 12, 84, 46, 21], ⟨areaIndex (0,4,7), true, (20183/200000)⟩⟩, ⟨.polynomial 17, [54, 41, 39, 13, 51, 47, 22], ⟨areaIndex (4,1,7), true, (20183/200000)⟩⟩, ⟨.polynomial 18, [58, 37, 55, 42, 57, 39, 21], ⟨areaIndex (3,7,9), true, (18223/100000)⟩⟩, ⟨.polynomial 19, [2, 12, 49], ⟨areaIndex (0,4,5), true, (30757/100000)⟩⟩, ⟨.polynomial 20, [17, 67, 50], ⟨areaIndex (2,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 21, [17, 57, 51], ⟨areaIndex (3,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 22, [52, 4, 14], ⟨areaIndex (4,5,1), true, (30757/100000)⟩⟩, ⟨.polynomial 23, [51, 25], ⟨areaIndex (5,8,9), true, (36929/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (5,8,9), true, (36929/250000)⟩, ⟨areaIndex (4,5,1), true, (30757/100000)⟩, ⟨areaIndex (3,4,5), true, (59931/200000)⟩, ⟨areaIndex (2,4,5), true, (59931/200000)⟩, ⟨areaIndex (0,4,5), true, (30757/100000)⟩, ⟨areaIndex (3,7,9), true, (18223/100000)⟩, ⟨areaIndex (4,1,7), true, (20183/200000)⟩, ⟨areaIndex (0,4,7), true, (20183/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [1], ⟨areaIndex (3,4,1), false, (69243/100000)⟩⟩, ⟨.polynomial 25, [3], ⟨areaIndex (3,5,1), false, (140069/200000)⟩⟩, ⟨.polynomial 26, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.polynomial 27, [], ⟨areaIndex (5,1,9), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [46, 12, 93, 104, 87, 71, 18], ⟨areaIndex (1,6,9), true, (124373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [46, 16, 18, 105, 98, 80, 27], ⟨areaIndex (3,6,8), true, (128391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [46, 72, 88, 106, 96, 79, 24], ⟨areaIndex (4,1,6), true, (151479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [47, 73, 89, 107, 92, 76, 16], ⟨areaIndex (1,6,7), true, (6299/50000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,6,7), true, (6299/50000)⟩, ⟨areaIndex (4,1,6), true, (151479/1000000)⟩, ⟨areaIndex (3,6,8), true, (128391/1000000)⟩, ⟨areaIndex (1,6,9), true, (124373/1000000)⟩, ⟨areaIndex (5,1,9), false, (249/1000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (3,5,1), false, (140069/200000)⟩, ⟨areaIndex (3,4,1), false, (69243/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [47, 73, 89, 108, 105, 87, 23], ⟨areaIndex (3,5,6), true, (86023/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [48, 74, 90, 109, 103, 85, 14], ⟨areaIndex (3,6,7), true, (13747/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [47, 4, 92, 105, 98, 71, 57], ⟨areaIndex (5,1,6), true, (164363/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [45, 6, 76, 81, 91, 74, 30], ⟨areaIndex (3,4,6), true, (86023/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, false⟩, [46, 7, 77, 82, 33, 18, 60], ⟨areaIndex (4,6,7), true, (49371/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,8, true⟩, [47, 8, 78, 83, 23, 60, 13], ⟨areaIndex (5,6,8), true, (161651/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [47, 68, 74, 34, 111, 18], ⟨areaIndex (0,5,7), true, (118271/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [48, 69, 75, 35, 14, 13], ⟨areaIndex (3,1,7), false, (146477/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,1,7), false, (146477/250000)⟩, ⟨areaIndex (0,5,7), true, (118271/1000000)⟩, ⟨areaIndex (5,6,8), true, (161651/1000000)⟩, ⟨areaIndex (4,6,7), true, (49371/500000)⟩, ⟨areaIndex (3,4,6), true, (86023/500000)⟩, ⟨areaIndex (5,1,6), true, (164363/1000000)⟩, ⟨areaIndex (3,6,7), true, (13747/100000)⟩, ⟨areaIndex (3,5,6), true, (86023/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [49, 70, 76, 36, 77, 17], ⟨areaIndex (5,1,7), true, (118271/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 10, 76, 5, 16], ⟨areaIndex (3,4,6), false, (447951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [17, 11, 77, 6, 33, 70, 64], ⟨areaIndex (5,6,9), true, (152503/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 8, 78, 10, 17], ⟨areaIndex (5,1,6), false, (435299/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 12, 10, 79, 122, 121, 119], ⟨areaIndex (0,2,6), true, (122523/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [49, 16, 78, 80, 81, 4, 66], ⟨areaIndex (5,6,7), true, (48203/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [49, 5, 28, 76, 25, 95], ⟨areaIndex (2,4,7), true, (121113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [50, 6, 29, 77, 25, 86], ⟨areaIndex (3,4,7), true, (121113/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,7), true, (121113/1000000)⟩, ⟨areaIndex (2,4,7), true, (121113/1000000)⟩, ⟨areaIndex (5,6,7), true, (48203/500000)⟩, ⟨areaIndex (0,2,6), true, (122523/1000000)⟩, ⟨areaIndex (5,1,6), false, (435299/1000000)⟩, ⟨areaIndex (5,6,9), true, (152503/1000000)⟩, ⟨areaIndex (3,4,6), false, (447951/1000000)⟩, ⟨areaIndex (5,1,7), true, (118271/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [49, 69, 72, 78, 51, 70], ⟨areaIndex (5,1,7), false, (335213/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [50, 70, 73, 79, 18, 14, 20], ⟨areaIndex (1,6,7), true, (27467/200000)⟩⟩, ⟨.polynomial 28, [30, 23], ⟨areaIndex (0,5,8), true, (266163/1000000)⟩⟩, ⟨.polynomial 29, [85, 26], ⟨areaIndex (4,1,9), true, (174551/1000000)⟩⟩, ⟨.polynomial 30, [123, 110, 22], ⟨areaIndex (0,3,8), true, (314391/1000000)⟩⟩, ⟨.polynomial 31, [36, 14, 83], ⟨areaIndex (0,4,5), true, (156093/500000)⟩⟩, ⟨.polynomial 32, [7, 101, 84], ⟨areaIndex (2,4,5), true, (307113/1000000)⟩⟩, ⟨.polynomial 33, [101, 96, 26], ⟨areaIndex (2,1,9), true, (310373/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,1,9), true, (310373/1000000)⟩, ⟨areaIndex (2,4,5), true, (307113/1000000)⟩, ⟨areaIndex (0,4,5), true, (156093/500000)⟩, ⟨areaIndex (0,3,8), true, (314391/1000000)⟩, ⟨areaIndex (4,1,9), true, (174551/1000000)⟩, ⟨areaIndex (0,5,8), true, (266163/1000000)⟩, ⟨areaIndex (1,6,7), true, (27467/200000)⟩, ⟨areaIndex (5,1,7), false, (335213/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [8, 92, 86], ⟨areaIndex (3,4,5), true, (307113/1000000)⟩⟩, ⟨.polynomial 34, [24, 92, 22], ⟨areaIndex (3,5,1), true, (429409/1000000)⟩⟩, ⟨.polynomial 35, [93, 24, 8], ⟨areaIndex (3,1,7), true, (73561/200000)⟩⟩, ⟨.polynomial 36, [94, 29, 79], ⟨areaIndex (3,1,8), true, (314391/1000000)⟩⟩, ⟨.polynomial 37, [95, 93, 31], ⟨areaIndex (3,1,9), true, (310373/1000000)⟩⟩, ⟨.polynomial 38, [91, 43, 20], ⟨areaIndex (4,5,1), true, (156093/500000)⟩⟩, ⟨.polynomial 39, [92, 25, 16], ⟨areaIndex (4,5,6), true, (72037/250000)⟩⟩, ⟨.polynomial 40, [119, 30, 116, 6, 21], ⟨areaIndex (2,3,5), true, (99479/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,5), true, (99479/1000000)⟩, ⟨areaIndex (4,5,6), true, (72037/250000)⟩, ⟨areaIndex (4,5,1), true, (156093/500000)⟩, ⟨areaIndex (3,1,9), true, (310373/1000000)⟩, ⟨areaIndex (3,1,8), true, (314391/1000000)⟩, ⟨areaIndex (3,1,7), true, (73561/200000)⟩, ⟨areaIndex (3,5,1), true, (429409/1000000)⟩, ⟨areaIndex (3,4,5), true, (307113/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [7, 4, 102, 6, 39], ⟨areaIndex (3,5,8), true, (39423/200000)⟩⟩, ⟨.polynomial 42, [0, 4, 56, 5, 39], ⟨areaIndex (3,8,9), true, (24993/125000)⟩⟩, ⟨.polynomial 2, [11, 48, 115, 96, 69], ⟨areaIndex (2,4,7), true, (6121/50000)⟩⟩, ⟨.polynomial 4, [10, 15, 106, 95, 70], ⟨areaIndex (3,4,9), true, (149431/500000)⟩⟩, ⟨.polynomial 5, [107, 93, 106, 50, 67], ⟨areaIndex (4,1,8), true, (62703/500000)⟩⟩, ⟨.polynomial 6, [142, 99, 15, 105, 78], ⟨areaIndex (0,5,7), true, (119017/1000000)⟩⟩, ⟨.polynomial 43, [16, 92, 134, 98, 73], ⟨areaIndex (0,5,9), true, (95521/1000000)⟩⟩, ⟨.polynomial 7, [13, 101, 107, 9, 80], ⟨areaIndex (5,1,7), true, (119823/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (5,1,7), true, (119823/1000000)⟩, ⟨areaIndex (0,5,9), true, (95521/1000000)⟩, ⟨areaIndex (0,5,7), true, (119017/1000000)⟩, ⟨areaIndex (4,1,8), true, (62703/500000)⟩, ⟨areaIndex (3,4,9), true, (149431/500000)⟩, ⟨areaIndex (2,4,7), true, (6121/50000)⟩, ⟨areaIndex (3,8,9), true, (24993/125000)⟩, ⟨areaIndex (3,5,8), true, (39423/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 8, [15, 94, 14, 100, 75], ⟨areaIndex (3,5,9), true, (32221/125000)⟩⟩, ⟨.polynomial 44, [137, 42, 135, 11, 29], ⟨areaIndex (0,4,1), true, (4953/50000)⟩⟩, ⟨.polynomial 45, [113, 96, 13, 12, 48], ⟨areaIndex (4,1,9), true, (194711/1000000)⟩⟩, ⟨.polynomial 46, [15, 0, 14, 6, 50], ⟨areaIndex (1,8,9), true, (72309/500000)⟩⟩, ⟨.polynomial 47, [112, 58, 17, 106, 27], ⟨areaIndex (3,4,7), true, (130039/1000000)⟩⟩, ⟨.polynomial 10, [20, 139, 15, 148, 19, 142, 52], ⟨areaIndex (0,5,6), true, (140851/1000000)⟩⟩, ⟨.polynomial 48, [100, 149, 17, 0, 5, 140, 52], ⟨areaIndex (0,6,9), true, (109/1000)⟩⟩, ⟨.polynomial 49, [22, 125, 17, 132, 118, 66, 53], ⟨areaIndex (2,4,6), true, (14763/100000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,4,6), true, (14763/100000)⟩, ⟨areaIndex (0,6,9), true, (109/1000)⟩, ⟨areaIndex (0,5,6), true, (140851/1000000)⟩, ⟨areaIndex (3,4,7), true, (130039/1000000)⟩, ⟨areaIndex (1,8,9), true, (72309/500000)⟩, ⟨areaIndex (4,1,9), true, (194711/1000000)⟩, ⟨areaIndex (0,4,1), true, (4953/50000)⟩, ⟨areaIndex (3,5,9), true, (32221/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 12, [18, 121, 102, 0, 108, 126, 80], ⟨areaIndex (2,5,6), true, (59687/500000)⟩⟩, ⟨.polynomial 50, [24, 125, 19, 132, 23, 129, 56], ⟨areaIndex (2,5,8), true, (55837/250000)⟩⟩, ⟨.polynomial 51, [104, 133, 21, 0, 9, 126, 56], ⟨areaIndex (2,8,9), true, (214019/1000000)⟩⟩, ⟨.polynomial 52, [145, 0, 141, 27, 143, 124, 98], ⟨areaIndex (1,6,8), true, (19951/200000)⟩⟩, ⟨.polynomial 53, [30, 23, 112, 156, 13, 123, 58], ⟨areaIndex (0,4,9), true, (233287/1000000)⟩⟩, ⟨.polynomial 15, [30, 120, 22, 139, 4, 124, 59], ⟨areaIndex (2,4,6), true, (151387/1000000)⟩⟩, ⟨.polynomial 54, [5, 26, 48, 140, 4, 121, 60], ⟨areaIndex (2,6,8), true, (13089/125000)⟩⟩, ⟨.polynomial 55, [109, 10, 12, 123, 115, 28, 90], ⟨areaIndex (3,7,9), true, (57689/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,7,9), true, (57689/250000)⟩, ⟨areaIndex (2,6,8), true, (13089/125000)⟩, ⟨areaIndex (2,4,6), true, (151387/1000000)⟩, ⟨areaIndex (0,4,9), true, (233287/1000000)⟩, ⟨areaIndex (1,6,8), true, (19951/200000)⟩, ⟨areaIndex (2,8,9), true, (214019/1000000)⟩, ⟨areaIndex (2,5,8), true, (55837/250000)⟩, ⟨areaIndex (2,5,6), true, (59687/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [161, 112, 17, 11, 156, 118, 93], ⟨areaIndex (0,4,7), true, (103373/1000000)⟩⟩, ⟨.polynomial 17, [31, 113, 111, 12, 28, 119, 94], ⟨areaIndex (4,1,7), true, (107429/1000000)⟩⟩, ⟨.polynomial 56, [168, 47, 26, 11, 163, 131, 107], ⟨areaIndex (3,6,9), true, (93473/1000000)⟩⟩, ⟨.polynomial 57, [46, 13, 10], ⟨areaIndex (0,2,5), true, (95687/250000)⟩⟩, ⟨.polynomial 58, [163, 13, 1], ⟨areaIndex (0,3,9), true, (295473/1000000)⟩⟩, ⟨.polynomial 19, [4, 23, 123], ⟨areaIndex (0,4,5), true, (31539/100000)⟩⟩, ⟨.polynomial 20, [27, 141, 124], ⟨areaIndex (2,4,5), true, (15421/50000)⟩⟩, ⟨.polynomial 59, [14, 141, 60], ⟨areaIndex (2,5,1), true, (376737/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,5,1), true, (376737/1000000)⟩, ⟨areaIndex (2,4,5), true, (15421/50000)⟩, ⟨areaIndex (0,4,5), true, (31539/100000)⟩, ⟨areaIndex (0,3,9), true, (295473/1000000)⟩, ⟨areaIndex (0,2,5), true, (95687/250000)⟩, ⟨areaIndex (3,6,9), true, (93473/1000000)⟩, ⟨areaIndex (4,1,7), true, (107429/1000000)⟩, ⟨areaIndex (0,4,7), true, (103373/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [142, 9, 12], ⟨areaIndex (2,1,8), true, (297467/1000000)⟩⟩, ⟨.polynomial 21, [20, 133, 127], ⟨areaIndex (3,4,5), true, (316039/1000000)⟩⟩, ⟨.polynomial 61, [72, 37, 70], ⟨areaIndex (3,5,9), false, (159743/250000)⟩⟩, ⟨.polynomial 62, [134, 8, 70], ⟨areaIndex (3,1,9), true, (155423/500000)⟩⟩, ⟨.polynomial 22, [130, 10, 28], ⟨areaIndex (4,5,1), true, (80063/250000)⟩⟩, ⟨.polynomial 63, [104, 129, 73], ⟨areaIndex (4,1,9), false, (272791/500000)⟩⟩, ⟨.polynomial 64, [1, 75], ⟨areaIndex (5,1,8), true, (121151/500000)⟩⟩, ⟨.polynomial 23, [131, 76], ⟨areaIndex (5,8,9), true, (21109/100000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,8,9), true, (21109/100000)⟩, ⟨areaIndex (5,1,8), true, (121151/500000)⟩, ⟨areaIndex (4,1,9), false, (272791/500000)⟩, ⟨areaIndex (4,5,1), true, (80063/250000)⟩, ⟨areaIndex (3,1,9), true, (155423/500000)⟩, ⟨areaIndex (3,5,9), false, (159743/250000)⟩, ⟨areaIndex (3,4,5), true, (316039/1000000)⟩, ⟨areaIndex (2,1,8), true, (297467/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [9, 77], ⟨areaIndex (2,5,8), true, (4667/20000)⟩⟩, ⟨.polynomial 24, [4], ⟨areaIndex (3,4,1), false, (169937/250000)⟩⟩, ⟨.polynomial 25, [8], ⟨areaIndex (3,5,1), false, (683961/1000000)⟩⟩, ⟨.polynomial 25, [49], ⟨areaIndex (3,4,5), false, (570591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [126, 22, 173, 63, 172, 12, 7], ⟨areaIndex (5,1,6), true, (34319/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [127, 23, 174, 64, 168, 53, 34], ⟨areaIndex (1,6,9), true, (70179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [126, 23, 168, 65, 36, 159, 41], ⟨areaIndex (4,1,6), true, (78619/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [126, 152, 32, 66, 184, 47, 38], ⟨areaIndex (3,5,6), true, (7427/40000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,5,6), true, (7427/40000)⟩, ⟨areaIndex (4,1,6), true, (78619/500000)⟩, ⟨areaIndex (1,6,9), true, (70179/500000)⟩, ⟨areaIndex (5,1,6), true, (34319/200000)⟩, ⟨areaIndex (3,4,5), false, (570591/1000000)⟩, ⟨areaIndex (3,5,1), false, (683961/1000000)⟩, ⟨areaIndex (3,4,1), false, (169937/250000)⟩, ⟨areaIndex (2,5,8), true, (4667/20000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [127, 153, 33, 67, 59, 163, 46], ⟨areaIndex (3,6,8), true, (9471/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [128, 154, 34, 68, 62, 8, 9], ⟨areaIndex (5,6,8), true, (224203/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [126, 144, 44, 25, 192, 170, 50], ⟨areaIndex (2,3,7), true, (9397/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [125, 5, 156, 161, 171, 154, 47], ⟨areaIndex (3,4,6), true, (179811/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [126, 6, 157, 162, 1, 57, 28], ⟨areaIndex (3,6,7), true, (40079/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,5, false⟩, [127, 7, 158, 163, 22, 16, 145], ⟨areaIndex (4,5,6), true, (292839/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, false⟩, [128, 8, 159, 164, 51, 28, 142], ⟨areaIndex (4,6,7), true, (20501/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [129, 9, 160, 165, 166, 47, 140], ⟨areaIndex (5,6,7), true, (97333/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,6,7), true, (97333/1000000)⟩, ⟨areaIndex (4,6,7), true, (20501/200000)⟩, ⟨areaIndex (4,5,6), true, (292839/1000000)⟩, ⟨areaIndex (3,6,7), true, (40079/250000)⟩, ⟨areaIndex (3,4,6), true, (179811/1000000)⟩, ⟨areaIndex (2,3,7), true, (9397/100000)⟩, ⟨areaIndex (5,6,8), true, (224203/1000000)⟩, ⟨areaIndex (3,6,8), true, (9471/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [12, 150, 156, 43, 193, 26], ⟨areaIndex (0,5,7), true, (6029/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [13, 151, 157, 44, 13], ⟨areaIndex (3,4,7), false, (384591/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [14, 152, 158, 45, 16, 15], ⟨areaIndex (3,1,7), false, (571797/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [15, 153, 159, 46, 65, 22], ⟨areaIndex (5,1,7), true, (61093/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [16, 154, 160, 47, 24, 49, 146], ⟨areaIndex (1,7,9), true, (36271/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [19, 14, 160, 9, 19], ⟨areaIndex (3,4,6), false, (42951/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [20, 15, 161, 10, 18, 129], ⟨areaIndex (4,5,6), false, (495679/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [20, 18, 162, 15, 205, 35, 204], ⟨areaIndex (0,2,6), true, (132397/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,2,6), true, (132397/1000000)⟩, ⟨areaIndex (4,5,6), false, (495679/1000000)⟩, ⟨areaIndex (3,4,6), false, (42951/100000)⟩, ⟨areaIndex (1,7,9), true, (36271/250000)⟩, ⟨areaIndex (5,1,7), true, (61093/500000)⟩, ⟨areaIndex (3,1,7), false, (571797/1000000)⟩, ⟨areaIndex (3,4,7), false, (384591/1000000)⟩, ⟨areaIndex (0,5,7), true, (6029/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [21, 19, 163, 16, 21], ⟨areaIndex (5,1,6), false, (202643/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [132, 5, 39, 159, 34, 178], ⟨areaIndex (2,4,7), true, (6307/50000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [3, 10, 11, 160, 186, 66, 183], ⟨areaIndex (2,3,7), true, (94339/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [132, 152, 155, 161, 37, 46], ⟨areaIndex (0,4,7), true, (106003/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [133, 153, 156, 162, 197, 54, 53], ⟨areaIndex (0,6,7), true, (21067/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,6, true⟩, [134, 154, 157, 163, 47, 52, 174], ⟨areaIndex (2,6,7), true, (7/64)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [135, 155, 158, 164, 23, 25, 24], ⟨areaIndex (1,6,7), true, (74827/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [136, 156, 159, 165, 66, 32, 59], ⟨areaIndex (1,7,8), true, (151701/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,7,8), true, (151701/1000000)⟩, ⟨areaIndex (1,6,7), true, (74827/500000)⟩, ⟨areaIndex (2,6,7), true, (7/64)⟩, ⟨areaIndex (0,6,7), true, (21067/200000)⟩, ⟨areaIndex (0,4,7), true, (106003/1000000)⟩, ⟨areaIndex (2,3,7), true, (94339/1000000)⟩, ⟨areaIndex (2,4,7), true, (6307/50000)⟩, ⟨areaIndex (5,1,6), false, (202643/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 66, [207, 201, 20], ⟨areaIndex (0,3,4), true, (365811/1000000)⟩⟩, ⟨.polynomial 67, [208, 4, 20], ⟨areaIndex (0,3,7), true, (358651/1000000)⟩⟩, ⟨.polynomial 30, [209, 196, 25], ⟨areaIndex (0,3,8), true, (5274/15625)⟩⟩, ⟨.polynomial 31, [7, 18, 169], ⟨areaIndex (0,4,5), true, (319583/1000000)⟩⟩, ⟨.polynomial 32, [10, 187, 170], ⟨areaIndex (2,4,5), true, (15607/50000)⟩⟩, ⟨.polynomial 68, [187, 7, 6], ⟨areaIndex (2,1,7), true, (352029/1000000)⟩⟩, ⟨.polynomial 33, [188, 183, 32], ⟨areaIndex (2,1,9), true, (163179/500000)⟩⟩, ⟨.polynomial 69, [27, 178, 32], ⟨areaIndex (3,4,1), true, (430049/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,4,1), true, (430049/1000000)⟩, ⟨areaIndex (2,1,9), true, (163179/500000)⟩, ⟨areaIndex (2,1,7), true, (352029/1000000)⟩, ⟨areaIndex (2,4,5), true, (15607/50000)⟩, ⟨areaIndex (0,4,5), true, (319583/1000000)⟩, ⟨areaIndex (0,3,8), true, (5274/15625)⟩, ⟨areaIndex (0,3,7), true, (358651/1000000)⟩, ⟨areaIndex (0,3,4), true, (365811/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [32, 179, 35], ⟨areaIndex (3,5,1), true, (45027/100000)⟩⟩, ⟨.polynomial 35, [180, 28, 10], ⟨areaIndex (3,1,7), true, (40297/100000)⟩⟩, ⟨.polynomial 36, [181, 33, 62], ⟨areaIndex (3,1,8), true, (344291/1000000)⟩⟩, ⟨.polynomial 37, [182, 56, 37], ⟨areaIndex (3,1,9), true, (326831/1000000)⟩⟩, ⟨.polynomial 38, [178, 58, 24], ⟨areaIndex (4,5,1), true, (64523/200000)⟩⟩, ⟨.polynomial 40, [205, 37, 202, 51, 23], ⟨areaIndex (2,3,5), true, (54317/500000)⟩⟩, ⟨.polynomial 41, [52, 3, 188, 5, 44], ⟨areaIndex (3,5,8), true, (55419/250000)⟩⟩, ⟨.polynomial 42, [0, 3, 78, 4, 44], ⟨areaIndex (3,8,9), true, (117841/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,8,9), true, (117841/500000)⟩, ⟨areaIndex (3,5,8), true, (55419/250000)⟩, ⟨areaIndex (2,3,5), true, (54317/500000)⟩, ⟨areaIndex (4,5,1), true, (64523/200000)⟩, ⟨areaIndex (3,1,9), true, (326831/1000000)⟩, ⟨areaIndex (3,1,8), true, (344291/1000000)⟩, ⟨areaIndex (3,1,7), true, (40297/100000)⟩, ⟨areaIndex (3,5,1), true, (45027/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [8, 177, 190, 62, 30], ⟨areaIndex (4,1,8), true, (12997/100000)⟩⟩, ⟨.polynomial 43, [13, 175, 217, 181, 156], ⟨areaIndex (0,5,9), true, (24179/250000)⟩⟩, ⟨.polynomial 7, [9, 184, 190, 5, 46], ⟨areaIndex (5,1,7), true, (125971/1000000)⟩⟩, ⟨.polynomial 8, [57, 177, 10, 183, 158], ⟨areaIndex (3,5,9), true, (134661/500000)⟩⟩, ⟨.polynomial 44, [220, 45, 218, 7, 27], ⟨areaIndex (0,4,1), true, (11011/100000)⟩⟩, ⟨.polynomial 45, [13, 179, 9, 8, 50], ⟨areaIndex (4,1,9), true, (53159/250000)⟩⟩, ⟨.polynomial 70, [11, 33, 10, 22, 35], ⟨areaIndex (1,8,9), true, (43517/250000)⟩⟩, ⟨.polynomial 71, [206, 69, 17, 189, 110], ⟨areaIndex (2,4,7), true, (127469/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,4,7), true, (127469/1000000)⟩, ⟨areaIndex (1,8,9), true, (43517/250000)⟩, ⟨areaIndex (4,1,9), true, (53159/250000)⟩, ⟨areaIndex (0,4,1), true, (11011/100000)⟩, ⟨areaIndex (3,5,9), true, (134661/500000)⟩, ⟨areaIndex (5,1,7), true, (125971/1000000)⟩, ⟨areaIndex (0,5,9), true, (24179/250000)⟩, ⟨areaIndex (4,1,8), true, (12997/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [196, 70, 14, 190, 111], ⟨areaIndex (3,4,7), true, (70801/500000)⟩⟩, ⟨.polynomial 10, [63, 223, 12, 232, 16, 226, 55], ⟨areaIndex (0,5,6), true, (148981/1000000)⟩⟩, ⟨.polynomial 72, [37, 233, 74, 224, 14, 29, 39], ⟨areaIndex (0,6,9), true, (15167/125000)⟩⟩, ⟨.polynomial 49, [65, 209, 14, 216, 19, 82, 56], ⟨areaIndex (2,4,6), true, (161897/1000000)⟩⟩, ⟨.polynomial 12, [15, 205, 186, 0, 192, 210, 62], ⟨areaIndex (2,5,6), true, (32537/250000)⟩⟩, ⟨.polynomial 50, [67, 68, 16, 216, 20, 213, 59], ⟨areaIndex (2,5,8), true, (48809/200000)⟩⟩, ⟨.polynomial 51, [188, 217, 18, 0, 10, 69, 59], ⟨areaIndex (2,8,9), true, (49279/200000)⟩⟩, ⟨.polynomial 52, [229, 0, 225, 24, 227, 208, 182], ⟨areaIndex (1,6,8), true, (107569/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (1,6,8), true, (107569/1000000)⟩, ⟨areaIndex (2,8,9), true, (49279/200000)⟩, ⟨areaIndex (2,5,8), true, (48809/200000)⟩, ⟨areaIndex (2,5,6), true, (32537/250000)⟩, ⟨areaIndex (2,4,6), true, (161897/1000000)⟩, ⟨areaIndex (0,6,9), true, (15167/125000)⟩, ⟨areaIndex (0,5,6), true, (148981/1000000)⟩, ⟨areaIndex (3,4,7), true, (70801/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 15, [27, 203, 50, 222, 3, 24, 61], ⟨areaIndex (2,4,6), true, (41023/250000)⟩⟩, ⟨.polynomial 54, [4, 22, 55, 223, 3, 204, 62], ⟨areaIndex (2,6,8), true, (64591/500000)⟩⟩, ⟨.polynomial 55, [192, 9, 12, 206, 198, 24, 173], ⟨areaIndex (3,7,9), true, (126283/500000)⟩⟩, ⟨.polynomial 16, [244, 195, 17, 10, 78, 201, 72], ⟨areaIndex (0,4,7), true, (12621/100000)⟩⟩, ⟨.polynomial 17, [27, 196, 194, 11, 24, 202, 73], ⟨areaIndex (4,1,7), true, (133713/1000000)⟩⟩, ⟨.polynomial 73, [195, 60, 25, 59, 17, 5, 66], ⟨areaIndex (6,8,9), true, (170097/1000000)⟩⟩, ⟨.polynomial 74, [252, 0, 225, 11, 35, 215, 190], ⟨areaIndex (3,6,9), true, (50813/500000)⟩⟩, ⟨.polynomial 57, [47, 13, 10], ⟨areaIndex (0,2,5), true, (205763/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,2,5), true, (205763/500000)⟩, ⟨areaIndex (3,6,9), true, (50813/500000)⟩, ⟨areaIndex (6,8,9), true, (170097/1000000)⟩, ⟨areaIndex (4,1,7), true, (133713/1000000)⟩, ⟨areaIndex (0,4,7), true, (12621/100000)⟩, ⟨areaIndex (3,7,9), true, (126283/500000)⟩, ⟨areaIndex (2,6,8), true, (64591/500000)⟩, ⟨areaIndex (2,4,6), true, (41023/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 75, [247, 14, 64], ⟨areaIndex (0,3,5), true, (53457/125000)⟩⟩, ⟨.polynomial 20, [17, 224, 207], ⟨areaIndex (2,4,5), true, (313469/1000000)⟩⟩, ⟨.polynomial 59, [13, 224, 69], ⟨areaIndex (2,5,1), true, (394743/1000000)⟩⟩, ⟨.polynomial 60, [225, 9, 11], ⟨areaIndex (2,1,8), true, (329751/1000000)⟩⟩, ⟨.polynomial 21, [19, 216, 210], ⟨areaIndex (3,4,5), true, (163801/500000)⟩⟩, ⟨.polynomial 61, [74, 25, 153], ⟨areaIndex (3,1,9), false, (663639/1000000)⟩⟩, ⟨.polynomial 61, [75, 34, 154], ⟨areaIndex (3,5,9), false, (60613/100000)⟩⟩, ⟨.polynomial 22, [213, 10, 28], ⟨areaIndex (4,5,1), true, (88171/250000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,5,1), true, (88171/250000)⟩, ⟨areaIndex (3,5,9), false, (60613/100000)⟩, ⟨areaIndex (3,1,9), false, (663639/1000000)⟩, ⟨areaIndex (3,4,5), true, (163801/500000)⟩, ⟨areaIndex (2,1,8), true, (329751/1000000)⟩, ⟨areaIndex (2,5,1), true, (394743/1000000)⟩, ⟨areaIndex (2,4,5), true, (313469/1000000)⟩, ⟨areaIndex (0,3,5), true, (53457/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 24, [0], ⟨areaIndex (3,4,1), false, (161829/250000)⟩⟩, ⟨.polynomial 24, [41], ⟨areaIndex (4,5,1), false, (569951/1000000)⟩⟩, ⟨.polynomial 25, [5], ⟨areaIndex (3,5,1), false, (336199/500000)⟩⟩, ⟨.polynomial 25, [42], ⟨areaIndex (3,4,5), false, (54973/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [206, 19, 253, 60, 252, 9, 4], ⟨areaIndex (5,1,6), true, (183497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [206, 24, 27, 61, 52, 245, 8], ⟨areaIndex (3,4,6), true, (189473/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [206, 20, 248, 62, 33, 239, 37], ⟨areaIndex (4,1,6), true, (82731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [207, 21, 249, 63, 250, 48, 32], ⟨areaIndex (1,6,9), true, (18669/125000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,6,9), true, (18669/125000)⟩, ⟨areaIndex (4,1,6), true, (82731/500000)⟩, ⟨areaIndex (3,4,6), true, (189473/1000000)⟩, ⟨areaIndex (5,1,6), true, (183497/1000000)⟩, ⟨areaIndex (3,4,5), false, (54973/100000)⟩, ⟨areaIndex (3,5,1), false, (336199/500000)⟩, ⟨areaIndex (4,5,1), false, (569951/1000000)⟩, ⟨areaIndex (3,4,1), false, (161829/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [207, 233, 29, 64, 15, 42, 36], ⟨areaIndex (3,5,6), true, (98571/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [208, 234, 30, 65, 55, 62, 22], ⟨areaIndex (3,6,7), true, (173441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [209, 235, 31, 66, 55, 245, 42], ⟨areaIndex (3,6,8), true, (165331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [208, 0, 253, 266, 23, 34, 220], ⟨areaIndex (4,6,7), true, (13799/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [8, 226, 232, 35, 249, 27, 31], ⟨areaIndex (2,6,7), true, (22919/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [9, 227, 233, 36, 9], ⟨areaIndex (3,4,7), false, (36373/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [10, 228, 234, 37, 54, 12], ⟨areaIndex (4,1,7), false, (304357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [11, 229, 235, 38, 54, 15], ⟨areaIndex (5,1,7), true, (67919/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,1,7), true, (67919/500000)⟩, ⟨areaIndex (4,1,7), false, (304357/1000000)⟩, ⟨areaIndex (3,4,7), false, (36373/100000)⟩, ⟨areaIndex (2,6,7), true, (22919/200000)⟩, ⟨areaIndex (4,6,7), true, (13799/125000)⟩, ⟨areaIndex (3,6,8), true, (165331/1000000)⟩, ⟨areaIndex (3,6,7), true, (173441/1000000)⟩, ⟨areaIndex (3,5,6), true, (98571/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 9, 235, 10, 15], ⟨areaIndex (3,4,6), false, (194427/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [16, 10, 236, 11, 13, 15], ⟨areaIndex (4,5,6), false, (241449/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 13, 237, 9, 280, 26, 279], ⟨areaIndex (0,2,6), true, (27411/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [16, 14, 238, 10, 16], ⟨areaIndex (5,1,6), false, (23891/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [22, 12, 29, 239, 240, 4, 225], ⟨areaIndex (5,6,7), true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [19, 5, 32, 235, 261, 55, 259], ⟨areaIndex (2,3,7), true, (96667/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [20, 6, 33, 236, 28, 255], ⟨areaIndex (2,4,7), true, (71397/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [21, 7, 34, 237, 26, 63], ⟨areaIndex (3,4,7), true, (36757/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,4,7), true, (36757/250000)⟩, ⟨areaIndex (2,4,7), true, (71397/500000)⟩, ⟨areaIndex (2,3,7), true, (96667/1000000)⟩, ⟨areaIndex (5,6,7), true, (99559/1000000)⟩, ⟨areaIndex (5,1,6), false, (23891/62500)⟩, ⟨areaIndex (0,2,6), true, (27411/200000)⟩, ⟨areaIndex (4,5,6), false, (241449/500000)⟩, ⟨areaIndex (3,4,6), false, (194427/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [209, 229, 232, 238, 273, 46, 45], ⟨areaIndex (0,6,7), true, (109289/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [210, 230, 233, 239, 23, 231], ⟨areaIndex (5,1,7), false, (165879/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [211, 231, 234, 240, 19, 21, 18], ⟨areaIndex (1,6,7), true, (159061/1000000)⟩⟩, ⟨.polynomial 66, [282, 276, 21], ⟨areaIndex (0,3,4), true, (375473/1000000)⟩⟩, ⟨.polynomial 67, [283, 3, 18], ⟨areaIndex (0,3,7), true, (37573/100000)⟩⟩, ⟨.polynomial 30, [284, 271, 18], ⟨areaIndex (0,3,8), true, (351331/1000000)⟩⟩, ⟨.polynomial 32, [7, 261, 244], ⟨areaIndex (2,4,5), true, (164397/500000)⟩⟩, ⟨.polynomial 68, [261, 18, 4], ⟨areaIndex (2,1,7), true, (5729/15625)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,1,7), true, (5729/15625)⟩, ⟨areaIndex (2,4,5), true, (164397/500000)⟩, ⟨areaIndex (0,3,8), true, (351331/1000000)⟩, ⟨areaIndex (0,3,7), true, (37573/100000)⟩, ⟨areaIndex (0,3,4), true, (375473/1000000)⟩, ⟨areaIndex (1,6,7), true, (159061/1000000)⟩, ⟨areaIndex (5,1,7), false, (165879/500000)⟩, ⟨areaIndex (0,6,7), true, (109289/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 33, [262, 257, 24], ⟨areaIndex (2,1,9), true, (41919/125000)⟩⟩, ⟨.polynomial 0, [9, 253, 247], ⟨areaIndex (3,4,5), true, (83257/250000)⟩⟩, ⟨.polynomial 69, [28, 253, 27], ⟨areaIndex (3,4,1), true, (89587/200000)⟩⟩, ⟨.polynomial 34, [26, 254, 30], ⟨areaIndex (3,5,1), true, (473639/1000000)⟩⟩, ⟨.polynomial 35, [255, 26, 9], ⟨areaIndex (3,1,7), true, (212751/500000)⟩⟩, ⟨.polynomial 36, [256, 26, 53], ⟨areaIndex (3,1,8), true, (3659/10000)⟩⟩, ⟨.polynomial 37, [257, 47, 30], ⟨areaIndex (3,1,9), true, (171989/500000)⟩⟩, ⟨.polynomial 38, [253, 50, 23], ⟨areaIndex (4,5,1), true, (362551/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,5,1), true, (362551/1000000)⟩, ⟨areaIndex (3,1,9), true, (171989/500000)⟩, ⟨areaIndex (3,1,8), true, (3659/10000)⟩, ⟨areaIndex (3,1,7), true, (212751/500000)⟩, ⟨areaIndex (3,5,1), true, (473639/1000000)⟩, ⟨areaIndex (3,4,1), true, (89587/200000)⟩, ⟨areaIndex (3,4,5), true, (83257/250000)⟩, ⟨areaIndex (2,1,9), true, (41919/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 39, [254, 28, 19], ⟨areaIndex (4,5,6), true, (302951/1000000)⟩⟩, ⟨.polynomial 40, [281, 32, 278, 7, 24], ⟨areaIndex (2,3,5), true, (126797/1000000)⟩⟩, ⟨.polynomial 41, [8, 4, 264, 6, 41], ⟨areaIndex (3,5,8), true, (128147/500000)⟩⟩, ⟨.polynomial 42, [0, 4, 71, 5, 40], ⟨areaIndex (3,8,9), true, (277669/1000000)⟩⟩, ⟨.polynomial 76, [16, 253, 56, 266, 30], ⟨areaIndex (0,4,8), true, (8017/62500)⟩⟩, ⟨.polynomial 2, [14, 56, 278, 259, 43], ⟨areaIndex (2,4,7), true, (146389/1000000)⟩⟩, ⟨.polynomial 5, [11, 255, 268, 57, 32], ⟨areaIndex (4,1,8), true, (74359/500000)⟩⟩, ⟨.polynomial 8, [13, 253, 11, 259, 45], ⟨areaIndex (3,5,9), true, (143097/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,5,9), true, (143097/500000)⟩, ⟨areaIndex (4,1,8), true, (74359/500000)⟩, ⟨areaIndex (2,4,7), true, (146389/1000000)⟩, ⟨areaIndex (0,4,8), true, (8017/62500)⟩, ⟨areaIndex (3,8,9), true, (277669/1000000)⟩, ⟨areaIndex (3,5,8), true, (128147/500000)⟩, ⟨areaIndex (2,3,5), true, (126797/1000000)⟩, ⟨areaIndex (4,5,6), true, (302951/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 77, [268, 260, 0, 262, 44], ⟨areaIndex (5,7,9), true, (1494/15625)⟩⟩, ⟨.polynomial 44, [297, 42, 295, 9, 29], ⟨areaIndex (0,4,1), true, (128461/1000000)⟩⟩, ⟨.polynomial 78, [14, 3, 12, 10, 49], ⟨areaIndex (5,1,8), true, (313751/1000000)⟩⟩, ⟨.polynomial 45, [16, 257, 12, 11, 48], ⟨areaIndex (4,1,9), true, (3866/15625)⟩⟩, ⟨.polynomial 46, [14, 0, 13, 5, 51], ⟨areaIndex (1,8,9), true, (43777/200000)⟩⟩, ⟨.polynomial 47, [273, 64, 16, 267, 27], ⟨areaIndex (3,4,7), true, (156761/1000000)⟩⟩, ⟨.polynomial 47, [274, 65, 17, 268, 40], ⟨areaIndex (5,1,7), true, (71491/500000)⟩⟩, ⟨.polynomial 10, [21, 301, 15, 310, 19, 304, 54], ⟨areaIndex (0,5,6), true, (167981/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,5,6), true, (167981/1000000)⟩, ⟨areaIndex (5,1,7), true, (71491/500000)⟩, ⟨areaIndex (3,4,7), true, (156761/1000000)⟩, ⟨areaIndex (1,8,9), true, (43777/200000)⟩, ⟨areaIndex (4,1,9), true, (3866/15625)⟩, ⟨areaIndex (5,1,8), true, (313751/1000000)⟩, ⟨areaIndex (0,4,1), true, (128461/1000000)⟩, ⟨areaIndex (5,7,9), true, (1494/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 79, [22, 298, 269, 311, 278, 0, 246], ⟨areaIndex (0,4,6), true, (95977/1000000)⟩⟩, ⟨.polynomial 48, [263, 312, 18, 1, 9, 303, 54], ⟨areaIndex (0,6,9), true, (6919/50000)⟩⟩, ⟨.polynomial 49, [24, 288, 18, 295, 23, 77, 55], ⟨areaIndex (2,4,6), true, (182907/1000000)⟩⟩, ⟨.polynomial 80, [8, 296, 21, 78, 16, 289, 56], ⟨areaIndex (2,6,8), true, (74833/500000)⟩⟩, ⟨.polynomial 12, [20, 285, 266, 1, 272, 290, 142], ⟨areaIndex (2,5,6), true, (140537/1000000)⟩⟩, ⟨.polynomial 81, [267, 15, 9, 292, 273, 29, 59], ⟨areaIndex (2,7,9), true, (243743/1000000)⟩⟩, ⟨.polynomial 50, [28, 66, 22, 297, 26, 294, 61], ⟨areaIndex (2,5,8), true, (36223/125000)⟩⟩, ⟨.polynomial 51, [269, 298, 24, 0, 15, 67, 60], ⟨areaIndex (2,8,9), true, (301459/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,8,9), true, (301459/1000000)⟩, ⟨areaIndex (2,5,8), true, (36223/125000)⟩, ⟨areaIndex (2,7,9), true, (243743/1000000)⟩, ⟨areaIndex (2,5,6), true, (140537/1000000)⟩, ⟨areaIndex (2,6,8), true, (74833/500000)⟩, ⟨areaIndex (2,4,6), true, (182907/1000000)⟩, ⟨areaIndex (0,6,9), true, (6919/50000)⟩, ⟨areaIndex (0,4,6), true, (95977/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 52, [310, 0, 306, 31, 308, 289, 263], ⟨areaIndex (1,6,8), true, (117919/1000000)⟩⟩, ⟨.polynomial 55, [271, 11, 13, 285, 277, 28, 63], ⟨areaIndex (3,7,9), true, (274241/1000000)⟩⟩, ⟨.polynomial 17, [30, 274, 272, 12, 27, 280, 51], ⟨areaIndex (3,5,9), true, (297733/1000000)⟩⟩, ⟨.polynomial 17, [31, 275, 273, 13, 28, 281, 68], ⟨areaIndex (4,1,7), true, (149501/1000000)⟩⟩, ⟨.polynomial 82, [21, 59, 30, 27, 290, 63, 67], ⟨areaIndex (5,6,8), true, (2429/10000)⟩⟩, ⟨.polynomial 73, [275, 58, 30, 0, 2, 4, 66], ⟨areaIndex (6,8,9), true, (9967/50000)⟩⟩, ⟨.polynomial 74, [332, 0, 305, 12, 40, 295, 270], ⟨areaIndex (3,6,9), true, (111333/1000000)⟩⟩, ⟨.polynomial 83, [52, 14, 12], ⟨areaIndex (0,2,4), true, (415939/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,2,4), true, (415939/1000000)⟩, ⟨areaIndex (3,6,9), true, (111333/1000000)⟩, ⟨areaIndex (6,8,9), true, (9967/50000)⟩, ⟨areaIndex (5,6,8), true, (2429/10000)⟩, ⟨areaIndex (4,1,7), true, (149501/1000000)⟩, ⟨areaIndex (3,5,9), true, (297733/1000000)⟩, ⟨areaIndex (3,7,9), true, (274241/1000000)⟩, ⟨areaIndex (1,6,8), true, (117919/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 57, [53, 16, 11], ⟨areaIndex (0,2,5), true, (445573/1000000)⟩⟩, ⟨.polynomial 84, [54, 15, 298], ⟨areaIndex (0,2,9), true, (73687/200000)⟩⟩, ⟨.polynomial 85, [329, 17, 68], ⟨areaIndex (0,3,4), true, (7569/20000)⟩⟩, ⟨.polynomial 75, [330, 19, 66], ⟨areaIndex (0,3,5), true, (458123/1000000)⟩⟩, ⟨.polynomial 86, [17, 306, 69], ⟨areaIndex (2,4,1), true, (441369/1000000)⟩⟩, ⟨.polynomial 21, [23, 297, 291], ⟨areaIndex (3,4,5), true, (342761/1000000)⟩⟩, ⟨.polynomial 61, [75, 11, 234], ⟨areaIndex (3,1,9), false, (124733/200000)⟩⟩, ⟨.polynomial 61, [76, 40, 235], ⟨areaIndex (3,5,9), false, (28871/50000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,5,9), false, (28871/50000)⟩, ⟨areaIndex (3,1,9), false, (124733/200000)⟩, ⟨areaIndex (3,4,5), true, (342761/1000000)⟩, ⟨areaIndex (2,4,1), true, (441369/1000000)⟩, ⟨areaIndex (0,3,5), true, (458123/1000000)⟩, ⟨areaIndex (0,3,4), true, (7569/20000)⟩, ⟨areaIndex (0,2,9), true, (73687/200000)⟩, ⟨areaIndex (0,2,5), true, (445573/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 22, [294, 12, 25], ⟨areaIndex (4,5,1), true, (385483/1000000)⟩⟩, ⟨.polynomial 87, [295, 289, 32], ⟨areaIndex (4,5,9), true, (17601/62500)⟩⟩, ⟨.polynomial 88, [1, 64], ⟨areaIndex (5,1,6), true, (203519/1000000)⟩⟩, ⟨.polynomial 24, [2], ⟨areaIndex (3,4,1), false, (614517/1000000)⟩⟩, ⟨.polynomial 24, [49], ⟨areaIndex (4,5,1), false, (110413/200000)⟩⟩, ⟨.polynomial 25, [7], ⟨areaIndex (3,5,1), false, (657239/1000000)⟩⟩, ⟨.polynomial 25, [50], ⟨areaIndex (3,4,5), false, (526361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [288, 26, 31, 68, 12, 327, 9], ⟨areaIndex (3,4,6), true, (200749/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,4,6), true, (200749/1000000)⟩, ⟨areaIndex (3,4,5), false, (526361/1000000)⟩, ⟨areaIndex (3,5,1), false, (657239/1000000)⟩, ⟨areaIndex (4,5,1), false, (110413/200000)⟩, ⟨areaIndex (3,4,1), false, (614517/1000000)⟩, ⟨areaIndex (5,1,6), true, (203519/1000000)⟩, ⟨areaIndex (4,5,9), true, (17601/62500)⟩, ⟨areaIndex (4,5,1), true, (385483/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 0,4, true⟩, [288, 28, 330, 69, 16, 43], ⟨areaIndex (0,4,6), true, (97749/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [289, 29, 331, 70, 39, 12, 42], ⟨areaIndex (4,1,6), true, (91921/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [290, 30, 332, 71, 333, 57, 37], ⟨areaIndex (1,6,9), true, (162133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [290, 316, 33, 72, 15, 49, 24], ⟨areaIndex (3,5,6), true, (221033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [291, 317, 34, 73, 63, 70, 26], ⟨areaIndex (3,6,7), true, (184039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [292, 318, 35, 74, 63, 328, 49], ⟨areaIndex (3,6,8), true, (22339/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [7, 308, 314, 40, 7], ⟨areaIndex (3,4,7), false, (340361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [8, 309, 315, 41, 60, 10], ⟨areaIndex (4,1,7), false, (277839/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (4,1,7), false, (277839/1000000)⟩, ⟨areaIndex (3,4,7), false, (340361/1000000)⟩, ⟨areaIndex (3,6,8), true, (22339/125000)⟩, ⟨areaIndex (3,6,7), true, (184039/1000000)⟩, ⟨areaIndex (3,5,6), true, (221033/1000000)⟩, ⟨areaIndex (1,6,9), true, (162133/1000000)⟩, ⟨areaIndex (4,1,6), true, (91921/500000)⟩, ⟨areaIndex (0,4,6), true, (97749/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [9, 310, 316, 42, 60, 15], ⟨areaIndex (5,1,7), true, (151793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [10, 311, 317, 43, 30, 15], ⟨areaIndex (5,7,9), true, (51181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [14, 8, 317, 10, 14], ⟨areaIndex (3,4,6), false, (13507/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [15, 9, 318, 11, 21, 13], ⟨areaIndex (3,5,6), false, (154639/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [16, 10, 319, 12, 13, 15], ⟨areaIndex (4,5,6), false, (460827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 18, 320, 9, 363, 28, 362], ⟨areaIndex (0,2,6), true, (142889/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [16, 19, 321, 10, 18, 21], ⟨areaIndex (4,1,6), false, (266351/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 20, 322, 11, 17], ⟨areaIndex (5,1,6), false, (171603/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (5,1,6), false, (171603/500000)⟩, ⟨areaIndex (4,1,6), false, (266351/1000000)⟩, ⟨areaIndex (0,2,6), true, (142889/1000000)⟩, ⟨areaIndex (4,5,6), false, (460827/1000000)⟩, ⟨areaIndex (3,5,6), false, (154639/500000)⟩, ⟨areaIndex (3,4,6), false, (13507/40000)⟩, ⟨areaIndex (5,7,9), true, (51181/500000)⟩, ⟨areaIndex (5,1,7), true, (151793/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,7, false⟩, [25, 13, 33, 323, 50, 36, 312], ⟨areaIndex (4,6,7), true, (59831/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [26, 14, 34, 324, 325, 8, 7], ⟨areaIndex (5,6,7), true, (104891/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [21, 9, 38, 320, 28, 71], ⟨areaIndex (3,4,7), true, (168279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, false⟩, [22, 10, 39, 321, 8, 7, 326], ⟨areaIndex (3,6,7), false, (51487/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,1, true⟩, [23, 11, 40, 322, 23], ⟨areaIndex (5,1,7), false, (77391/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, true⟩, [8, 3, 4, 323, 6, 5], ⟨areaIndex (1,6,7), false, (5129/20000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [295, 12, 318, 324, 38, 37, 36], ⟨areaIndex (0,2,7), true, (393439/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [296, 13, 319, 325, 22, 55, 53], ⟨areaIndex (0,6,7), true, (119167/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,6,7), true, (119167/1000000)⟩, ⟨areaIndex (0,2,7), true, (393439/1000000)⟩, ⟨areaIndex (1,6,7), false, (5129/20000)⟩, ⟨areaIndex (5,1,7), false, (77391/250000)⟩, ⟨areaIndex (3,6,7), false, (51487/200000)⟩, ⟨areaIndex (3,4,7), true, (168279/1000000)⟩, ⟨areaIndex (5,6,7), true, (104891/1000000)⟩, ⟨areaIndex (4,6,7), true, (59831/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [297, 14, 320, 326, 22, 29, 21], ⟨areaIndex (1,6,7), true, (34949/200000)⟩⟩, ⟨.polynomial 89, [11, 24, 54], ⟨areaIndex (0,2,4), true, (84709/200000)⟩⟩, ⟨.polynomial 0, [7, 334, 328], ⟨areaIndex (3,4,5), true, (354279/1000000)⟩⟩, ⟨.polynomial 69, [27, 334, 25], ⟨areaIndex (3,4,1), true, (477591/1000000)⟩⟩, ⟨.polynomial 34, [24, 335, 33], ⟨areaIndex (3,5,1), true, (32347/62500)⟩⟩, ⟨.polynomial 35, [336, 24, 4], ⟨areaIndex (3,1,7), true, (56473/125000)⟩⟩, ⟨.polynomial 36, [337, 24, 53], ⟨areaIndex (3,1,8), true, (389631/1000000)⟩⟩, ⟨.polynomial 37, [338, 48, 28], ⟨areaIndex (3,1,9), true, (183233/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,1,9), true, (183233/500000)⟩, ⟨areaIndex (3,1,8), true, (389631/1000000)⟩, ⟨areaIndex (3,1,7), true, (56473/125000)⟩, ⟨areaIndex (3,5,1), true, (32347/62500)⟩, ⟨areaIndex (3,4,1), true, (477591/1000000)⟩, ⟨areaIndex (3,4,5), true, (354279/1000000)⟩, ⟨areaIndex (0,2,4), true, (84709/200000)⟩, ⟨areaIndex (1,6,7), true, (34949/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 38, [334, 52, 23], ⟨areaIndex (4,5,1), true, (197147/500000)⟩⟩, ⟨.polynomial 90, [335, 329, 23], ⟨areaIndex (4,5,9), true, (144181/500000)⟩⟩, ⟨.polynomial 91, [8, 364, 20, 77, 322], ⟨areaIndex (0,4,6), true, (50139/500000)⟩⟩, ⟨.polynomial 92, [21, 61, 12, 348, 322], ⟨areaIndex (2,6,7), true, (124079/1000000)⟩⟩, ⟨.polynomial 40, [364, 32, 361, 9, 25], ⟨areaIndex (2,3,5), true, (9903/62500)⟩⟩, ⟨.polynomial 93, [10, 344, 9, 33, 39], ⟨areaIndex (3,4,6), true, (210747/1000000)⟩⟩, ⟨.polynomial 41, [11, 7, 348, 9, 42], ⟨areaIndex (3,5,8), true, (151477/500000)⟩⟩, ⟨.polynomial 94, [12, 7, 11, 60, 41], ⟨areaIndex (3,4,9), true, (413891/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,4,9), true, (413891/1000000)⟩, ⟨areaIndex (3,5,8), true, (151477/500000)⟩, ⟨areaIndex (3,4,6), true, (210747/1000000)⟩, ⟨areaIndex (2,3,5), true, (9903/62500)⟩, ⟨areaIndex (2,6,7), true, (124079/1000000)⟩, ⟨areaIndex (0,4,6), true, (50139/500000)⟩, ⟨areaIndex (4,5,9), true, (144181/500000)⟩, ⟨areaIndex (4,5,1), true, (197147/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 5, [12, 337, 350, 60, 33], ⟨areaIndex (4,1,8), true, (85673/500000)⟩⟩, ⟨.polynomial 44, [377, 39, 375, 8, 25], ⟨areaIndex (0,4,1), true, (156659/1000000)⟩⟩, ⟨.polynomial 78, [13, 1, 11, 9, 46], ⟨areaIndex (5,1,8), true, (394309/1000000)⟩⟩, ⟨.polynomial 45, [15, 337, 11, 10, 45], ⟨areaIndex (4,1,9), true, (287431/1000000)⟩⟩, ⟨.polynomial 95, [378, 39, 20, 351, 22], ⟨areaIndex (0,3,6), true, (21991/200000)⟩⟩, ⟨.polynomial 96, [370, 20, 9, 352, 25], ⟨areaIndex (2,1,6), true, (6747/62500)⟩⟩, ⟨.polynomial 47, [354, 66, 16, 348, 25], ⟨areaIndex (3,4,7), true, (180639/1000000)⟩⟩, ⟨.polynomial 47, [355, 67, 17, 349, 40], ⟨areaIndex (5,1,7), true, (82147/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (5,1,7), true, (82147/500000)⟩, ⟨areaIndex (3,4,7), true, (180639/1000000)⟩, ⟨areaIndex (2,1,6), true, (6747/62500)⟩, ⟨areaIndex (0,3,6), true, (21991/200000)⟩, ⟨areaIndex (4,1,9), true, (287431/1000000)⟩, ⟨areaIndex (5,1,8), true, (394309/1000000)⟩, ⟨areaIndex (0,4,1), true, (156659/1000000)⟩, ⟨areaIndex (4,1,8), true, (85673/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 10, [21, 382, 15, 3, 19, 13, 52], ⟨areaIndex (0,5,6), true, (208621/1000000)⟩⟩, ⟨.polynomial 79, [22, 379, 350, 4, 359, 0, 327], ⟨areaIndex (0,4,6), true, (27179/250000)⟩⟩, ⟨.polynomial 97, [6, 5, 18, 0, 10, 384, 54], ⟨areaIndex (0,6,9), true, (178899/1000000)⟩⟩, ⟨.polynomial 49, [24, 5, 18, 376, 23, 78, 53], ⟨areaIndex (2,4,6), true, (108053/500000)⟩⟩, ⟨.polynomial 80, [9, 377, 21, 79, 13, 6, 54], ⟨areaIndex (2,6,8), true, (18887/100000)⟩⟩, ⟨.polynomial 17, [24, 349, 347, 6, 21, 355, 45], ⟨areaIndex (3,5,9), true, (22273/62500)⟩⟩, ⟨.polynomial 17, [25, 350, 348, 7, 22, 356, 62], ⟨areaIndex (4,1,7), true, (6859/40000)⟩⟩, ⟨.polynomial 98, [28, 52, 21, 362, 1, 53, 39], ⟨areaIndex (3,4,9), true, (87279/200000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,4,9), true, (87279/200000)⟩, ⟨areaIndex (4,1,7), true, (6859/40000)⟩, ⟨areaIndex (3,5,9), true, (22273/62500)⟩, ⟨areaIndex (2,6,8), true, (18887/100000)⟩, ⟨areaIndex (2,4,6), true, (108053/500000)⟩, ⟨areaIndex (0,6,9), true, (178899/1000000)⟩, ⟨areaIndex (0,4,6), true, (27179/250000)⟩, ⟨areaIndex (0,5,6), true, (208621/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 85, [11, 6, 18], ⟨areaIndex (0,3,4), true, (214709/500000)⟩⟩, ⟨.polynomial 75, [12, 8, 53], ⟨areaIndex (0,3,5), true, (539609/1000000)⟩⟩, ⟨.polynomial 86, [6, 12, 56], ⟨areaIndex (2,4,1), true, (5079/10000)⟩⟩, ⟨.polynomial 21, [12, 367, 361], ⟨areaIndex (3,4,5), true, (366639/1000000)⟩⟩, ⟨.polynomial 22, [362, 5, 12], ⟨areaIndex (4,5,1), true, (428769/1000000)⟩⟩, ⟨.polynomial 24, [0], ⟨areaIndex (3,4,1), false, (571231/1000000)⟩⟩, ⟨.polynomial 25, [2], ⟨areaIndex (3,5,1), false, (633361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [351, 10, 393, 49, 21, 4, 22], ⟨areaIndex (4,1,6), true, (217057/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (4,1,6), true, (217057/1000000)⟩, ⟨areaIndex (3,5,1), false, (633361/1000000)⟩, ⟨areaIndex (3,4,1), false, (571231/1000000)⟩, ⟨areaIndex (4,5,1), true, (428769/1000000)⟩, ⟨areaIndex (3,4,5), true, (366639/1000000)⟩, ⟨areaIndex (2,4,1), true, (5079/10000)⟩, ⟨areaIndex (0,3,5), true, (539609/1000000)⟩, ⟨areaIndex (0,3,4), true, (214709/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [351, 377, 13, 50, 7, 392, 8], ⟨areaIndex (3,4,6), true, (46521/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [352, 378, 14, 51, 7, 28, 11], ⟨areaIndex (3,5,6), true, (16823/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [4, 2, 373, 1, 6, 3], ⟨areaIndex (3,5,6), false, (22989/100000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,5,6), false, (22989/100000)⟩, ⟨areaIndex (3,5,6), true, (16823/62500)⟩, ⟨areaIndex (3,4,6), true, (46521/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  exact false_of_endpoints (index := areaIndex (3,5,6))
    (l := 1) (u := 0) (low := (16823/62500)) (high := (22989/100000))
    hstate42 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmppmmp
