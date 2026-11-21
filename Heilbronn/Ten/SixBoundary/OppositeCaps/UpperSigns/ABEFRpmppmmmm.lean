module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmppm

/-! The scalar contradiction of the AB/EF route Rpmppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmppmmmm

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

def facts : List SFact := [Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf7 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (1,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (7,0,4) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb11 := (Bracket.fact (6,2,1) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb12 := (Bracket.fact (7,2,5) false) :: tb11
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
  have hf18 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (7,9,0) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (7,9,2) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (7,9,3) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,9,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 3) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (5,9,8)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (7,9,8) true
    change 0 < sarea (W 7) (W 9) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (7,9,8) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (1,8,9), false, (69/100)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (4,5,8), false, (1329069793/2761000000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,8,9), false, (69/100)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,8), false, (31657/55000)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (5,8,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,8,9), true, (279/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,8), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,8), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,9), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,3,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 4 1 5 7 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 1 9 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 6 9 0 2 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,2,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,3,7,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,0,4,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 2 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 2 9 0 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.six 5 7 0 3 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 5 7 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 6 9 0 2 3 4
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.affine (3,4,5,8)
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨0,2,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨4,5,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,3,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨1,0,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C100

namespace C101
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.six 0 6 2 1 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C104

namespace C105
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.six 2 9 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C106

namespace C107
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C110

namespace C111
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts false).getD []]
end C111

namespace C112
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C114

namespace C115
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨2,0,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨5,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨1,0,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨1,3,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨7,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨7,5,1,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C146

namespace C147
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C147

namespace C148
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C148

namespace C149
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C149

namespace C150
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C150

namespace C151
def rel : Relation := Relation.six 0 6 3 1 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C151

namespace C152
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C152

namespace C153
def rel : Relation := Relation.six 0 8 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C153

namespace C154
def rel : Relation := Relation.six 0 8 3 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C154

namespace C155
def rel : Relation := Relation.six 0 8 4 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C155

namespace C156
def rel : Relation := Relation.six 0 9 4 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C156

namespace C157
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C157

namespace C158
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C158

namespace C159
def rel : Relation := Relation.six 2 6 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C159

namespace C160
def rel : Relation := Relation.six 2 6 5 1 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C160

namespace C161
def rel : Relation := Relation.six 2 7 3 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C161

namespace C162
def rel : Relation := Relation.six 2 8 3 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C162

namespace C163
def rel : Relation := Relation.six 2 8 3 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C163

namespace C164
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C164

namespace C165
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C165

namespace C166
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C166

namespace C167
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C167

namespace C168
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C168

namespace C169
def rel : Relation := Relation.six 2 9 3 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C169

namespace C170
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C170

namespace C171
def rel : Relation := Relation.six 2 9 3 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C171

namespace C172
def rel : Relation := Relation.six 2 9 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C172

namespace C173
def rel : Relation := Relation.six 2 9 3 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C173

namespace C174
def rel : Relation := Relation.six 2 9 3 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C174

namespace C175
def rel : Relation := Relation.six 2 9 4 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C175

namespace C176
def rel : Relation := Relation.six 2 9 4 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C176

namespace C177
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C177

namespace C178
def rel : Relation := Relation.six 3 4 5 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C178

namespace C179
def rel : Relation := Relation.six 3 5 0 2 4 9
def clause : Clause := [(rel.index facts false).getD []]
end C179

namespace C180
def rel : Relation := Relation.six 3 5 0 2 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C180

namespace C181
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C181

namespace C182
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C182

namespace C183
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C183

namespace C184
def rel : Relation := Relation.six 3 1 4 7 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C184

namespace C185
def rel : Relation := Relation.six 3 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C185

namespace C186
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C186

namespace C187
def rel : Relation := Relation.six 3 6 2 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C187

namespace C188
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C188

namespace C189
def rel : Relation := Relation.six 3 6 4 1 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C189

namespace C190
def rel : Relation := Relation.six 3 6 5 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C190

namespace C191
def rel : Relation := Relation.six 3 6 5 1 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C191

namespace C192
def rel : Relation := Relation.six 3 7 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C192

namespace C193
def rel : Relation := Relation.six 3 7 5 1 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C193

namespace C194
def rel : Relation := Relation.six 3 7 1 6 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C194

namespace C195
def rel : Relation := Relation.six 3 8 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C195

namespace C196
def rel : Relation := Relation.six 3 9 0 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C196

namespace C197
def rel : Relation := Relation.six 4 1 0 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C197

namespace C198
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C198

namespace C199
def rel : Relation := Relation.six 4 1 2 3 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C199

namespace C200
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C200

namespace C201
def rel : Relation := Relation.six 4 9 2 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C201

namespace C202
def rel : Relation := Relation.six 5 6 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C202

namespace C203
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [(rel.index facts false).getD []]
end C203

namespace C204
def rel : Relation := Relation.six 5 7 0 2 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C204

namespace C205
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C205

namespace C206
def rel : Relation := Relation.six 5 7 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C206

namespace C207
def rel : Relation := Relation.six 5 7 0 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C207

namespace C208
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C208

namespace C209
def rel : Relation := Relation.six 5 7 2 3 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C209

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause, C209.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel false (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel true (by decide) (by decide +kernel),
    equation_clause hs C109.rel true (by decide) (by decide +kernel),
    equation_clause hs C110.rel false (by decide) (by decide +kernel),
    equation_clause hs C111.rel false (by decide) (by decide +kernel),
    equation_clause hs C112.rel true (by decide) (by decide +kernel),
    equation_clause hs C113.rel true (by decide) (by decide +kernel),
    equation_clause hs C114.rel false (by decide) (by decide +kernel),
    equation_clause hs C115.rel true (by decide) (by decide +kernel),
    equation_clause hs C116.rel true (by decide) (by decide +kernel),
    equation_clause hs C117.rel false (by decide) (by decide +kernel),
    equation_clause hs C118.rel true (by decide) (by decide +kernel),
    equation_clause hs C119.rel false (by decide) (by decide +kernel),
    equation_clause hs C120.rel true (by decide) (by decide +kernel),
    equation_clause hs C121.rel false (by decide) (by decide +kernel),
    equation_clause hs C122.rel true (by decide) (by decide +kernel),
    equation_clause hs C123.rel false (by decide) (by decide +kernel),
    equation_clause hs C124.rel false (by decide) (by decide +kernel),
    equation_clause hs C125.rel false (by decide) (by decide +kernel),
    equation_clause hs C126.rel false (by decide) (by decide +kernel),
    equation_clause hs C127.rel true (by decide) (by decide +kernel),
    equation_clause hs C128.rel false (by decide) (by decide +kernel),
    equation_clause hs C129.rel true (by decide) (by decide +kernel),
    equation_clause hs C130.rel true (by decide) (by decide +kernel),
    equation_clause hs C131.rel false (by decide) (by decide +kernel),
    equation_clause hs C132.rel false (by decide) (by decide +kernel),
    equation_clause hs C133.rel true (by decide) (by decide +kernel),
    equation_clause hs C134.rel false (by decide) (by decide +kernel),
    equation_clause hs C135.rel false (by decide) (by decide +kernel),
    equation_clause hs C136.rel true (by decide) (by decide +kernel),
    equation_clause hs C137.rel false (by decide) (by decide +kernel),
    equation_clause hs C138.rel false (by decide) (by decide +kernel),
    equation_clause hs C139.rel true (by decide) (by decide +kernel),
    equation_clause hs C140.rel true (by decide) (by decide +kernel),
    equation_clause hs C141.rel false (by decide) (by decide +kernel),
    equation_clause hs C142.rel true (by decide) (by decide +kernel),
    equation_clause hs C143.rel false (by decide) (by decide +kernel),
    equation_clause hs C144.rel false (by decide) (by decide +kernel),
    equation_clause hs C145.rel false (by decide) (by decide +kernel),
    equation_clause hs C146.rel true (by decide) (by decide +kernel),
    equation_clause hs C147.rel true (by decide) (by decide +kernel),
    equation_clause hs C148.rel true (by decide) (by decide +kernel),
    equation_clause hs C149.rel false (by decide) (by decide +kernel),
    equation_clause hs C150.rel true (by decide) (by decide +kernel),
    equation_clause hs C151.rel false (by decide) (by decide +kernel),
    equation_clause hs C152.rel true (by decide) (by decide +kernel),
    equation_clause hs C153.rel true (by decide) (by decide +kernel),
    equation_clause hs C154.rel true (by decide) (by decide +kernel),
    equation_clause hs C155.rel true (by decide) (by decide +kernel),
    equation_clause hs C156.rel true (by decide) (by decide +kernel),
    equation_clause hs C157.rel true (by decide) (by decide +kernel),
    equation_clause hs C158.rel false (by decide) (by decide +kernel),
    equation_clause hs C159.rel false (by decide) (by decide +kernel),
    equation_clause hs C160.rel true (by decide) (by decide +kernel),
    equation_clause hs C161.rel true (by decide) (by decide +kernel),
    equation_clause hs C162.rel false (by decide) (by decide +kernel),
    equation_clause hs C163.rel true (by decide) (by decide +kernel),
    equation_clause hs C164.rel false (by decide) (by decide +kernel),
    equation_clause hs C165.rel true (by decide) (by decide +kernel),
    equation_clause hs C166.rel true (by decide) (by decide +kernel),
    equation_clause hs C167.rel false (by decide) (by decide +kernel),
    equation_clause hs C168.rel false (by decide) (by decide +kernel),
    equation_clause hs C169.rel false (by decide) (by decide +kernel),
    equation_clause hs C170.rel false (by decide) (by decide +kernel),
    equation_clause hs C171.rel false (by decide) (by decide +kernel),
    equation_clause hs C172.rel false (by decide) (by decide +kernel),
    equation_clause hs C173.rel false (by decide) (by decide +kernel),
    equation_clause hs C174.rel false (by decide) (by decide +kernel),
    equation_clause hs C175.rel true (by decide) (by decide +kernel),
    equation_clause hs C176.rel true (by decide) (by decide +kernel),
    equation_clause hs C177.rel true (by decide) (by decide +kernel),
    equation_clause hs C178.rel true (by decide) (by decide +kernel),
    equation_clause hs C179.rel false (by decide) (by decide +kernel),
    equation_clause hs C180.rel false (by decide) (by decide +kernel),
    equation_clause hs C181.rel false (by decide) (by decide +kernel),
    equation_clause hs C182.rel false (by decide) (by decide +kernel),
    equation_clause hs C183.rel false (by decide) (by decide +kernel),
    equation_clause hs C184.rel true (by decide) (by decide +kernel),
    equation_clause hs C185.rel true (by decide) (by decide +kernel),
    equation_clause hs C186.rel false (by decide) (by decide +kernel),
    equation_clause hs C187.rel true (by decide) (by decide +kernel),
    equation_clause hs C188.rel true (by decide) (by decide +kernel),
    equation_clause hs C189.rel true (by decide) (by decide +kernel),
    equation_clause hs C190.rel true (by decide) (by decide +kernel),
    equation_clause hs C191.rel true (by decide) (by decide +kernel),
    equation_clause hs C192.rel false (by decide) (by decide +kernel),
    equation_clause hs C193.rel true (by decide) (by decide +kernel),
    equation_clause hs C194.rel false (by decide) (by decide +kernel),
    equation_clause hs C195.rel true (by decide) (by decide +kernel),
    equation_clause hs C196.rel false (by decide) (by decide +kernel),
    equation_clause hs C197.rel true (by decide) (by decide +kernel),
    equation_clause hs C198.rel true (by decide) (by decide +kernel),
    equation_clause hs C199.rel false (by decide) (by decide +kernel),
    equation_clause hs C200.rel false (by decide) (by decide +kernel),
    equation_clause hs C201.rel true (by decide) (by decide +kernel),
    equation_clause hs C202.rel false (by decide) (by decide +kernel),
    equation_clause hs C203.rel false (by decide) (by decide +kernel),
    equation_clause hs C204.rel true (by decide) (by decide +kernel),
    equation_clause hs C205.rel true (by decide) (by decide +kernel),
    equation_clause hs C206.rel true (by decide) (by decide +kernel),
    equation_clause hs C207.rel true (by decide) (by decide +kernel),
    equation_clause hs C208.rel true (by decide) (by decide +kernel),
    equation_clause hs C209.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 51, 46], ⟨areaIndex (1,6,9), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [5, 34, 31], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 2, [3, 32, 28], ⟨areaIndex (1,7,9), false, (194791/500000)⟩⟩, ⟨.polynomial 3, [82, 46, 79, 48, 19], ⟨areaIndex (3,5,8), true, (17471/125000)⟩⟩, ⟨.polynomial 4, [84, 36, 78, 47, 15], ⟨areaIndex (0,4,8), true, (90159/500000)⟩⟩, ⟨.polynomial 5, [63, 35, 62, 38, 9], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 6, [51, 36, 50, 39, 10], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 7, [51, 39, 50, 41, 18], ⟨areaIndex (4,1,8), true, (125403/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,1,8), true, (125403/500000)⟩, ⟨areaIndex (3,4,7), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (0,4,8), true, (90159/500000)⟩, ⟨areaIndex (3,5,8), true, (17471/125000)⟩, ⟨areaIndex (1,7,9), false, (194791/500000)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩, ⟨areaIndex (1,6,9), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 41, 48, 42, 19], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 9, [50, 41, 5, 43, 20], ⟨areaIndex (5,1,8), true, (68369/250000)⟩⟩, ⟨.polynomial 10, [51, 32, 50, 34, 8], ⟨areaIndex (3,5,9), true, (30879/250000)⟩⟩, ⟨.polynomial 11, [94, 40, 76, 68, 23], ⟨areaIndex (0,4,1), true, (22731/200000)⟩⟩, ⟨.polynomial 12, [61, 41, 60, 4, 25], ⟨areaIndex (1,8,9), true, (42161/250000)⟩⟩, ⟨.polynomial 13, [56, 0, 51, 38, 15], ⟨areaIndex (3,8,9), true, (24841/200000)⟩⟩, ⟨.polynomial 14, [70, 89, 39, 98, 69, 90, 30], ⟨areaIndex (2,8,9), true, (154569/1000000)⟩⟩, ⟨.polynomial 15, [60, 83, 49, 92, 56, 88, 25], ⟨areaIndex (0,5,6), true, (104239/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,6), true, (104239/1000000)⟩, ⟨areaIndex (2,8,9), true, (154569/1000000)⟩, ⟨areaIndex (3,8,9), true, (24841/200000)⟩, ⟨areaIndex (1,8,9), true, (42161/250000)⟩, ⟨areaIndex (0,4,1), true, (22731/200000)⟩, ⟨areaIndex (3,5,9), true, (30879/250000)⟩, ⟨areaIndex (5,1,8), true, (68369/250000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 80, 48, 93, 59, 0, 24], ⟨areaIndex (0,4,6), true, (107001/1000000)⟩⟩, ⟨.polynomial 17, [46, 94, 54, 0, 59, 85, 27], ⟨areaIndex (0,6,9), true, (46633/500000)⟩⟩, ⟨.polynomial 18, [59, 82, 8, 95, 14, 86, 25], ⟨areaIndex (0,5,6), true, (56451/500000)⟩⟩, ⟨.polynomial 19, [63, 65, 48, 79, 61, 70, 25], ⟨areaIndex (2,4,6), true, (33103/250000)⟩⟩, ⟨.polynomial 20, [92, 9, 46, 99, 91, 60, 31], ⟨areaIndex (0,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 21, [51, 10, 47, 62, 50, 61, 32], ⟨areaIndex (1,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 22, [75, 51, 44, 79, 74, 52, 26], ⟨areaIndex (2,7,9), true, (128681/1000000)⟩⟩, ⟨.polynomial 23, [63, 52, 45, 67, 12, 53, 27], ⟨areaIndex (3,7,9), true, (33403/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,7,9), true, (33403/250000)⟩, ⟨areaIndex (2,7,9), true, (128681/1000000)⟩, ⟨areaIndex (1,7,9), true, (33403/250000)⟩, ⟨areaIndex (0,7,9), true, (33403/250000)⟩, ⟨areaIndex (2,4,6), true, (33103/250000)⟩, ⟨areaIndex (0,5,6), true, (56451/500000)⟩, ⟨areaIndex (0,6,9), true, (46633/500000)⟩, ⟨areaIndex (0,4,6), true, (107001/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [47, 53, 45, 54, 46, 16, 28], ⟨areaIndex (7,8,9), true, (10063/100000)⟩⟩, ⟨.polynomial 25, [82, 48, 74, 58, 81, 16, 27], ⟨areaIndex (2,5,7), true, (20183/200000)⟩⟩, ⟨.polynomial 26, [70, 49, 64, 59, 69, 17, 28], ⟨areaIndex (3,5,7), true, (20183/200000)⟩⟩, ⟨.polynomial 27, [7, 92, 10, 75, 109, 56, 46], ⟨areaIndex (1,6,9), true, (24679/250000)⟩⟩, ⟨.polynomial 28, [84, 10, 23, 74, 109, 56, 47], ⟨areaIndex (6,8,9), true, (149687/1000000)⟩⟩, ⟨.polynomial 29, [63, 64, 70, 56, 73, 52, 40], ⟨areaIndex (1,7,8), true, (18223/100000)⟩⟩, ⟨.polynomial 30, [112, 13, 10], ⟨areaIndex (0,2,4), true, (332413/1000000)⟩⟩, ⟨.polynomial 31, [108, 13, 67], ⟨areaIndex (0,3,9), true, (139633/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,9), true, (139633/500000)⟩, ⟨areaIndex (0,2,4), true, (332413/1000000)⟩, ⟨areaIndex (1,7,8), true, (18223/100000)⟩, ⟨areaIndex (6,8,9), true, (149687/1000000)⟩, ⟨areaIndex (1,6,9), true, (24679/250000)⟩, ⟨areaIndex (3,5,7), true, (20183/200000)⟩, ⟨areaIndex (2,5,7), true, (20183/200000)⟩, ⟨areaIndex (7,8,9), true, (10063/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [104, 11, 58], ⟨areaIndex (0,4,9), true, (79903/250000)⟩⟩, ⟨.polynomial 33, [27, 10, 59], ⟨areaIndex (2,4,9), true, (41917/125000)⟩⟩, ⟨.polynomial 34, [85, 80, 6], ⟨areaIndex (2,1,9), true, (71179/250000)⟩⟩, ⟨.polynomial 35, [28, 8, 68], ⟨areaIndex (3,4,5), true, (30757/100000)⟩⟩, ⟨.polynomial 36, [29, 12, 62], ⟨areaIndex (3,4,9), true, (340267/1000000)⟩⟩, ⟨.polynomial 37, [76, 73, 9], ⟨areaIndex (3,1,9), true, (71179/250000)⟩⟩, ⟨.polynomial 38, [71, 68, 29], ⟨areaIndex (4,5,1), true, (59931/200000)⟩⟩, ⟨.polynomial 39, [69, 65, 17], ⟨areaIndex (4,1,9), true, (79903/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,1,9), true, (79903/250000)⟩, ⟨areaIndex (4,5,1), true, (59931/200000)⟩, ⟨areaIndex (3,1,9), true, (71179/250000)⟩, ⟨areaIndex (3,4,9), true, (340267/1000000)⟩, ⟨areaIndex (3,4,5), true, (30757/100000)⟩, ⟨areaIndex (2,1,9), true, (71179/250000)⟩, ⟨areaIndex (2,4,9), true, (41917/125000)⟩, ⟨areaIndex (0,4,9), true, (79903/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [67, 66, 15], ⟨areaIndex (4,8,9), true, (28663/100000)⟩⟩, ⟨.polynomial 41, [2], ⟨areaIndex (3,4,1), false, (140069/200000)⟩⟩, ⟨.polynomial 42, [6], ⟨areaIndex (3,5,1), false, (69243/100000)⟩⟩, ⟨.polynomial 43, [], ⟨areaIndex (3,4,8), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 24, 27, 126, 120, 103, 87], ⟨areaIndex (3,6,8), true, (128693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [64, 25, 28, 127, 110, 10, 5], ⟨areaIndex (1,6,9), true, (153273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 93, 110, 128, 34, 103, 38], ⟨areaIndex (4,1,6), true, (186027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [65, 94, 111, 129, 119, 41, 74], ⟨areaIndex (4,6,7), true, (96337/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,6,7), true, (96337/1000000)⟩, ⟨areaIndex (4,1,6), true, (186027/1000000)⟩, ⟨areaIndex (1,6,9), true, (153273/1000000)⟩, ⟨areaIndex (3,6,8), true, (128693/1000000)⟩, ⟨areaIndex (3,4,8), false, (249/1000)⟩, ⟨areaIndex (3,5,1), false, (69243/100000)⟩, ⟨areaIndex (3,4,1), false, (140069/200000)⟩, ⟨areaIndex (4,8,9), true, (28663/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [66, 95, 112, 130, 115, 98, 18], ⟨areaIndex (1,6,7), true, (13747/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 95, 31, 131, 128, 111, 38], ⟨areaIndex (3,5,6), true, (151479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [65, 5, 114, 127, 17, 13, 9], ⟨areaIndex (4,6,9), true, (30267/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [66, 6, 115, 128, 121, 92, 41], ⟨areaIndex (5,1,6), true, (175709/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [64, 6, 98, 103, 115, 96, 15], ⟨areaIndex (3,4,6), true, (186501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [64, 86, 26, 46, 21, 20, 122], ⟨areaIndex (0,7,9), true, (162827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [65, 87, 27, 47, 95, 15], ⟨areaIndex (5,1,7), true, (121113/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [66, 88, 28, 48, 17, 15, 79], ⟨areaIndex (1,7,9), true, (163707/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,7,9), true, (163707/1000000)⟩, ⟨areaIndex (5,1,7), true, (121113/1000000)⟩, ⟨areaIndex (0,7,9), true, (162827/1000000)⟩, ⟨areaIndex (3,4,6), true, (186501/1000000)⟩, ⟨areaIndex (5,1,6), true, (175709/1000000)⟩, ⟨areaIndex (4,6,9), true, (30267/100000)⟩, ⟨areaIndex (3,5,6), true, (151479/1000000)⟩, ⟨areaIndex (1,6,7), true, (13747/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 9, 95, 3, 140, 25, 139], ⟨areaIndex (0,2,6), true, (15599/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 10, 96, 4, 15], ⟨areaIndex (3,4,6), false, (210659/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [16, 11, 97, 5, 47, 89, 82], ⟨areaIndex (5,6,9), true, (20221/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [16, 7, 98, 9, 68, 90, 60], ⟨areaIndex (4,6,9), false, (656411/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,6, false⟩, [63, 83, 87, 93, 43, 41, 124], ⟨areaIndex (0,6,7), true, (99549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [64, 84, 88, 94, 41, 115, 108], ⟨areaIndex (2,6,7), true, (50307/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [65, 85, 89, 95, 28, 114, 47], ⟨areaIndex (2,7,9), true, (151713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,4, true⟩, [66, 86, 90, 96, 74, 106], ⟨areaIndex (3,4,7), false, (335213/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,7), false, (335213/1000000)⟩, ⟨areaIndex (2,7,9), true, (151713/1000000)⟩, ⟨areaIndex (2,6,7), true, (50307/500000)⟩, ⟨areaIndex (0,6,7), true, (99549/1000000)⟩, ⟨areaIndex (4,6,9), false, (656411/1000000)⟩, ⟨areaIndex (5,6,9), true, (20221/200000)⟩, ⟨areaIndex (3,4,6), false, (210659/500000)⟩, ⟨areaIndex (0,2,6), true, (15599/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [67, 87, 91, 97, 11, 14, 19], ⟨areaIndex (3,6,7), true, (144263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [68, 88, 92, 98, 28, 54, 51], ⟨areaIndex (3,7,9), true, (41381/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [69, 89, 93, 99, 15, 7, 37], ⟨areaIndex (6,7,9), true, (18679/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [68, 11, 93, 97, 124, 33], ⟨areaIndex (2,4,7), true, (122757/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [69, 12, 94, 98, 112, 31], ⟨areaIndex (3,4,7), true, (61777/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,5, false⟩, [70, 13, 95, 99, 80, 110, 58], ⟨areaIndex (3,5,7), false, (6021/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [71, 14, 96, 100, 74, 94], ⟨areaIndex (5,1,7), false, (93639/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 4, 97, 23, 59, 139, 136], ⟨areaIndex (0,1,7), true, (48851/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,1,7), true, (48851/500000)⟩, ⟨areaIndex (5,1,7), false, (93639/250000)⟩, ⟨areaIndex (3,5,7), false, (6021/20000)⟩, ⟨areaIndex (3,4,7), true, (61777/500000)⟩, ⟨areaIndex (2,4,7), true, (122757/1000000)⟩, ⟨areaIndex (6,7,9), true, (18679/125000)⟩, ⟨areaIndex (3,7,9), true, (41381/250000)⟩, ⟨areaIndex (3,6,7), true, (144263/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [149, 55, 19], ⟨areaIndex (0,3,4), true, (193251/500000)⟩⟩, ⟨.polynomial 45, [150, 12, 8], ⟨areaIndex (0,3,7), true, (84203/250000)⟩⟩, ⟨.polynomial 46, [151, 138, 29], ⟨areaIndex (0,3,8), true, (314693/1000000)⟩⟩, ⟨.polynomial 47, [147, 21, 101], ⟨areaIndex (0,4,9), true, (348827/1000000)⟩⟩, ⟨.polynomial 48, [8, 50, 109], ⟨areaIndex (2,4,5), true, (4948/15625)⟩⟩, ⟨.polynomial 49, [9, 14, 103], ⟨areaIndex (2,4,9), true, (36747/100000)⟩⟩, ⟨.polynomial 50, [132, 129, 26], ⟨areaIndex (2,5,1), true, (361709/1000000)⟩⟩, ⟨.polynomial 51, [130, 17, 30], ⟨areaIndex (2,1,7), true, (82771/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,1,7), true, (82771/250000)⟩, ⟨areaIndex (2,5,1), true, (361709/1000000)⟩, ⟨areaIndex (2,4,9), true, (36747/100000)⟩, ⟨areaIndex (2,4,5), true, (4948/15625)⟩, ⟨areaIndex (0,4,9), true, (348827/1000000)⟩, ⟨areaIndex (0,3,8), true, (314693/1000000)⟩, ⟨areaIndex (0,3,7), true, (84203/250000)⟩, ⟨areaIndex (0,3,4), true, (193251/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [131, 126, 34], ⟨areaIndex (2,1,9), true, (339273/1000000)⟩⟩, ⟨.polynomial 52, [12, 54, 114], ⟨areaIndex (3,4,5), true, (317469/1000000)⟩⟩, ⟨.polynomial 53, [29, 121, 35], ⟨areaIndex (3,4,1), true, (58191/125000)⟩⟩, ⟨.polynomial 54, [14, 17, 109], ⟨areaIndex (3,4,9), true, (191039/500000)⟩⟩, ⟨.polynomial 55, [123, 19, 35], ⟨areaIndex (3,1,7), true, (374733/1000000)⟩⟩, ⟨.polynomial 56, [124, 40, 105], ⟨areaIndex (3,1,8), true, (314693/1000000)⟩⟩, ⟨.polynomial 57, [125, 122, 40], ⟨areaIndex (3,1,9), true, (339273/1000000)⟩⟩, ⟨.polynomial 1, [120, 117, 32], ⟨areaIndex (4,5,1), true, (307113/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,5,1), true, (307113/1000000)⟩, ⟨areaIndex (3,1,9), true, (339273/1000000)⟩, ⟨areaIndex (3,1,8), true, (314693/1000000)⟩, ⟨areaIndex (3,1,7), true, (374733/1000000)⟩, ⟨areaIndex (3,4,9), true, (191039/500000)⟩, ⟨areaIndex (3,4,1), true, (58191/125000)⟩, ⟨areaIndex (3,4,5), true, (317469/1000000)⟩, ⟨areaIndex (2,1,9), true, (339273/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [118, 114, 32], ⟨areaIndex (4,1,9), true, (349707/1000000)⟩⟩, ⟨.polynomial 58, [41, 115, 22], ⟨areaIndex (4,6,9), true, (338769/1000000)⟩⟩, ⟨.polynomial 59, [153, 40, 150, 8, 32], ⟨areaIndex (2,3,5), true, (103513/1000000)⟩⟩, ⟨.polynomial 60, [154, 127, 151, 7, 33], ⟨areaIndex (2,3,9), true, (52433/500000)⟩⟩, ⟨.polynomial 61, [10, 6, 135, 133, 50], ⟨areaIndex (3,5,8), true, (19901/100000)⟩⟩, ⟨.polynomial 62, [136, 6, 9, 7, 51], ⟨areaIndex (3,8,9), true, (43347/200000)⟩⟩, ⟨.polynomial 63, [157, 126, 17, 137, 105], ⟨areaIndex (2,4,8), true, (48123/500000)⟩⟩, ⟨.polynomial 64, [152, 121, 17, 125, 96], ⟨areaIndex (2,4,7), true, (127949/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,4,7), true, (127949/1000000)⟩, ⟨areaIndex (2,4,8), true, (48123/500000)⟩, ⟨areaIndex (3,8,9), true, (43347/200000)⟩, ⟨areaIndex (3,5,8), true, (19901/100000)⟩, ⟨areaIndex (2,3,9), true, (52433/500000)⟩, ⟨areaIndex (2,3,5), true, (103513/1000000)⟩, ⟨areaIndex (4,6,9), true, (338769/1000000)⟩, ⟨areaIndex (4,1,9), true, (349707/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [13, 128, 139, 8, 107], ⟨areaIndex (4,1,8), true, (11011/40000)⟩⟩, ⟨.polynomial 65, [14, 123, 13, 127, 98], ⟨areaIndex (3,4,7), true, (17119/125000)⟩⟩, ⟨.polynomial 9, [139, 130, 5, 10, 109], ⟨areaIndex (5,1,8), true, (38989/125000)⟩⟩, ⟨.polynomial 10, [140, 121, 72, 123, 28], ⟨areaIndex (3,5,9), true, (130437/1000000)⟩⟩, ⟨.polynomial 66, [7, 122, 0, 123, 30], ⟨areaIndex (5,8,9), true, (25443/250000)⟩⟩, ⟨.polynomial 67, [169, 12, 166, 54, 100], ⟨areaIndex (0,4,1), true, (127889/1000000)⟩⟩, ⟨.polynomial 68, [75, 132, 17, 135, 38], ⟨areaIndex (5,1,7), true, (131961/1000000)⟩⟩, ⟨.polynomial 69, [22, 125, 40, 127, 100], ⟨areaIndex (2,5,9), true, (58603/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,5,9), true, (58603/500000)⟩, ⟨areaIndex (5,1,7), true, (131961/1000000)⟩, ⟨areaIndex (0,4,1), true, (127889/1000000)⟩, ⟨areaIndex (5,8,9), true, (25443/250000)⟩, ⟨areaIndex (3,5,9), true, (130437/1000000)⟩, ⟨areaIndex (5,1,8), true, (38989/125000)⟩, ⟨areaIndex (3,4,7), true, (17119/125000)⟩, ⟨areaIndex (4,1,8), true, (11011/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 15, [22, 172, 16, 181, 145, 87, 62], ⟨areaIndex (0,5,6), true, (147783/1000000)⟩⟩, ⟨.polynomial 16, [23, 169, 137, 182, 148, 0, 113], ⟨areaIndex (0,4,6), true, (30063/250000)⟩⟩, ⟨.polynomial 17, [17, 183, 19, 0, 22, 174, 64], ⟨areaIndex (0,6,9), true, (155429/1000000)⟩⟩, ⟨.polynomial 70, [25, 158, 19, 167, 24, 161, 64], ⟨areaIndex (2,4,6), true, (36603/250000)⟩⟩, ⟨.polynomial 71, [11, 168, 22, 0, 151, 159, 66], ⟨areaIndex (2,6,8), true, (28673/250000)⟩⟩, ⟨.polynomial 19, [26, 155, 20, 169, 25, 160, 115], ⟨areaIndex (2,4,6), true, (5043/31250)⟩⟩, ⟨.polynomial 72, [21, 169, 23, 15, 26, 159, 68], ⟨areaIndex (2,8,9), true, (245273/1000000)⟩⟩, ⟨.polynomial 73, [179, 0, 175, 30, 177, 157, 128], ⟨areaIndex (1,6,8), true, (54737/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,6,8), true, (54737/500000)⟩, ⟨areaIndex (2,8,9), true, (245273/1000000)⟩, ⟨areaIndex (2,4,6), true, (5043/31250)⟩, ⟨areaIndex (2,6,8), true, (28673/250000)⟩, ⟨areaIndex (2,4,6), true, (36603/250000)⟩, ⟨areaIndex (0,6,9), true, (155429/1000000)⟩, ⟨areaIndex (0,4,6), true, (30063/250000)⟩, ⟨areaIndex (0,5,6), true, (147783/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [15, 20, 26, 34, 155, 31, 70], ⟨areaIndex (2,8,9), true, (251389/1000000)⟩⟩, ⟨.polynomial 24, [136, 24, 12, 143, 135, 16, 117], ⟨areaIndex (7,8,9), true, (4697/40000)⟩⟩, ⟨.polynomial 75, [193, 140, 87, 38, 40, 145, 123], ⟨areaIndex (0,5,7), true, (63143/500000)⟩⟩, ⟨.polynomial 76, [42, 138, 158, 0, 40, 148, 45], ⟨areaIndex (0,4,8), true, (31953/125000)⟩⟩, ⟨.polynomial 25, [173, 139, 165, 149, 21, 13, 118], ⟨areaIndex (2,5,7), true, (1621/15625)⟩⟩, ⟨.polynomial 26, [34, 140, 31, 150, 160, 14, 47], ⟨areaIndex (4,1,8), true, (28179/100000)⟩⟩, ⟨.polynomial 26, [35, 141, 32, 151, 161, 15, 120], ⟨areaIndex (3,5,7), true, (112661/1000000)⟩⟩, ⟨.polynomial 77, [36, 141, 30, 0, 32, 152, 128], ⟨areaIndex (5,1,7), true, (68057/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,1,7), true, (68057/500000)⟩, ⟨areaIndex (3,5,7), true, (112661/1000000)⟩, ⟨areaIndex (4,1,8), true, (28179/100000)⟩, ⟨areaIndex (2,5,7), true, (1621/15625)⟩, ⟨areaIndex (0,4,8), true, (31953/125000)⟩, ⟨areaIndex (0,5,7), true, (63143/500000)⟩, ⟨areaIndex (7,8,9), true, (4697/40000)⟩, ⟨areaIndex (2,8,9), true, (251389/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [152, 35, 27, 150, 163, 0, 131], ⟨areaIndex (1,7,8), true, (235791/1000000)⟩⟩, ⟨.polynomial 79, [205, 31, 184, 14, 48, 167, 140], ⟨areaIndex (3,6,9), true, (118703/1000000)⟩⟩, ⟨.polynomial 80, [4, 0, 36, 32, 165, 76, 80], ⟨areaIndex (6,8,9), true, (220337/1000000)⟩⟩, ⟨.polynomial 30, [66, 17, 13], ⟨areaIndex (0,2,4), true, (20321/50000)⟩⟩, ⟨.polynomial 81, [201, 18, 71], ⟨areaIndex (0,3,4), true, (399753/1000000)⟩⟩, ⟨.polynomial 31, [202, 18, 3], ⟨areaIndex (0,3,9), true, (91783/250000)⟩⟩, ⟨.polynomial 82, [30, 9, 159], ⟨areaIndex (2,4,5), true, (324693/1000000)⟩⟩, ⟨.polynomial 83, [17, 178, 80], ⟨areaIndex (2,4,1), true, (440403/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,4,1), true, (440403/1000000)⟩, ⟨areaIndex (2,4,5), true, (324693/1000000)⟩, ⟨areaIndex (0,3,9), true, (91783/250000)⟩, ⟨areaIndex (0,3,4), true, (399753/1000000)⟩, ⟨areaIndex (0,2,4), true, (20321/50000)⟩, ⟨areaIndex (6,8,9), true, (220337/1000000)⟩, ⟨areaIndex (3,6,9), true, (118703/1000000)⟩, ⟨areaIndex (1,7,8), true, (235791/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 33, [32, 65, 154], ⟨areaIndex (2,4,9), true, (186331/500000)⟩⟩, ⟨.polynomial 35, [31, 10, 162], ⟨areaIndex (3,4,5), true, (342613/1000000)⟩⟩, ⟨.polynomial 84, [141, 86, 162], ⟨areaIndex (3,5,8), false, (272791/500000)⟩⟩, ⟨.polynomial 85, [89, 87, 13], ⟨areaIndex (3,1,8), false, (133511/200000)⟩⟩, ⟨.polynomial 85, [90, 88, 46], ⟨areaIndex (4,1,8), false, (158663/250000)⟩⟩, ⟨.polynomial 36, [35, 67, 159], ⟨areaIndex (3,4,9), true, (98869/250000)⟩⟩, ⟨.polynomial 37, [173, 12, 88], ⟨areaIndex (3,1,9), true, (22811/62500)⟩⟩, ⟨.polynomial 38, [168, 165, 15], ⟨areaIndex (4,5,1), true, (161057/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,5,1), true, (161057/500000)⟩, ⟨areaIndex (3,1,9), true, (22811/62500)⟩, ⟨areaIndex (3,4,9), true, (98869/250000)⟩, ⟨areaIndex (4,1,8), false, (158663/250000)⟩, ⟨areaIndex (3,1,8), false, (133511/200000)⟩, ⟨areaIndex (3,5,8), false, (272791/500000)⟩, ⟨areaIndex (3,4,5), true, (342613/1000000)⟩, ⟨areaIndex (2,4,9), true, (186331/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [163, 162, 22], ⟨areaIndex (4,8,9), true, (12137/40000)⟩⟩, ⟨.polynomial 41, [1], ⟨areaIndex (3,4,1), false, (338943/500000)⟩⟩, ⟨.polynomial 41, [55], ⟨areaIndex (4,5,1), false, (66809/125000)⟩⟩, ⟨.polynomial 42, [9], ⟨areaIndex (3,5,1), false, (657387/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [159, 30, 34, 83, 205, 59, 51], ⟨areaIndex (1,6,9), true, (182347/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,4, true⟩, [159, 32, 205, 84, 17, 25], ⟨areaIndex (0,4,6), true, (121089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [160, 33, 206, 85, 40, 14, 24], ⟨areaIndex (4,1,6), true, (847/4000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [161, 34, 207, 86, 213, 64, 44], ⟨areaIndex (5,1,6), true, (183879/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,1,6), true, (183879/1000000)⟩, ⟨areaIndex (4,1,6), true, (847/4000)⟩, ⟨areaIndex (0,4,6), true, (121089/1000000)⟩, ⟨areaIndex (1,6,9), true, (182347/1000000)⟩, ⟨areaIndex (3,5,1), false, (657387/1000000)⟩, ⟨areaIndex (4,5,1), false, (66809/125000)⟩, ⟨areaIndex (3,4,1), false, (338943/500000)⟩, ⟨areaIndex (4,8,9), true, (12137/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [162, 35, 208, 87, 72, 64, 23], ⟨areaIndex (1,6,7), true, (165349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,4, false⟩, [162, 191, 38, 88, 164, 69], ⟨areaIndex (0,4,6), false, (70657/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [163, 192, 39, 89, 21, 209, 12], ⟨areaIndex (3,4,6), true, (208143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [164, 193, 40, 90, 226, 56, 47], ⟨areaIndex (3,5,6), true, (403/2500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [165, 194, 41, 91, 73, 207, 54], ⟨areaIndex (3,6,8), true, (155647/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [163, 182, 34, 221, 233, 212, 58], ⟨areaIndex (2,3,7), true, (5901/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [162, 9, 196, 201, 0, 65, 84], ⟨areaIndex (3,6,7), true, (151197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [162, 184, 32, 53, 25, 75, 220], ⟨areaIndex (0,7,9), true, (187367/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,7,9), true, (187367/1000000)⟩, ⟨areaIndex (3,6,7), true, (151197/1000000)⟩, ⟨areaIndex (2,3,7), true, (5901/62500)⟩, ⟨areaIndex (3,6,8), true, (155647/1000000)⟩, ⟨areaIndex (3,5,6), true, (403/2500)⟩, ⟨areaIndex (3,4,6), true, (208143/1000000)⟩, ⟨areaIndex (0,4,6), false, (70657/200000)⟩, ⟨areaIndex (1,6,7), true, (165349/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [163, 185, 33, 54, 14, 12], ⟨areaIndex (3,1,7), false, (563479/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [164, 186, 34, 55, 18, 64, 177], ⟨areaIndex (1,7,9), true, (187191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 11, 193, 7, 238, 30, 237], ⟨areaIndex (0,2,6), true, (67999/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [17, 12, 194, 8, 17], ⟨areaIndex (3,4,6), false, (23321/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [18, 13, 195, 9, 56, 187, 180], ⟨areaIndex (5,6,9), true, (52347/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [19, 14, 196, 10, 162, 20, 157], ⟨areaIndex (6,8,9), false, (553711/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [18, 14, 197, 10, 167, 189, 159], ⟨areaIndex (4,6,9), false, (16069/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [6, 14, 8, 198, 21, 189], ⟨areaIndex (4,1,6), false, (368759/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,1,6), false, (368759/1000000)⟩, ⟨areaIndex (4,6,9), false, (16069/25000)⟩, ⟨areaIndex (6,8,9), false, (553711/1000000)⟩, ⟨areaIndex (5,6,9), true, (52347/500000)⟩, ⟨areaIndex (3,4,6), false, (23321/62500)⟩, ⟨areaIndex (0,2,6), true, (67999/500000)⟩, ⟨areaIndex (1,7,9), true, (187191/1000000)⟩, ⟨areaIndex (3,1,7), false, (563479/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [28, 48, 11, 199, 62, 190, 187], ⟨areaIndex (4,6,7), true, (100207/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [22, 41, 191, 194, 34, 33], ⟨areaIndex (2,4,7), true, (133129/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [23, 42, 192, 195, 32, 79], ⟨areaIndex (3,4,7), true, (140619/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, true⟩, [24, 43, 193, 196, 195, 45], ⟨areaIndex (4,7,8), true, (97579/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [167, 187, 0, 197, 35, 60, 51], ⟨areaIndex (2,7,9), true, (192483/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [168, 188, 1, 198, 18, 17, 16], ⟨areaIndex (3,6,7), true, (83457/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [169, 189, 2, 199, 32, 66, 72], ⟨areaIndex (3,7,9), true, (99157/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [170, 190, 3, 200, 77, 10, 44], ⟨areaIndex (6,7,9), true, (86129/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (6,7,9), true, (86129/500000)⟩, ⟨areaIndex (3,7,9), true, (99157/500000)⟩, ⟨areaIndex (3,6,7), true, (83457/500000)⟩, ⟨areaIndex (2,7,9), true, (192483/1000000)⟩, ⟨areaIndex (4,7,8), true, (97579/1000000)⟩, ⟨areaIndex (3,4,7), true, (140619/1000000)⟩, ⟨areaIndex (2,4,7), true, (133129/1000000)⟩, ⟨areaIndex (4,6,7), true, (100207/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [169, 14, 194, 198, 26, 236, 61], ⟨areaIndex (0,6,7), true, (56111/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,5, false⟩, [170, 15, 195, 199, 180, 210, 69], ⟨areaIndex (3,5,7), false, (299931/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [171, 16, 196, 200, 31, 194], ⟨areaIndex (5,1,7), false, (346731/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [12, 3, 197, 10, 69, 239, 236], ⟨areaIndex (0,1,7), true, (2047/20000)⟩⟩, ⟨.polynomial 86, [17, 30, 62], ⟨areaIndex (0,2,4), true, (418463/1000000)⟩⟩, ⟨.polynomial 87, [18, 66, 219], ⟨areaIndex (0,2,9), true, (384427/1000000)⟩⟩, ⟨.polynomial 87, [191, 19, 220], ⟨areaIndex (0,6,9), false, (43323/125000)⟩⟩, ⟨.polynomial 44, [252, 33, 28], ⟨areaIndex (0,3,4), true, (52779/125000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,4), true, (52779/125000)⟩, ⟨areaIndex (0,6,9), false, (43323/125000)⟩, ⟨areaIndex (0,2,9), true, (384427/1000000)⟩, ⟨areaIndex (0,2,4), true, (418463/1000000)⟩, ⟨areaIndex (0,1,7), true, (2047/20000)⟩, ⟨areaIndex (5,1,7), false, (346731/1000000)⟩, ⟨areaIndex (3,5,7), false, (299931/1000000)⟩, ⟨areaIndex (0,6,7), true, (56111/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [253, 7, 10], ⟨areaIndex (0,3,7), true, (46517/125000)⟩⟩, ⟨.polynomial 46, [254, 241, 28], ⟨areaIndex (0,3,8), true, (341647/1000000)⟩⟩, ⟨.polynomial 47, [250, 26, 204], ⟨areaIndex (0,4,9), true, (373367/1000000)⟩⟩, ⟨.polynomial 88, [69, 230, 36], ⟨areaIndex (2,4,1), true, (233063/500000)⟩⟩, ⟨.polynomial 49, [18, 15, 206], ⟨areaIndex (2,4,9), true, (104653/250000)⟩⟩, ⟨.polynomial 0, [232, 227, 40], ⟨areaIndex (2,1,9), true, (368347/1000000)⟩⟩, ⟨.polynomial 52, [19, 63, 215], ⟨areaIndex (3,4,5), true, (8657/25000)⟩⟩, ⟨.polynomial 53, [36, 222, 40], ⟨areaIndex (3,4,1), true, (512893/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,1), true, (512893/1000000)⟩, ⟨areaIndex (3,4,5), true, (8657/25000)⟩, ⟨areaIndex (2,1,9), true, (368347/1000000)⟩, ⟨areaIndex (2,4,9), true, (104653/250000)⟩, ⟨areaIndex (2,4,1), true, (233063/500000)⟩, ⟨areaIndex (0,4,9), true, (373367/1000000)⟩, ⟨areaIndex (0,3,8), true, (341647/1000000)⟩, ⟨areaIndex (0,3,7), true, (46517/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 54, [21, 17, 210], ⟨areaIndex (3,4,9), true, (431933/1000000)⟩⟩, ⟨.polynomial 89, [37, 224, 41], ⟨areaIndex (3,5,1), true, (438079/1000000)⟩⟩, ⟨.polynomial 55, [225, 20, 41], ⟨areaIndex (3,1,7), true, (425263/1000000)⟩⟩, ⟨.polynomial 56, [226, 38, 75], ⟨areaIndex (3,1,8), true, (358121/1000000)⟩⟩, ⟨.polynomial 57, [227, 66, 47], ⟨areaIndex (3,1,9), true, (7881/20000)⟩⟩, ⟨.polynomial 90, [222, 25, 212], ⟨areaIndex (4,5,8), true, (283579/1000000)⟩⟩, ⟨.polynomial 2, [220, 216, 36], ⟨areaIndex (4,1,9), true, (373191/1000000)⟩⟩, ⟨.polynomial 58, [30, 217, 23], ⟨areaIndex (4,6,9), true, (73093/200000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,6,9), true, (73093/200000)⟩, ⟨areaIndex (4,1,9), true, (373191/1000000)⟩, ⟨areaIndex (4,5,8), true, (283579/1000000)⟩, ⟨areaIndex (3,1,9), true, (7881/20000)⟩, ⟨areaIndex (3,1,8), true, (358121/1000000)⟩, ⟨areaIndex (3,1,7), true, (425263/1000000)⟩, ⟨areaIndex (3,5,1), true, (438079/1000000)⟩, ⟨areaIndex (3,4,9), true, (431933/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 91, [28, 218, 78], ⟨areaIndex (4,8,9), true, (77001/250000)⟩⟩, ⟨.polynomial 92, [20, 257, 38, 77, 211], ⟨areaIndex (0,4,6), true, (32003/250000)⟩⟩, ⟨.polynomial 59, [257, 46, 254, 11, 38], ⟨areaIndex (2,3,5), true, (126483/1000000)⟩⟩, ⟨.polynomial 60, [258, 73, 255, 10, 39], ⟨areaIndex (2,3,9), true, (137239/1000000)⟩⟩, ⟨.polynomial 61, [13, 8, 239, 10, 58], ⟨areaIndex (3,5,8), true, (243037/1000000)⟩⟩, ⟨.polynomial 62, [240, 8, 12, 9, 59], ⟨areaIndex (3,8,9), true, (141123/500000)⟩⟩, ⟨.polynomial 93, [261, 80, 18, 241, 60], ⟨areaIndex (2,4,8), true, (102607/1000000)⟩⟩, ⟨.polynomial 64, [19, 225, 18, 229, 200], ⟨areaIndex (2,4,7), true, (17869/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,4,7), true, (17869/125000)⟩, ⟨areaIndex (2,4,8), true, (102607/1000000)⟩, ⟨areaIndex (3,8,9), true, (141123/500000)⟩, ⟨areaIndex (3,5,8), true, (243037/1000000)⟩, ⟨areaIndex (2,3,9), true, (137239/1000000)⟩, ⟨areaIndex (2,3,5), true, (126483/1000000)⟩, ⟨areaIndex (0,4,6), true, (32003/250000)⟩, ⟨areaIndex (4,8,9), true, (77001/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 7, [16, 10, 243, 64, 211], ⟨areaIndex (4,1,8), true, (304739/1000000)⟩⟩, ⟨.polynomial 65, [17, 227, 16, 231, 202], ⟨areaIndex (3,4,7), true, (7633/50000)⟩⟩, ⟨.polynomial 94, [235, 1, 12, 232, 63], ⟨areaIndex (4,7,8), true, (102369/1000000)⟩⟩, ⟨.polynomial 95, [20, 226, 6, 236, 206], ⟨areaIndex (3,5,7), true, (56927/500000)⟩⟩, ⟨.polynomial 10, [18, 226, 0, 228, 33], ⟨areaIndex (3,5,9), true, (148039/1000000)⟩⟩, ⟨.polynomial 66, [8, 227, 0, 228, 35], ⟨areaIndex (5,8,9), true, (121261/1000000)⟩⟩, ⟨.polynomial 11, [289, 15, 271, 26, 218], ⟨areaIndex (0,4,1), true, (135613/1000000)⟩⟩, ⟨.polynomial 96, [0, 95, 275, 6, 47], ⟨areaIndex (0,1,8), true, (117113/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,1,8), true, (117113/1000000)⟩, ⟨areaIndex (0,4,1), true, (135613/1000000)⟩, ⟨areaIndex (5,8,9), true, (121261/1000000)⟩, ⟨areaIndex (3,5,9), true, (148039/1000000)⟩, ⟨areaIndex (3,5,7), true, (56927/500000)⟩, ⟨areaIndex (4,7,8), true, (102369/1000000)⟩, ⟨areaIndex (3,4,7), true, (7633/50000)⟩, ⟨areaIndex (4,1,8), true, (304739/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 67, [276, 17, 273, 65, 207], ⟨areaIndex (0,4,1), true, (27927/200000)⟩⟩, ⟨.polynomial 97, [21, 18, 20, 8, 71], ⟨areaIndex (1,8,9), true, (74859/200000)⟩⟩, ⟨.polynomial 98, [55, 18, 16, 256, 35], ⟨areaIndex (2,4,6), true, (44439/250000)⟩⟩, ⟨.polynomial 99, [271, 68, 0, 250, 55], ⟨areaIndex (2,1,6), true, (2427/25000)⟩⟩, ⟨.polynomial 68, [8, 242, 25, 245, 148], ⟨areaIndex (5,1,7), true, (14957/100000)⟩⟩, ⟨.polynomial 69, [31, 235, 48, 237, 210], ⟨areaIndex (2,5,9), true, (133879/1000000)⟩⟩, ⟨.polynomial 100, [274, 35, 260, 38, 18, 20, 233], ⟨areaIndex (3,6,9), true, (66347/500000)⟩⟩, ⟨.polynomial 101, [24, 60, 33, 21, 34, 283, 228], ⟨areaIndex (0,6,9), true, (78059/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,6,9), true, (78059/500000)⟩, ⟨areaIndex (3,6,9), true, (66347/500000)⟩, ⟨areaIndex (2,5,9), true, (133879/1000000)⟩, ⟨areaIndex (5,1,7), true, (14957/100000)⟩, ⟨areaIndex (2,1,6), true, (2427/25000)⟩, ⟨areaIndex (2,4,6), true, (44439/250000)⟩, ⟨areaIndex (1,8,9), true, (74859/200000)⟩, ⟨areaIndex (0,4,1), true, (27927/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 102, [17, 0, 23, 61, 35, 280, 70], ⟨areaIndex (2,8,9), true, (137053/500000)⟩⟩, ⟨.polynomial 103, [7, 62, 0, 285, 35, 281, 42], ⟨areaIndex (2,1,8), true, (319263/1000000)⟩⟩, ⟨.polynomial 15, [35, 286, 82, 295, 32, 24, 80], ⟨areaIndex (0,5,6), true, (21803/125000)⟩⟩, ⟨.polynomial 16, [36, 283, 29, 296, 262, 0, 88], ⟨areaIndex (0,4,6), true, (68549/500000)⟩⟩, ⟨.polynomial 17, [29, 297, 31, 0, 35, 288, 82], ⟨areaIndex (0,6,9), true, (190149/1000000)⟩⟩, ⟨.polynomial 71, [20, 281, 33, 10, 264, 9, 83], ⟨areaIndex (2,6,8), true, (18629/125000)⟩⟩, ⟨.polynomial 19, [38, 268, 31, 282, 37, 10, 228], ⟨areaIndex (2,4,6), true, (180199/1000000)⟩⟩, ⟨.polynomial 104, [36, 269, 69, 283, 56, 11, 229], ⟨areaIndex (2,6,7), true, (2209/20000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,6,7), true, (2209/20000)⟩, ⟨areaIndex (2,4,6), true, (180199/1000000)⟩, ⟨areaIndex (2,6,8), true, (18629/125000)⟩, ⟨areaIndex (0,6,9), true, (190149/1000000)⟩, ⟨areaIndex (0,4,6), true, (68549/500000)⟩, ⟨areaIndex (0,5,6), true, (21803/125000)⟩, ⟨areaIndex (2,1,8), true, (319263/1000000)⟩, ⟨areaIndex (2,8,9), true, (137053/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 105, [88, 270, 248, 1, 255, 12, 225], ⟨areaIndex (2,5,6), true, (96847/1000000)⟩⟩, ⟨.polynomial 72, [34, 284, 36, 26, 40, 7, 87], ⟨areaIndex (2,8,9), true, (31427/100000)⟩⟩, ⟨.polynomial 106, [304, 272, 265, 52, 294, 30, 238], ⟨areaIndex (0,3,6), true, (19863/200000)⟩⟩, ⟨.polynomial 73, [295, 1, 291, 45, 19, 273, 244], ⟨areaIndex (1,6,8), true, (2019/15625)⟩⟩, ⟨.polynomial 24, [251, 37, 22, 258, 250, 27, 89], ⟨areaIndex (7,8,9), true, (69531/500000)⟩⟩, ⟨.polynomial 107, [312, 255, 294, 29, 55, 259, 241], ⟨areaIndex (0,4,7), true, (50119/500000)⟩⟩, ⟨.polynomial 75, [309, 256, 26, 51, 53, 261, 239], ⟨areaIndex (0,5,7), true, (138907/1000000)⟩⟩, ⟨.polynomial 76, [55, 254, 274, 0, 53, 264, 61], ⟨areaIndex (0,4,8), true, (34991/125000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,4,8), true, (34991/125000)⟩, ⟨areaIndex (0,5,7), true, (138907/1000000)⟩, ⟨areaIndex (0,4,7), true, (50119/500000)⟩, ⟨areaIndex (7,8,9), true, (69531/500000)⟩, ⟨areaIndex (1,6,8), true, (2019/15625)⟩, ⟨areaIndex (0,3,6), true, (19863/200000)⟩, ⟨areaIndex (2,8,9), true, (31427/100000)⟩, ⟨areaIndex (2,5,6), true, (96847/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 26, [48, 255, 44, 265, 275, 19, 62], ⟨areaIndex (4,1,8), true, (316453/1000000)⟩⟩, ⟨.polynomial 26, [49, 256, 45, 266, 276, 20, 100], ⟨areaIndex (3,5,7), true, (149553/1000000)⟩⟩, ⟨.polynomial 77, [50, 256, 43, 0, 45, 267, 243], ⟨areaIndex (5,1,7), true, (166987/1000000)⟩⟩, ⟨.polynomial 78, [45, 48, 38, 265, 278, 0, 246], ⟨areaIndex (1,7,8), true, (275769/1000000)⟩⟩, ⟨.polynomial 80, [3, 21, 48, 44, 279, 95, 98], ⟨areaIndex (6,8,9), true, (8751/31250)⟩⟩, ⟨.polynomial 30, [82, 17, 14], ⟨areaIndex (0,2,4), true, (90659/200000)⟩⟩, ⟨.polynomial 108, [83, 19, 13], ⟨areaIndex (0,2,5), true, (407269/1000000)⟩⟩, ⟨.polynomial 81, [12, 19, 92], ⟨areaIndex (0,3,4), true, (111139/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,3,4), true, (111139/250000)⟩, ⟨areaIndex (0,2,5), true, (407269/1000000)⟩, ⟨areaIndex (0,2,4), true, (90659/200000)⟩, ⟨areaIndex (6,8,9), true, (8751/31250)⟩, ⟨areaIndex (1,7,8), true, (275769/1000000)⟩, ⟨areaIndex (5,1,7), true, (166987/1000000)⟩, ⟨areaIndex (3,5,7), true, (149553/1000000)⟩, ⟨areaIndex (4,1,8), true, (316453/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 109, [13, 21, 92], ⟨areaIndex (0,3,5), true, (434939/1000000)⟩⟩, ⟨.polynomial 110, [14, 305, 92], ⟨areaIndex (0,3,8), true, (173981/500000)⟩⟩, ⟨.polynomial 31, [15, 21, 27], ⟨areaIndex (0,3,9), true, (211079/500000)⟩⟩, ⟨.polynomial 32, [13, 91, 269], ⟨areaIndex (0,4,9), true, (76121/200000)⟩⟩, ⟨.polynomial 111, [308, 69, 86], ⟨areaIndex (0,8,9), false, (161459/200000)⟩⟩, ⟨.polynomial 83, [22, 33, 102], ⟨areaIndex (2,4,1), true, (489029/1000000)⟩⟩, ⟨.polynomial 112, [34, 22, 101], ⟨areaIndex (2,1,7), true, (372879/1000000)⟩⟩, ⟨.polynomial 34, [35, 293, 106], ⟨areaIndex (2,1,9), true, (372427/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,1,9), true, (372427/1000000)⟩, ⟨areaIndex (2,1,7), true, (372879/1000000)⟩, ⟨areaIndex (2,4,1), true, (489029/1000000)⟩, ⟨areaIndex (0,8,9), false, (161459/200000)⟩, ⟨areaIndex (0,4,9), true, (76121/200000)⟩, ⟨areaIndex (0,3,9), true, (211079/500000)⟩, ⟨areaIndex (0,3,8), true, (173981/500000)⟩, ⟨areaIndex (0,3,5), true, (434939/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 35, [46, 14, 281], ⟨areaIndex (3,4,5), true, (395213/1000000)⟩⟩, ⟨.polynomial 84, [260, 205, 59], ⟨areaIndex (3,5,8), false, (541003/1000000)⟩⟩, ⟨.polynomial 85, [112, 206, 17], ⟨areaIndex (3,1,8), false, (610433/1000000)⟩⟩, ⟨.polynomial 36, [49, 84, 277], ⟨areaIndex (3,4,9), true, (221987/500000)⟩⟩, ⟨.polynomial 113, [291, 103, 24], ⟨areaIndex (3,1,8), true, (377863/1000000)⟩⟩, ⟨.polynomial 37, [292, 38, 112], ⟨areaIndex (3,1,9), true, (408041/1000000)⟩⟩, ⟨.polynomial 38, [287, 284, 19], ⟨areaIndex (4,5,1), true, (352987/1000000)⟩⟩, ⟨.polynomial 114, [288, 52, 278], ⟨areaIndex (4,5,8), true, (288369/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (4,5,8), true, (288369/1000000)⟩, ⟨areaIndex (4,5,1), true, (352987/1000000)⟩, ⟨areaIndex (3,1,9), true, (408041/1000000)⟩, ⟨areaIndex (3,1,8), true, (377863/1000000)⟩, ⟨areaIndex (3,4,9), true, (221987/500000)⟩, ⟨areaIndex (3,1,8), false, (610433/1000000)⟩, ⟨areaIndex (3,5,8), false, (541003/1000000)⟩, ⟨areaIndex (3,4,5), true, (395213/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 40, [53, 282, 27], ⟨areaIndex (4,8,9), true, (334431/1000000)⟩⟩, ⟨.polynomial 41, [2], ⟨areaIndex (3,4,1), false, (647013/1000000)⟩⟩, ⟨.polynomial 41, [74], ⟨areaIndex (4,5,1), false, (487107/1000000)⟩⟩, ⟨.polynomial 42, [10], ⟨areaIndex (3,5,1), false, (604787/1000000)⟩⟩, ⟨.polynomial 42, [74], ⟨areaIndex (3,4,5), false, (561921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,4, true⟩, [279, 39, 325, 106, 23, 29], ⟨areaIndex (0,4,6), true, (69691/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [280, 40, 326, 107, 281, 63], ⟨areaIndex (2,4,6), false, (391237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [281, 41, 327, 108, 54, 17, 30], ⟨areaIndex (4,1,6), true, (118933/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,1,6), true, (118933/500000)⟩, ⟨areaIndex (2,4,6), false, (391237/1000000)⟩, ⟨areaIndex (0,4,6), true, (69691/500000)⟩, ⟨areaIndex (3,4,5), false, (561921/1000000)⟩, ⟨areaIndex (3,5,1), false, (604787/1000000)⟩, ⟨areaIndex (4,5,1), false, (487107/1000000)⟩, ⟨areaIndex (3,4,1), false, (647013/1000000)⟩, ⟨areaIndex (4,8,9), true, (334431/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [282, 42, 328, 109, 92, 17, 28], ⟨areaIndex (1,6,7), true, (46759/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [283, 43, 329, 110, 330, 17, 55], ⟨areaIndex (1,6,9), true, (51153/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, false⟩, [283, 312, 45, 111, 27, 52], ⟨areaIndex (2,5,6), true, (97437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [284, 313, 46, 112, 27, 330, 15], ⟨areaIndex (3,4,6), true, (23273/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [285, 314, 47, 113, 27, 73, 63], ⟨areaIndex (3,5,6), true, (36283/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [286, 315, 48, 114, 27, 328, 71], ⟨areaIndex (3,6,8), true, (17891/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [285, 0, 334, 43, 40, 68, 67], ⟨areaIndex (4,6,7), true, (4363/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [10, 304, 37, 69, 28, 27, 340], ⟨areaIndex (0,7,9), true, (224021/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,7,9), true, (224021/1000000)⟩, ⟨areaIndex (4,6,7), true, (4363/40000)⟩, ⟨areaIndex (3,6,8), true, (17891/100000)⟩, ⟨areaIndex (3,5,6), true, (36283/200000)⟩, ⟨areaIndex (3,4,6), true, (23273/100000)⟩, ⟨areaIndex (2,5,6), true, (97437/1000000)⟩, ⟨areaIndex (1,6,9), true, (51153/250000)⟩, ⟨areaIndex (1,6,7), true, (46759/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [11, 305, 38, 70, 11], ⟨areaIndex (3,4,7), false, (39921/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [12, 306, 39, 71, 19, 82, 297], ⟨areaIndex (1,7,9), true, (3433/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 10, 313, 6, 358, 36, 357], ⟨areaIndex (0,2,6), true, (144787/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [17, 11, 314, 7, 336, 29], ⟨areaIndex (2,1,6), true, (52241/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [18, 12, 315, 8, 18], ⟨areaIndex (3,4,6), false, (316147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [19, 13, 316, 9, 28, 17], ⟨areaIndex (3,5,6), false, (59677/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [20, 14, 317, 10, 92, 23], ⟨areaIndex (5,1,6), true, (211791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [21, 15, 318, 11, 74, 310, 303], ⟨areaIndex (5,6,9), true, (56617/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (5,6,9), true, (56617/500000)⟩, ⟨areaIndex (5,1,6), true, (211791/1000000)⟩, ⟨areaIndex (3,5,6), false, (59677/250000)⟩, ⟨areaIndex (3,4,6), false, (316147/1000000)⟩, ⟨areaIndex (2,1,6), true, (52241/500000)⟩, ⟨areaIndex (0,2,6), true, (144787/1000000)⟩, ⟨areaIndex (1,7,9), true, (3433/15625)⟩, ⟨areaIndex (3,4,7), false, (39921/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [20, 1, 319, 11, 22, 25], ⟨areaIndex (4,1,6), false, (299159/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [21, 2, 320, 12, 324, 25, 48], ⟨areaIndex (4,6,8), true, (19007/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [22, 3, 321, 13, 291, 313, 283], ⟨areaIndex (4,6,9), false, (38553/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [23, 4, 322, 14, 23], ⟨areaIndex (5,1,6), false, (82593/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [33, 56, 14, 323, 35, 29, 28], ⟨areaIndex (4,5,6), true, (82481/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [34, 57, 15, 324, 33, 94, 28], ⟨areaIndex (4,6,9), true, (368979/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 5,7, true⟩, [35, 58, 16, 325, 52, 51, 309], ⟨areaIndex (5,6,7), true, (25331/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [28, 52, 317, 320, 38, 103], ⟨areaIndex (3,4,7), true, (86689/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,4,7), true, (86689/500000)⟩, ⟨areaIndex (5,6,7), true, (25331/200000)⟩, ⟨areaIndex (4,6,9), true, (368979/1000000)⟩, ⟨areaIndex (4,5,6), true, (82481/250000)⟩, ⟨areaIndex (5,1,6), false, (82593/250000)⟩, ⟨areaIndex (4,6,9), false, (38553/62500)⟩, ⟨areaIndex (4,6,8), true, (19007/100000)⟩, ⟨areaIndex (4,1,6), false, (299159/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,5, false⟩, [29, 53, 318, 321, 27, 102], ⟨areaIndex (3,5,7), false, (52743/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [30, 54, 319, 322, 31, 29], ⟨areaIndex (3,1,7), false, (257711/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, false⟩, [31, 55, 320, 323, 13, 12, 329], ⟨areaIndex (3,6,7), false, (223247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [32, 56, 321, 324, 334, 94, 38], ⟨areaIndex (3,7,8), true, (5501/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, true⟩, [33, 57, 322, 325, 36, 59], ⟨areaIndex (4,7,8), true, (57737/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,1, true⟩, [34, 58, 323, 326, 34], ⟨areaIndex (5,1,7), false, (301107/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [297, 317, 1, 327, 71, 27, 72], ⟨areaIndex (2,6,7), true, (61697/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [298, 318, 2, 328, 27, 26, 25], ⟨areaIndex (3,6,7), true, (47477/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,6,7), true, (47477/250000)⟩, ⟨areaIndex (2,6,7), true, (61697/500000)⟩, ⟨areaIndex (5,1,7), false, (301107/1000000)⟩, ⟨areaIndex (4,7,8), true, (57737/500000)⟩, ⟨areaIndex (3,7,8), true, (5501/31250)⟩, ⟨areaIndex (3,6,7), false, (223247/1000000)⟩, ⟨areaIndex (3,1,7), false, (257711/500000)⟩, ⟨areaIndex (3,5,7), false, (52743/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [299, 319, 3, 329, 44, 91, 98], ⟨areaIndex (3,7,9), true, (231141/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [300, 320, 4, 330, 11, 17, 60], ⟨areaIndex (6,7,9), true, (48717/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [299, 24, 324, 328, 36, 366, 77], ⟨areaIndex (0,6,7), true, (126401/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [16, 1, 325, 28, 90, 367, 364], ⟨areaIndex (0,1,7), true, (26933/250000)⟩⟩, ⟨.polynomial 86, [25, 38, 77], ⟨areaIndex (0,2,4), true, (29023/62500)⟩⟩, ⟨.polynomial 115, [26, 82, 34], ⟨areaIndex (0,2,5), true, (52081/125000)⟩⟩, ⟨.polynomial 87, [27, 81, 348], ⟨areaIndex (0,2,9), true, (13373/31250)⟩⟩, ⟨.polynomial 87, [320, 28, 349], ⟨areaIndex (0,6,9), false, (67559/200000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,6,9), false, (67559/200000)⟩, ⟨areaIndex (0,2,9), true, (13373/31250)⟩, ⟨areaIndex (0,2,5), true, (52081/125000)⟩, ⟨areaIndex (0,2,4), true, (29023/62500)⟩, ⟨areaIndex (0,1,7), true, (26933/250000)⟩, ⟨areaIndex (0,6,7), true, (126401/1000000)⟩, ⟨areaIndex (6,7,9), true, (48717/250000)⟩, ⟨areaIndex (3,7,9), true, (231141/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 44, [77, 42, 36], ⟨areaIndex (0,3,4), true, (471427/1000000)⟩⟩, ⟨.polynomial 45, [78, 6, 9], ⟨areaIndex (0,3,7), true, (51953/125000)⟩⟩, ⟨.polynomial 47, [76, 34, 332], ⟨areaIndex (0,4,9), true, (417259/1000000)⟩⟩, ⟨.polynomial 88, [84, 31, 43], ⟨areaIndex (2,4,1), true, (522547/1000000)⟩⟩, ⟨.polynomial 50, [41, 32, 29], ⟨areaIndex (2,5,1), true, (41371/100000)⟩⟩, ⟨.polynomial 51, [33, 14, 44], ⟨areaIndex (2,1,7), true, (6483/15625)⟩⟩, ⟨.polynomial 0, [34, 356, 44], ⟨areaIndex (2,1,9), true, (201047/500000)⟩⟩, ⟨.polynomial 52, [23, 77, 344], ⟨areaIndex (3,4,5), true, (415931/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,4,5), true, (415931/1000000)⟩, ⟨areaIndex (2,1,9), true, (201047/500000)⟩, ⟨areaIndex (2,1,7), true, (6483/15625)⟩, ⟨areaIndex (2,5,1), true, (41371/100000)⟩, ⟨areaIndex (2,4,1), true, (522547/1000000)⟩, ⟨areaIndex (0,4,9), true, (417259/1000000)⟩, ⟨areaIndex (0,3,7), true, (51953/125000)⟩, ⟨areaIndex (0,3,4), true, (471427/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [44, 351, 48], ⟨areaIndex (3,4,1), true, (140899/250000)⟩⟩, ⟨.polynomial 54, [25, 16, 339], ⟨areaIndex (3,4,9), true, (497519/1000000)⟩⟩, ⟨.polynomial 89, [45, 353, 35], ⟨areaIndex (3,5,1), true, (243103/500000)⟩⟩, ⟨.polynomial 55, [354, 19, 50], ⟨areaIndex (3,1,7), true, (58743/125000)⟩⟩, ⟨.polynomial 55, [26, 355, 20], ⟨areaIndex (1,6,7), false, (116257/500000)⟩⟩, ⟨.polynomial 56, [356, 47, 89], ⟨areaIndex (3,1,8), true, (200563/500000)⟩⟩, ⟨.polynomial 57, [357, 103, 52], ⟨areaIndex (3,1,9), true, (215153/500000)⟩⟩, ⟨.polynomial 90, [352, 26, 342], ⟨areaIndex (4,5,8), true, (150737/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (4,5,8), true, (150737/500000)⟩, ⟨areaIndex (3,1,9), true, (215153/500000)⟩, ⟨areaIndex (3,1,8), true, (200563/500000)⟩, ⟨areaIndex (1,6,7), false, (116257/500000)⟩, ⟨areaIndex (3,1,7), true, (58743/125000)⟩, ⟨areaIndex (3,5,1), true, (243103/500000)⟩, ⟨areaIndex (3,4,9), true, (497519/1000000)⟩, ⟨areaIndex (3,4,1), true, (140899/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 2, [350, 346, 46], ⟨areaIndex (4,1,9), true, (25357/62500)⟩⟩, ⟨.polynomial 58, [50, 347, 23], ⟨areaIndex (4,6,9), true, (396943/1000000)⟩⟩, ⟨.polynomial 91, [29, 348, 93], ⟨areaIndex (4,8,9), true, (21721/62500)⟩⟩, ⟨.polynomial 92, [22, 387, 48, 91, 341], ⟨areaIndex (0,4,6), true, (72723/500000)⟩⟩, ⟨.polynomial 116, [0, 389, 17, 392, 20], ⟨areaIndex (0,4,1), true, (154921/1000000)⟩⟩, ⟨.polynomial 117, [23, 371, 50, 111, 342], ⟨areaIndex (2,5,6), true, (100997/1000000)⟩⟩, ⟨.polynomial 59, [389, 57, 386, 14, 49], ⟨areaIndex (2,3,5), true, (175719/1000000)⟩⟩, ⟨.polynomial 118, [0, 370, 386, 15, 77], ⟨areaIndex (2,3,4), true, (50853/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,3,4), true, (50853/500000)⟩, ⟨areaIndex (2,3,5), true, (175719/1000000)⟩, ⟨areaIndex (2,5,6), true, (100997/1000000)⟩, ⟨areaIndex (0,4,1), true, (154921/1000000)⟩, ⟨areaIndex (0,4,6), true, (72723/500000)⟩, ⟨areaIndex (4,8,9), true, (21721/62500)⟩, ⟨areaIndex (4,6,9), true, (396943/1000000)⟩, ⟨areaIndex (4,1,9), true, (25357/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 119, [0, 32, 388, 40, 51], ⟨areaIndex (2,3,7), true, (3503/31250)⟩⟩, ⟨.polynomial 60, [1, 114, 389, 15, 52], ⟨areaIndex (2,3,9), true, (189041/1000000)⟩⟩, ⟨.polynomial 61, [18, 12, 373, 15, 72], ⟨areaIndex (3,5,8), true, (327749/1000000)⟩⟩, ⟨.polynomial 120, [18, 35, 43, 370, 41], ⟨areaIndex (3,4,6), true, (238941/1000000)⟩⟩, ⟨.polynomial 121, [27, 77, 7, 20, 74], ⟨areaIndex (0,4,5), true, (22299/62500)⟩⟩, ⟨.polynomial 4, [28, 13, 0, 376, 72], ⟨areaIndex (0,4,8), true, (77993/250000)⟩⟩, ⟨.polynomial 93, [6, 101, 26, 377, 76], ⟨areaIndex (2,4,8), true, (124853/1000000)⟩⟩, ⟨.polynomial 6, [23, 365, 22, 368, 76], ⟨areaIndex (3,4,7), true, (93507/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,4,7), true, (93507/500000)⟩, ⟨areaIndex (2,4,8), true, (124853/1000000)⟩, ⟨areaIndex (0,4,8), true, (77993/250000)⟩, ⟨areaIndex (0,4,5), true, (22299/62500)⟩, ⟨areaIndex (3,4,6), true, (238941/1000000)⟩, ⟨areaIndex (3,5,8), true, (327749/1000000)⟩, ⟨areaIndex (2,3,9), true, (189041/1000000)⟩, ⟨areaIndex (2,3,7), true, (3503/31250)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 7, [23, 16, 379, 81, 75], ⟨areaIndex (4,1,8), true, (360793/1000000)⟩⟩, ⟨.polynomial 122, [10, 52, 11, 25, 59], ⟨areaIndex (2,4,5), true, (83769/200000)⟩⟩, ⟨.polynomial 123, [11, 51, 12, 104, 60], ⟨areaIndex (2,5,7), true, (156509/1000000)⟩⟩, ⟨.polynomial 124, [30, 361, 0, 363, 45], ⟨areaIndex (2,5,9), true, (88059/500000)⟩⟩, ⟨.polynomial 8, [25, 373, 106, 85, 79], ⟨areaIndex (5,1,7), true, (87207/500000)⟩⟩, ⟨.polynomial 10, [26, 363, 107, 365, 47], ⟨areaIndex (3,5,9), true, (4909/25000)⟩⟩, ⟨.polynomial 66, [11, 364, 0, 365, 53], ⟨areaIndex (5,8,9), true, (46207/250000)⟩⟩, ⟨.polynomial 125, [413, 79, 411, 88, 59], ⟨areaIndex (0,4,1), true, (6653/40000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,4,1), true, (6653/40000)⟩, ⟨areaIndex (5,8,9), true, (46207/250000)⟩, ⟨areaIndex (3,5,9), true, (4909/25000)⟩, ⟨areaIndex (5,1,7), true, (87207/500000)⟩, ⟨areaIndex (2,5,9), true, (88059/500000)⟩, ⟨areaIndex (2,5,7), true, (156509/1000000)⟩, ⟨areaIndex (2,4,5), true, (83769/200000)⟩, ⟨areaIndex (4,1,8), true, (360793/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 96, [0, 116, 412, 7, 63], ⟨areaIndex (0,1,8), true, (184001/1000000)⟩⟩, ⟨.polynomial 126, [30, 8, 27, 90, 87], ⟨areaIndex (5,1,8), true, (244981/500000)⟩⟩, ⟨.polynomial 127, [385, 25, 27, 82, 88], ⟨areaIndex (1,6,9), true, (3383/15625)⟩⟩, ⟨.polynomial 128, [31, 10, 29, 377, 89], ⟨areaIndex (1,7,8), true, (319711/1000000)⟩⟩, ⟨.polynomial 97, [30, 27, 29, 11, 90], ⟨areaIndex (1,8,9), true, (245739/500000)⟩⟩, ⟨.polynomial 129, [98, 32, 388, 1, 33], ⟨areaIndex (1,6,8), false, (47751/200000)⟩⟩, ⟨.polynomial 130, [26, 389, 418, 18, 69], ⟨areaIndex (0,3,6), true, (59747/500000)⟩⟩, ⟨.polynomial 131, [0, 80, 27, 55, 74], ⟨areaIndex (0,6,7), true, (25719/200000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,6,7), true, (25719/200000)⟩, ⟨areaIndex (0,3,6), true, (59747/500000)⟩, ⟨areaIndex (1,6,8), false, (47751/200000)⟩, ⟨areaIndex (1,8,9), true, (245739/500000)⟩, ⟨areaIndex (1,7,8), true, (319711/1000000)⟩, ⟨areaIndex (1,6,9), true, (3383/15625)⟩, ⟨areaIndex (5,1,8), true, (244981/500000)⟩, ⟨areaIndex (0,1,8), true, (184001/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 132, [420, 56, 0, 391, 35], ⟨areaIndex (0,3,6), true, (127393/1000000)⟩⟩, ⟨.polynomial 133, [421, 71, 417, 89, 3], ⟨areaIndex (0,4,6), true, (166689/1000000)⟩⟩, ⟨.polynomial 134, [0, 7, 422, 32, 73], ⟨areaIndex (0,6,9), true, (244037/1000000)⟩⟩, ⟨.polynomial 134, [51, 74, 423, 33, 8], ⟨areaIndex (0,4,6), false, (296237/1000000)⟩⟩, ⟨.polynomial 135, [420, 34, 1, 74, 0], ⟨areaIndex (6,8,9), true, (281193/1000000)⟩⟩, ⟨.polynomial 136, [425, 0, 421, 10, 53], ⟨areaIndex (1,6,8), true, (5481/40000)⟩⟩, ⟨.polynomial 137, [418, 73, 32, 26, 80], ⟨areaIndex (2,4,6), true, (229633/1000000)⟩⟩, ⟨.polynomial 99, [419, 95, 0, 398, 82], ⟨areaIndex (2,1,6), true, (68761/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,1,6), true, (68761/500000)⟩, ⟨areaIndex (2,4,6), true, (229633/1000000)⟩, ⟨areaIndex (1,6,8), true, (5481/40000)⟩, ⟨areaIndex (6,8,9), true, (281193/1000000)⟩, ⟨areaIndex (0,4,6), false, (296237/1000000)⟩, ⟨areaIndex (0,6,9), true, (244037/1000000)⟩, ⟨areaIndex (0,4,6), true, (166689/1000000)⟩, ⟨areaIndex (0,3,6), true, (127393/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 138, [420, 38, 406, 28, 97], ⟨areaIndex (3,6,9), true, (75577/500000)⟩⟩, ⟨.polynomial 139, [2, 3, 1, 79, 80], ⟨areaIndex (2,6,8), true, (96277/500000)⟩⟩, ⟨.polynomial 140, [93, 98, 401, 77, 85], ⟨areaIndex (5,1,6), true, (233547/1000000)⟩⟩, ⟨.polynomial 141, [402, 41, 2, 99, 86], ⟨areaIndex (1,6,9), true, (115247/500000)⟩⟩, ⟨.polynomial 142, [58, 394, 64, 28, 74], ⟨areaIndex (0,4,7), true, (57041/500000)⟩⟩, ⟨.polynomial 143, [36, 24, 55, 131, 75], ⟨areaIndex (2,5,7), true, (158321/1000000)⟩⟩, ⟨.polynomial 68, [132, 396, 50, 399, 72], ⟨areaIndex (3,4,7), true, (95669/500000)⟩⟩, ⟨.polynomial 68, [133, 397, 51, 400, 94], ⟨areaIndex (5,1,7), true, (180397/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (5,1,7), true, (180397/1000000)⟩, ⟨areaIndex (3,4,7), true, (95669/500000)⟩, ⟨areaIndex (2,5,7), true, (158321/1000000)⟩, ⟨areaIndex (0,4,7), true, (57041/500000)⟩, ⟨areaIndex (1,6,9), true, (115247/500000)⟩, ⟨areaIndex (5,1,6), true, (233547/1000000)⟩, ⟨areaIndex (2,6,8), true, (96277/500000)⟩, ⟨areaIndex (3,6,9), true, (75577/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 144, [1, 391, 76, 401, 79], ⟨areaIndex (4,7,8), true, (64777/500000)⟩⟩, ⟨.polynomial 145, [392, 95, 391, 21, 75], ⟨areaIndex (7,8,9), true, (83303/500000)⟩⟩, ⟨.polynomial 146, [67, 394, 435, 30, 382], ⟨areaIndex (0,5,9), true, (61/625)⟩⟩, ⟨.polynomial 100, [431, 64, 417, 66, 41, 17, 390], ⟨areaIndex (3,6,9), true, (165447/1000000)⟩⟩, ⟨.polynomial 147, [411, 7, 76, 28, 56, 18, 55], ⟨areaIndex (0,3,4), true, (518379/1000000)⟩⟩, ⟨.polynomial 15, [61, 441, 118, 20, 58, 19, 115], ⟨areaIndex (0,5,6), true, (127273/500000)⟩⟩, ⟨.polynomial 16, [62, 438, 54, 21, 417, 0, 124], ⟨areaIndex (0,4,6), true, (93123/500000)⟩⟩, ⟨.polynomial 148, [405, 22, 59, 0, 8, 443, 117], ⟨areaIndex (0,6,7), true, (181089/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,6,7), true, (181089/1000000)⟩, ⟨areaIndex (0,4,6), true, (93123/500000)⟩, ⟨areaIndex (0,5,6), true, (127273/500000)⟩, ⟨areaIndex (0,3,4), true, (518379/1000000)⟩, ⟨areaIndex (3,6,9), true, (165447/1000000)⟩, ⟨areaIndex (0,5,9), true, (61/625)⟩, ⟨areaIndex (7,8,9), true, (83303/500000)⟩, ⟨areaIndex (4,7,8), true, (64777/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 17, [55, 23, 57, 1, 62, 444, 118], ⟨areaIndex (0,6,9), true, (13763/50000)⟩⟩, ⟨.polynomial 17, [119, 73, 56, 24, 63, 445, 58], ⟨areaIndex (0,4,6), false, (11211/40000)⟩⟩, ⟨.polynomial 149, [11, 442, 9, 25, 421, 2, 0], ⟨areaIndex (3,7,8), true, (182463/1000000)⟩⟩, ⟨.polynomial 150, [422, 2, 56, 26, 65, 443, 1], ⟨areaIndex (3,8,9), true, (207193/500000)⟩⟩, ⟨.polynomial 151, [31, 27, 0, 448, 61, 444, 76], ⟨areaIndex (3,1,8), true, (417907/1000000)⟩⟩, ⟨.polynomial 152, [68, 445, 420, 47, 49, 36, 100], ⟨areaIndex (0,3,8), true, (26197/62500)⟩⟩, ⟨.polynomial 153, [412, 0, 66, 48, 15, 37, 124], ⟨areaIndex (0,7,8), true, (68251/200000)⟩⟩, ⟨.polynomial 154, [422, 0, 87, 38, 67, 447, 398], ⟨areaIndex (1,6,7), true, (191779/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (1,6,7), true, (191779/1000000)⟩, ⟨areaIndex (0,7,8), true, (68251/200000)⟩, ⟨areaIndex (0,3,8), true, (26197/62500)⟩, ⟨areaIndex (3,1,8), true, (417907/1000000)⟩, ⟨areaIndex (3,8,9), true, (207193/500000)⟩, ⟨areaIndex (3,7,8), true, (182463/1000000)⟩, ⟨areaIndex (0,4,6), false, (11211/40000)⟩, ⟨areaIndex (0,6,9), true, (13763/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 154, [423, 1, 88, 39, 68, 448, 67], ⟨areaIndex (0,3,8), true, (59343/125000)⟩⟩, ⟨.polynomial 155, [130, 449, 22, 51, 100, 40, 104], ⟨areaIndex (0,5,8), true, (278103/500000)⟩⟩, ⟨.polynomial 156, [131, 9, 122, 15, 101, 451, 102], ⟨areaIndex (0,4,9), true, (457247/1000000)⟩⟩, ⟨.polynomial 157, [107, 59, 15, 49, 45, 28, 109], ⟨areaIndex (2,4,9), true, (527439/1000000)⟩⟩, ⟨.polynomial 158, [2, 434, 45, 113, 17, 26, 143], ⟨areaIndex (2,5,6), true, (60251/500000)⟩⟩, ⟨.polynomial 70, [77, 29, 134, 449, 76, 0, 129], ⟨areaIndex (2,4,6), true, (8161/31250)⟩⟩, ⟨.polynomial 71, [53, 450, 9, 0, 433, 30, 132], ⟨areaIndex (2,6,8), true, (48061/200000)⟩⟩, ⟨.polynomial 159, [23, 451, 75, 2, 157, 31, 131], ⟨areaIndex (2,6,7), true, (155381/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,6,7), true, (155381/1000000)⟩, ⟨areaIndex (2,6,8), true, (48061/200000)⟩, ⟨areaIndex (2,4,6), true, (8161/31250)⟩, ⟨areaIndex (2,5,6), true, (60251/500000)⟩, ⟨areaIndex (2,4,9), true, (527439/1000000)⟩, ⟨areaIndex (0,4,9), true, (457247/1000000)⟩, ⟨areaIndex (0,5,8), true, (278103/500000)⟩, ⟨areaIndex (0,3,8), true, (59343/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 160, [46, 438, 49, 32, 416, 1, 392], ⟨areaIndex (2,5,6), true, (4227/31250)⟩⟩, ⟨.polynomial 161, [113, 64, 21, 27, 51, 1, 115], ⟨areaIndex (2,7,9), true, (1817/6250)⟩⟩, ⟨.polynomial 162, [82, 3, 109, 453, 125, 59, 117], ⟨areaIndex (2,5,8), true, (30303/62500)⟩⟩, ⟨.polynomial 163, [115, 454, 23, 0, 53, 4, 117], ⟨areaIndex (2,8,9), true, (288917/500000)⟩⟩, ⟨.polynomial 164, [23, 442, 21, 66, 43, 8, 413], ⟨areaIndex (3,4,6), true, (8177/31250)⟩⟩, ⟨.polynomial 165, [44, 3, 21, 67, 91, 443, 106], ⟨areaIndex (0,2,9), true, (246189/500000)⟩⟩, ⟨.polynomial 166, [45, 2, 462, 68, 13, 444, 415], ⟨areaIndex (3,6,8), true, (117571/500000)⟩⟩, ⟨.polynomial 167, [55, 445, 467, 11, 24, 88, 416], ⟨areaIndex (4,1,6), true, (60551/250000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (4,1,6), true, (60551/250000)⟩, ⟨areaIndex (3,6,8), true, (117571/500000)⟩, ⟨areaIndex (0,2,9), true, (246189/500000)⟩, ⟨areaIndex (3,4,6), true, (8177/31250)⟩, ⟨areaIndex (2,8,9), true, (288917/500000)⟩, ⟨areaIndex (2,5,8), true, (30303/62500)⟩, ⟨areaIndex (2,7,9), true, (1817/6250)⟩, ⟨areaIndex (2,5,6), true, (4227/31250)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 168, [83, 417, 468, 6, 100, 446, 24], ⟨areaIndex (2,1,9), false, (106881/200000)⟩⟩, ⟨.polynomial 73, [469, 5, 465, 90, 56, 447, 418], ⟨areaIndex (1,6,8), true, (94031/500000)⟩⟩, ⟨.polynomial 169, [90, 448, 117, 72, 5, 62, 124], ⟨areaIndex (2,4,9), true, (308189/500000)⟩⟩, ⟨.polynomial 170, [126, 2, 90, 449, 3, 73, 442], ⟨areaIndex (2,4,9), false, (760749/1000000)⟩⟩, ⟨.polynomial 170, [91, 450, 4, 74, 443, 1, 3], ⟨areaIndex (3,4,6), true, (145511/500000)⟩⟩, ⟨.polynomial 170, [92, 451, 5, 75, 444, 2, 128], ⟨areaIndex (2,1,9), true, (98387/200000)⟩⟩, ⟨.polynomial 171, [124, 76, 7, 3, 449, 452, 129], ⟨areaIndex (2,8,9), true, (18733/31250)⟩⟩, ⟨.polynomial 172, [39, 77, 91, 67, 173, 1, 147], ⟨areaIndex (2,7,9), true, (62977/200000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,7,9), true, (62977/200000)⟩, ⟨areaIndex (2,8,9), true, (18733/31250)⟩, ⟨areaIndex (2,1,9), true, (98387/200000)⟩, ⟨areaIndex (3,4,6), true, (145511/500000)⟩, ⟨areaIndex (2,4,9), false, (760749/1000000)⟩, ⟨areaIndex (2,4,9), true, (308189/500000)⟩, ⟨areaIndex (1,6,8), true, (94031/500000)⟩, ⟨areaIndex (2,1,9), false, (106881/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 173, [117, 7, 24, 78, 92, 454, 447], ⟨areaIndex (2,7,9), false, (42307/100000)⟩⟩, ⟨.polynomial 173, [448, 1, 25, 79, 93, 455, 8], ⟨areaIndex (3,6,7), true, (10221/50000)⟩⟩, ⟨.polynomial 174, [449, 3, 8, 80, 29, 456, 9], ⟨areaIndex (3,6,8), true, (60893/250000)⟩⟩, ⟨.polynomial 175, [156, 4, 74, 71, 91, 5, 7], ⟨areaIndex (5,1,8), true, (556619/1000000)⟩⟩, ⟨.polynomial 176, [445, 5, 435, 9, 43, 72, 3], ⟨areaIndex (4,5,8), true, (160599/500000)⟩⟩, ⟨.polynomial 177, [12, 136, 49, 85, 459, 100, 53], ⟨areaIndex (3,4,9), false, (84617/125000)⟩⟩, ⟨.polynomial 178, [51, 457, 12, 102, 2, 9, 156], ⟨areaIndex (5,6,8), true, (101207/250000)⟩⟩, ⟨.polynomial 179, [114, 73, 28, 88, 17, 103, 11], ⟨areaIndex (0,3,5), true, (494677/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,3,5), true, (494677/1000000)⟩, ⟨areaIndex (5,6,8), true, (101207/250000)⟩, ⟨areaIndex (3,4,9), false, (84617/125000)⟩, ⟨areaIndex (4,5,8), true, (160599/500000)⟩, ⟨areaIndex (5,1,8), true, (556619/1000000)⟩, ⟨areaIndex (3,6,8), true, (60893/250000)⟩, ⟨areaIndex (3,6,7), true, (10221/50000)⟩, ⟨areaIndex (2,7,9), false, (42307/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 180, [141, 74, 462, 0, 39, 89, 138], ⟨areaIndex (0,2,9), true, (514451/1000000)⟩⟩, ⟨.polynomial 180, [142, 75, 463, 1, 40, 90, 434], ⟨areaIndex (3,5,6), true, (42671/200000)⟩⟩, ⟨.polynomial 181, [74, 0, 486, 106, 43, 103, 137], ⟨areaIndex (0,3,5), true, (68827/125000)⟩⟩, ⟨.polynomial 182, [75, 77, 98, 0, 484, 107, 159], ⟨areaIndex (0,4,9), true, (487333/1000000)⟩⟩, ⟨.polynomial 183, [16, 142, 30, 78, 466, 108, 93], ⟨areaIndex (4,6,9), false, (521489/1000000)⟩⟩, ⟨.polynomial 183, [31, 79, 99, 94, 467, 109, 143], ⟨areaIndex (2,4,9), true, (669067/1000000)⟩⟩, ⟨.polynomial 184, [53, 103, 52, 109, 448, 41, 132], ⟨areaIndex (4,8,9), true, (182871/500000)⟩⟩, ⟨.polynomial 185, [506, 51, 488, 483, 6, 462, 22], ⟨areaIndex (0,3,6), true, (134503/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,3,6), true, (134503/1000000)⟩, ⟨areaIndex (4,8,9), true, (182871/500000)⟩, ⟨areaIndex (2,4,9), true, (669067/1000000)⟩, ⟨areaIndex (4,6,9), false, (521489/1000000)⟩, ⟨areaIndex (0,4,9), true, (487333/1000000)⟩, ⟨areaIndex (0,3,5), true, (68827/125000)⟩, ⟨areaIndex (3,5,6), true, (42671/200000)⟩, ⟨areaIndex (0,2,9), true, (514451/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 186, [179, 147, 1, 0, 4, 13, 52], ⟨areaIndex (0,4,8), false, (263921/500000)⟩⟩, ⟨.polynomial 186, [180, 148, 91, 53, 2, 1, 14], ⟨areaIndex (0,4,9), false, (158491/250000)⟩⟩, ⟨.polynomial 187, [88, 15, 13, 486, 91, 8, 149], ⟨areaIndex (2,5,8), true, (250719/500000)⟩⟩, ⟨.polynomial 188, [172, 16, 90, 9, 14, 466, 150], ⟨areaIndex (5,1,8), true, (24397/40000)⟩⟩, ⟨.polynomial 189, [91, 56, 5, 467, 107, 17, 151], ⟨areaIndex (1,8,9), true, (38061/62500)⟩⟩, ⟨.polynomial 189, [429, 152, 92, 57, 6, 468, 18], ⟨areaIndex (4,1,9), false, (510877/1000000)⟩⟩, ⟨.polynomial 190, [62, 58, 452, 469, 454, 20, 152], ⟨areaIndex (1,7,9), true, (120453/500000)⟩⟩, ⟨.polynomial 191, [431, 153, 88, 470, 455, 20, 59], ⟨areaIndex (5,1,8), false, (94341/125000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (5,1,8), false, (94341/125000)⟩, ⟨areaIndex (1,7,9), true, (120453/500000)⟩, ⟨areaIndex (4,1,9), false, (510877/1000000)⟩, ⟨areaIndex (1,8,9), true, (38061/62500)⟩, ⟨areaIndex (5,1,8), true, (24397/40000)⟩, ⟨areaIndex (2,5,8), true, (250719/500000)⟩, ⟨areaIndex (0,4,9), false, (158491/250000)⟩, ⟨areaIndex (0,4,8), false, (263921/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 191, [432, 154, 89, 471, 456, 21, 4], ⟨areaIndex (3,6,9), false, (102363/500000)⟩⟩, ⟨.polynomial 192, [89, 23, 501, 66, 58, 117, 152], ⟨areaIndex (0,3,7), true, (58213/125000)⟩⟩, ⟨.polynomial 193, [5, 200, 91, 118, 458, 55, 2], ⟨areaIndex (3,7,9), true, (258241/1000000)⟩⟩, ⟨.polynomial 194, [33, 0, 6, 25, 71, 56, 145], ⟨areaIndex (6,8,9), true, (83469/200000)⟩⟩, ⟨.polynomial 195, [466, 56, 5, 479, 462, 55, 6], ⟨areaIndex (3,7,8), true, (39073/200000)⟩⟩, ⟨.polynomial 196, [505, 2, 61, 118, 137, 65, 120], ⟨areaIndex (0,3,9), true, (515083/1000000)⟩⟩, ⟨.polynomial 197, [502, 117, 2, 94, 61, 101, 193], ⟨areaIndex (4,1,6), true, (12787/50000)⟩⟩, ⟨.polynomial 197, [194, 158, 503, 118, 3, 95, 62], ⟨areaIndex (4,1,8), false, (488133/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (4,1,8), false, (488133/1000000)⟩, ⟨areaIndex (4,1,6), true, (12787/50000)⟩, ⟨areaIndex (0,3,9), true, (515083/1000000)⟩, ⟨areaIndex (3,7,8), true, (39073/200000)⟩, ⟨areaIndex (6,8,9), true, (83469/200000)⟩, ⟨areaIndex (3,7,9), true, (258241/1000000)⟩, ⟨areaIndex (0,3,7), true, (58213/125000)⟩, ⟨areaIndex (3,6,9), false, (102363/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 198, [500, 119, 486, 127, 110, 1, 7], ⟨areaIndex (2,4,1), true, (676469/1000000)⟩⟩, ⟨.polynomial 199, [112, 104, 4, 0, 500, 471, 183], ⟨areaIndex (2,7,8), true, (140067/500000)⟩⟩, ⟨.polynomial 22, [33, 183, 464, 1, 102, 472, 121], ⟨areaIndex (2,5,7), false, (4883/15625)⟩⟩, ⟨.polynomial 75, [24, 469, 209, 23, 9, 474, 29], ⟨areaIndex (0,5,7), true, (24729/100000)⟩⟩, ⟨.polynomial 200, [467, 22, 2, 475, 17, 470, 1], ⟨areaIndex (4,8,9), true, (431693/1000000)⟩⟩, ⟨.polynomial 201, [85, 0, 43, 23, 54, 124, 24], ⟨areaIndex (2,1,8), true, (271039/500000)⟩⟩, ⟨.polynomial 202, [530, 161, 118, 72, 73, 53, 168], ⟨areaIndex (0,2,4), true, (530731/1000000)⟩⟩, ⟨.polynomial 203, [531, 32, 506, 73, 62, 54, 169], ⟨areaIndex (0,2,8), true, (32869/62500)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,2,8), true, (32869/62500)⟩, ⟨areaIndex (0,2,4), true, (530731/1000000)⟩, ⟨areaIndex (2,1,8), true, (271039/500000)⟩, ⟨areaIndex (4,8,9), true, (431693/1000000)⟩, ⟨areaIndex (0,5,7), true, (24729/100000)⟩, ⟨areaIndex (2,5,7), false, (4883/15625)⟩, ⟨areaIndex (2,7,8), true, (140067/500000)⟩, ⟨areaIndex (2,4,1), true, (676469/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 204, [1, 471, 113, 4, 0, 481, 23], ⟨areaIndex (2,5,7), true, (12233/50000)⟩⟩, ⟨.polynomial 205, [2, 471, 29, 0, 32, 482, 45], ⟨areaIndex (0,5,7), true, (284499/1000000)⟩⟩, ⟨.polynomial 76, [77, 473, 493, 0, 65, 483, 25], ⟨areaIndex (3,5,7), true, (225103/1000000)⟩⟩, ⟨.polynomial 206, [78, 473, 31, 0, 13, 484, 37], ⟨areaIndex (0,5,7), true, (152017/500000)⟩⟩, ⟨.polynomial 207, [108, 474, 131, 0, 517, 485, 26], ⟨areaIndex (5,1,7), true, (232611/1000000)⟩⟩, ⟨.polynomial 208, [125, 0, 12, 2, 514, 486, 195], ⟨areaIndex (2,5,7), true, (285283/1000000)⟩⟩, ⟨.polynomial 208, [196, 11, 126, 1, 515, 487, 13], ⟨areaIndex (3,5,7), false, (125573/500000)⟩⟩, ⟨.polynomial 209, [127, 478, 498, 1, 514, 488, 0], ⟨areaIndex (2,4,8), true, (177741/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (2,4,8), true, (177741/1000000)⟩, ⟨areaIndex (3,5,7), false, (125573/500000)⟩, ⟨areaIndex (2,5,7), true, (285283/1000000)⟩, ⟨areaIndex (5,1,7), true, (232611/1000000)⟩, ⟨areaIndex (0,5,7), true, (152017/500000)⟩, ⟨areaIndex (3,5,7), true, (225103/1000000)⟩, ⟨areaIndex (0,5,7), true, (284499/1000000)⟩, ⟨areaIndex (2,5,7), true, (12233/50000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 25, [16, 13, 10, 489, 0, 3, 479], ⟨areaIndex (2,4,1), false, (653653/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,4,1), false, (653653/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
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
  exact false_of_endpoints (index := areaIndex (2,4,1))
    (l := 16) (u := 0) (low := (676469/1000000)) (high := (653653/1000000))
    hstate57 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmppmmmm
