module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFBoundsRppmpm

/-! The scalar contradiction of the BC/EF route Rppmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rppmpmpmp

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.BC_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,5) true, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,9) true, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (3,5,6) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((173958983399/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-32414620880547/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    apply Bracket.fact_intro (0,5,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-113626161/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((45210011/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,5,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-29109504054837/552200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((205403634263/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-4474635833053/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-143188352199/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((757658818671/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((53290121142591/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-877545169/13750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb12 := (Bracket.fact (2,6,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,4)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (2,7,4) false
    exact h
  let tb13 := (Bracket.fact (2,7,4) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,8,5) true) :: tb13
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
  have hf15 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb16 := (Bracket.fact (7,8,2) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,9,3) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb18 := (Bracket.fact (7,9,4) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 5) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,2,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 5 true
            [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((163510220934469/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 2) (W 4) (W 5) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb19 := (Bracket.fact (2,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (4,5,8), false, (47901103/125500000)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,4,9), false, (51959052743/63001000000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (115344513/251000000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,7), false, (1723689/2510000)⟩, ⟨areaIndex (0,2,4), false, (33232426779739/50200000000000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (135655487/251000000)⟩, ⟨areaIndex (3,4,9), true, (347/500)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (87489779065531/251000000000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (540159/1000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (54142387097/100000000000)⟩, ⟨areaIndex (0,3,4), true, (87744744883673/251000000000000)⟩, ⟨areaIndex (0,2,7), true, (7276690233/63001000000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (11022977179/63001000000)⟩, ⟨areaIndex (0,2,4), true, (11022977179/63001000000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (47901103/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((47901103/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51959052743/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51959052743/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (115344513/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((115344513/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (1723689/2510000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((1723689/2510000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (33232426779739/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((33232426779739/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (135655487/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-135655487/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (87489779065531/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-87489779065531/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (540159/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-540159/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (54142387097/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-54142387097/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (87744744883673/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-87744744883673/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (7276690233/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-7276690233/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11022977179/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11022977179/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (11022977179/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11022977179/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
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
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 4 7 3 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 6 7 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (5,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 3 9 4 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 5 7 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C52

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.2
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 33, 26], ⟨areaIndex (3,4,7), false, (13677/50000)⟩⟩, ⟨.polynomial 1, [63, 47, 60, 51, 14], ⟨areaIndex (2,3,1), true, (57539/500000)⟩⟩, ⟨.polynomial 2, [41, 31, 38, 36, 3], ⟨areaIndex (3,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 3, [60, 26, 56, 41, 2], ⟨areaIndex (0,4,1), true, (354803/1000000)⟩⟩, ⟨.polynomial 3, [61, 27, 57, 42, 15], ⟨areaIndex (3,4,7), true, (12889/100000)⟩⟩, ⟨.polynomial 4, [61, 31, 59, 38, 9], ⟨areaIndex (0,5,7), true, (83017/500000)⟩⟩, ⟨.polynomial 5, [41, 32, 39, 34, 10], ⟨areaIndex (5,1,7), true, (134371/1000000)⟩⟩, ⟨.polynomial 6, [66, 45, 3, 5, 13], ⟨areaIndex (0,3,1), true, (120219/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,1), true, (120219/1000000)⟩, ⟨areaIndex (5,1,7), true, (134371/1000000)⟩, ⟨areaIndex (0,5,7), true, (83017/500000)⟩, ⟨areaIndex (3,4,7), true, (12889/100000)⟩, ⟨areaIndex (0,4,1), true, (354803/1000000)⟩, ⟨areaIndex (3,4,6), true, (120173/1000000)⟩, ⟨areaIndex (2,3,1), true, (57539/500000)⟩, ⟨areaIndex (3,4,7), false, (13677/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [0, 30, 60, 46, 19], ⟨areaIndex (3,1,9), true, (50281/500000)⟩⟩, ⟨.polynomial 8, [57, 35, 53, 42, 8], ⟨areaIndex (2,5,7), true, (5059/40000)⟩⟩, ⟨.polynomial 9, [46, 26, 1, 35, 11], ⟨areaIndex (4,1,9), true, (49067/500000)⟩⟩, ⟨.polynomial 10, [7, 44, 34, 67, 64, 46, 15], ⟨areaIndex (0,1,7), true, (290751/1000000)⟩⟩, ⟨.polynomial 11, [36, 45, 33, 47, 35, 46, 16], ⟨areaIndex (1,6,7), true, (9233/50000)⟩⟩, ⟨.polynomial 12, [34, 45, 30, 47, 32, 46, 17], ⟨areaIndex (6,7,9), true, (65873/500000)⟩⟩, ⟨.polynomial 13, [76, 41, 70, 59, 74, 11, 21], ⟨areaIndex (0,4,6), true, (32313/250000)⟩⟩, ⟨.polynomial 14, [50, 36, 46, 41, 49, 38, 14], ⟨areaIndex (5,1,6), true, (123493/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (5,1,6), true, (123493/500000)⟩, ⟨areaIndex (0,4,6), true, (32313/250000)⟩, ⟨areaIndex (6,7,9), true, (65873/500000)⟩, ⟨areaIndex (1,6,7), true, (9233/50000)⟩, ⟨areaIndex (0,1,7), true, (290751/1000000)⟩, ⟨areaIndex (4,1,9), true, (49067/500000)⟩, ⟨areaIndex (2,5,7), true, (5059/40000)⟩, ⟨areaIndex (3,1,9), true, (50281/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [50, 33, 45, 42, 48, 37, 15], ⟨areaIndex (5,6,9), true, (158093/1000000)⟩⟩, ⟨.polynomial 16, [79, 32, 73, 58, 77, 47, 24], ⟨areaIndex (0,6,7), true, (19993/200000)⟩⟩, ⟨.polynomial 17, [71, 12, 44], ⟨areaIndex (0,4,5), true, (176017/500000)⟩⟩, ⟨.polynomial 18, [72, 7, 42], ⟨areaIndex (0,4,1), true, (476751/1000000)⟩⟩, ⟨.polynomial 19, [5, 71, 40], ⟨areaIndex (0,4,8), true, (78813/250000)⟩⟩, ⟨.polynomial 20, [3, 72, 35], ⟨areaIndex (0,7,8), true, (57193/200000)⟩⟩, ⟨.polynomial 21, [71, 67, 19], ⟨areaIndex (2,3,4), true, (306173/1000000)⟩⟩, ⟨.polynomial 22, [67, 13, 49], ⟨areaIndex (2,4,5), true, (12499/40000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,4,5), true, (12499/40000)⟩, ⟨areaIndex (2,3,4), true, (306173/1000000)⟩, ⟨areaIndex (0,7,8), true, (57193/200000)⟩, ⟨areaIndex (0,4,8), true, (78813/250000)⟩, ⟨areaIndex (0,4,1), true, (476751/1000000)⟩, ⟨areaIndex (0,4,5), true, (176017/500000)⟩, ⟨areaIndex (0,6,7), true, (19993/200000)⟩, ⟨areaIndex (5,6,9), true, (158093/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [19, 57, 50], ⟨areaIndex (3,4,5), true, (31489/100000)⟩⟩, ⟨.polynomial 24, [59, 54, 8], ⟨areaIndex (3,5,9), true, (344093/1000000)⟩⟩, ⟨.polynomial 25, [49, 47, 13], ⟨areaIndex (4,1,6), true, (18533/50000)⟩⟩, ⟨.polynomial 26, [48, 44, 13], ⟨areaIndex (4,6,9), true, (158873/500000)⟩⟩, ⟨.polynomial 27, [55, 28], ⟨areaIndex (5,6,8), true, (21863/125000)⟩⟩, ⟨.polynomial 28, [6], ⟨areaIndex (2,3,1), true, (306173/1000000)⟩⟩, ⟨.polynomial 29, [68], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.polynomial 30, [6], ⟨areaIndex (3,5,1), false, (68511/100000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,5,1), false, (68511/100000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (2,3,1), true, (306173/1000000)⟩, ⟨areaIndex (5,6,8), true, (21863/125000)⟩, ⟨areaIndex (4,6,9), true, (158873/500000)⟩, ⟨areaIndex (4,1,6), true, (18533/50000)⟩, ⟨areaIndex (3,5,9), true, (344093/1000000)⟩, ⟨areaIndex (3,4,5), true, (31489/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [44, 62, 14, 87, 11, 69, 50], ⟨areaIndex (4,6,8), true, (61549/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [43, 0, 84, 18, 95, 10, 80], ⟨areaIndex (2,3,6), true, (3729/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [42, 31, 79, 0, 94, 90, 15], ⟨areaIndex (0,5,6), true, (258617/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [40, 2, 75, 80, 93, 88, 13], ⟨areaIndex (0,6,7), true, (124387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [40, 62, 69, 31, 92, 17], ⟨areaIndex (0,5,7), true, (90407/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [41, 63, 70, 32, 7, 83, 80], ⟨areaIndex (2,1,7), true, (45677/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [41, 11, 69, 35, 12, 63, 54], ⟨areaIndex (5,6,9), true, (12449/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [7, 23, 70, 73, 101, 99, 98], ⟨areaIndex (0,2,6), true, (52063/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,6), true, (52063/500000)⟩, ⟨areaIndex (5,6,9), true, (12449/62500)⟩, ⟨areaIndex (2,1,7), true, (45677/125000)⟩, ⟨areaIndex (0,5,7), true, (90407/500000)⟩, ⟨areaIndex (0,6,7), true, (124387/1000000)⟩, ⟨areaIndex (0,5,6), true, (258617/1000000)⟩, ⟨areaIndex (2,3,6), true, (3729/31250)⟩, ⟨areaIndex (4,6,8), true, (61549/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [8, 24, 71, 74, 15, 78], ⟨areaIndex (3,4,6), true, (136951/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [9, 25, 72, 75, 45, 10], ⟨areaIndex (4,5,6), false, (188159/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [10, 26, 73, 76, 10], ⟨areaIndex (5,1,6), false, (49911/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 58, 64, 69, 104, 103, 3], ⟨areaIndex (0,2,7), true, (139139/1000000)⟩⟩, ⟨.polynomial 31, [97, 7, 70], ⟨areaIndex (0,4,5), true, (183407/500000)⟩⟩, ⟨.polynomial 32, [11, 90, 4], ⟨areaIndex (2,3,4), true, (349279/1000000)⟩⟩, ⟨.polynomial 33, [90, 8, 69], ⟨areaIndex (2,4,1), true, (68927/125000)⟩⟩, ⟨.polynomial 34, [81, 76, 8], ⟨areaIndex (3,5,9), true, (12037/31250)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,9), true, (12037/31250)⟩, ⟨areaIndex (2,4,1), true, (68927/125000)⟩, ⟨areaIndex (2,3,4), true, (349279/1000000)⟩, ⟨areaIndex (0,4,5), true, (183407/500000)⟩, ⟨areaIndex (0,2,7), true, (139139/1000000)⟩, ⟨areaIndex (5,1,6), false, (49911/100000)⟩, ⟨areaIndex (4,5,6), false, (188159/500000)⟩, ⟨areaIndex (3,4,6), true, (136951/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 35, [86, 77, 7, 39, 50], ⟨areaIndex (3,1,6), true, (23739/250000)⟩⟩, ⟨.polynomial 4, [105, 75, 4, 82, 53], ⟨areaIndex (0,5,7), true, (36761/200000)⟩⟩, ⟨.polynomial 6, [109, 88, 30, 20, 56], ⟨areaIndex (0,3,1), true, (240173/1000000)⟩⟩, ⟨.polynomial 7, [0, 40, 103, 89, 62], ⟨areaIndex (3,1,9), true, (23403/200000)⟩⟩, ⟨.polynomial 36, [90, 68, 0, 80, 20], ⟨areaIndex (4,1,9), true, (115301/1000000)⟩⟩, ⟨.polynomial 10, [33, 86, 76, 109, 106, 88, 57], ⟨areaIndex (0,1,7), true, (31543/100000)⟩⟩, ⟨.polynomial 11, [27, 87, 75, 89, 77, 88, 58], ⟨areaIndex (1,6,7), true, (20321/100000)⟩⟩, ⟨.polynomial 12, [76, 7, 72, 89, 27, 88, 59], ⟨areaIndex (6,7,9), true, (161077/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (6,7,9), true, (161077/1000000)⟩, ⟨areaIndex (1,6,7), true, (20321/100000)⟩, ⟨areaIndex (0,1,7), true, (31543/100000)⟩, ⟨areaIndex (4,1,9), true, (115301/1000000)⟩, ⟨areaIndex (3,1,9), true, (23403/200000)⟩, ⟨areaIndex (0,3,1), true, (240173/1000000)⟩, ⟨areaIndex (0,5,7), true, (36761/200000)⟩, ⟨areaIndex (3,1,6), true, (23739/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [32, 7, 83, 26, 101, 91, 59], ⟨areaIndex (2,5,6), true, (11791/62500)⟩⟩, ⟨.polynomial 38, [118, 8, 37, 23, 116, 16, 63], ⟨areaIndex (0,3,6), true, (12299/125000)⟩⟩, ⟨.polynomial 13, [120, 85, 114, 103, 118, 17, 65], ⟨areaIndex (0,4,6), true, (2663/20000)⟩⟩, ⟨.polynomial 14, [94, 80, 10, 85, 93, 82, 16], ⟨areaIndex (3,4,7), true, (67863/500000)⟩⟩, ⟨.polynomial 39, [14, 53, 13, 93, 30, 86, 63], ⟨areaIndex (2,5,7), true, (7227/50000)⟩⟩, ⟨.polynomial 40, [3, 25, 91], ⟨areaIndex (0,3,7), true, (315779/1000000)⟩⟩, ⟨.polynomial 17, [115, 12, 88], ⟨areaIndex (0,4,5), true, (73961/200000)⟩⟩, ⟨.polynomial 18, [116, 9, 86], ⟨areaIndex (0,4,1), true, (50143/100000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,1), true, (50143/100000)⟩, ⟨areaIndex (0,4,5), true, (73961/200000)⟩, ⟨areaIndex (0,3,7), true, (315779/1000000)⟩, ⟨areaIndex (2,5,7), true, (7227/50000)⟩, ⟨areaIndex (3,4,7), true, (67863/500000)⟩, ⟨areaIndex (0,4,6), true, (2663/20000)⟩, ⟨areaIndex (0,3,6), true, (12299/125000)⟩, ⟨areaIndex (2,5,6), true, (11791/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 19, [5, 115, 31], ⟨areaIndex (0,4,8), true, (5457/15625)⟩⟩, ⟨.polynomial 41, [31, 8, 99], ⟨areaIndex (2,3,5), true, (50123/125000)⟩⟩, ⟨.polynomial 22, [110, 5, 92], ⟨areaIndex (2,4,5), true, (16527/50000)⟩⟩, ⟨.polynomial 23, [7, 100, 93], ⟨areaIndex (3,4,5), true, (160863/500000)⟩⟩, ⟨.polynomial 25, [91, 89, 13], ⟨areaIndex (4,1,6), true, (38921/100000)⟩⟩, ⟨.polynomial 26, [90, 86, 13], ⟨areaIndex (4,6,9), true, (347077/1000000)⟩⟩, ⟨.polynomial 28, [24], ⟨areaIndex (2,3,1), true, (349279/1000000)⟩⟩, ⟨.polynomial 30, [3], ⟨areaIndex (3,5,1), false, (339137/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,5,1), false, (339137/500000)⟩, ⟨areaIndex (2,3,1), true, (349279/1000000)⟩, ⟨areaIndex (4,6,9), true, (347077/1000000)⟩, ⟨areaIndex (4,1,6), true, (38921/100000)⟩, ⟨areaIndex (3,4,5), true, (160863/500000)⟩, ⟨areaIndex (2,4,5), true, (16527/50000)⟩, ⟨areaIndex (2,3,5), true, (50123/125000)⟩, ⟨areaIndex (0,4,8), true, (5457/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [84, 102, 36, 14, 7, 109, 90], ⟨areaIndex (4,6,8), true, (63851/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [82, 44, 124, 38, 135, 7, 120], ⟨areaIndex (2,3,6), true, (62839/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [82, 33, 119, 0, 134, 130, 11], ⟨areaIndex (0,5,6), true, (52741/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [83, 34, 120, 1, 31, 13, 128], ⟨areaIndex (0,6,7), true, (66983/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [80, 102, 109, 16, 132, 13], ⟨areaIndex (0,5,7), true, (184411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [81, 103, 110, 17, 11, 10], ⟨areaIndex (2,5,7), true, (148043/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [82, 104, 111, 18, 7, 31, 121], ⟨areaIndex (2,1,7), true, (389761/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [82, 10, 30, 38, 114, 107], ⟨areaIndex (5,1,6), true, (253373/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (5,1,6), true, (253373/1000000)⟩, ⟨areaIndex (2,1,7), true, (389761/1000000)⟩, ⟨areaIndex (2,5,7), true, (148043/1000000)⟩, ⟨areaIndex (0,5,7), true, (184411/1000000)⟩, ⟨areaIndex (0,6,7), true, (66983/500000)⟩, ⟨areaIndex (0,5,6), true, (52741/200000)⟩, ⟨areaIndex (2,3,6), true, (62839/500000)⟩, ⟨areaIndex (4,6,8), true, (63851/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [83, 11, 31, 39, 32, 105, 96], ⟨areaIndex (5,6,9), true, (44549/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [83, 11, 110, 40, 119, 29], ⟨areaIndex (3,1,6), true, (12211/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 0, 116, 144, 142, 141], ⟨areaIndex (0,2,6), true, (26201/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 3, 1, 117, 139, 32], ⟨areaIndex (0,3,6), true, (110909/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [12, 4, 2, 118, 16, 122], ⟨areaIndex (3,4,6), true, (35373/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 5, 3, 119, 89, 54], ⟨areaIndex (4,5,6), false, (372303/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 6, 4, 120, 14], ⟨areaIndex (5,1,6), false, (243793/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 102, 108, 113, 148, 147, 4], ⟨areaIndex (0,2,7), true, (8741/62500)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,2,7), true, (8741/62500)⟩, ⟨areaIndex (5,1,6), false, (243793/500000)⟩, ⟨areaIndex (4,5,6), false, (372303/1000000)⟩, ⟨areaIndex (3,4,6), true, (35373/250000)⟩, ⟨areaIndex (0,3,6), true, (110909/1000000)⟩, ⟨areaIndex (0,2,6), true, (26201/250000)⟩, ⟨areaIndex (3,1,6), true, (12211/125000)⟩, ⟨areaIndex (5,6,9), true, (44549/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 42, [4, 12, 118], ⟨areaIndex (0,3,7), true, (2703/8000)⟩⟩, ⟨.polynomial 31, [142, 12, 115], ⟨areaIndex (0,4,5), true, (370411/1000000)⟩⟩, ⟨.polynomial 32, [16, 135, 5], ⟨areaIndex (2,3,4), true, (36017/100000)⟩⟩, ⟨.polynomial 43, [135, 13, 117], ⟨areaIndex (2,4,5), true, (334043/1000000)⟩⟩, ⟨.polynomial 33, [136, 13, 115], ⟨areaIndex (2,4,1), true, (575761/1000000)⟩⟩, ⟨.polynomial 34, [127, 122, 12], ⟨areaIndex (3,5,9), true, (81749/200000)⟩⟩, ⟨.polynomial 35, [132, 123, 9, 42, 96], ⟨areaIndex (3,1,6), true, (98333/1000000)⟩⟩, ⟨.polynomial 4, [151, 121, 5, 128, 99], ⟨areaIndex (0,5,7), true, (184533/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,7), true, (184533/1000000)⟩, ⟨areaIndex (3,1,6), true, (98333/1000000)⟩, ⟨areaIndex (3,5,9), true, (81749/200000)⟩, ⟨areaIndex (2,4,1), true, (575761/1000000)⟩, ⟨areaIndex (2,4,5), true, (334043/1000000)⟩, ⟨areaIndex (2,3,4), true, (36017/100000)⟩, ⟨areaIndex (0,4,5), true, (370411/1000000)⟩, ⟨areaIndex (0,3,7), true, (2703/8000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [155, 134, 32, 25, 102], ⟨areaIndex (0,3,1), true, (136727/500000)⟩⟩, ⟨.polynomial 7, [0, 44, 149, 135, 108], ⟨areaIndex (3,1,9), true, (127587/1000000)⟩⟩, ⟨.polynomial 36, [136, 114, 0, 126, 26], ⟨areaIndex (4,1,9), true, (29597/250000)⟩⟩, ⟨.polynomial 10, [35, 132, 122, 155, 152, 134, 103], ⟨areaIndex (0,1,7), true, (12817/40000)⟩⟩, ⟨.polynomial 11, [31, 133, 121, 135, 123, 134, 104], ⟨areaIndex (1,6,7), true, (51741/250000)⟩⟩, ⟨.polynomial 12, [122, 7, 118, 135, 31, 134, 105], ⟨areaIndex (6,7,9), true, (171781/1000000)⟩⟩, ⟨.polynomial 37, [10, 7, 129, 31, 147, 137, 105], ⟨areaIndex (2,5,6), true, (206001/1000000)⟩⟩, ⟨.polynomial 13, [165, 130, 159, 148, 163, 18, 110], ⟨areaIndex (0,4,6), true, (67103/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,4,6), true, (67103/500000)⟩, ⟨areaIndex (2,5,6), true, (206001/1000000)⟩, ⟨areaIndex (6,7,9), true, (171781/1000000)⟩, ⟨areaIndex (1,6,7), true, (51741/250000)⟩, ⟨areaIndex (0,1,7), true, (12817/40000)⟩, ⟨areaIndex (4,1,9), true, (29597/250000)⟩, ⟨areaIndex (3,1,9), true, (127587/1000000)⟩, ⟨areaIndex (0,3,1), true, (136727/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [139, 125, 9, 130, 138, 127, 17], ⟨areaIndex (3,4,7), true, (69789/500000)⟩⟩, ⟨.polynomial 39, [14, 98, 12, 138, 34, 131, 108], ⟨areaIndex (2,5,7), true, (76683/500000)⟩⟩, ⟨.polynomial 17, [159, 10, 132], ⟨areaIndex (0,4,5), true, (370533/1000000)⟩⟩, ⟨.polynomial 18, [160, 7, 130], ⟨areaIndex (0,4,1), true, (20257/40000)⟩⟩, ⟨.polynomial 19, [4, 159, 35], ⟨areaIndex (0,4,8), true, (88727/250000)⟩⟩, ⟨.polynomial 41, [35, 6, 143], ⟨areaIndex (2,3,5), true, (424679/1000000)⟩⟩, ⟨.polynomial 22, [154, 4, 136], ⟨areaIndex (2,4,5), true, (169683/500000)⟩⟩, ⟨.polynomial 23, [6, 144, 137], ⟨areaIndex (3,4,5), true, (162789/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,4,5), true, (162789/500000)⟩, ⟨areaIndex (2,4,5), true, (169683/500000)⟩, ⟨areaIndex (2,3,5), true, (424679/1000000)⟩, ⟨areaIndex (0,4,8), true, (88727/250000)⟩, ⟨areaIndex (0,4,1), true, (20257/40000)⟩, ⟨areaIndex (0,4,5), true, (370533/1000000)⟩, ⟨areaIndex (2,5,7), true, (76683/500000)⟩, ⟨areaIndex (3,4,7), true, (69789/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [135, 133, 11], ⟨areaIndex (4,1,6), true, (98241/250000)⟩⟩, ⟨.polynomial 26, [134, 130, 11], ⟨areaIndex (4,6,9), true, (357781/1000000)⟩⟩, ⟨.polynomial 28, [23], ⟨areaIndex (2,3,1), true, (36017/100000)⟩⟩, ⟨.polynomial 30, [3], ⟨areaIndex (3,5,1), false, (337211/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [128, 146, 40, 32, 7, 153, 134], ⟨areaIndex (4,6,8), true, (32117/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [126, 88, 168, 42, 179, 7, 164], ⟨areaIndex (2,3,6), true, (2003/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [126, 33, 163, 0, 178, 174, 11], ⟨areaIndex (0,5,6), true, (264589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [127, 34, 164, 1, 31, 30, 172], ⟨areaIndex (0,6,7), true, (2751/20000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,6,7), true, (2751/20000)⟩, ⟨areaIndex (0,5,6), true, (264589/1000000)⟩, ⟨areaIndex (2,3,6), true, (2003/15625)⟩, ⟨areaIndex (4,6,8), true, (32117/250000)⟩, ⟨areaIndex (3,5,1), false, (337211/500000)⟩, ⟨areaIndex (2,3,1), true, (36017/100000)⟩, ⟨areaIndex (4,6,9), true, (357781/1000000)⟩, ⟨areaIndex (4,1,6), true, (98241/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [124, 146, 153, 15, 176, 13], ⟨areaIndex (0,5,7), true, (92279/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [125, 147, 154, 16, 11, 10], ⟨areaIndex (2,5,7), true, (2416/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [126, 148, 155, 17, 7, 29, 165], ⟨areaIndex (2,1,7), true, (99223/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [126, 10, 28, 38, 158, 151], ⟨areaIndex (5,1,6), true, (256163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [127, 11, 29, 39, 30, 149, 140], ⟨areaIndex (5,6,9), true, (234559/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [127, 11, 154, 40, 163, 27], ⟨areaIndex (3,1,6), true, (50073/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 0, 160, 188, 186, 185], ⟨areaIndex (0,2,6), true, (105171/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 3, 1, 161, 183, 30], ⟨areaIndex (0,3,6), true, (23621/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,3,6), true, (23621/200000)⟩, ⟨areaIndex (0,2,6), true, (105171/1000000)⟩, ⟨areaIndex (3,1,6), true, (50073/500000)⟩, ⟨areaIndex (5,6,9), true, (234559/1000000)⟩, ⟨areaIndex (5,1,6), true, (256163/1000000)⟩, ⟨areaIndex (2,1,7), true, (99223/250000)⟩, ⟨areaIndex (2,5,7), true, (2416/15625)⟩, ⟨areaIndex (0,5,7), true, (92279/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [12, 4, 2, 162, 16, 166], ⟨areaIndex (3,4,6), true, (28809/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 5, 3, 163, 133, 98], ⟨areaIndex (4,5,6), false, (37013/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 6, 4, 164, 14], ⟨areaIndex (5,1,6), false, (120319/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 146, 152, 157, 192, 191, 4], ⟨areaIndex (0,2,7), true, (35061/250000)⟩⟩, ⟨.polynomial 42, [4, 12, 162], ⟨areaIndex (0,3,7), true, (69731/200000)⟩⟩, ⟨.polynomial 31, [186, 12, 159], ⟨areaIndex (0,4,5), true, (185279/500000)⟩⟩, ⟨.polynomial 32, [16, 179, 5], ⟨areaIndex (2,3,4), true, (365237/1000000)⟩⟩, ⟨.polynomial 43, [179, 13, 161], ⟨areaIndex (2,4,5), true, (21289/62500)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,4,5), true, (21289/62500)⟩, ⟨areaIndex (2,3,4), true, (365237/1000000)⟩, ⟨areaIndex (0,4,5), true, (185279/500000)⟩, ⟨areaIndex (0,3,7), true, (69731/200000)⟩, ⟨areaIndex (0,2,7), true, (35061/250000)⟩, ⟨areaIndex (5,1,6), false, (120319/250000)⟩, ⟨areaIndex (4,5,6), false, (37013/100000)⟩, ⟨areaIndex (3,4,6), true, (28809/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [180, 13, 159], ⟨areaIndex (2,4,1), true, (145723/250000)⟩⟩, ⟨.polynomial 34, [171, 166, 12], ⟨areaIndex (3,5,9), true, (420559/1000000)⟩⟩, ⟨.polynomial 35, [176, 167, 9, 40, 140], ⟨areaIndex (3,1,6), true, (100541/1000000)⟩⟩, ⟨.polynomial 44, [200, 162, 192, 2, 150], ⟨areaIndex (2,4,7), true, (93601/1000000)⟩⟩, ⟨.polynomial 45, [28, 41, 178, 165, 142], ⟨areaIndex (4,5,1), true, (124993/1000000)⟩⟩, ⟨.polynomial 4, [197, 167, 7, 174, 145], ⟨areaIndex (0,5,7), true, (184563/1000000)⟩⟩, ⟨.polynomial 5, [177, 168, 175, 1, 146], ⟨areaIndex (5,1,7), true, (134671/1000000)⟩⟩, ⟨.polynomial 6, [202, 181, 35, 28, 149], ⟨areaIndex (0,3,1), true, (281737/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,1), true, (281737/1000000)⟩, ⟨areaIndex (5,1,7), true, (134671/1000000)⟩, ⟨areaIndex (0,5,7), true, (184563/1000000)⟩, ⟨areaIndex (4,5,1), true, (124993/1000000)⟩, ⟨areaIndex (2,4,7), true, (93601/1000000)⟩, ⟨areaIndex (3,1,6), true, (100541/1000000)⟩, ⟨areaIndex (3,5,9), true, (420559/1000000)⟩, ⟨areaIndex (2,4,1), true, (145723/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 7, [0, 45, 196, 182, 155], ⟨areaIndex (3,1,9), true, (13001/100000)⟩⟩, ⟨.polynomial 36, [183, 161, 0, 4, 29], ⟨areaIndex (4,1,9), true, (59897/500000)⟩⟩, ⟨.polynomial 10, [38, 179, 169, 202, 199, 181, 150], ⟨areaIndex (0,1,7), true, (80359/250000)⟩⟩, ⟨.polynomial 11, [34, 180, 168, 182, 170, 181, 151], ⟨areaIndex (1,6,7), true, (207723/1000000)⟩⟩, ⟨.polynomial 12, [169, 10, 165, 182, 34, 181, 152], ⟨areaIndex (6,7,9), true, (88169/500000)⟩⟩, ⟨.polynomial 37, [13, 10, 176, 34, 194, 184, 152], ⟨areaIndex (2,5,6), true, (26383/125000)⟩⟩, ⟨.polynomial 46, [9, 179, 37, 12, 177, 5, 152], ⟨areaIndex (5,1,6), true, (258461/1000000)⟩⟩, ⟨.polynomial 13, [213, 178, 207, 196, 211, 22, 158], ⟨areaIndex (0,4,6), true, (134799/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,6), true, (134799/1000000)⟩, ⟨areaIndex (5,1,6), true, (258461/1000000)⟩, ⟨areaIndex (2,5,6), true, (26383/125000)⟩, ⟨areaIndex (6,7,9), true, (88169/500000)⟩, ⟨areaIndex (1,6,7), true, (207723/1000000)⟩, ⟨areaIndex (0,1,7), true, (80359/250000)⟩, ⟨areaIndex (4,1,9), true, (59897/500000)⟩, ⟨areaIndex (3,1,9), true, (13001/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 14, [187, 173, 13, 178, 186, 175, 21], ⟨areaIndex (3,4,7), true, (28367/200000)⟩⟩, ⟨.polynomial 47, [169, 0, 8, 179, 15, 176, 37], ⟨areaIndex (4,7,9), true, (95479/1000000)⟩⟩, ⟨.polynomial 39, [19, 11, 17, 187, 39, 180, 157], ⟨areaIndex (2,5,7), true, (7809/50000)⟩⟩, ⟨.polynomial 17, [208, 13, 181], ⟨areaIndex (0,4,5), true, (370563/1000000)⟩⟩, ⟨.polynomial 18, [209, 9, 179], ⟨areaIndex (0,4,1), true, (126859/250000)⟩⟩, ⟨.polynomial 19, [5, 208, 40], ⟨areaIndex (0,4,8), true, (356267/1000000)⟩⟩, ⟨.polynomial 41, [40, 8, 192], ⟨areaIndex (2,3,5), true, (6754/15625)⟩⟩, ⟨.polynomial 22, [19, 4, 185], ⟨areaIndex (2,4,5), true, (342781/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,4,5), true, (342781/1000000)⟩, ⟨areaIndex (2,3,5), true, (6754/15625)⟩, ⟨areaIndex (0,4,8), true, (356267/1000000)⟩, ⟨areaIndex (0,4,1), true, (126859/250000)⟩, ⟨areaIndex (0,4,5), true, (370563/1000000)⟩, ⟨areaIndex (2,5,7), true, (7809/50000)⟩, ⟨areaIndex (4,7,9), true, (95479/1000000)⟩, ⟨areaIndex (3,4,7), true, (28367/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 48, [20, 37, 183], ⟨areaIndex (2,4,1), true, (583493/1000000)⟩⟩, ⟨.polynomial 23, [8, 194, 187], ⟨areaIndex (3,4,5), true, (65567/200000)⟩⟩, ⟨.polynomial 49, [23, 192, 14], ⟨areaIndex (3,1,7), true, (25079/62500)⟩⟩, ⟨.polynomial 25, [186, 184, 15], ⟨areaIndex (4,1,6), true, (393723/1000000)⟩⟩, ⟨.polynomial 26, [185, 10, 15], ⟨areaIndex (4,6,9), true, (364817/1000000)⟩⟩, ⟨.polynomial 28, [30], ⟨areaIndex (2,3,1), true, (365237/1000000)⟩⟩, ⟨.polynomial 29, [25], ⟨areaIndex (3,4,1), false, (875007/1000000)⟩⟩, ⟨.polynomial 30, [5], ⟨areaIndex (3,5,1), false, (134433/200000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,5,1), false, (134433/200000)⟩, ⟨areaIndex (3,4,1), false, (875007/1000000)⟩, ⟨areaIndex (2,3,1), true, (365237/1000000)⟩, ⟨areaIndex (4,6,9), true, (364817/1000000)⟩, ⟨areaIndex (4,1,6), true, (393723/1000000)⟩, ⟨areaIndex (3,1,7), true, (25079/62500)⟩, ⟨areaIndex (3,4,5), true, (65567/200000)⟩, ⟨areaIndex (2,4,1), true, (583493/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [180, 198, 48, 40, 10, 205, 186], ⟨areaIndex (4,6,8), true, (32163/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [180, 192, 22, 222, 230, 8], ⟨areaIndex (2,4,7), true, (3747/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [179, 141, 221, 51, 232, 11, 217], ⟨areaIndex (2,3,6), true, (32249/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [179, 42, 216, 0, 231, 227, 15], ⟨areaIndex (0,5,6), true, (264833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [180, 43, 217, 1, 40, 39, 225], ⟨areaIndex (0,6,7), true, (27867/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [177, 199, 206, 20, 229, 17], ⟨areaIndex (0,5,7), true, (46141/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [178, 200, 207, 21, 15, 14], ⟨areaIndex (2,5,7), true, (156849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [179, 201, 208, 22, 9, 14, 218], ⟨areaIndex (2,1,7), true, (199741/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,1,7), true, (199741/500000)⟩, ⟨areaIndex (2,5,7), true, (156849/1000000)⟩, ⟨areaIndex (0,5,7), true, (46141/250000)⟩, ⟨areaIndex (0,6,7), true, (27867/200000)⟩, ⟨areaIndex (0,5,6), true, (264833/1000000)⟩, ⟨areaIndex (2,3,6), true, (32249/250000)⟩, ⟨areaIndex (2,4,7), true, (3747/40000)⟩, ⟨areaIndex (4,6,8), true, (32163/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [9, 12, 37, 47, 38, 201, 192], ⟨areaIndex (5,6,9), true, (24039/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [10, 200, 14, 24, 39, 202, 193], ⟨areaIndex (5,7,9), true, (63907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [180, 13, 207, 49, 216, 33], ⟨areaIndex (3,1,6), true, (20193/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 28, 0, 213, 241, 239, 238], ⟨areaIndex (0,2,6), true, (105311/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 29, 1, 214, 236, 36], ⟨areaIndex (0,3,6), true, (120307/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [13, 30, 2, 215, 19, 219], ⟨areaIndex (3,4,6), true, (9079/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 31, 3, 216, 186, 151], ⟨areaIndex (4,5,6), false, (36927/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [15, 32, 4, 217, 15], ⟨areaIndex (5,1,6), false, (2391/5000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (5,1,6), false, (2391/5000)⟩, ⟨areaIndex (4,5,6), false, (36927/100000)⟩, ⟨areaIndex (3,4,6), true, (9079/62500)⟩, ⟨areaIndex (0,3,6), true, (120307/1000000)⟩, ⟨areaIndex (0,2,6), true, (105311/1000000)⟩, ⟨areaIndex (3,1,6), true, (20193/200000)⟩, ⟨areaIndex (5,7,9), true, (63907/500000)⟩, ⟨areaIndex (5,6,9), true, (24039/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 199, 205, 210, 245, 244, 4], ⟨areaIndex (0,2,7), true, (28079/200000)⟩⟩, ⟨.polynomial 42, [4, 12, 215], ⟨areaIndex (0,3,7), true, (176321/500000)⟩⟩, ⟨.polynomial 31, [239, 12, 212], ⟨areaIndex (0,4,5), true, (92641/250000)⟩⟩, ⟨.polynomial 32, [16, 232, 5], ⟨areaIndex (2,3,4), true, (18363/50000)⟩⟩, ⟨.polynomial 43, [18, 13, 214], ⟨areaIndex (2,4,5), true, (85881/250000)⟩⟩, ⟨.polynomial 33, [19, 13, 212], ⟨areaIndex (2,4,1), true, (586157/1000000)⟩⟩, ⟨.polynomial 34, [224, 219, 13], ⟨areaIndex (3,5,9), true, (42639/100000)⟩⟩, ⟨.polynomial 35, [229, 220, 9, 46, 193], ⟨areaIndex (3,1,6), true, (101157/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,1,6), true, (101157/1000000)⟩, ⟨areaIndex (3,5,9), true, (42639/100000)⟩, ⟨areaIndex (2,4,1), true, (586157/1000000)⟩, ⟨areaIndex (2,4,5), true, (85881/250000)⟩, ⟨areaIndex (2,3,4), true, (18363/50000)⟩, ⟨areaIndex (0,4,5), true, (92641/250000)⟩, ⟨areaIndex (0,3,7), true, (176321/500000)⟩, ⟨areaIndex (0,2,7), true, (28079/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [253, 215, 245, 2, 203], ⟨areaIndex (2,4,7), true, (23501/250000)⟩⟩, ⟨.polynomial 45, [31, 47, 231, 218, 195], ⟨areaIndex (4,5,1), true, (31469/250000)⟩⟩, ⟨.polynomial 5, [229, 220, 227, 0, 198], ⟨areaIndex (5,1,7), true, (2697/20000)⟩⟩, ⟨.polynomial 6, [254, 233, 38, 29, 201], ⟨areaIndex (0,3,1), true, (142543/500000)⟩⟩, ⟨.polynomial 7, [0, 50, 248, 234, 207], ⟨areaIndex (3,1,9), true, (131069/1000000)⟩⟩, ⟨.polynomial 36, [235, 213, 0, 3, 29], ⟨areaIndex (4,1,9), true, (60283/500000)⟩⟩, ⟨.polynomial 10, [41, 231, 221, 254, 251, 233, 202], ⟨areaIndex (0,1,7), true, (8041/25000)⟩⟩, ⟨.polynomial 11, [35, 232, 220, 234, 222, 233, 203], ⟨areaIndex (1,6,7), true, (207877/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,6,7), true, (207877/1000000)⟩, ⟨areaIndex (0,1,7), true, (8041/25000)⟩, ⟨areaIndex (4,1,9), true, (60283/500000)⟩, ⟨areaIndex (3,1,9), true, (131069/1000000)⟩, ⟨areaIndex (0,3,1), true, (142543/500000)⟩, ⟨areaIndex (5,1,7), true, (2697/20000)⟩, ⟨areaIndex (4,5,1), true, (31469/250000)⟩, ⟨areaIndex (2,4,7), true, (23501/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 12, [221, 9, 46, 234, 35, 233, 204], ⟨areaIndex (6,7,9), true, (44861/250000)⟩⟩, ⟨.polynomial 37, [12, 9, 228, 35, 246, 236, 34], ⟨areaIndex (2,5,6), true, (106807/500000)⟩⟩, ⟨.polynomial 46, [8, 231, 38, 11, 229, 5, 204], ⟨areaIndex (5,1,6), true, (262089/1000000)⟩⟩, ⟨.polynomial 13, [265, 230, 259, 248, 263, 21, 210], ⟨areaIndex (0,4,6), true, (67541/500000)⟩⟩, ⟨.polynomial 14, [239, 225, 12, 230, 238, 227, 20], ⟨areaIndex (3,4,7), true, (142867/1000000)⟩⟩, ⟨.polynomial 47, [221, 0, 8, 231, 14, 228, 37], ⟨areaIndex (4,7,9), true, (1514/15625)⟩⟩, ⟨.polynomial 39, [18, 11, 16, 239, 40, 232, 39], ⟨areaIndex (2,5,7), true, (78859/500000)⟩⟩, ⟨.polynomial 50, [245, 29, 9, 240, 10, 233, 209], ⟨areaIndex (5,1,7), true, (16991/125000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (5,1,7), true, (16991/125000)⟩, ⟨areaIndex (2,5,7), true, (78859/500000)⟩, ⟨areaIndex (4,7,9), true, (1514/15625)⟩, ⟨areaIndex (3,4,7), true, (142867/1000000)⟩, ⟨areaIndex (0,4,6), true, (67541/500000)⟩, ⟨areaIndex (5,1,6), true, (262089/1000000)⟩, ⟨areaIndex (2,5,6), true, (106807/500000)⟩, ⟨areaIndex (6,7,9), true, (44861/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 18, [261, 9, 231], ⟨areaIndex (0,4,1), true, (12691/25000)⟩⟩, ⟨.polynomial 19, [5, 260, 40], ⟨areaIndex (0,4,8), true, (178367/500000)⟩⟩, ⟨.polynomial 41, [39, 8, 244], ⟨areaIndex (2,3,5), true, (43561/100000)⟩⟩, ⟨.polynomial 22, [18, 4, 237], ⟨areaIndex (2,4,5), true, (172361/500000)⟩⟩, ⟨.polynomial 48, [19, 36, 235], ⟨areaIndex (2,4,1), true, (293243/500000)⟩⟩, ⟨.polynomial 23, [8, 246, 239], ⟨areaIndex (3,4,5), true, (328867/1000000)⟩⟩, ⟨.polynomial 49, [22, 244, 14], ⟨areaIndex (3,1,7), true, (201017/500000)⟩⟩, ⟨.polynomial 25, [238, 236, 15], ⟨areaIndex (4,1,6), true, (393877/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (4,1,6), true, (393877/1000000)⟩, ⟨areaIndex (3,1,7), true, (201017/500000)⟩, ⟨areaIndex (3,4,5), true, (328867/1000000)⟩, ⟨areaIndex (2,4,1), true, (293243/500000)⟩, ⟨areaIndex (2,4,5), true, (172361/500000)⟩, ⟨areaIndex (2,3,5), true, (43561/100000)⟩, ⟨areaIndex (0,4,8), true, (178367/500000)⟩, ⟨areaIndex (0,4,1), true, (12691/25000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 26, [237, 10, 15], ⟨areaIndex (4,6,9), true, (18467/50000)⟩⟩, ⟨.polynomial 28, [29], ⟨areaIndex (2,3,1), true, (18363/50000)⟩⟩, ⟨.polynomial 29, [24], ⟨areaIndex (3,4,1), false, (218531/250000)⟩⟩, ⟨.polynomial 30, [5], ⟨areaIndex (3,5,1), false, (671133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [232, 250, 47, 39, 10, 257, 238], ⟨areaIndex (4,6,8), true, (32179/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [232, 244, 22, 274, 282, 8], ⟨areaIndex (2,4,7), true, (18809/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [231, 193, 273, 50, 284, 11, 269], ⟨areaIndex (2,3,6), true, (16169/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [231, 41, 268, 0, 283, 279, 36], ⟨areaIndex (0,5,6), true, (132469/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,5,6), true, (132469/500000)⟩, ⟨areaIndex (2,3,6), true, (16169/125000)⟩, ⟨areaIndex (2,4,7), true, (18809/200000)⟩, ⟨areaIndex (4,6,8), true, (32179/250000)⟩, ⟨areaIndex (3,5,1), false, (671133/1000000)⟩, ⟨areaIndex (3,4,1), false, (218531/250000)⟩, ⟨areaIndex (2,3,1), true, (18363/50000)⟩, ⟨areaIndex (4,6,9), true, (18467/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [232, 42, 269, 1, 39, 38, 277], ⟨areaIndex (0,6,7), true, (70009/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [229, 251, 258, 20, 14, 13], ⟨areaIndex (2,5,7), true, (987/6250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [230, 252, 259, 21, 8, 13, 269], ⟨areaIndex (2,1,7), true, (400497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [8, 11, 35, 45, 36, 252, 243], ⟨areaIndex (5,6,9), true, (30403/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [9, 251, 13, 23, 37, 253, 244], ⟨areaIndex (5,7,9), true, (12847/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [231, 12, 258, 47, 267, 32], ⟨areaIndex (3,1,6), true, (101343/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 27, 0, 264, 292, 290, 289], ⟨areaIndex (0,2,6), true, (3293/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 28, 1, 265, 287, 35], ⟨areaIndex (0,3,6), true, (121261/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,6), true, (121261/1000000)⟩, ⟨areaIndex (0,2,6), true, (3293/31250)⟩, ⟨areaIndex (3,1,6), true, (101343/1000000)⟩, ⟨areaIndex (5,7,9), true, (12847/100000)⟩, ⟨areaIndex (5,6,9), true, (30403/125000)⟩, ⟨areaIndex (2,1,7), true, (400497/1000000)⟩, ⟨areaIndex (2,5,7), true, (987/6250)⟩, ⟨areaIndex (0,6,7), true, (70009/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [12, 29, 2, 266, 18, 270], ⟨areaIndex (3,4,6), true, (36457/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 30, 3, 267, 237, 202], ⟨areaIndex (4,5,6), false, (46109/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 31, 4, 268, 14], ⟨areaIndex (5,1,6), false, (47679/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 250, 256, 261, 296, 295, 4], ⟨areaIndex (0,2,7), true, (28093/200000)⟩⟩, ⟨.polynomial 42, [4, 11, 266], ⟨areaIndex (0,3,7), true, (354279/1000000)⟩⟩, ⟨.polynomial 32, [14, 282, 4], ⟨areaIndex (2,3,4), true, (18409/50000)⟩⟩, ⟨.polynomial 43, [16, 12, 264], ⟨areaIndex (2,4,5), true, (68993/200000)⟩⟩, ⟨.polynomial 33, [17, 12, 262], ⟨areaIndex (2,4,1), true, (293771/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,4,1), true, (293771/500000)⟩, ⟨areaIndex (2,4,5), true, (68993/200000)⟩, ⟨areaIndex (2,3,4), true, (18409/50000)⟩, ⟨areaIndex (0,3,7), true, (354279/1000000)⟩, ⟨areaIndex (0,2,7), true, (28093/200000)⟩, ⟨areaIndex (5,1,6), false, (47679/100000)⟩, ⟨areaIndex (4,5,6), false, (46109/125000)⟩, ⟨areaIndex (3,4,6), true, (36457/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [274, 269, 12], ⟨areaIndex (3,5,9), true, (53653/125000)⟩⟩, ⟨.polynomial 35, [279, 270, 8, 44, 243], ⟨areaIndex (3,1,6), true, (101433/1000000)⟩⟩, ⟨.polynomial 44, [303, 265, 295, 2, 253], ⟨areaIndex (2,4,7), true, (3767/40000)⟩⟩, ⟨.polynomial 45, [29, 45, 281, 268, 245], ⟨areaIndex (4,5,1), true, (63167/500000)⟩⟩, ⟨.polynomial 6, [303, 282, 35, 26, 250], ⟨areaIndex (0,3,1), true, (143171/500000)⟩⟩, ⟨.polynomial 7, [0, 47, 297, 283, 256], ⟨areaIndex (3,1,9), true, (65781/500000)⟩⟩, ⟨.polynomial 36, [284, 262, 0, 2, 26], ⟨areaIndex (4,1,9), true, (120933/1000000)⟩⟩, ⟨.polynomial 10, [38, 280, 270, 303, 300, 282, 251], ⟨areaIndex (0,1,7), true, (160841/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,1,7), true, (160841/500000)⟩, ⟨areaIndex (4,1,9), true, (120933/1000000)⟩, ⟨areaIndex (3,1,9), true, (65781/500000)⟩, ⟨areaIndex (0,3,1), true, (143171/500000)⟩, ⟨areaIndex (4,5,1), true, (63167/500000)⟩, ⟨areaIndex (2,4,7), true, (3767/40000)⟩, ⟨areaIndex (3,1,6), true, (101433/1000000)⟩, ⟨areaIndex (3,5,9), true, (53653/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 11, [32, 281, 269, 283, 271, 282, 252], ⟨areaIndex (1,6,7), true, (51977/250000)⟩⟩, ⟨.polynomial 12, [270, 8, 43, 283, 32, 282, 253], ⟨areaIndex (6,7,9), true, (181219/1000000)⟩⟩, ⟨.polynomial 37, [11, 8, 277, 32, 295, 285, 31], ⟨areaIndex (2,5,6), true, (214751/1000000)⟩⟩, ⟨.polynomial 46, [7, 280, 35, 10, 278, 5, 253], ⟨areaIndex (5,1,6), true, (263741/1000000)⟩⟩, ⟨.polynomial 13, [314, 279, 308, 297, 312, 19, 259], ⟨areaIndex (0,4,6), true, (135213/1000000)⟩⟩, ⟨.polynomial 14, [288, 274, 11, 279, 287, 276, 18], ⟨areaIndex (3,4,7), true, (8959/62500)⟩⟩, ⟨.polynomial 47, [270, 0, 8, 280, 13, 277, 34], ⟨areaIndex (4,7,9), true, (24393/250000)⟩⟩, ⟨.polynomial 39, [17, 47, 15, 288, 37, 281, 36], ⟨areaIndex (2,5,7), true, (39709/250000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,5,7), true, (39709/250000)⟩, ⟨areaIndex (4,7,9), true, (24393/250000)⟩, ⟨areaIndex (3,4,7), true, (8959/62500)⟩, ⟨areaIndex (0,4,6), true, (135213/1000000)⟩, ⟨areaIndex (5,1,6), true, (263741/1000000)⟩, ⟨areaIndex (2,5,6), true, (214751/1000000)⟩, ⟨areaIndex (6,7,9), true, (181219/1000000)⟩, ⟨areaIndex (1,6,7), true, (51977/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 50, [294, 27, 9, 289, 10, 282, 258], ⟨areaIndex (5,1,7), true, (136577/1000000)⟩⟩, ⟨.polynomial 18, [310, 9, 280], ⟨areaIndex (0,4,1), true, (253841/500000)⟩⟩, ⟨.polynomial 19, [5, 309, 37], ⟨areaIndex (0,4,8), true, (356929/1000000)⟩⟩, ⟨.polynomial 41, [36, 8, 293], ⟨areaIndex (2,3,5), true, (437103/1000000)⟩⟩, ⟨.polynomial 48, [17, 33, 283], ⟨areaIndex (2,4,1), true, (73459/125000)⟩⟩, ⟨.polynomial 23, [7, 294, 287], ⟨areaIndex (3,4,5), true, (5146/15625)⟩⟩, ⟨.polynomial 49, [20, 292, 13], ⟨areaIndex (3,1,7), true, (402341/1000000)⟩⟩, ⟨.polynomial 25, [286, 284, 14], ⟨areaIndex (4,1,6), true, (98477/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,1,6), true, (98477/250000)⟩, ⟨areaIndex (3,1,7), true, (402341/1000000)⟩, ⟨areaIndex (3,4,5), true, (5146/15625)⟩, ⟨areaIndex (2,4,1), true, (73459/125000)⟩, ⟨areaIndex (2,3,5), true, (437103/1000000)⟩, ⟨areaIndex (0,4,8), true, (356929/1000000)⟩, ⟨areaIndex (0,4,1), true, (253841/500000)⟩, ⟨areaIndex (5,1,7), true, (136577/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 26, [285, 9, 14], ⟨areaIndex (4,6,9), true, (371791/1000000)⟩⟩, ⟨.polynomial 28, [27], ⟨areaIndex (2,3,1), true, (18409/50000)⟩⟩, ⟨.polynomial 29, [22], ⟨areaIndex (3,4,1), false, (436833/500000)⟩⟩, ⟨.polynomial 30, [5], ⟨areaIndex (3,5,1), false, (10479/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [280, 298, 43, 36, 9, 305, 286], ⟨areaIndex (4,6,8), true, (64371/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [280, 292, 21, 322, 330, 8], ⟨areaIndex (2,4,7), true, (94191/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [279, 241, 321, 46, 332, 10, 317], ⟨areaIndex (2,3,6), true, (12951/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [279, 38, 316, 0, 331, 327, 84], ⟨areaIndex (0,5,6), true, (52997/200000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,5,6), true, (52997/200000)⟩, ⟨areaIndex (2,3,6), true, (12951/100000)⟩, ⟨areaIndex (2,4,7), true, (94191/1000000)⟩, ⟨areaIndex (4,6,8), true, (64371/500000)⟩, ⟨areaIndex (3,5,1), false, (10479/15625)⟩, ⟨areaIndex (3,4,1), false, (436833/500000)⟩, ⟨areaIndex (2,3,1), true, (18409/50000)⟩, ⟨areaIndex (4,6,9), true, (371791/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [280, 39, 317, 1, 36, 35, 325], ⟨areaIndex (0,6,7), true, (8769/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [277, 299, 306, 19, 7, 12, 316], ⟨areaIndex (2,1,7), true, (100231/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [7, 10, 32, 41, 33, 299, 290], ⟨areaIndex (5,6,9), true, (15287/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [8, 298, 12, 21, 34, 300, 291], ⟨areaIndex (5,7,9), true, (12879/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [278, 11, 305, 43, 314, 30], ⟨areaIndex (3,1,6), true, (1269/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [9, 25, 0, 311, 339, 337, 336], ⟨areaIndex (0,2,6), true, (105407/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 26, 1, 312, 334, 33], ⟨areaIndex (0,3,6), true, (1901/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [11, 27, 2, 313, 17, 317], ⟨areaIndex (3,4,6), true, (146091/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,4,6), true, (146091/1000000)⟩, ⟨areaIndex (0,3,6), true, (1901/15625)⟩, ⟨areaIndex (0,2,6), true, (105407/1000000)⟩, ⟨areaIndex (3,1,6), true, (1269/12500)⟩, ⟨areaIndex (5,7,9), true, (12879/100000)⟩, ⟨areaIndex (5,6,9), true, (15287/62500)⟩, ⟨areaIndex (2,1,7), true, (100231/250000)⟩, ⟨areaIndex (0,6,7), true, (8769/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 28, 3, 314, 284, 249], ⟨areaIndex (4,5,6), false, (368687/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [13, 29, 4, 315, 13], ⟨areaIndex (5,1,6), false, (59517/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 297, 303, 308, 343, 342, 4], ⟨areaIndex (0,2,7), true, (70249/500000)⟩⟩, ⟨.polynomial 42, [4, 10, 313], ⟨areaIndex (0,3,7), true, (44371/125000)⟩⟩, ⟨.polynomial 32, [13, 329, 4], ⟨areaIndex (2,3,4), true, (368601/1000000)⟩⟩, ⟨.polynomial 43, [15, 29, 311], ⟨areaIndex (2,4,5), true, (346027/1000000)⟩⟩, ⟨.polynomial 33, [16, 12, 309], ⟨areaIndex (2,4,1), true, (117623/200000)⟩⟩, ⟨.polynomial 34, [321, 316, 12], ⟨areaIndex (3,5,9), true, (6728/15625)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,5,9), true, (6728/15625)⟩, ⟨areaIndex (2,4,1), true, (117623/200000)⟩, ⟨areaIndex (2,4,5), true, (346027/1000000)⟩, ⟨areaIndex (2,3,4), true, (368601/1000000)⟩, ⟨areaIndex (0,3,7), true, (44371/125000)⟩, ⟨areaIndex (0,2,7), true, (70249/500000)⟩, ⟨areaIndex (5,1,6), false, (59517/125000)⟩, ⟨areaIndex (4,5,6), false, (368687/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [326, 317, 8, 42, 290], ⟨areaIndex (3,1,6), true, (50781/500000)⟩⟩, ⟨.polynomial 44, [350, 312, 342, 2, 300], ⟨areaIndex (2,4,7), true, (47123/500000)⟩⟩, ⟨.polynomial 45, [28, 43, 328, 315, 292], ⟨areaIndex (4,5,1), true, (2531/20000)⟩⟩, ⟨.polynomial 6, [350, 329, 33, 25, 297], ⟨areaIndex (0,3,1), true, (286893/1000000)⟩⟩, ⟨.polynomial 7, [0, 45, 344, 330, 303], ⟨areaIndex (3,1,9), true, (13179/100000)⟩⟩, ⟨.polynomial 36, [331, 309, 0, 2, 25], ⟨areaIndex (4,1,9), true, (24221/200000)⟩⟩, ⟨.polynomial 10, [36, 327, 317, 350, 347, 329, 298], ⟨areaIndex (0,1,7), true, (32169/100000)⟩⟩, ⟨.polynomial 11, [31, 328, 316, 330, 318, 329, 299], ⟨areaIndex (1,6,7), true, (103957/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (1,6,7), true, (103957/500000)⟩, ⟨areaIndex (0,1,7), true, (32169/100000)⟩, ⟨areaIndex (4,1,9), true, (24221/200000)⟩, ⟨areaIndex (3,1,9), true, (13179/100000)⟩, ⟨areaIndex (0,3,1), true, (286893/1000000)⟩, ⟨areaIndex (4,5,1), true, (2531/20000)⟩, ⟨areaIndex (2,4,7), true, (47123/500000)⟩, ⟨areaIndex (3,1,6), true, (50781/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 12, [317, 8, 41, 330, 31, 329, 300], ⟨areaIndex (6,7,9), true, (182129/1000000)⟩⟩, ⟨.polynomial 37, [11, 8, 324, 31, 342, 332, 30], ⟨areaIndex (2,5,6), true, (215331/1000000)⟩⟩, ⟨.polynomial 46, [7, 327, 34, 10, 325, 5, 300], ⟨areaIndex (5,1,6), true, (4133/15625)⟩⟩, ⟨.polynomial 13, [361, 326, 355, 344, 359, 19, 306], ⟨areaIndex (0,4,6), true, (67637/500000)⟩⟩, ⟨.polynomial 14, [335, 321, 11, 326, 334, 323, 18], ⟨areaIndex (3,4,7), true, (71783/500000)⟩⟩, ⟨.polynomial 47, [317, 0, 8, 327, 13, 324, 33], ⟨areaIndex (4,7,9), true, (97893/1000000)⟩⟩, ⟨.polynomial 39, [17, 45, 15, 335, 36, 328, 35], ⟨areaIndex (2,5,7), true, (159417/1000000)⟩⟩, ⟨.polynomial 50, [341, 27, 9, 336, 10, 329, 305], ⟨areaIndex (5,1,7), true, (34223/250000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (5,1,7), true, (34223/250000)⟩, ⟨areaIndex (2,5,7), true, (159417/1000000)⟩, ⟨areaIndex (4,7,9), true, (97893/1000000)⟩, ⟨areaIndex (3,4,7), true, (71783/500000)⟩, ⟨areaIndex (0,4,6), true, (67637/500000)⟩, ⟨areaIndex (5,1,6), true, (4133/15625)⟩, ⟨areaIndex (2,5,6), true, (215331/1000000)⟩, ⟨areaIndex (6,7,9), true, (182129/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 18, [357, 9, 327], ⟨areaIndex (0,4,1), true, (50769/100000)⟩⟩, ⟨.polynomial 19, [5, 356, 36], ⟨areaIndex (0,4,8), true, (44627/125000)⟩⟩, ⟨.polynomial 41, [35, 8, 340], ⟨areaIndex (2,3,5), true, (437841/1000000)⟩⟩, ⟨.polynomial 48, [17, 33, 330], ⟨areaIndex (2,4,1), true, (58817/100000)⟩⟩, ⟨.polynomial 23, [7, 341, 334], ⟨areaIndex (3,4,5), true, (164783/500000)⟩⟩, ⟨.polynomial 49, [20, 339, 13], ⟨areaIndex (3,1,7), true, (100619/250000)⟩⟩, ⟨.polynomial 25, [333, 331, 14], ⟨areaIndex (4,1,6), true, (196957/500000)⟩⟩, ⟨.polynomial 26, [332, 9, 14], ⟨areaIndex (4,6,9), true, (186511/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (4,6,9), true, (186511/500000)⟩, ⟨areaIndex (4,1,6), true, (196957/500000)⟩, ⟨areaIndex (3,1,7), true, (100619/250000)⟩, ⟨areaIndex (3,4,5), true, (164783/500000)⟩, ⟨areaIndex (2,4,1), true, (58817/100000)⟩, ⟨areaIndex (2,3,5), true, (437841/1000000)⟩, ⟨areaIndex (0,4,8), true, (44627/125000)⟩, ⟨areaIndex (0,4,1), true, (50769/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 28, [27], ⟨areaIndex (2,3,1), true, (368601/1000000)⟩⟩, ⟨.polynomial 29, [22], ⟨areaIndex (3,4,1), false, (17469/20000)⟩⟩, ⟨.polynomial 30, [5], ⟨areaIndex (3,5,1), false, (335217/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [327, 345, 42, 36, 9, 352, 333], ⟨areaIndex (4,6,8), true, (64377/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [327, 339, 21, 369, 377, 8], ⟨areaIndex (2,4,7), true, (94253/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [326, 288, 368, 45, 379, 10, 364], ⟨areaIndex (2,3,6), true, (129589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [326, 38, 363, 0, 378, 374, 131], ⟨areaIndex (0,5,6), true, (265009/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [327, 39, 364, 1, 36, 35, 372], ⟨areaIndex (0,6,7), true, (35107/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,6,7), true, (35107/250000)⟩, ⟨areaIndex (0,5,6), true, (265009/1000000)⟩, ⟨areaIndex (2,3,6), true, (129589/1000000)⟩, ⟨areaIndex (2,4,7), true, (94253/1000000)⟩, ⟨areaIndex (4,6,8), true, (64377/500000)⟩, ⟨areaIndex (3,5,1), false, (335217/500000)⟩, ⟨areaIndex (3,4,1), false, (17469/20000)⟩, ⟨areaIndex (2,3,1), true, (368601/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [324, 346, 353, 19, 7, 12, 363], ⟨areaIndex (2,1,7), true, (40111/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [7, 10, 32, 41, 33, 346, 337], ⟨areaIndex (5,6,9), true, (245249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [8, 345, 12, 21, 34, 347, 338], ⟨areaIndex (5,7,9), true, (8059/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [325, 11, 352, 43, 361, 30], ⟨areaIndex (3,1,6), true, (50801/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [9, 25, 0, 358, 386, 384, 383], ⟨areaIndex (0,2,6), true, (105421/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 26, 1, 359, 381, 33], ⟨areaIndex (0,3,6), true, (121847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [11, 27, 2, 360, 17, 364], ⟨areaIndex (3,4,6), true, (146213/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 28, 3, 361, 331, 296], ⟨areaIndex (4,5,6), false, (1843/5000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,5,6), false, (1843/5000)⟩, ⟨areaIndex (3,4,6), true, (146213/1000000)⟩, ⟨areaIndex (0,3,6), true, (121847/1000000)⟩, ⟨areaIndex (0,2,6), true, (105421/1000000)⟩, ⟨areaIndex (3,1,6), true, (50801/500000)⟩, ⟨areaIndex (5,7,9), true, (8059/62500)⟩, ⟨areaIndex (5,6,9), true, (245249/1000000)⟩, ⟨areaIndex (2,1,7), true, (40111/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [13, 29, 4, 362, 13], ⟨areaIndex (5,1,6), false, (59479/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 344, 350, 355, 390, 389, 4], ⟨areaIndex (0,2,7), true, (140513/1000000)⟩⟩, ⟨.polynomial 42, [4, 10, 360], ⟨areaIndex (0,3,7), true, (14211/40000)⟩⟩, ⟨.polynomial 32, [13, 376, 4], ⟨areaIndex (2,3,4), true, (184401/500000)⟩⟩, ⟨.polynomial 43, [15, 29, 358], ⟨areaIndex (2,4,5), true, (34667/100000)⟩⟩, ⟨.polynomial 33, [16, 12, 356], ⟨areaIndex (2,4,1), true, (588363/1000000)⟩⟩, ⟨.polynomial 34, [368, 363, 12], ⟨areaIndex (3,5,9), true, (431249/1000000)⟩⟩, ⟨.polynomial 35, [373, 364, 8, 42, 337], ⟨areaIndex (3,1,6), true, (50811/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,1,6), true, (50811/500000)⟩, ⟨areaIndex (3,5,9), true, (431249/1000000)⟩, ⟨areaIndex (2,4,1), true, (588363/1000000)⟩, ⟨areaIndex (2,4,5), true, (34667/100000)⟩, ⟨areaIndex (2,3,4), true, (184401/500000)⟩, ⟨areaIndex (0,3,7), true, (14211/40000)⟩, ⟨areaIndex (0,2,7), true, (140513/1000000)⟩, ⟨areaIndex (5,1,6), false, (59479/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 44, [397, 359, 389, 2, 347], ⟨areaIndex (2,4,7), true, (94277/1000000)⟩⟩, ⟨.polynomial 45, [28, 43, 375, 362, 339], ⟨areaIndex (4,5,1), true, (126651/1000000)⟩⟩, ⟨.polynomial 6, [397, 376, 33, 25, 344], ⟨areaIndex (0,3,1), true, (14357/50000)⟩⟩, ⟨.polynomial 7, [0, 45, 391, 377, 350], ⟨areaIndex (3,1,9), true, (26379/200000)⟩⟩, ⟨.polynomial 36, [378, 356, 0, 2, 25], ⟨areaIndex (4,1,9), true, (24237/200000)⟩⟩, ⟨.polynomial 10, [36, 374, 364, 397, 394, 376, 345], ⟨areaIndex (0,1,7), true, (80423/250000)⟩⟩, ⟨.polynomial 11, [31, 375, 363, 377, 365, 376, 346], ⟨areaIndex (1,6,7), true, (51979/250000)⟩⟩, ⟨.polynomial 12, [364, 8, 41, 377, 31, 376, 347], ⟨areaIndex (6,7,9), true, (11411/62500)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (6,7,9), true, (11411/62500)⟩, ⟨areaIndex (1,6,7), true, (51979/250000)⟩, ⟨areaIndex (0,1,7), true, (80423/250000)⟩, ⟨areaIndex (4,1,9), true, (24237/200000)⟩, ⟨areaIndex (3,1,9), true, (26379/200000)⟩, ⟨areaIndex (0,3,1), true, (14357/50000)⟩, ⟨areaIndex (4,5,1), true, (126651/1000000)⟩, ⟨areaIndex (2,4,7), true, (94277/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 37, [11, 8, 371, 31, 389, 379, 30], ⟨areaIndex (2,5,6), true, (107809/500000)⟩⟩, ⟨.polynomial 46, [7, 374, 34, 10, 372, 5, 347], ⟨areaIndex (5,1,6), true, (66219/250000)⟩⟩, ⟨.polynomial 13, [408, 373, 402, 391, 406, 19, 353], ⟨areaIndex (0,4,6), true, (135303/1000000)⟩⟩, ⟨.polynomial 14, [382, 368, 11, 373, 381, 370, 18], ⟨areaIndex (3,4,7), true, (143669/1000000)⟩⟩, ⟨.polynomial 47, [364, 0, 8, 374, 13, 371, 33], ⟨areaIndex (4,7,9), true, (49023/500000)⟩⟩, ⟨.polynomial 39, [17, 45, 15, 382, 36, 375, 35], ⟨areaIndex (2,5,7), true, (39923/250000)⟩⟩, ⟨.polynomial 50, [388, 27, 9, 383, 10, 376, 352], ⟨areaIndex (5,1,7), true, (68521/500000)⟩⟩, ⟨.polynomial 18, [404, 9, 374], ⟨areaIndex (0,4,1), true, (126923/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,4,1), true, (126923/250000)⟩, ⟨areaIndex (5,1,7), true, (68521/500000)⟩, ⟨areaIndex (2,5,7), true, (39923/250000)⟩, ⟨areaIndex (4,7,9), true, (49023/500000)⟩, ⟨areaIndex (3,4,7), true, (143669/1000000)⟩, ⟨areaIndex (0,4,6), true, (135303/1000000)⟩, ⟨areaIndex (5,1,6), true, (66219/250000)⟩, ⟨areaIndex (2,5,6), true, (107809/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 19, [5, 403, 36], ⟨areaIndex (0,4,8), true, (357057/1000000)⟩⟩, ⟨.polynomial 41, [35, 8, 387], ⟨areaIndex (2,3,5), true, (438207/1000000)⟩⟩, ⟨.polynomial 48, [17, 33, 377], ⟨areaIndex (2,4,1), true, (588387/1000000)⟩⟩, ⟨.polynomial 23, [7, 388, 381], ⟨areaIndex (3,4,5), true, (329669/1000000)⟩⟩, ⟨.polynomial 25, [379, 377, 13], ⟨areaIndex (4,1,6), true, (98479/250000)⟩⟩, ⟨.polynomial 26, [378, 8, 13], ⟨areaIndex (4,6,9), true, (186811/500000)⟩⟩, ⟨.polynomial 28, [26], ⟨areaIndex (2,3,1), true, (184401/500000)⟩⟩, ⟨.polynomial 29, [21], ⟨areaIndex (3,4,1), false, (873349/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,4,1), false, (873349/1000000)⟩, ⟨areaIndex (2,3,1), true, (184401/500000)⟩, ⟨areaIndex (4,6,9), true, (186811/500000)⟩, ⟨areaIndex (4,1,6), true, (98479/250000)⟩, ⟨areaIndex (3,4,5), true, (329669/1000000)⟩, ⟨areaIndex (2,4,1), true, (588387/1000000)⟩, ⟨areaIndex (2,3,5), true, (438207/1000000)⟩, ⟨areaIndex (0,4,8), true, (357057/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 30, [4], ⟨areaIndex (3,5,1), false, (670331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [373, 391, 41, 35, 8, 398, 379], ⟨areaIndex (4,6,8), true, (128759/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [373, 385, 20, 415, 423, 7], ⟨areaIndex (2,4,7), true, (2357/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [372, 334, 414, 44, 425, 9, 410], ⟨areaIndex (2,3,6), true, (32407/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [372, 37, 409, 0, 424, 420, 177], ⟨areaIndex (0,5,6), true, (13251/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [373, 38, 410, 1, 35, 34, 418], ⟨areaIndex (0,6,7), true, (140483/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [370, 392, 399, 18, 7, 11, 409], ⟨areaIndex (2,1,7), true, (200597/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [7, 10, 31, 40, 32, 392, 383], ⟨areaIndex (5,6,9), true, (61391/250000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (5,6,9), true, (61391/250000)⟩, ⟨areaIndex (2,1,7), true, (200597/500000)⟩, ⟨areaIndex (0,6,7), true, (140483/1000000)⟩, ⟨areaIndex (0,5,6), true, (13251/50000)⟩, ⟨areaIndex (2,3,6), true, (32407/250000)⟩, ⟨areaIndex (2,4,7), true, (2357/25000)⟩, ⟨areaIndex (4,6,8), true, (128759/1000000)⟩, ⟨areaIndex (3,5,1), false, (670331/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [370, 10, 397, 41, 9, 13, 410], ⟨areaIndex (2,1,6), true, (54761/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [371, 11, 398, 42, 407, 29], ⟨areaIndex (3,1,6), true, (2541/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [9, 24, 0, 404, 432, 430, 429], ⟨areaIndex (0,2,6), true, (26357/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 25, 1, 405, 427, 32], ⟨areaIndex (0,3,6), true, (121931/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [11, 26, 2, 406, 16, 410], ⟨areaIndex (3,4,6), true, (14627/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [12, 27, 3, 407, 12], ⟨areaIndex (5,1,6), false, (475691/1000000)⟩⟩, ⟨.polynomial 32, [10, 419, 1], ⟨areaIndex (2,3,4), true, (184449/500000)⟩⟩, ⟨.polynomial 43, [12, 25, 401], ⟨areaIndex (2,4,5), true, (86743/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,4,5), true, (86743/250000)⟩, ⟨areaIndex (2,3,4), true, (184449/500000)⟩, ⟨areaIndex (5,1,6), false, (475691/1000000)⟩, ⟨areaIndex (3,4,6), true, (14627/100000)⟩, ⟨areaIndex (0,3,6), true, (121931/1000000)⟩, ⟨areaIndex (0,2,6), true, (26357/250000)⟩, ⟨areaIndex (3,1,6), true, (2541/25000)⟩, ⟨areaIndex (2,1,6), true, (54761/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 33, [13, 9, 399], ⟨areaIndex (2,4,1), true, (294237/500000)⟩⟩, ⟨.polynomial 34, [411, 406, 9], ⟨areaIndex (3,5,9), true, (107891/250000)⟩⟩, ⟨.polynomial 35, [416, 407, 5, 38, 380], ⟨areaIndex (3,1,6), true, (2033/20000)⟩⟩, ⟨.polynomial 44, [440, 402, 432, 2, 390], ⟨areaIndex (2,4,7), true, (9429/100000)⟩⟩, ⟨.polynomial 45, [24, 39, 418, 405, 382], ⟨areaIndex (4,5,1), true, (63349/500000)⟩⟩, ⟨.polynomial 6, [440, 419, 29, 22, 387], ⟨areaIndex (0,3,1), true, (287257/1000000)⟩⟩, ⟨.polynomial 7, [0, 41, 434, 420, 393], ⟨areaIndex (3,1,9), true, (26389/200000)⟩⟩, ⟨.polynomial 36, [421, 399, 0, 2, 22], ⟨areaIndex (4,1,9), true, (60611/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (4,1,9), true, (60611/500000)⟩, ⟨areaIndex (3,1,9), true, (26389/200000)⟩, ⟨areaIndex (0,3,1), true, (287257/1000000)⟩, ⟨areaIndex (4,5,1), true, (63349/500000)⟩, ⟨areaIndex (2,4,7), true, (9429/100000)⟩, ⟨areaIndex (3,1,6), true, (2033/20000)⟩, ⟨areaIndex (3,5,9), true, (107891/250000)⟩, ⟨areaIndex (2,4,1), true, (294237/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 12, [405, 6, 35, 418, 26, 417, 388], ⟨areaIndex (6,7,9), true, (22849/125000)⟩⟩, ⟨.polynomial 37, [9, 6, 412, 26, 430, 420, 25], ⟨areaIndex (2,5,6), true, (215753/1000000)⟩⟩, ⟨.polynomial 46, [5, 415, 29, 8, 413, 3, 388], ⟨areaIndex (5,1,6), true, (265049/1000000)⟩⟩, ⟨.polynomial 13, [449, 414, 443, 432, 447, 14, 394], ⟨areaIndex (0,4,6), true, (33829/250000)⟩⟩, ⟨.polynomial 14, [423, 409, 9, 414, 422, 411, 14], ⟨areaIndex (3,4,7), true, (143717/1000000)⟩⟩, ⟨.polynomial 47, [405, 0, 6, 415, 11, 412, 28], ⟨areaIndex (4,7,9), true, (49059/500000)⟩⟩, ⟨.polynomial 39, [15, 39, 13, 423, 31, 416, 30], ⟨areaIndex (2,5,7), true, (79911/500000)⟩⟩, ⟨.polynomial 19, [3, 442, 29], ⟨areaIndex (0,4,8), true, (14283/40000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,4,8), true, (14283/40000)⟩, ⟨areaIndex (2,5,7), true, (79911/500000)⟩, ⟨areaIndex (4,7,9), true, (49059/500000)⟩, ⟨areaIndex (3,4,7), true, (143717/1000000)⟩, ⟨areaIndex (0,4,6), true, (33829/250000)⟩, ⟨areaIndex (5,1,6), true, (265049/1000000)⟩, ⟨areaIndex (2,5,6), true, (215753/1000000)⟩, ⟨areaIndex (6,7,9), true, (22849/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 41, [28, 6, 426], ⟨areaIndex (2,3,5), true, (438381/1000000)⟩⟩, ⟨.polynomial 48, [13, 26, 416], ⟨areaIndex (2,4,1), true, (147121/250000)⟩⟩, ⟨.polynomial 23, [5, 427, 420], ⟨areaIndex (3,4,5), true, (329717/1000000)⟩⟩, ⟨.polynomial 26, [416, 5, 10], ⟨areaIndex (4,6,9), true, (37391/100000)⟩⟩, ⟨.polynomial 28, [21], ⟨areaIndex (2,3,1), true, (184449/500000)⟩⟩, ⟨.polynomial 29, [16], ⟨areaIndex (3,4,1), false, (436651/500000)⟩⟩, ⟨.polynomial 30, [3], ⟨areaIndex (3,5,1), false, (670283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [411, 429, 33, 27, 7, 436, 417], ⟨areaIndex (4,6,8), true, (64381/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (4,6,8), true, (64381/500000)⟩, ⟨areaIndex (3,5,1), false, (670283/1000000)⟩, ⟨areaIndex (3,4,1), false, (436651/500000)⟩, ⟨areaIndex (2,3,1), true, (184449/500000)⟩, ⟨areaIndex (4,6,9), true, (37391/100000)⟩, ⟨areaIndex (3,4,5), true, (329717/1000000)⟩, ⟨areaIndex (2,4,1), true, (147121/250000)⟩, ⟨areaIndex (2,3,5), true, (438381/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [411, 423, 58, 453, 461, 6], ⟨areaIndex (2,4,7), true, (23573/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [412, 424, 59, 454, 30, 446, 32], ⟨areaIndex (2,6,7), true, (23373/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [411, 373, 453, 37, 464, 9, 449], ⟨areaIndex (2,3,6), true, (64823/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [411, 30, 448, 0, 463, 459, 216], ⟨areaIndex (0,5,6), true, (132513/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [406, 8, 433, 31, 442, 21], ⟨areaIndex (3,1,6), true, (50829/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [6, 18, 0, 439, 10, 443], ⟨areaIndex (3,4,6), true, (18287/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [7, 19, 1, 440, 7], ⟨areaIndex (5,1,6), false, (761/1600)⟩⟩, ⟨.polynomial 32, [4, 452, 1], ⟨areaIndex (2,3,4), true, (184471/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,3,4), true, (184471/500000)⟩, ⟨areaIndex (5,1,6), false, (761/1600)⟩, ⟨areaIndex (3,4,6), true, (18287/125000)⟩, ⟨areaIndex (3,1,6), true, (50829/500000)⟩, ⟨areaIndex (0,5,6), true, (132513/500000)⟩, ⟨areaIndex (2,3,6), true, (64823/500000)⟩, ⟨areaIndex (2,6,7), true, (23373/200000)⟩, ⟨areaIndex (2,4,7), true, (23573/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 51, [5, 6, 438], ⟨areaIndex (2,3,7), true, (339511/1000000)⟩⟩, ⟨.polynomial 43, [8, 18, 435], ⟨areaIndex (2,4,5), true, (173557/500000)⟩⟩, ⟨.polynomial 52, [455, 450, 10], ⟨areaIndex (2,4,8), true, (157381/500000)⟩⟩, ⟨.polynomial 35, [449, 440, 5, 28, 413], ⟨areaIndex (3,1,6), true, (101663/1000000)⟩⟩, ⟨.polynomial 45, [17, 28, 450, 437, 414], ⟨areaIndex (4,5,1), true, (396/3125)⟩⟩, ⟨.polynomial 6, [472, 451, 61, 16, 419], ⟨areaIndex (0,3,1), true, (287313/1000000)⟩⟩, ⟨.polynomial 7, [0, 30, 466, 452, 425], ⟨areaIndex (3,1,9), true, (2062/15625)⟩⟩, ⟨.polynomial 36, [453, 431, 0, 2, 16], ⟨areaIndex (4,1,9), true, (121239/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (4,1,9), true, (121239/1000000)⟩, ⟨areaIndex (3,1,9), true, (2062/15625)⟩, ⟨areaIndex (0,3,1), true, (287313/1000000)⟩, ⟨areaIndex (4,5,1), true, (396/3125)⟩, ⟨areaIndex (3,1,6), true, (101663/1000000)⟩, ⟨areaIndex (2,4,8), true, (157381/500000)⟩, ⟨areaIndex (2,4,5), true, (173557/500000)⟩, ⟨areaIndex (2,3,7), true, (339511/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 37, [6, 4, 443, 19, 461, 451, 18], ⟨areaIndex (2,5,6), true, (215817/1000000)⟩⟩, ⟨.polynomial 13, [479, 444, 473, 462, 477, 11, 424], ⟨areaIndex (0,4,6), true, (67661/500000)⟩⟩, ⟨.polynomial 14, [453, 439, 6, 444, 452, 441, 11], ⟨areaIndex (3,4,7), true, (7187/50000)⟩⟩, ⟨.polynomial 19, [1, 470, 19], ⟨areaIndex (0,4,8), true, (89271/250000)⟩⟩, ⟨.polynomial 41, [17, 3, 454], ⟨areaIndex (2,3,5), true, (438463/1000000)⟩⟩, ⟨.polynomial 23, [2, 454, 447], ⟨areaIndex (3,4,5), true, (16487/50000)⟩⟩, ⟨.polynomial 30, [0], ⟨areaIndex (3,5,1), false, (33513/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [432, 394, 474, 19, 485, 2, 470], ⟨areaIndex (2,3,6), true, (25931/200000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,3,6), true, (25931/200000)⟩, ⟨areaIndex (3,5,1), false, (33513/50000)⟩, ⟨areaIndex (3,4,5), true, (16487/50000)⟩, ⟨areaIndex (2,3,5), true, (438463/1000000)⟩, ⟨areaIndex (0,4,8), true, (89271/250000)⟩, ⟨areaIndex (3,4,7), true, (7187/50000)⟩, ⟨areaIndex (0,4,6), true, (67661/500000)⟩, ⟨areaIndex (2,5,6), true, (215817/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-126923/250000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-184471/500000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-438463/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-157381/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [((33513/50000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor6 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((33513/50000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-121239/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((721/1000),[]), (1,[3, 6])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-98479/250000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] false
end CoordinateRelation19
def factor19 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[11]), (1,[3, 10]), (-1,[0, 10])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] false
end CoordinateRelation21
def factor21 : Polynomial := [((32/125),[]), (-1,[1]), (-1,[3, 4]), (-1,[11]), (1,[1, 11]), (1,[3, 10])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (3,4,5,6) [7] false
end CoordinateRelation22
def factor22 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 7]), (-1,[2, 7]), (-1,[6])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation24
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-89271/250000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-339511/1000000),[])]
def factor31 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor33 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-7187/50000),[])]
def factor34 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor39 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-25931/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,1), true, (126923/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((126923/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (184471/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((184471/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (438463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((438463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (157381/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((157381/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨areaIndex (3,4,5), true, (16487/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((16487/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,9), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,1), false, (33513/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((33513/50000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (121239/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((121239/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (98479/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((98479/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,8,4,5) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,8,4,5) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,4,5,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation24.terms (by simpa [CoordinateRelation24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (89271/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((89271/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (339511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((339511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), true, (7187/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((7187/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (25931/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((25931/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((73531/500000),(220067/1000000)), ((16911/125000),(3747/20000)), ((66877/100000),(688781/1000000)), ((170001/250000),(691573/1000000)), ((649479/1000000),(335451/500000)), ((185529/250000),(12912/15625)), ((261139/500000),(591477/1000000)), ((120373/500000),(160083/500000)), ((176677/250000),(149377/200000)), ((77087/125000),(159527/250000)), ((874309/1000000),1), ((37093/250000),(300437/1000000)), ((16911/125000),(144213/1000000)), ((981367/1000000),1)]

def box0 : Box := [((31/251),(368803/1000000)), ((31/251),(27377/62500)), ((35123/62500),(220/251)), ((540159/1000000),(220/251)), ((540159/1000000),(220/251)), ((631197/1000000),(220/251)), ((89223/200000),(189449/250000)), ((43301/200000),(487313/1000000)), ((594491/1000000),(220/251)), ((232101/500000),(156699/200000)), ((145959/200000),1), ((31/251),(25869/50000)), ((31/251),(31657/55000)), ((711059/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(368803/1000000)⟩, ⟨0,5,true,(631197/1000000)⟩, ⟨1,1,false,(91113/200000)⟩, ⟨1,2,true,(108887/200000)⟩, ⟨2,1,false,(27377/62500)⟩, ⟨2,2,true,(35123/62500)⟩, ⟨3,11,false,(25869/50000)⟩, ⟨4,10,true,(145959/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(368803/1000000)), ((31/251),(27377/62500)), ((35123/62500),(220/251)), ((291893/500000),(220/251)), ((540159/1000000),(146707/200000)), ((631197/1000000),(847549/1000000)), ((89223/200000),(189449/250000)), ((43301/200000),(478391/1000000)), ((594491/1000000),(220/251)), ((232101/500000),(156699/200000)), ((145959/200000),1), ((31/251),(25869/50000)), ((31/251),(67483/250000)), ((205019/250000),1)]
def cutGroup1 : List Cut := [⟨5,4,false,(15249/20000)⟩, ⟨6,3,true,(291893/500000)⟩, ⟨6,12,false,(67483/250000)⟩, ⟨7,4,false,(146707/200000)⟩, ⟨8,13,true,(369819/500000)⟩, ⟨9,5,false,(847549/1000000)⟩, ⟨9,13,true,(205019/250000)⟩, ⟨10,7,false,(478391/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(368803/1000000)), ((31/251),(27377/62500)), ((35123/62500),(220/251)), ((291893/500000),(146707/200000)), ((540159/1000000),(146707/200000)), ((631197/1000000),(847549/1000000)), ((89223/200000),(752543/1000000)), ((43301/200000),(29723/62500)), ((318979/500000),(220/251)), ((490163/1000000),(9749/12500)), ((145959/200000),1), ((31/251),(25869/50000)), ((31/251),(67483/250000)), ((205019/250000),1)]
def cutGroup2 : List Cut := [⟨11,8,true,(118909/200000)⟩, ⟨12,7,false,(29723/62500)⟩, ⟨13,9,false,(9749/12500)⟩, ⟨14,9,true,(490163/1000000)⟩, ⟨15,6,false,(752543/1000000)⟩, ⟨16,8,true,(318979/500000)⟩, ⟨17,3,false,(847549/1000000)⟩, ⟨18,3,false,(146707/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(368803/1000000)), ((31/251),(367101/1000000)), ((291893/500000),(41803/50000)), ((291893/500000),(146707/200000)), ((291893/500000),(146707/200000)), ((631197/1000000),(847549/1000000)), ((89223/200000),(702339/1000000)), ((43301/200000),(29723/62500)), ((318979/500000),(220/251)), ((490163/1000000),(9749/12500)), ((151281/200000),1), ((31/251),(124873/250000)), ((31/251),(67483/250000)), ((205019/250000),1)]
def cutGroup3 : List Cut := [⟨18,4,true,(291893/500000)⟩, ⟨19,11,false,(509903/1000000)⟩, ⟨20,1,false,(367101/1000000)⟩, ⟨20,10,true,(151281/200000)⟩, ⟨21,11,false,(124873/250000)⟩, ⟨22,6,false,(702339/1000000)⟩, ⟨23,2,false,(41803/50000)⟩, ⟨24,2,true,(291893/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((32629/250000),(339857/1000000)), ((129701/1000000),(41637/125000)), ((291893/500000),(41803/50000)), ((291893/500000),(146707/200000)), ((291893/500000),(146707/200000)), ((9972/15625),(847549/1000000)), ((89223/200000),(702339/1000000)), ((43301/200000),(29723/62500)), ((318979/500000),(220/251)), ((490163/1000000),(9749/12500)), ((151281/200000),1), ((131661/1000000),(376451/1000000)), ((129701/1000000),(67483/250000)), ((205019/250000),1)]
def cutGroup4 : List Cut := [⟨25,0,true,(32629/250000)⟩, ⟨26,1,true,(129701/1000000)⟩, ⟨27,11,false,(376451/1000000)⟩, ⟨0,0,false,(339857/1000000)⟩, ⟨0,5,true,(9972/15625)⟩, ⟨28,12,true,(129701/1000000)⟩, ⟨29,11,true,(131661/1000000)⟩, ⟨1,1,false,(41637/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((32629/250000),(339857/1000000)), ((129701/1000000),(41637/125000)), ((126533/200000),(791323/1000000)), ((649479/1000000),(146707/200000)), ((291893/500000),(87133/125000)), ((9972/15625),(847549/1000000)), ((89223/200000),(702339/1000000)), ((43301/200000),(29723/62500)), ((318979/500000),(220/251)), ((490163/1000000),(9749/12500)), ((41269/50000),1), ((131661/1000000),(46483/125000)), ((129701/1000000),(23417/125000)), ((884909/1000000),1)]
def cutGroup5 : List Cut := [⟨1,2,true,(126533/200000)⟩, ⟨3,11,false,(46483/125000)⟩, ⟨4,10,true,(41269/50000)⟩, ⟨5,4,false,(87133/125000)⟩, ⟨6,2,false,(791323/1000000)⟩, ⟨6,3,true,(649479/1000000)⟩, ⟨6,12,false,(23417/125000)⟩, ⟨6,13,true,(884909/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((32629/250000),(339857/1000000)), ((129701/1000000),(41637/125000)), ((126533/200000),(791323/1000000)), ((649479/1000000),(146707/200000)), ((291893/500000),(691573/1000000)), ((9972/15625),(417241/500000)), ((89223/200000),(27917/40000)), ((43301/200000),(222807/500000)), ((318979/500000),(105107/125000)), ((513149/1000000),(759403/1000000)), ((41269/50000),1), ((131661/1000000),(46483/125000)), ((129701/1000000),(23417/125000)), ((884909/1000000),1)]
def cutGroup6 : List Cut := [⟨7,4,false,(691573/1000000)⟩, ⟨9,5,false,(417241/500000)⟩, ⟨10,7,false,(222807/500000)⟩, ⟨30,9,true,(513149/1000000)⟩, ⟨31,8,false,(216097/250000)⟩, ⟨32,9,false,(759403/1000000)⟩, ⟨33,8,false,(105107/125000)⟩, ⟨34,6,false,(27917/40000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((32629/250000),(339857/1000000)), ((129701/1000000),(41637/125000)), ((126533/200000),(791323/1000000)), ((649479/1000000),(146707/200000)), ((291893/500000),(691573/1000000)), ((9972/15625),(417241/500000)), ((261139/500000),(675977/1000000)), ((112013/500000),(395533/1000000)), ((692569/1000000),(105107/125000)), ((17331/31250),(677083/1000000)), ((41269/50000),1), ((131661/1000000),(46483/125000)), ((129701/1000000),(23417/125000)), ((884909/1000000),1)]
def cutGroup7 : List Cut := [⟨12,7,false,(395533/1000000)⟩, ⟨13,9,false,(677083/1000000)⟩, ⟨14,9,true,(17331/31250)⟩, ⟨35,7,true,(112013/500000)⟩, ⟨15,6,false,(675977/1000000)⟩, ⟨16,8,true,(692569/1000000)⟩, ⟨36,6,true,(512947/1000000)⟩, ⟨37,6,true,(261139/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((32629/250000),(339857/1000000)), ((129701/1000000),(77757/250000)), ((126533/200000),(762087/1000000)), ((649479/1000000),(691573/1000000)), ((649479/1000000),(691573/1000000)), ((649479/1000000),(417241/500000)), ((261139/500000),(617319/1000000)), ((112013/500000),(88393/250000)), ((692569/1000000),(105107/125000)), ((17331/31250),(677083/1000000)), ((837497/1000000),1), ((131661/1000000),(46483/125000)), ((129701/1000000),(23417/125000)), ((884909/1000000),1)]
def cutGroup8 : List Cut := [⟨37,7,false,(88393/250000)⟩, ⟨17,5,true,(649479/1000000)⟩, ⟨18,3,false,(691573/1000000)⟩, ⟨18,4,true,(649479/1000000)⟩, ⟨20,1,false,(77757/250000)⟩, ⟨22,6,false,(617319/1000000)⟩, ⟨23,2,false,(762087/1000000)⟩, ⟨23,10,true,(837497/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((73531/500000),(32679/100000)), ((16911/125000),(77757/250000)), ((649479/1000000),(762087/1000000)), ((649479/1000000),(691573/1000000)), ((649479/1000000),(691573/1000000)), ((327377/500000),(417241/500000)), ((261139/500000),(617319/1000000)), ((112013/500000),(88393/250000)), ((692569/1000000),(105107/125000)), ((17331/31250),(677083/1000000)), ((837497/1000000),1), ((37093/250000),(334489/1000000)), ((16911/125000),(23417/125000)), ((884909/1000000),1)]
def cutGroup9 : List Cut := [⟨24,2,true,(649479/1000000)⟩, ⟨25,0,true,(73531/500000)⟩, ⟨26,1,true,(16911/125000)⟩, ⟨27,11,false,(334489/1000000)⟩, ⟨0,0,false,(32679/100000)⟩, ⟨0,5,true,(327377/500000)⟩, ⟨28,12,true,(16911/125000)⟩, ⟨29,11,true,(37093/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((73531/500000),(32679/100000)), ((16911/125000),(45721/200000)), ((66877/100000),(688781/1000000)), ((170001/250000),(691573/1000000)), ((649479/1000000),(134213/200000)), ((327377/500000),(417241/500000)), ((261139/500000),(617319/1000000)), ((112013/500000),(88393/250000)), ((692569/1000000),(105107/125000)), ((17331/31250),(677083/1000000)), ((874309/1000000),1), ((37093/250000),(163783/500000)), ((16911/125000),(23417/125000)), ((884909/1000000),1)]
def cutGroup10 : List Cut := [⟨1,1,false,(45721/200000)⟩, ⟨1,2,true,(66877/100000)⟩, ⟨3,11,false,(163783/500000)⟩, ⟨4,10,true,(874309/1000000)⟩, ⟨5,2,false,(716857/1000000)⟩, ⟨5,4,false,(134213/200000)⟩, ⟨6,2,false,(688781/1000000)⟩, ⟨6,3,true,(170001/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((73531/500000),(32679/100000)), ((16911/125000),(45721/200000)), ((66877/100000),(688781/1000000)), ((170001/250000),(691573/1000000)), ((649479/1000000),(335451/500000)), ((6989/10000),(12912/15625)), ((261139/500000),(77049/125000)), ((29281/125000),(160083/500000)), ((692569/1000000),(105107/125000)), ((17331/31250),(677083/1000000)), ((874309/1000000),1), ((37093/250000),(163783/500000)), ((16911/125000),(144213/1000000)), ((981367/1000000),1)]
def cutGroup11 : List Cut := [⟨6,12,false,(144213/1000000)⟩, ⟨6,13,true,(981367/1000000)⟩, ⟨38,5,true,(6989/10000)⟩, ⟨7,4,false,(335451/500000)⟩, ⟨9,5,false,(12912/15625)⟩, ⟨39,7,true,(29281/125000)⟩, ⟨10,6,false,(77049/125000)⟩, ⟨10,7,false,(160083/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((73531/500000),(32679/100000)), ((16911/125000),(3747/20000)), ((66877/100000),(688781/1000000)), ((170001/250000),(691573/1000000)), ((649479/1000000),(335451/500000)), ((185529/250000),(12912/15625)), ((261139/500000),(119601/200000)), ((29281/125000),(160083/500000)), ((176677/250000),(787283/1000000)), ((613397/1000000),(677083/1000000)), ((874309/1000000),1), ((37093/250000),(163783/500000)), ((16911/125000),(144213/1000000)), ((981367/1000000),1)]
def cutGroup12 : List Cut := [⟨30,1,false,(3747/20000)⟩, ⟨30,9,true,(613397/1000000)⟩, ⟨31,8,false,(828793/1000000)⟩, ⟨32,8,false,(196829/250000)⟩, ⟨33,8,false,(787283/1000000)⟩, ⟨34,6,false,(119601/200000)⟩, ⟨11,8,true,(176677/250000)⟩, ⟨13,5,true,(185529/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨13,9,false,(159527/250000)⟩, ⟨14,0,false,(220067/1000000)⟩, ⟨14,8,false,(149377/200000)⟩, ⟨14,9,true,(77087/125000)⟩, ⟨35,7,true,(120373/500000)⟩, ⟨35,11,false,(300437/1000000)⟩, ⟨15,6,false,(591477/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hbox hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor16.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor16 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAEP hAEQ hAPR hCFP hCFQ hCPS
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
  exact coordinate_false p hbox hs hstate52


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc hEHP hEHQ hAEP hAEQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAEP hAEQ hAPR hCFP hCFQ hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rppmpmpmp
