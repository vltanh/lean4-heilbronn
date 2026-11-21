module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFBoundsRppmpm

/-! The scalar contradiction of the BC/EF route Rppmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rppmpmpmm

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

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,9) true, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false] ++ base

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
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (3,5,6) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf16 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb17 := (Bracket.fact (7,8,2) false) :: tb16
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
  have hf18 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb19 := (Bracket.fact (7,9,4) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 5) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,2,7)) (sg := true) ht19 (by decide)⟩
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
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb20 := (Bracket.fact (2,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,6,9), false, (8150874617/12600200000)⟩, ⟨areaIndex (4,5,8), false, (47901103/125500000)⟩, ⟨areaIndex (4,5,6), false, (403528411299/1000000000000)⟩, ⟨areaIndex (4,5,1), false, (459841/1000000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,9), false, (51959052743/63001000000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (115344513/251000000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,9), false, (189/251)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,9), false, (51978022821/63001000000)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (163510220934469/251000000000000)⟩, ⟨areaIndex (0,3,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,7), false, (1723689/2510000)⟩, ⟨areaIndex (0,3,4), false, (10428820097/12600200000)⟩, ⟨areaIndex (0,2,4), false, (33232426779739/50200000000000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (135655487/251000000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (87489779065531/251000000000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (540159/1000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (54142387097/100000000000)⟩, ⟨areaIndex (0,3,4), true, (87744744883673/251000000000000)⟩, ⟨areaIndex (0,2,7), true, (7276690233/63001000000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (11022977179/63001000000)⟩, ⟨areaIndex (0,2,4), true, (11022977179/63001000000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (47901103/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((47901103/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (403528411299/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((403528411299/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (459841/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((459841/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,9) true (51978022821/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51978022821/63001000000))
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
    cap_seed hs (0,4,5) true (163510220934469/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((163510220934469/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,4) true (10428820097/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((10428820097/12600200000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (135655487/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-135655487/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 4 6 3 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 4 7 3 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 6 7 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,1,7)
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
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,5,7)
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
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (9,0,2,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (5,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 6 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (1,0,2,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 2 4 3 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.six 5 7 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C91

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.1
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.2
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 40, 32], ⟨areaIndex (3,4,7), false, (13677/50000)⟩⟩, ⟨.polynomial 1, [72, 53, 69, 57, 22], ⟨areaIndex (2,3,1), true, (57539/500000)⟩⟩, ⟨.polynomial 2, [47, 37, 45, 41, 6], ⟨areaIndex (3,4,6), true, (131143/1000000)⟩⟩, ⟨.polynomial 3, [68, 33, 63, 48, 2], ⟨areaIndex (0,4,1), true, (354803/1000000)⟩⟩, ⟨.polynomial 3, [69, 34, 64, 49, 20], ⟨areaIndex (3,4,7), true, (12889/100000)⟩⟩, ⟨.polynomial 4, [50, 34, 2, 35, 4], ⟨areaIndex (4,1,6), true, (280537/1000000)⟩⟩, ⟨.polynomial 5, [70, 38, 67, 46, 13], ⟨areaIndex (0,5,7), true, (83017/500000)⟩⟩, ⟨.polynomial 6, [49, 39, 47, 41, 14], ⟨areaIndex (5,1,7), true, (134371/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,1,7), true, (134371/1000000)⟩, ⟨areaIndex (0,5,7), true, (83017/500000)⟩, ⟨areaIndex (4,1,6), true, (280537/1000000)⟩, ⟨areaIndex (3,4,7), true, (12889/100000)⟩, ⟨areaIndex (0,4,1), true, (354803/1000000)⟩, ⟨areaIndex (3,4,6), true, (131143/1000000)⟩, ⟨areaIndex (2,3,1), true, (57539/500000)⟩, ⟨areaIndex (3,4,7), false, (13677/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [54, 32, 50, 39, 11], ⟨areaIndex (3,5,9), true, (16573/100000)⟩⟩, ⟨.polynomial 8, [77, 54, 5, 7, 17], ⟨areaIndex (0,3,1), true, (120219/1000000)⟩⟩, ⟨.polynomial 9, [64, 42, 60, 50, 9], ⟨areaIndex (2,5,7), true, (5059/40000)⟩⟩, ⟨.polynomial 10, [56, 78, 7, 66, 1, 62, 31], ⟨areaIndex (2,1,6), true, (26271/200000)⟩⟩, ⟨.polynomial 11, [8, 52, 42, 76, 72, 54, 19], ⟨areaIndex (0,1,7), true, (290751/1000000)⟩⟩, ⟨.polynomial 12, [73, 4, 38, 77, 72, 53, 20], ⟨areaIndex (0,7,9), true, (99787/500000)⟩⟩, ⟨.polynomial 13, [8, 54, 43, 56, 44, 55, 21], ⟨areaIndex (1,6,7), true, (184971/1000000)⟩⟩, ⟨.polynomial 14, [86, 48, 79, 66, 84, 12, 25], ⟨areaIndex (0,4,6), true, (131801/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,6), true, (131801/1000000)⟩, ⟨areaIndex (1,6,7), true, (184971/1000000)⟩, ⟨areaIndex (0,7,9), true, (99787/500000)⟩, ⟨areaIndex (0,1,7), true, (290751/1000000)⟩, ⟨areaIndex (2,1,6), true, (26271/200000)⟩, ⟨areaIndex (2,5,7), true, (5059/40000)⟩, ⟨areaIndex (0,3,1), true, (120219/1000000)⟩, ⟨areaIndex (3,5,9), true, (16573/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [56, 43, 38, 13, 7, 45, 18], ⟨areaIndex (3,7,9), true, (132719/1000000)⟩⟩, ⟨.polynomial 16, [59, 46, 56, 49, 58, 47, 16], ⟨areaIndex (5,1,6), true, (123493/500000)⟩⟩, ⟨.polynomial 17, [57, 43, 53, 48, 56, 47, 17], ⟨areaIndex (1,6,9), true, (158093/1000000)⟩⟩, ⟨.polynomial 18, [90, 42, 83, 67, 88, 56, 29], ⟨areaIndex (0,6,7), true, (19993/200000)⟩⟩, ⟨.polynomial 19, [83, 4, 17], ⟨areaIndex (0,3,4), true, (44493/125000)⟩⟩, ⟨.polynomial 20, [84, 1, 58], ⟨areaIndex (0,3,7), true, (57193/200000)⟩⟩, ⟨.polynomial 21, [82, 15, 54], ⟨areaIndex (0,4,5), true, (176017/500000)⟩⟩, ⟨.polynomial 22, [83, 10, 53], ⟨areaIndex (0,4,1), true, (476751/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,1), true, (476751/1000000)⟩, ⟨areaIndex (0,4,5), true, (176017/500000)⟩, ⟨areaIndex (0,3,7), true, (57193/200000)⟩, ⟨areaIndex (0,3,4), true, (44493/125000)⟩, ⟨areaIndex (0,6,7), true, (19993/200000)⟩, ⟨areaIndex (1,6,9), true, (158093/1000000)⟩, ⟨areaIndex (5,1,6), true, (123493/500000)⟩, ⟨areaIndex (3,7,9), true, (132719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [8, 81, 52], ⟨areaIndex (0,4,8), true, (317801/1000000)⟩⟩, ⟨.polynomial 24, [85, 11, 50], ⟨areaIndex (0,4,9), true, (192787/500000)⟩⟩, ⟨.polynomial 25, [81, 77, 23], ⟨areaIndex (2,3,4), true, (317143/1000000)⟩⟩, ⟨.polynomial 26, [77, 16, 59], ⟨areaIndex (2,4,5), true, (12499/40000)⟩⟩, ⟨.polynomial 27, [23, 68, 60], ⟨areaIndex (3,4,5), true, (31489/100000)⟩⟩, ⟨.polynomial 28, [24, 12, 54], ⟨areaIndex (3,4,9), true, (354609/1000000)⟩⟩, ⟨.polynomial 29, [69, 67, 15], ⟨areaIndex (3,1,7), true, (370971/1000000)⟩⟩, ⟨.polynomial 30, [70, 66, 12], ⟨areaIndex (3,1,9), true, (344093/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,1,9), true, (344093/1000000)⟩, ⟨areaIndex (3,1,7), true, (370971/1000000)⟩, ⟨areaIndex (3,4,9), true, (354609/1000000)⟩, ⟨areaIndex (3,4,5), true, (31489/100000)⟩, ⟨areaIndex (2,4,5), true, (12499/40000)⟩, ⟨areaIndex (2,3,4), true, (317143/1000000)⟩, ⟨areaIndex (0,4,9), true, (192787/500000)⟩, ⟨areaIndex (0,4,8), true, (317801/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [62, 61, 17], ⟨areaIndex (4,1,6), true, (370971/1000000)⟩⟩, ⟨.polynomial 32, [7, 33], ⟨areaIndex (0,6,9), true, (141759/1000000)⟩⟩, ⟨.polynomial 33, [10, 51], ⟨areaIndex (0,5,1), true, (173161/1000000)⟩⟩, ⟨.polynomial 34, [68, 36], ⟨areaIndex (5,6,8), true, (21863/125000)⟩⟩, ⟨.polynomial 35, [9], ⟨areaIndex (2,3,1), true, (317143/1000000)⟩⟩, ⟨.polynomial 36, [82], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.polynomial 37, [9], ⟨areaIndex (3,5,1), false, (68511/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [58, 76, 19, 102, 14, 83, 65], ⟨areaIndex (4,6,8), true, (123443/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,6,8), true, (123443/1000000)⟩, ⟨areaIndex (3,5,1), false, (68511/100000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (2,3,1), true, (317143/1000000)⟩, ⟨areaIndex (5,6,8), true, (21863/125000)⟩, ⟨areaIndex (0,5,1), true, (173161/1000000)⟩, ⟨areaIndex (0,6,9), true, (141759/1000000)⟩, ⟨areaIndex (4,1,6), true, (370971/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [58, 75, 6, 103, 33, 80, 62], ⟨areaIndex (5,6,7), true, (25273/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [57, 71, 28, 101, 108, 92, 29], ⟨areaIndex (2,6,7), true, (97737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [58, 72, 29, 102, 21, 87], ⟨areaIndex (3,4,7), true, (32419/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [58, 3, 100, 27, 114, 16, 96], ⟨areaIndex (2,3,6), true, (120683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 41, 95, 0, 113, 108, 21], ⟨areaIndex (0,5,6), true, (258981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 42, 96, 1, 111, 23, 105], ⟨areaIndex (0,6,7), true, (62331/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [53, 78, 86, 3, 110, 23], ⟨areaIndex (0,5,7), true, (90407/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [54, 79, 87, 4, 10, 99, 96], ⟨areaIndex (2,1,7), true, (185571/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,1,7), true, (185571/500000)⟩, ⟨areaIndex (0,5,7), true, (90407/500000)⟩, ⟨areaIndex (0,6,7), true, (62331/500000)⟩, ⟨areaIndex (0,5,6), true, (258981/1000000)⟩, ⟨areaIndex (2,3,6), true, (120683/1000000)⟩, ⟨areaIndex (3,4,7), true, (32419/250000)⟩, ⟨areaIndex (2,6,7), true, (97737/1000000)⟩, ⟨areaIndex (5,6,7), true, (25273/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 78, 17, 5, 39, 79, 72], ⟨areaIndex (5,7,9), true, (25179/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 31, 88, 90, 120, 118, 117], ⟨areaIndex (0,2,6), true, (52063/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 32, 89, 91, 57, 12], ⟨areaIndex (4,5,6), false, (188159/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [12, 33, 90, 92, 57, 85], ⟨areaIndex (4,1,6), false, (621771/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [56, 33, 87, 91, 97, 22], ⟨areaIndex (3,4,6), true, (70667/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [57, 34, 88, 92, 14, 77], ⟨areaIndex (5,1,6), false, (243947/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [3, 13, 83, 86, 124, 123, 4], ⟨areaIndex (0,2,7), true, (70331/500000)⟩⟩, ⟨.polynomial 38, [115, 8, 87], ⟨areaIndex (0,4,5), true, (183407/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,4,5), true, (183407/500000)⟩, ⟨areaIndex (0,2,7), true, (70331/500000)⟩, ⟨areaIndex (5,1,6), false, (243947/500000)⟩, ⟨areaIndex (3,4,6), true, (70667/500000)⟩, ⟨areaIndex (4,1,6), false, (621771/1000000)⟩, ⟨areaIndex (4,5,6), false, (188159/500000)⟩, ⟨areaIndex (0,2,6), true, (52063/500000)⟩, ⟨areaIndex (5,7,9), true, (25179/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [11, 113, 20], ⟨areaIndex (0,5,8), true, (105377/200000)⟩⟩, ⟨.polynomial 40, [13, 108, 4], ⟨areaIndex (2,3,4), true, (355017/1000000)⟩⟩, ⟨.polynomial 41, [14, 16, 95], ⟨areaIndex (2,3,7), true, (15571/50000)⟩⟩, ⟨.polynomial 42, [109, 11, 89], ⟨areaIndex (2,4,1), true, (278571/500000)⟩⟩, ⟨.polynomial 0, [17, 100, 92], ⟨areaIndex (3,4,5), true, (78919/250000)⟩⟩, ⟨.polynomial 43, [18, 44, 86], ⟨areaIndex (3,4,9), true, (71079/200000)⟩⟩, ⟨.polynomial 44, [94, 91, 21], ⟨areaIndex (4,5,6), true, (71773/250000)⟩⟩, ⟨.polynomial 2, [108, 98, 1, 102, 67], ⟨areaIndex (3,4,6), true, (442/3125)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,6), true, (442/3125)⟩, ⟨areaIndex (4,5,6), true, (71773/250000)⟩, ⟨areaIndex (3,4,9), true, (71079/200000)⟩, ⟨areaIndex (3,4,5), true, (78919/250000)⟩, ⟨areaIndex (2,4,1), true, (278571/500000)⟩, ⟨areaIndex (2,3,7), true, (15571/50000)⟩, ⟨areaIndex (2,3,4), true, (355017/1000000)⟩, ⟨areaIndex (0,5,8), true, (105377/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 5, [128, 96, 8, 104, 71], ⟨areaIndex (0,5,7), true, (36761/200000)⟩⟩, ⟨.polynomial 45, [9, 89, 30, 96, 27], ⟨areaIndex (0,5,9), true, (16411/100000)⟩⟩, ⟨.polynomial 46, [38, 90, 115, 97, 28], ⟨areaIndex (2,5,9), true, (25113/125000)⟩⟩, ⟨.polynomial 7, [6, 91, 109, 98, 29], ⟨areaIndex (3,5,9), true, (130099/500000)⟩⟩, ⟨.polynomial 47, [5, 92, 99, 50, 30], ⟨areaIndex (5,6,9), true, (162317/1000000)⟩⟩, ⟨.polynomial 8, [137, 114, 45, 32, 77], ⟨areaIndex (0,3,1), true, (12307/50000)⟩⟩, ⟨.polynomial 48, [115, 94, 38, 104, 31], ⟨areaIndex (4,1,9), true, (156237/1000000)⟩⟩, ⟨.polynomial 9, [12, 103, 121, 111, 70], ⟨areaIndex (2,5,7), true, (137497/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,5,7), true, (137497/1000000)⟩, ⟨areaIndex (4,1,9), true, (156237/1000000)⟩, ⟨areaIndex (0,3,1), true, (12307/50000)⟩, ⟨areaIndex (5,6,9), true, (162317/1000000)⟩, ⟨areaIndex (3,5,9), true, (130099/500000)⟩, ⟨areaIndex (2,5,9), true, (25113/125000)⟩, ⟨areaIndex (0,5,9), true, (16411/100000)⟩, ⟨areaIndex (0,5,7), true, (36761/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [3, 134, 107, 15, 4, 129, 84], ⟨areaIndex (3,5,6), true, (20147/200000)⟩⟩, ⟨.polynomial 50, [97, 15, 41, 45, 5, 13, 34], ⟨areaIndex (2,4,9), true, (416727/1000000)⟩⟩, ⟨.polynomial 51, [113, 0, 109, 14, 42, 125, 85], ⟨areaIndex (1,6,9), true, (37143/200000)⟩⟩, ⟨.polynomial 52, [99, 16, 43, 3, 7, 27, 36], ⟨areaIndex (2,7,9), true, (126143/500000)⟩⟩, ⟨.polynomial 11, [52, 116, 106, 140, 136, 118, 83], ⟨areaIndex (0,1,7), true, (31543/100000)⟩⟩, ⟨.polynomial 13, [44, 117, 106, 119, 107, 4, 84], ⟨areaIndex (1,6,7), true, (102419/500000)⟩⟩, ⟨.polynomial 53, [33, 46, 9, 8, 12, 117, 39], ⟨areaIndex (0,6,9), true, (26333/125000)⟩⟩, ⟨.polynomial 54, [51, 118, 16, 42, 130, 121, 85], ⟨areaIndex (2,5,6), true, (194379/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,5,6), true, (194379/1000000)⟩, ⟨areaIndex (0,6,9), true, (26333/125000)⟩, ⟨areaIndex (1,6,7), true, (102419/500000)⟩, ⟨areaIndex (0,1,7), true, (31543/100000)⟩, ⟨areaIndex (2,7,9), true, (126143/500000)⟩, ⟨areaIndex (1,6,9), true, (37143/200000)⟩, ⟨areaIndex (2,4,9), true, (416727/1000000)⟩, ⟨areaIndex (3,5,6), true, (20147/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [0, 48, 11, 43, 13, 119, 41], ⟨areaIndex (2,6,9), true, (40007/200000)⟩⟩, ⟨.polynomial 56, [151, 120, 57, 37, 149, 17, 89], ⟨areaIndex (0,3,6), true, (19843/200000)⟩⟩, ⟨.polynomial 14, [153, 19, 146, 133, 151, 18, 92], ⟨areaIndex (0,4,6), true, (135193/1000000)⟩⟩, ⟨.polynomial 16, [125, 112, 122, 115, 10, 113, 29], ⟨areaIndex (3,4,7), true, (34987/250000)⟩⟩, ⟨.polynomial 57, [108, 0, 52, 116, 16, 114, 45], ⟨areaIndex (4,7,9), true, (50513/500000)⟩⟩, ⟨.polynomial 58, [27, 77, 25, 125, 48, 117, 91], ⟨areaIndex (2,5,7), true, (147191/1000000)⟩⟩, ⟨.polynomial 59, [110, 115, 15, 45, 117, 8, 48], ⟨areaIndex (6,7,9), true, (71067/500000)⟩⟩, ⟨.polynomial 20, [5, 41, 124], ⟨areaIndex (0,3,7), true, (316877/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,7), true, (316877/1000000)⟩, ⟨areaIndex (6,7,9), true, (71067/500000)⟩, ⟨areaIndex (2,5,7), true, (147191/1000000)⟩, ⟨areaIndex (4,7,9), true, (50513/500000)⟩, ⟨areaIndex (3,4,7), true, (34987/250000)⟩, ⟨areaIndex (0,4,6), true, (135193/1000000)⟩, ⟨areaIndex (0,3,6), true, (19843/200000)⟩, ⟨areaIndex (2,6,9), true, (40007/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [148, 23, 120], ⟨areaIndex (0,4,5), true, (73961/200000)⟩⟩, ⟨.polynomial 22, [149, 12, 119], ⟨areaIndex (0,4,1), true, (50143/100000)⟩⟩, ⟨.polynomial 23, [7, 147, 50], ⟨areaIndex (0,4,8), true, (87909/250000)⟩⟩, ⟨.polynomial 25, [47, 142, 27], ⟨areaIndex (2,3,4), true, (355123/1000000)⟩⟩, ⟨.polynomial 60, [48, 12, 19], ⟨areaIndex (2,3,5), true, (415797/1000000)⟩⟩, ⟨.polynomial 61, [49, 12, 128], ⟨areaIndex (2,3,9), true, (206859/500000)⟩⟩, ⟨.polynomial 26, [144, 8, 126], ⟨areaIndex (2,4,5), true, (333191/1000000)⟩⟩, ⟨.polynomial 62, [145, 19, 10], ⟨areaIndex (2,4,9), true, (55789/125000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,4,9), true, (55789/125000)⟩, ⟨areaIndex (2,4,5), true, (333191/1000000)⟩, ⟨areaIndex (2,3,9), true, (206859/500000)⟩, ⟨areaIndex (2,3,5), true, (415797/1000000)⟩, ⟨areaIndex (2,3,4), true, (355123/1000000)⟩, ⟨areaIndex (0,4,8), true, (87909/250000)⟩, ⟨areaIndex (0,4,1), true, (50143/100000)⟩, ⟨areaIndex (0,4,5), true, (73961/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [12, 136, 128], ⟨areaIndex (3,4,5), true, (81487/250000)⟩⟩, ⟨.polynomial 29, [136, 134, 19], ⟨areaIndex (3,1,7), true, (195419/500000)⟩⟩, ⟨.polynomial 30, [137, 133, 23], ⟨areaIndex (3,1,9), true, (74343/200000)⟩⟩, ⟨.polynomial 31, [129, 128, 21], ⟨areaIndex (4,1,6), true, (195419/500000)⟩⟩, ⟨.polynomial 63, [129, 15, 13], ⟨areaIndex (4,6,9), true, (2101/6250)⟩⟩, ⟨.polynomial 64, [11, 49], ⟨areaIndex (0,1,6), true, (24583/125000)⟩⟩, ⟨.polynomial 33, [12, 119], ⟨areaIndex (0,5,1), true, (45531/250000)⟩⟩, ⟨.polynomial 34, [40, 104], ⟨areaIndex (5,6,8), true, (179977/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,6,8), true, (179977/1000000)⟩, ⟨areaIndex (0,5,1), true, (45531/250000)⟩, ⟨areaIndex (0,1,6), true, (24583/125000)⟩, ⟨areaIndex (4,6,9), true, (2101/6250)⟩, ⟨areaIndex (4,1,6), true, (195419/500000)⟩, ⟨areaIndex (3,1,9), true, (74343/200000)⟩, ⟨areaIndex (3,1,7), true, (195419/500000)⟩, ⟨areaIndex (3,4,5), true, (81487/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [12], ⟨areaIndex (2,3,1), true, (355123/1000000)⟩⟩, ⟨.polynomial 37, [8], ⟨areaIndex (3,5,1), false, (168513/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [125, 143, 60, 24, 15, 150, 132], ⟨areaIndex (4,6,8), true, (5121/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [125, 142, 28, 25, 42, 147, 58], ⟨areaIndex (5,6,7), true, (103973/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [125, 140, 43, 168, 58, 159, 28], ⟨areaIndex (2,6,7), true, (109061/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [122, 5, 166, 64, 180, 16, 162], ⟨areaIndex (2,3,6), true, (509/4000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [121, 46, 161, 0, 179, 174, 21], ⟨areaIndex (0,5,6), true, (264169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [122, 47, 162, 1, 56, 23, 171], ⟨areaIndex (0,6,7), true, (134761/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,6,7), true, (134761/1000000)⟩, ⟨areaIndex (0,5,6), true, (264169/1000000)⟩, ⟨areaIndex (2,3,6), true, (509/4000)⟩, ⟨areaIndex (2,6,7), true, (109061/1000000)⟩, ⟨areaIndex (5,6,7), true, (103973/1000000)⟩, ⟨areaIndex (4,6,8), true, (5121/40000)⟩, ⟨areaIndex (3,5,1), false, (168513/250000)⟩, ⟨areaIndex (2,3,1), true, (355123/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [119, 144, 152, 28, 176, 23], ⟨areaIndex (0,5,7), true, (184411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [120, 145, 153, 29, 20, 18], ⟨areaIndex (2,5,7), true, (151577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [121, 146, 154, 30, 9, 54, 163], ⟨areaIndex (2,1,7), true, (392103/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [122, 147, 155, 31, 21, 19, 48], ⟨areaIndex (2,7,9), true, (293637/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [123, 148, 156, 32, 151, 15, 47], ⟨areaIndex (6,7,9), true, (163319/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [123, 17, 156, 53, 20, 11], ⟨areaIndex (3,5,6), false, (267381/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [124, 18, 157, 54, 160, 152], ⟨areaIndex (5,1,6), true, (254101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [125, 19, 158, 55, 51, 150, 143], ⟨areaIndex (5,6,9), true, (33511/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,6,9), true, (33511/200000)⟩, ⟨areaIndex (5,1,6), true, (254101/1000000)⟩, ⟨areaIndex (3,5,6), false, (267381/1000000)⟩, ⟨areaIndex (6,7,9), true, (163319/1000000)⟩, ⟨areaIndex (2,7,9), true, (293637/1000000)⟩, ⟨areaIndex (2,1,7), true, (392103/1000000)⟩, ⟨areaIndex (2,5,7), true, (151577/1000000)⟩, ⟨areaIndex (0,5,7), true, (184411/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [126, 150, 22, 36, 52, 151, 144], ⟨areaIndex (5,7,9), true, (5537/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 2, 160, 48, 192, 190, 189], ⟨areaIndex (0,2,6), true, (26077/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [16, 3, 161, 49, 186, 52], ⟨areaIndex (0,3,6), true, (22297/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 4, 162, 50, 130, 85], ⟨areaIndex (4,5,6), false, (373191/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [18, 5, 163, 51, 130, 158], ⟨areaIndex (4,1,6), false, (303767/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [129, 50, 160, 164, 167, 57], ⟨areaIndex (3,5,6), true, (53957/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [2, 18, 155, 158, 196, 195, 4], ⟨areaIndex (0,2,7), true, (141601/1000000)⟩⟩, ⟨.polynomial 65, [4, 15, 164], ⟨areaIndex (0,3,7), true, (169623/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,3,7), true, (169623/500000)⟩, ⟨areaIndex (0,2,7), true, (141601/1000000)⟩, ⟨areaIndex (3,5,6), true, (53957/500000)⟩, ⟨areaIndex (4,1,6), false, (303767/500000)⟩, ⟨areaIndex (4,5,6), false, (373191/1000000)⟩, ⟨areaIndex (0,3,6), true, (22297/200000)⟩, ⟨areaIndex (0,2,6), true, (26077/250000)⟩, ⟨areaIndex (5,7,9), true, (5537/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [188, 15, 160], ⟨areaIndex (0,4,5), true, (370411/1000000)⟩⟩, ⟨.polynomial 66, [19, 49, 3], ⟨areaIndex (2,3,5), true, (429543/1000000)⟩⟩, ⟨.polynomial 41, [20, 21, 167], ⟨areaIndex (2,3,7), true, (329311/1000000)⟩⟩, ⟨.polynomial 67, [181, 17, 163], ⟨areaIndex (2,4,5), true, (337577/1000000)⟩⟩, ⟨.polynomial 42, [182, 17, 162], ⟨areaIndex (2,4,1), true, (578103/1000000)⟩⟩, ⟨.polynomial 68, [184, 180, 26], ⟨areaIndex (2,4,8), true, (12561/40000)⟩⟩, ⟨.polynomial 69, [184, 18, 49], ⟨areaIndex (2,4,9), true, (487663/1000000)⟩⟩, ⟨.polynomial 70, [29, 9, 174], ⟨areaIndex (5,1,6), false, (236569/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (5,1,6), false, (236569/500000)⟩, ⟨areaIndex (2,4,9), true, (487663/1000000)⟩, ⟨areaIndex (2,4,8), true, (12561/40000)⟩, ⟨areaIndex (2,4,1), true, (578103/1000000)⟩, ⟨areaIndex (2,4,5), true, (337577/1000000)⟩, ⟨areaIndex (2,3,7), true, (329311/1000000)⟩, ⟨areaIndex (2,3,5), true, (429543/1000000)⟩, ⟨areaIndex (0,4,5), true, (370411/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [168, 165, 28], ⟨areaIndex (4,5,6), true, (289973/1000000)⟩⟩, ⟨.polynomial 71, [166, 52, 20], ⟨areaIndex (4,6,9), true, (71469/200000)⟩⟩, ⟨.polynomial 72, [202, 177, 68, 12, 32], ⟨areaIndex (0,3,6), true, (114107/1000000)⟩⟩, ⟨.polynomial 73, [34, 183, 192, 184, 150], ⟨areaIndex (3,1,8), true, (147833/1000000)⟩⟩, ⟨.polynomial 74, [43, 179, 185, 14, 34], ⟨areaIndex (3,4,6), true, (156079/1000000)⟩⟩, ⟨.polynomial 75, [44, 1, 185, 183, 147], ⟨areaIndex (3,5,8), true, (351/3125)⟩⟩, ⟨.polynomial 76, [0, 177, 74, 178, 24], ⟨areaIndex (3,8,9), true, (4049/31250)⟩⟩, ⟨.polynomial 77, [213, 173, 203, 10, 159], ⟨areaIndex (2,4,7), true, (93009/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,4,7), true, (93009/1000000)⟩, ⟨areaIndex (3,8,9), true, (4049/31250)⟩, ⟨areaIndex (3,5,8), true, (351/3125)⟩, ⟨areaIndex (3,4,6), true, (156079/1000000)⟩, ⟨areaIndex (3,1,8), true, (147833/1000000)⟩, ⟨areaIndex (0,3,6), true, (114107/1000000)⟩, ⟨areaIndex (4,6,9), true, (71469/200000)⟩, ⟨areaIndex (4,5,6), true, (289973/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 78, [47, 73, 189, 175, 149], ⟨areaIndex (4,5,1), true, (28001/200000)⟩⟩, ⟨.polynomial 5, [209, 177, 16, 185, 152], ⟨areaIndex (0,5,7), true, (184533/1000000)⟩⟩, ⟨.polynomial 45, [17, 170, 43, 177, 108], ⟨areaIndex (0,5,9), true, (167927/1000000)⟩⟩, ⟨.polynomial 46, [15, 171, 196, 178, 109], ⟨areaIndex (2,5,9), true, (208533/1000000)⟩⟩, ⟨.polynomial 7, [51, 172, 190, 179, 110], ⟨areaIndex (3,5,9), true, (6583/25000)⟩⟩, ⟨.polynomial 8, [217, 194, 59, 44, 157], ⟨areaIndex (0,3,1), true, (276797/1000000)⟩⟩, ⟨.polynomial 48, [195, 174, 51, 5, 44], ⟨areaIndex (4,1,9), true, (172959/1000000)⟩⟩, ⟨.polynomial 79, [175, 12, 52, 40, 2, 49, 45], ⟨areaIndex (0,6,9), true, (953/4000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,6,9), true, (953/4000)⟩, ⟨areaIndex (4,1,9), true, (172959/1000000)⟩, ⟨areaIndex (0,3,1), true, (276797/1000000)⟩, ⟨areaIndex (3,5,9), true, (6583/25000)⟩, ⟨areaIndex (2,5,9), true, (208533/1000000)⟩, ⟨areaIndex (0,5,9), true, (167927/1000000)⟩, ⟨areaIndex (0,5,7), true, (184533/1000000)⟩, ⟨areaIndex (4,5,1), true, (28001/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 80, [176, 24, 53, 6, 3, 75, 46], ⟨areaIndex (0,7,9), true, (16987/62500)⟩⟩, ⟨.polynomial 51, [192, 18, 188, 20, 54, 204, 164], ⟨areaIndex (1,6,9), true, (202557/1000000)⟩⟩, ⟨.polynomial 81, [190, 19, 11, 205, 189, 20, 165], ⟨areaIndex (6,8,9), true, (16403/125000)⟩⟩, ⟨.polynomial 11, [65, 195, 185, 219, 215, 197, 162], ⟨areaIndex (0,1,7), true, (12817/40000)⟩⟩, ⟨.polynomial 13, [56, 196, 185, 198, 186, 30, 163], ⟨areaIndex (1,6,7), true, (210311/1000000)⟩⟩, ⟨.polynomial 54, [25, 196, 20, 52, 208, 199, 163], ⟨areaIndex (2,5,6), true, (4213/20000)⟩⟩, ⟨.polynomial 82, [209, 59, 20, 53, 23, 197, 164], ⟨areaIndex (2,6,9), true, (117983/500000)⟩⟩, ⟨.polynomial 83, [183, 75, 8, 199, 190, 61, 121], ⟨areaIndex (3,7,9), true, (213883/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,7,9), true, (213883/1000000)⟩, ⟨areaIndex (2,6,9), true, (117983/500000)⟩, ⟨areaIndex (2,5,6), true, (4213/20000)⟩, ⟨areaIndex (1,6,7), true, (210311/1000000)⟩, ⟨areaIndex (0,1,7), true, (12817/40000)⟩, ⟨areaIndex (6,8,9), true, (16403/125000)⟩, ⟨areaIndex (1,6,9), true, (202557/1000000)⟩, ⟨areaIndex (0,7,9), true, (16987/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 84, [30, 190, 200, 27, 29, 15, 166], ⟨areaIndex (2,5,7), true, (159517/1000000)⟩⟩, ⟨.polynomial 14, [232, 24, 225, 212, 230, 20, 171], ⟨areaIndex (0,4,6), true, (2779/20000)⟩⟩, ⟨.polynomial 16, [204, 191, 201, 194, 36, 192, 26], ⟨areaIndex (3,4,7), true, (36431/250000)⟩⟩, ⟨.polynomial 57, [187, 0, 64, 195, 14, 193, 57], ⟨areaIndex (4,7,9), true, (53861/500000)⟩⟩, ⟨.polynomial 85, [209, 43, 13, 204, 65, 196, 169], ⟨areaIndex (5,1,7), true, (30921/200000)⟩⟩, ⟨.polynomial 20, [26, 53, 202], ⟨areaIndex (0,3,7), true, (85467/250000)⟩⟩, ⟨.polynomial 86, [27, 14, 201], ⟨areaIndex (0,3,9), true, (445357/1000000)⟩⟩, ⟨.polynomial 21, [227, 21, 199], ⟨areaIndex (0,4,5), true, (370533/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,4,5), true, (370533/1000000)⟩, ⟨areaIndex (0,3,9), true, (445357/1000000)⟩, ⟨areaIndex (0,3,7), true, (85467/250000)⟩, ⟨areaIndex (5,1,7), true, (30921/200000)⟩, ⟨areaIndex (4,7,9), true, (53861/500000)⟩, ⟨areaIndex (3,4,7), true, (36431/250000)⟩, ⟨areaIndex (0,4,6), true, (2779/20000)⟩, ⟨areaIndex (2,5,7), true, (159517/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 22, [228, 12, 198], ⟨areaIndex (0,4,1), true, (20257/40000)⟩⟩, ⟨.polynomial 23, [7, 226, 62], ⟨areaIndex (0,4,8), true, (14399/40000)⟩⟩, ⟨.polynomial 24, [230, 17, 6], ⟨areaIndex (0,4,9), true, (236257/500000)⟩⟩, ⟨.polynomial 25, [61, 222, 30], ⟨areaIndex (2,3,4), true, (376329/1000000)⟩⟩, ⟨.polynomial 60, [62, 14, 46], ⟨areaIndex (2,3,5), true, (222907/500000)⟩⟩, ⟨.polynomial 61, [63, 14, 208], ⟨areaIndex (2,3,9), true, (57027/125000)⟩⟩, ⟨.polynomial 26, [30, 13, 206], ⟨areaIndex (2,4,5), true, (172763/500000)⟩⟩, ⟨.polynomial 87, [31, 60, 205], ⟨areaIndex (2,4,1), true, (9033/15625)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,4,1), true, (9033/15625)⟩, ⟨areaIndex (2,4,5), true, (172763/500000)⟩, ⟨areaIndex (2,3,9), true, (57027/125000)⟩, ⟨areaIndex (2,3,5), true, (222907/500000)⟩, ⟨areaIndex (2,3,4), true, (376329/1000000)⟩, ⟨areaIndex (0,4,9), true, (236257/500000)⟩, ⟨areaIndex (0,4,8), true, (14399/40000)⟩, ⟨areaIndex (0,4,1), true, (20257/40000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [32, 60, 12], ⟨areaIndex (2,4,9), true, (15449/31250)⟩⟩, ⟨.polynomial 27, [14, 217, 209], ⟨areaIndex (3,4,5), true, (82931/250000)⟩⟩, ⟨.polynomial 28, [15, 18, 14], ⟨areaIndex (3,4,9), true, (467329/1000000)⟩⟩, ⟨.polynomial 29, [218, 216, 22], ⟨areaIndex (3,1,7), true, (396311/1000000)⟩⟩, ⟨.polynomial 30, [219, 215, 26], ⟨areaIndex (3,1,9), true, (388557/1000000)⟩⟩, ⟨.polynomial 31, [211, 210, 24], ⟨areaIndex (4,1,6), true, (396311/1000000)⟩⟩, ⟨.polynomial 63, [211, 18, 65], ⟨areaIndex (4,6,9), true, (364041/1000000)⟩⟩, ⟨.polynomial 64, [14, 58], ⟨areaIndex (0,1,6), true, (205671/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,1,6), true, (205671/1000000)⟩, ⟨areaIndex (4,6,9), true, (364041/1000000)⟩, ⟨areaIndex (4,1,6), true, (396311/1000000)⟩, ⟨areaIndex (3,1,9), true, (388557/1000000)⟩, ⟨areaIndex (3,1,7), true, (396311/1000000)⟩, ⟨areaIndex (3,4,9), true, (467329/1000000)⟩, ⟨areaIndex (3,4,5), true, (82931/250000)⟩, ⟨areaIndex (2,4,9), true, (15449/31250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 33, [15, 201], ⟨areaIndex (0,5,1), true, (183939/1000000)⟩⟩, ⟨.polynomial 35, [13], ⟨areaIndex (2,3,1), true, (376329/1000000)⟩⟩, ⟨.polynomial 36, [41], ⟨areaIndex (3,4,1), false, (171999/200000)⟩⟩, ⟨.polynomial 37, [9], ⟨areaIndex (3,5,1), false, (167069/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [207, 225, 76, 49, 18, 232, 214], ⟨areaIndex (4,6,8), true, (64577/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [207, 224, 37, 50, 43, 229, 68], ⟨areaIndex (5,6,7), true, (105553/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [206, 220, 34, 250, 260, 14], ⟨areaIndex (2,4,7), true, (93011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [203, 36, 39, 248, 262, 244, 17], ⟨areaIndex (2,3,6), true, (65769/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,3,6), true, (65769/500000)⟩, ⟨areaIndex (2,4,7), true, (93011/1000000)⟩, ⟨areaIndex (5,6,7), true, (105553/1000000)⟩, ⟨areaIndex (4,6,8), true, (64577/500000)⟩, ⟨areaIndex (3,5,1), false, (167069/250000)⟩, ⟨areaIndex (3,4,1), false, (171999/200000)⟩, ⟨areaIndex (2,3,1), true, (376329/1000000)⟩, ⟨areaIndex (0,5,1), true, (183939/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [203, 51, 243, 0, 261, 256, 24], ⟨areaIndex (0,5,6), true, (13279/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [204, 52, 244, 1, 66, 27, 253], ⟨areaIndex (0,6,7), true, (139561/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [201, 226, 234, 31, 258, 26], ⟨areaIndex (0,5,7), true, (92279/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [202, 227, 235, 32, 28, 24, 48], ⟨areaIndex (0,7,9), true, (285713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [203, 228, 236, 33, 23, 21], ⟨areaIndex (2,5,7), true, (40037/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [204, 229, 237, 34, 11, 21, 246], ⟨areaIndex (2,1,7), true, (200319/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [205, 230, 238, 35, 24, 21, 50], ⟨areaIndex (2,7,9), true, (39563/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [206, 231, 239, 36, 234, 16, 79], ⟨areaIndex (6,7,9), true, (85747/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (6,7,9), true, (85747/500000)⟩, ⟨areaIndex (2,7,9), true, (39563/125000)⟩, ⟨areaIndex (2,1,7), true, (200319/500000)⟩, ⟨areaIndex (2,5,7), true, (40037/250000)⟩, ⟨areaIndex (0,7,9), true, (285713/1000000)⟩, ⟨areaIndex (0,5,7), true, (92279/500000)⟩, ⟨areaIndex (0,6,7), true, (139561/1000000)⟩, ⟨areaIndex (0,5,6), true, (13279/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [13, 18, 239, 59, 13], ⟨areaIndex (3,4,6), false, (92671/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [14, 19, 240, 60, 243, 56], ⟨areaIndex (5,1,6), true, (1321/5000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [15, 20, 241, 61, 53, 233, 226], ⟨areaIndex (5,6,9), true, (5359/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [16, 233, 23, 40, 54, 234, 227], ⟨areaIndex (5,7,9), true, (55709/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [16, 2, 243, 78, 275, 273, 272], ⟨areaIndex (0,2,6), true, (52203/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [17, 3, 244, 79, 269, 55], ⟨areaIndex (0,3,6), true, (30011/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [18, 4, 245, 80, 28, 251], ⟨areaIndex (3,4,6), true, (158231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [19, 5, 246, 81, 214, 169], ⟨areaIndex (4,5,6), false, (74159/200000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,5,6), false, (74159/200000)⟩, ⟨areaIndex (3,4,6), true, (158231/1000000)⟩, ⟨areaIndex (0,3,6), true, (30011/250000)⟩, ⟨areaIndex (0,2,6), true, (52203/500000)⟩, ⟨areaIndex (5,7,9), true, (55709/500000)⟩, ⟨areaIndex (5,6,9), true, (5359/31250)⟩, ⟨areaIndex (5,1,6), true, (1321/5000)⟩, ⟨areaIndex (3,4,6), false, (92671/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [20, 6, 247, 82, 21, 63], ⟨areaIndex (4,1,6), false, (290979/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [213, 55, 244, 248, 251, 60], ⟨areaIndex (3,5,6), true, (21667/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [2, 20, 239, 242, 280, 279, 5], ⟨areaIndex (0,2,7), true, (35547/250000)⟩⟩, ⟨.polynomial 88, [5, 59, 246], ⟨areaIndex (0,3,9), true, (225647/500000)⟩⟩, ⟨.polynomial 38, [272, 17, 244], ⟨areaIndex (0,4,5), true, (185279/500000)⟩⟩, ⟨.polynomial 40, [21, 264, 6], ⟨areaIndex (2,3,4), true, (382769/1000000)⟩⟩, ⟨.polynomial 67, [23, 17, 246], ⟨areaIndex (2,4,5), true, (346159/1000000)⟩⟩, ⟨.polynomial 42, [24, 17, 245], ⟨areaIndex (2,4,1), true, (586649/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,4,1), true, (586649/1000000)⟩, ⟨areaIndex (2,4,5), true, (346159/1000000)⟩, ⟨areaIndex (2,3,4), true, (382769/1000000)⟩, ⟨areaIndex (0,4,5), true, (185279/500000)⟩, ⟨areaIndex (0,3,9), true, (225647/500000)⟩, ⟨areaIndex (0,2,7), true, (35547/250000)⟩, ⟨areaIndex (3,5,6), true, (21667/200000)⟩, ⟨areaIndex (4,1,6), false, (290979/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 68, [267, 263, 27], ⟨areaIndex (2,4,8), true, (157577/500000)⟩⟩, ⟨.polynomial 69, [26, 18, 53], ⟨areaIndex (2,4,9), true, (517237/1000000)⟩⟩, ⟨.polynomial 70, [30, 8, 257], ⟨areaIndex (5,1,6), false, (466941/1000000)⟩⟩, ⟨.polynomial 71, [248, 55, 19], ⟨areaIndex (4,6,9), true, (46527/125000)⟩⟩, ⟨.polynomial 72, [284, 259, 70, 10, 32], ⟨areaIndex (0,3,6), true, (60109/500000)⟩⟩, ⟨.polynomial 74, [43, 260, 266, 11, 33], ⟨areaIndex (3,4,6), true, (158669/1000000)⟩⟩, ⟨.polynomial 89, [266, 257, 43, 258, 21], ⟨areaIndex (3,8,9), true, (140579/1000000)⟩⟩, ⟨.polynomial 77, [293, 253, 283, 7, 239], ⟨areaIndex (2,4,7), true, (18813/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,4,7), true, (18813/200000)⟩, ⟨areaIndex (3,8,9), true, (140579/1000000)⟩, ⟨areaIndex (3,4,6), true, (158669/1000000)⟩, ⟨areaIndex (0,3,6), true, (60109/500000)⟩, ⟨areaIndex (4,6,9), true, (46527/125000)⟩, ⟨areaIndex (5,1,6), false, (466941/1000000)⟩, ⟨areaIndex (2,4,9), true, (517237/1000000)⟩, ⟨areaIndex (2,4,8), true, (157577/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 78, [46, 73, 269, 255, 229], ⟨areaIndex (4,5,1), true, (5913/40000)⟩⟩, ⟨.polynomial 5, [289, 257, 12, 265, 232], ⟨areaIndex (0,5,7), true, (184563/1000000)⟩⟩, ⟨.polynomial 45, [13, 250, 41, 257, 188], ⟨areaIndex (0,5,9), true, (168523/1000000)⟩⟩, ⟨.polynomial 46, [12, 251, 276, 258, 189], ⟨areaIndex (2,5,9), true, (211141/1000000)⟩⟩, ⟨.polynomial 7, [50, 252, 270, 259, 190], ⟨areaIndex (3,5,9), true, (10603/40000)⟩⟩, ⟨.polynomial 8, [297, 274, 60, 43, 237], ⟨areaIndex (0,3,1), true, (291073/1000000)⟩⟩, ⟨.polynomial 48, [275, 254, 49, 5, 42], ⟨areaIndex (4,1,9), true, (18253/100000)⟩⟩, ⟨.polynomial 79, [255, 10, 50, 38, 2, 47, 43], ⟨areaIndex (0,6,9), true, (252727/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,6,9), true, (252727/1000000)⟩, ⟨areaIndex (4,1,9), true, (18253/100000)⟩, ⟨areaIndex (0,3,1), true, (291073/1000000)⟩, ⟨areaIndex (3,5,9), true, (10603/40000)⟩, ⟨areaIndex (2,5,9), true, (211141/1000000)⟩, ⟨areaIndex (0,5,9), true, (168523/1000000)⟩, ⟨areaIndex (0,5,7), true, (184563/1000000)⟩, ⟨areaIndex (4,5,1), true, (5913/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [271, 14, 267, 16, 51, 283, 243], ⟨areaIndex (1,6,9), true, (105151/500000)⟩⟩, ⟨.polynomial 81, [269, 15, 10, 284, 268, 16, 244], ⟨areaIndex (6,8,9), true, (68551/500000)⟩⟩, ⟨.polynomial 11, [65, 274, 264, 298, 294, 276, 241], ⟨areaIndex (0,1,7), true, (80359/250000)⟩⟩, ⟨.polynomial 13, [53, 275, 264, 277, 265, 25, 242], ⟨areaIndex (1,6,7), true, (13219/62500)⟩⟩, ⟨.polynomial 82, [287, 55, 16, 50, 18, 275, 49], ⟨areaIndex (2,6,9), true, (8151/31250)⟩⟩, ⟨.polynomial 83, [261, 74, 6, 277, 268, 57, 199], ⟨areaIndex (3,7,9), true, (22021/100000)⟩⟩, ⟨.polynomial 90, [308, 273, 289, 26, 33, 59, 247], ⟨areaIndex (0,4,6), true, (28429/200000)⟩⟩, ⟨.polynomial 16, [281, 268, 278, 271, 29, 269, 20], ⟨areaIndex (3,4,7), true, (73871/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,4,7), true, (73871/500000)⟩, ⟨areaIndex (0,4,6), true, (28429/200000)⟩, ⟨areaIndex (3,7,9), true, (22021/100000)⟩, ⟨areaIndex (2,6,9), true, (8151/31250)⟩, ⟨areaIndex (1,6,7), true, (13219/62500)⟩, ⟨areaIndex (0,1,7), true, (80359/250000)⟩, ⟨areaIndex (6,8,9), true, (68551/500000)⟩, ⟨areaIndex (1,6,9), true, (105151/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 57, [264, 0, 59, 272, 11, 270, 52], ⟨areaIndex (4,7,9), true, (55761/500000)⟩⟩, ⟨.polynomial 58, [27, 76, 25, 281, 55, 273, 54], ⟨areaIndex (2,5,7), true, (43237/250000)⟩⟩, ⟨.polynomial 85, [287, 38, 11, 282, 61, 274, 247], ⟨areaIndex (5,1,7), true, (79077/500000)⟩⟩, ⟨.polynomial 20, [22, 49, 280], ⟨areaIndex (0,3,7), true, (352779/1000000)⟩⟩, ⟨.polynomial 86, [23, 12, 279], ⟨areaIndex (0,3,9), true, (93189/200000)⟩⟩, ⟨.polynomial 21, [305, 19, 277], ⟨areaIndex (0,4,5), true, (370563/1000000)⟩⟩, ⟨.polynomial 22, [306, 11, 276], ⟨areaIndex (0,4,1), true, (126859/250000)⟩⟩, ⟨.polynomial 23, [8, 304, 58], ⟨areaIndex (0,4,8), true, (364299/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,4,8), true, (364299/1000000)⟩, ⟨areaIndex (0,4,1), true, (126859/250000)⟩, ⟨areaIndex (0,4,5), true, (370563/1000000)⟩, ⟨areaIndex (0,3,9), true, (93189/200000)⟩, ⟨areaIndex (0,3,7), true, (352779/1000000)⟩, ⟨areaIndex (5,1,7), true, (79077/500000)⟩, ⟨areaIndex (2,5,7), true, (43237/250000)⟩, ⟨areaIndex (4,7,9), true, (55761/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 24, [308, 52, 7], ⟨areaIndex (0,4,9), true, (98047/200000)⟩⟩, ⟨.polynomial 25, [57, 300, 27], ⟨areaIndex (2,3,4), true, (383207/1000000)⟩⟩, ⟨.polynomial 61, [58, 13, 285], ⟨areaIndex (2,3,9), true, (48537/100000)⟩⟩, ⟨.polynomial 87, [27, 53, 281], ⟨areaIndex (2,4,1), true, (587703/1000000)⟩⟩, ⟨.polynomial 62, [28, 53, 11], ⟨areaIndex (2,4,9), true, (522091/1000000)⟩⟩, ⟨.polynomial 27, [13, 293, 285], ⟨areaIndex (3,4,5), true, (166871/500000)⟩⟩, ⟨.polynomial 28, [14, 16, 13], ⟨areaIndex (3,4,9), true, (239737/500000)⟩⟩, ⟨.polynomial 29, [294, 292, 19], ⟨areaIndex (3,1,7), true, (6211/15625)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,1,7), true, (6211/15625)⟩, ⟨areaIndex (3,4,9), true, (239737/500000)⟩, ⟨areaIndex (3,4,5), true, (166871/500000)⟩, ⟨areaIndex (2,4,9), true, (522091/1000000)⟩, ⟨areaIndex (2,4,1), true, (587703/1000000)⟩, ⟨areaIndex (2,3,9), true, (48537/100000)⟩, ⟨areaIndex (2,3,4), true, (383207/1000000)⟩, ⟨areaIndex (0,4,9), true, (98047/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [295, 291, 23], ⟨areaIndex (3,1,9), true, (198151/500000)⟩⟩, ⟨.polynomial 31, [287, 286, 21], ⟨areaIndex (4,1,6), true, (6211/15625)⟩⟩, ⟨.polynomial 63, [287, 17, 58], ⟨areaIndex (4,6,9), true, (23501/62500)⟩⟩, ⟨.polynomial 64, [12, 50], ⟨areaIndex (0,1,6), true, (13673/62500)⟩⟩, ⟨.polynomial 33, [13, 277], ⟨areaIndex (0,5,1), true, (92153/500000)⟩⟩, ⟨.polynomial 35, [11], ⟨areaIndex (2,3,1), true, (383207/1000000)⟩⟩, ⟨.polynomial 36, [37], ⟨areaIndex (3,4,1), false, (34087/40000)⟩⟩, ⟨.polynomial 37, [9], ⟨areaIndex (3,5,1), false, (333129/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,5,1), false, (333129/500000)⟩, ⟨areaIndex (3,4,1), false, (34087/40000)⟩, ⟨areaIndex (2,3,1), true, (383207/1000000)⟩, ⟨areaIndex (0,5,1), true, (92153/500000)⟩, ⟨areaIndex (0,1,6), true, (13673/62500)⟩, ⟨areaIndex (4,6,9), true, (23501/62500)⟩, ⟨areaIndex (4,1,6), true, (6211/15625)⟩, ⟨areaIndex (3,1,9), true, (198151/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [283, 301, 70, 43, 16, 308, 290], ⟨areaIndex (4,6,8), true, (6487/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [281, 295, 30, 325, 335, 13], ⟨areaIndex (2,4,7), true, (18839/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [278, 32, 34, 323, 337, 319, 15], ⟨areaIndex (2,3,6), true, (16829/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [278, 45, 318, 0, 336, 331, 21], ⟨areaIndex (0,5,6), true, (266503/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [279, 46, 319, 1, 57, 24, 328], ⟨areaIndex (0,6,7), true, (141431/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,7, true⟩, [278, 304, 32, 2, 27, 309, 65], ⟨areaIndex (5,6,7), true, (106167/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [277, 302, 310, 30, 334, 24], ⟨areaIndex (0,5,7), true, (46141/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [278, 303, 311, 31, 26, 22, 44], ⟨areaIndex (0,7,9), true, (293821/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,7,9), true, (293821/1000000)⟩, ⟨areaIndex (0,5,7), true, (46141/250000)⟩, ⟨areaIndex (5,6,7), true, (106167/1000000)⟩, ⟨areaIndex (0,6,7), true, (141431/1000000)⟩, ⟨areaIndex (0,5,6), true, (266503/1000000)⟩, ⟨areaIndex (2,3,6), true, (16829/125000)⟩, ⟨areaIndex (2,4,7), true, (18839/200000)⟩, ⟨areaIndex (4,6,8), true, (6487/50000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [279, 304, 312, 32, 10, 20, 321], ⟨areaIndex (2,1,7), true, (403971/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [280, 305, 313, 33, 22, 20, 45], ⟨areaIndex (2,7,9), true, (329567/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [281, 306, 314, 34, 309, 15, 71], ⟨areaIndex (6,7,9), true, (175509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [12, 17, 314, 53, 12], ⟨areaIndex (3,4,6), false, (361671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [13, 18, 315, 54, 318, 51], ⟨areaIndex (5,1,6), true, (134117/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [14, 19, 316, 55, 48, 308, 301], ⟨areaIndex (5,6,9), true, (34653/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [15, 308, 22, 38, 49, 309, 302], ⟨areaIndex (5,7,9), true, (55889/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 2, 318, 69, 350, 348, 347], ⟨areaIndex (0,2,6), true, (104441/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,2,6), true, (104441/1000000)⟩, ⟨areaIndex (5,7,9), true, (55889/500000)⟩, ⟨areaIndex (5,6,9), true, (34653/200000)⟩, ⟨areaIndex (5,1,6), true, (134117/500000)⟩, ⟨areaIndex (3,4,6), false, (361671/1000000)⟩, ⟨areaIndex (6,7,9), true, (175509/1000000)⟩, ⟨areaIndex (2,7,9), true, (329567/1000000)⟩, ⟨areaIndex (2,1,7), true, (403971/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [16, 3, 319, 70, 344, 50], ⟨areaIndex (0,3,6), true, (15363/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [17, 4, 320, 71, 27, 326], ⟨areaIndex (3,4,6), true, (159431/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 5, 321, 72, 289, 244], ⟨areaIndex (4,5,6), false, (370429/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [19, 6, 322, 73, 20, 58], ⟨areaIndex (4,1,6), false, (71753/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [288, 51, 319, 323, 326, 55], ⟨areaIndex (3,5,6), true, (27143/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [2, 15, 314, 317, 355, 354, 5], ⟨areaIndex (0,2,7), true, (142359/1000000)⟩⟩, ⟨.polynomial 88, [5, 54, 321], ⟨areaIndex (0,3,9), true, (468631/1000000)⟩⟩, ⟨.polynomial 38, [347, 16, 319], ⟨areaIndex (0,4,5), true, (92641/250000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,4,5), true, (92641/250000)⟩, ⟨areaIndex (0,3,9), true, (468631/1000000)⟩, ⟨areaIndex (0,2,7), true, (142359/1000000)⟩, ⟨areaIndex (3,5,6), true, (27143/250000)⟩, ⟨areaIndex (4,1,6), false, (71753/125000)⟩, ⟨areaIndex (4,5,6), false, (370429/1000000)⟩, ⟨areaIndex (3,4,6), true, (159431/1000000)⟩, ⟨areaIndex (0,3,6), true, (15363/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 40, [21, 339, 6], ⟨areaIndex (2,3,4), true, (387063/1000000)⟩⟩, ⟨.polynomial 67, [23, 47, 321], ⟨areaIndex (2,4,5), true, (360143/1000000)⟩⟩, ⟨.polynomial 42, [24, 17, 320], ⟨areaIndex (2,4,1), true, (295583/500000)⟩⟩, ⟨.polynomial 68, [342, 338, 26], ⟨areaIndex (2,4,8), true, (15787/50000)⟩⟩, ⟨.polynomial 69, [26, 18, 51], ⟨areaIndex (2,4,9), true, (133821/250000)⟩⟩, ⟨.polynomial 70, [29, 8, 332], ⟨areaIndex (5,1,6), false, (232343/500000)⟩⟩, ⟨.polynomial 71, [323, 53, 19], ⟨areaIndex (4,6,9), true, (380031/1000000)⟩⟩, ⟨.polynomial 72, [359, 334, 65, 10, 31], ⟨areaIndex (0,3,6), true, (123007/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,3,6), true, (123007/1000000)⟩, ⟨areaIndex (4,6,9), true, (380031/1000000)⟩, ⟨areaIndex (5,1,6), false, (232343/500000)⟩, ⟨areaIndex (2,4,9), true, (133821/250000)⟩, ⟨areaIndex (2,4,8), true, (15787/50000)⟩, ⟨areaIndex (2,4,1), true, (295583/500000)⟩, ⟨areaIndex (2,4,5), true, (360143/1000000)⟩, ⟨areaIndex (2,3,4), true, (387063/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 74, [42, 335, 341, 11, 32], ⟨areaIndex (3,4,6), true, (79839/500000)⟩⟩, ⟨.polynomial 89, [341, 332, 42, 333, 21], ⟨areaIndex (3,8,9), true, (29441/200000)⟩⟩, ⟨.polynomial 77, [368, 328, 358, 7, 314], ⟨areaIndex (2,4,7), true, (94623/1000000)⟩⟩, ⟨.polynomial 78, [45, 68, 344, 330, 304], ⟨areaIndex (4,5,1), true, (152121/1000000)⟩⟩, ⟨.polynomial 45, [12, 324, 39, 331, 262], ⟨areaIndex (0,5,9), true, (42159/250000)⟩⟩, ⟨.polynomial 46, [11, 325, 350, 332, 263], ⟨areaIndex (2,5,9), true, (215391/1000000)⟩⟩, ⟨.polynomial 7, [48, 326, 344, 333, 264], ⟨areaIndex (3,5,9), true, (33211/125000)⟩⟩, ⟨.polynomial 8, [371, 348, 56, 41, 311], ⟨areaIndex (0,3,1), true, (295489/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,3,1), true, (295489/1000000)⟩, ⟨areaIndex (3,5,9), true, (33211/125000)⟩, ⟨areaIndex (2,5,9), true, (215391/1000000)⟩, ⟨areaIndex (0,5,9), true, (42159/250000)⟩, ⟨areaIndex (4,5,1), true, (152121/1000000)⟩, ⟨areaIndex (2,4,7), true, (94623/1000000)⟩, ⟨areaIndex (3,8,9), true, (29441/200000)⟩, ⟨areaIndex (3,4,6), true, (79839/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [349, 328, 47, 4, 40], ⟨areaIndex (4,1,9), true, (46839/250000)⟩⟩, ⟨.polynomial 79, [329, 9, 48, 37, 2, 45, 41], ⟨areaIndex (0,6,9), true, (26293/100000)⟩⟩, ⟨.polynomial 51, [345, 13, 341, 15, 49, 357, 317], ⟨areaIndex (1,6,9), true, (214573/1000000)⟩⟩, ⟨.polynomial 81, [343, 14, 9, 358, 342, 15, 318], ⟨areaIndex (6,8,9), true, (140661/1000000)⟩⟩, ⟨.polynomial 11, [61, 348, 338, 372, 368, 350, 315], ⟨areaIndex (0,1,7), true, (8041/25000)⟩⟩, ⟨.polynomial 13, [51, 349, 338, 351, 339, 24, 316], ⟨areaIndex (1,6,7), true, (105897/500000)⟩⟩, ⟨.polynomial 82, [361, 53, 15, 48, 17, 349, 47], ⟨areaIndex (2,6,9), true, (272559/1000000)⟩⟩, ⟨.polynomial 83, [335, 71, 6, 351, 342, 55, 273], ⟨areaIndex (3,7,9), true, (222653/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,7,9), true, (222653/1000000)⟩, ⟨areaIndex (2,6,9), true, (272559/1000000)⟩, ⟨areaIndex (1,6,7), true, (105897/500000)⟩, ⟨areaIndex (0,1,7), true, (8041/25000)⟩, ⟨areaIndex (6,8,9), true, (140661/1000000)⟩, ⟨areaIndex (1,6,9), true, (214573/1000000)⟩, ⟨areaIndex (0,6,9), true, (26293/100000)⟩, ⟨areaIndex (4,1,9), true, (46839/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 90, [382, 347, 363, 25, 32, 57, 321], ⟨areaIndex (0,4,6), true, (145993/1000000)⟩⟩, ⟨.polynomial 16, [355, 342, 352, 345, 28, 343, 19], ⟨areaIndex (3,4,7), true, (74253/500000)⟩⟩, ⟨.polynomial 57, [338, 0, 57, 346, 11, 344, 50], ⟨areaIndex (4,7,9), true, (113133/1000000)⟩⟩, ⟨.polynomial 58, [26, 72, 24, 355, 53, 347, 52], ⟨areaIndex (2,5,7), true, (17817/100000)⟩⟩, ⟨.polynomial 85, [361, 37, 11, 356, 59, 348, 321], ⟨areaIndex (5,1,7), true, (79937/500000)⟩⟩, ⟨.polynomial 20, [21, 48, 354], ⟨areaIndex (0,3,7), true, (178719/500000)⟩⟩, ⟨.polynomial 86, [22, 12, 353], ⟨areaIndex (0,3,9), true, (478937/1000000)⟩⟩, ⟨.polynomial 22, [379, 10, 349], ⟨areaIndex (0,4,1), true, (12691/25000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,4,1), true, (12691/25000)⟩, ⟨areaIndex (0,3,9), true, (478937/1000000)⟩, ⟨areaIndex (0,3,7), true, (178719/500000)⟩, ⟨areaIndex (5,1,7), true, (79937/500000)⟩, ⟨areaIndex (2,5,7), true, (17817/100000)⟩, ⟨areaIndex (4,7,9), true, (113133/1000000)⟩, ⟨areaIndex (3,4,7), true, (74253/500000)⟩, ⟨areaIndex (0,4,6), true, (145993/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 23, [7, 377, 55], ⟨areaIndex (0,4,8), true, (368733/1000000)⟩⟩, ⟨.polynomial 24, [381, 49, 6], ⟨areaIndex (0,4,9), true, (249977/500000)⟩⟩, ⟨.polynomial 25, [55, 373, 25], ⟨areaIndex (2,3,4), true, (38731/100000)⟩⟩, ⟨.polynomial 61, [56, 12, 358], ⟨areaIndex (2,3,9), true, (500191/1000000)⟩⟩, ⟨.polynomial 87, [25, 51, 354], ⟨areaIndex (2,4,1), true, (295797/500000)⟩⟩, ⟨.polynomial 62, [26, 51, 10], ⟨areaIndex (2,4,9), true, (537323/1000000)⟩⟩, ⟨.polynomial 27, [12, 366, 358], ⟨areaIndex (3,4,5), true, (167253/500000)⟩⟩, ⟨.polynomial 28, [13, 15, 12], ⟨areaIndex (3,4,9), true, (121073/250000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,4,9), true, (121073/250000)⟩, ⟨areaIndex (3,4,5), true, (167253/500000)⟩, ⟨areaIndex (2,4,9), true, (537323/1000000)⟩, ⟨areaIndex (2,4,1), true, (295797/500000)⟩, ⟨areaIndex (2,3,9), true, (500191/1000000)⟩, ⟨areaIndex (2,3,4), true, (38731/100000)⟩, ⟨areaIndex (0,4,9), true, (249977/500000)⟩, ⟨areaIndex (0,4,8), true, (368733/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 29, [367, 365, 18], ⟨areaIndex (3,1,7), true, (198897/500000)⟩⟩, ⟨.polynomial 30, [368, 364, 22], ⟨areaIndex (3,1,9), true, (400573/1000000)⟩⟩, ⟨.polynomial 31, [360, 359, 20], ⟨areaIndex (4,1,6), true, (198897/500000)⟩⟩, ⟨.polynomial 63, [360, 16, 56], ⟨areaIndex (4,6,9), true, (190821/500000)⟩⟩, ⟨.polynomial 64, [12, 48], ⟨areaIndex (0,1,6), true, (222793/1000000)⟩⟩, ⟨.polynomial 33, [13, 350], ⟨areaIndex (0,5,1), true, (9219/50000)⟩⟩, ⟨.polynomial 35, [11], ⟨areaIndex (2,3,1), true, (38731/100000)⟩⟩, ⟨.polynomial 36, [35], ⟨areaIndex (3,4,1), false, (847879/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,4,1), false, (847879/1000000)⟩, ⟨areaIndex (2,3,1), true, (38731/100000)⟩, ⟨areaIndex (0,5,1), true, (9219/50000)⟩, ⟨areaIndex (0,1,6), true, (222793/1000000)⟩, ⟨areaIndex (4,6,9), true, (190821/500000)⟩, ⟨areaIndex (4,1,6), true, (198897/500000)⟩, ⟨areaIndex (3,1,9), true, (400573/1000000)⟩, ⟨areaIndex (3,1,7), true, (198897/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 37, [9], ⟨areaIndex (3,5,1), false, (332747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [356, 374, 68, 41, 16, 381, 363], ⟨areaIndex (4,6,8), true, (130341/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [354, 368, 29, 398, 408, 13], ⟨areaIndex (2,4,7), true, (23669/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [351, 31, 33, 396, 410, 392, 15], ⟨areaIndex (2,3,6), true, (34051/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [351, 43, 391, 0, 409, 404, 52], ⟨areaIndex (0,5,6), true, (266969/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [352, 44, 392, 1, 55, 23, 401], ⟨areaIndex (0,6,7), true, (35551/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,7, true⟩, [351, 377, 31, 2, 26, 382, 63], ⟨areaIndex (5,6,7), true, (21383/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [350, 375, 383, 29, 24, 21, 42], ⟨areaIndex (0,7,9), true, (74621/250000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,7,9), true, (74621/250000)⟩, ⟨areaIndex (5,6,7), true, (21383/200000)⟩, ⟨areaIndex (0,6,7), true, (35551/250000)⟩, ⟨areaIndex (0,5,6), true, (266969/1000000)⟩, ⟨areaIndex (2,3,6), true, (34051/250000)⟩, ⟨areaIndex (2,4,7), true, (23669/250000)⟩, ⟨areaIndex (4,6,8), true, (130341/1000000)⟩, ⟨areaIndex (3,5,1), false, (332747/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [351, 376, 384, 30, 9, 19, 393], ⟨areaIndex (2,1,7), true, (405589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [352, 377, 385, 31, 21, 19, 43], ⟨areaIndex (2,7,9), true, (338179/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [353, 378, 386, 32, 381, 14, 68], ⟨areaIndex (6,7,9), true, (22169/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [11, 16, 386, 50, 11], ⟨areaIndex (3,4,6), false, (71417/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [12, 17, 387, 51, 390, 48], ⟨areaIndex (5,1,6), true, (270249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [13, 18, 388, 52, 46, 380, 373], ⟨areaIndex (5,6,9), true, (87009/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [14, 380, 21, 36, 47, 381, 374], ⟨areaIndex (5,7,9), true, (111941/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [14, 2, 390, 66, 422, 420, 419], ⟨areaIndex (0,2,6), true, (52227/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,2,6), true, (52227/500000)⟩, ⟨areaIndex (5,7,9), true, (111941/1000000)⟩, ⟨areaIndex (5,6,9), true, (87009/500000)⟩, ⟨areaIndex (5,1,6), true, (270249/1000000)⟩, ⟨areaIndex (3,4,6), false, (71417/200000)⟩, ⟨areaIndex (6,7,9), true, (22169/125000)⟩, ⟨areaIndex (2,7,9), true, (338179/1000000)⟩, ⟨areaIndex (2,1,7), true, (405589/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [15, 3, 391, 67, 416, 48], ⟨areaIndex (0,3,6), true, (123869/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [16, 4, 392, 68, 26, 398], ⟨areaIndex (3,4,6), true, (4999/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 5, 393, 69, 361, 316], ⟨areaIndex (4,5,6), false, (11571/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [18, 6, 394, 70, 19, 55], ⟨areaIndex (4,1,6), false, (284903/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [360, 49, 391, 395, 398, 53], ⟨areaIndex (3,5,6), true, (54327/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [2, 14, 386, 389, 427, 426, 5], ⟨areaIndex (0,2,7), true, (142523/1000000)⟩⟩, ⟨.polynomial 88, [5, 52, 393], ⟨areaIndex (0,3,9), true, (479799/1000000)⟩⟩, ⟨.polynomial 40, [19, 410, 5], ⟨areaIndex (2,3,4), true, (97293/250000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,3,4), true, (97293/250000)⟩, ⟨areaIndex (0,3,9), true, (479799/1000000)⟩, ⟨areaIndex (0,2,7), true, (142523/1000000)⟩, ⟨areaIndex (3,5,6), true, (54327/500000)⟩, ⟨areaIndex (4,1,6), false, (284903/500000)⟩, ⟨areaIndex (4,5,6), false, (11571/31250)⟩, ⟨areaIndex (3,4,6), true, (4999/31250)⟩, ⟨areaIndex (0,3,6), true, (123869/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 67, [21, 44, 392], ⟨areaIndex (2,4,5), true, (182923/500000)⟩⟩, ⟨.polynomial 42, [22, 16, 391], ⟨areaIndex (2,4,1), true, (118653/200000)⟩⟩, ⟨.polynomial 68, [413, 409, 24], ⟨areaIndex (2,4,8), true, (316341/1000000)⟩⟩, ⟨.polynomial 69, [24, 17, 48], ⟨areaIndex (2,4,9), true, (136497/250000)⟩⟩, ⟨.polynomial 70, [27, 7, 403], ⟨areaIndex (5,1,6), false, (2899/6250)⟩⟩, ⟨.polynomial 71, [394, 50, 18], ⟨areaIndex (4,6,9), true, (76697/200000)⟩⟩, ⟨.polynomial 72, [430, 405, 62, 9, 29], ⟨areaIndex (0,3,6), true, (24781/200000)⟩⟩, ⟨.polynomial 74, [40, 406, 412, 10, 30], ⟨areaIndex (3,4,6), true, (160053/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,4,6), true, (160053/1000000)⟩, ⟨areaIndex (0,3,6), true, (24781/200000)⟩, ⟨areaIndex (4,6,9), true, (76697/200000)⟩, ⟨areaIndex (5,1,6), false, (2899/6250)⟩, ⟨areaIndex (2,4,9), true, (136497/250000)⟩, ⟨areaIndex (2,4,8), true, (316341/1000000)⟩, ⟨areaIndex (2,4,1), true, (118653/200000)⟩, ⟨areaIndex (2,4,5), true, (182923/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 89, [412, 403, 40, 404, 20], ⟨areaIndex (3,8,9), true, (150351/1000000)⟩⟩, ⟨.polynomial 77, [439, 399, 429, 7, 385], ⟨areaIndex (2,4,7), true, (47441/500000)⟩⟩, ⟨.polynomial 78, [43, 65, 415, 401, 375], ⟨areaIndex (4,5,1), true, (19281/125000)⟩⟩, ⟨.polynomial 45, [83, 395, 37, 402, 333], ⟨areaIndex (0,5,9), true, (168659/1000000)⟩⟩, ⟨.polynomial 46, [11, 396, 421, 403, 334], ⟨areaIndex (2,5,9), true, (54281/250000)⟩⟩, ⟨.polynomial 7, [46, 397, 415, 404, 335], ⟨areaIndex (3,5,9), true, (265921/1000000)⟩⟩, ⟨.polynomial 8, [442, 419, 54, 39, 382], ⟨areaIndex (0,3,1), true, (59591/200000)⟩⟩, ⟨.polynomial 48, [420, 399, 45, 4, 38], ⟨areaIndex (4,1,9), true, (47457/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (4,1,9), true, (47457/250000)⟩, ⟨areaIndex (0,3,1), true, (59591/200000)⟩, ⟨areaIndex (3,5,9), true, (265921/1000000)⟩, ⟨areaIndex (2,5,9), true, (54281/250000)⟩, ⟨areaIndex (0,5,9), true, (168659/1000000)⟩, ⟨areaIndex (4,5,1), true, (19281/125000)⟩, ⟨areaIndex (2,4,7), true, (47441/500000)⟩, ⟨areaIndex (3,8,9), true, (150351/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 79, [400, 9, 46, 35, 2, 43, 39], ⟨areaIndex (0,6,9), true, (267033/1000000)⟩⟩, ⟨.polynomial 51, [416, 13, 412, 15, 47, 428, 388], ⟨areaIndex (1,6,9), true, (108489/500000)⟩⟩, ⟨.polynomial 81, [414, 14, 9, 429, 413, 15, 389], ⟨areaIndex (6,8,9), true, (71349/500000)⟩⟩, ⟨.polynomial 11, [59, 419, 409, 443, 439, 421, 386], ⟨areaIndex (0,1,7), true, (160841/500000)⟩⟩, ⟨.polynomial 13, [49, 420, 409, 422, 410, 23, 387], ⟨areaIndex (1,6,7), true, (211869/1000000)⟩⟩, ⟨.polynomial 82, [432, 51, 15, 46, 17, 420, 45], ⟨areaIndex (2,6,9), true, (278999/1000000)⟩⟩, ⟨.polynomial 83, [406, 68, 6, 422, 413, 53, 344], ⟨areaIndex (3,7,9), true, (8949/40000)⟩⟩, ⟨.polynomial 90, [453, 418, 434, 24, 31, 55, 392], ⟨areaIndex (0,4,6), true, (148049/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,4,6), true, (148049/1000000)⟩, ⟨areaIndex (3,7,9), true, (8949/40000)⟩, ⟨areaIndex (2,6,9), true, (278999/1000000)⟩, ⟨areaIndex (1,6,7), true, (211869/1000000)⟩, ⟨areaIndex (0,1,7), true, (160841/500000)⟩, ⟨areaIndex (6,8,9), true, (71349/500000)⟩, ⟨areaIndex (1,6,9), true, (108489/500000)⟩, ⟨areaIndex (0,6,9), true, (267033/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 16, [426, 413, 423, 416, 27, 414, 19], ⟨areaIndex (3,4,7), true, (74397/500000)⟩⟩, ⟨.polynomial 57, [409, 0, 55, 417, 11, 415, 48], ⟨areaIndex (4,7,9), true, (113933/1000000)⟩⟩, ⟨.polynomial 58, [26, 69, 24, 426, 51, 418, 50], ⟨areaIndex (2,5,7), true, (22617/125000)⟩⟩, ⟨.polynomial 20, [20, 45, 424], ⟨areaIndex (0,3,7), true, (359109/1000000)⟩⟩, ⟨.polynomial 86, [21, 11, 423], ⟨areaIndex (0,3,9), true, (241969/500000)⟩⟩, ⟨.polynomial 22, [449, 9, 419], ⟨areaIndex (0,4,1), true, (253841/500000)⟩⟩, ⟨.polynomial 23, [6, 447, 52], ⟨areaIndex (0,4,8), true, (37139/100000)⟩⟩, ⟨.polynomial 24, [451, 47, 5], ⟨areaIndex (0,4,9), true, (505417/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,4,9), true, (505417/1000000)⟩, ⟨areaIndex (0,4,8), true, (37139/100000)⟩, ⟨areaIndex (0,4,1), true, (253841/500000)⟩, ⟨areaIndex (0,3,9), true, (241969/500000)⟩, ⟨areaIndex (0,3,7), true, (359109/1000000)⟩, ⟨areaIndex (2,5,7), true, (22617/125000)⟩, ⟨areaIndex (4,7,9), true, (113933/1000000)⟩, ⟨areaIndex (3,4,7), true, (74397/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 25, [52, 443, 24], ⟨areaIndex (2,3,4), true, (389257/1000000)⟩⟩, ⟨.polynomial 61, [53, 11, 428], ⟨areaIndex (2,3,9), true, (508203/1000000)⟩⟩, ⟨.polynomial 87, [24, 49, 424], ⟨areaIndex (2,4,1), true, (593471/1000000)⟩⟩, ⟨.polynomial 62, [25, 49, 9], ⟨areaIndex (2,4,9), true, (273497/500000)⟩⟩, ⟨.polynomial 27, [11, 436, 428], ⟨areaIndex (3,4,5), true, (167397/500000)⟩⟩, ⟨.polynomial 28, [12, 14, 11], ⟨areaIndex (3,4,9), true, (121613/250000)⟩⟩, ⟨.polynomial 29, [437, 435, 17], ⟨areaIndex (3,1,7), true, (397869/1000000)⟩⟩, ⟨.polynomial 30, [438, 434, 21], ⟨areaIndex (3,1,9), true, (201489/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (3,1,9), true, (201489/500000)⟩, ⟨areaIndex (3,1,7), true, (397869/1000000)⟩, ⟨areaIndex (3,4,9), true, (121613/250000)⟩, ⟨areaIndex (3,4,5), true, (167397/500000)⟩, ⟨areaIndex (2,4,9), true, (273497/500000)⟩, ⟨areaIndex (2,4,1), true, (593471/1000000)⟩, ⟨areaIndex (2,3,9), true, (508203/1000000)⟩, ⟨areaIndex (2,3,4), true, (389257/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 31, [430, 429, 19], ⟨areaIndex (4,1,6), true, (397869/1000000)⟩⟩, ⟨.polynomial 63, [430, 15, 54], ⟨areaIndex (4,6,9), true, (76857/200000)⟩⟩, ⟨.polynomial 64, [12, 46], ⟨areaIndex (0,1,6), true, (44981/200000)⟩⟩, ⟨.polynomial 33, [13, 420], ⟨areaIndex (0,5,1), true, (36879/200000)⟩⟩, ⟨.polynomial 35, [11], ⟨areaIndex (2,3,1), true, (389257/1000000)⟩⟩, ⟨.polynomial 36, [34], ⟨areaIndex (3,4,1), false, (105719/125000)⟩⟩, ⟨.polynomial 37, [9], ⟨areaIndex (3,5,1), false, (332603/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [426, 444, 65, 40, 16, 451, 433], ⟨areaIndex (4,6,8), true, (1307/10000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (4,6,8), true, (1307/10000)⟩, ⟨areaIndex (3,5,1), false, (332603/500000)⟩, ⟨areaIndex (3,4,1), false, (105719/125000)⟩, ⟨areaIndex (2,3,1), true, (389257/1000000)⟩, ⟨areaIndex (0,5,1), true, (36879/200000)⟩, ⟨areaIndex (0,1,6), true, (44981/200000)⟩, ⟨areaIndex (4,6,9), true, (76857/200000)⟩, ⟨areaIndex (4,1,6), true, (397869/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [424, 438, 28, 468, 478, 13], ⟨areaIndex (2,4,7), true, (94907/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [423, 23, 65, 469, 57, 460, 27], ⟨areaIndex (2,6,7), true, (28887/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [422, 31, 33, 467, 481, 463, 16], ⟨areaIndex (2,3,6), true, (68527/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [422, 43, 462, 0, 480, 475, 123], ⟨areaIndex (0,5,6), true, (267221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [423, 44, 463, 1, 54, 24, 472], ⟨areaIndex (0,6,7), true, (142507/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,7, true⟩, [422, 448, 31, 2, 26, 453, 62], ⟨areaIndex (5,6,7), true, (26827/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [421, 446, 454, 29, 25, 22, 42], ⟨areaIndex (0,7,9), true, (60123/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [422, 447, 455, 30, 10, 20, 464], ⟨areaIndex (2,1,7), true, (406363/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,1,7), true, (406363/1000000)⟩, ⟨areaIndex (0,7,9), true, (60123/200000)⟩, ⟨areaIndex (5,6,7), true, (26827/250000)⟩, ⟨areaIndex (0,6,7), true, (142507/1000000)⟩, ⟨areaIndex (0,5,6), true, (267221/1000000)⟩, ⟨areaIndex (2,3,6), true, (68527/500000)⟩, ⟨areaIndex (2,6,7), true, (28887/250000)⟩, ⟨areaIndex (2,4,7), true, (94907/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [423, 448, 456, 31, 22, 20, 43], ⟨areaIndex (2,7,9), true, (342789/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [424, 449, 457, 32, 452, 15, 67], ⟨areaIndex (6,7,9), true, (178181/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [12, 17, 457, 50, 12], ⟨areaIndex (3,4,6), false, (354883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [13, 18, 458, 51, 461, 48], ⟨areaIndex (5,1,6), true, (271211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [14, 19, 459, 52, 46, 451, 444], ⟨areaIndex (5,6,9), true, (174347/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [15, 451, 22, 36, 47, 452, 445], ⟨areaIndex (5,7,9), true, (56007/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 2, 461, 65, 493, 491, 490], ⟨areaIndex (0,2,6), true, (104459/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [16, 3, 462, 66, 487, 48], ⟨areaIndex (0,3,6), true, (62181/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,3,6), true, (62181/500000)⟩, ⟨areaIndex (0,2,6), true, (104459/1000000)⟩, ⟨areaIndex (5,7,9), true, (56007/500000)⟩, ⟨areaIndex (5,6,9), true, (174347/1000000)⟩, ⟨areaIndex (5,1,6), true, (271211/1000000)⟩, ⟨areaIndex (3,4,6), false, (354883/1000000)⟩, ⟨areaIndex (6,7,9), true, (178181/1000000)⟩, ⟨areaIndex (2,7,9), true, (342789/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 4, 463, 67, 431, 386], ⟨areaIndex (4,5,6), false, (74043/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [18, 5, 464, 68, 19, 54], ⟨areaIndex (4,1,6), false, (283901/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [430, 48, 461, 465, 468, 52], ⟨areaIndex (3,5,6), true, (54343/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [2, 13, 456, 459, 497, 496, 4], ⟨areaIndex (0,2,7), true, (71303/500000)⟩⟩, ⟨.polynomial 88, [4, 51, 463], ⟨areaIndex (0,3,9), true, (96879/200000)⟩⟩, ⟨.polynomial 67, [20, 42, 461], ⟨areaIndex (2,4,5), true, (368843/1000000)⟩⟩, ⟨.polynomial 42, [21, 14, 460], ⟨areaIndex (2,4,1), true, (59427/100000)⟩⟩, ⟨.polynomial 68, [482, 478, 23], ⟨areaIndex (2,4,8), true, (3167/10000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,4,8), true, (3167/10000)⟩, ⟨areaIndex (2,4,1), true, (59427/100000)⟩, ⟨areaIndex (2,4,5), true, (368843/1000000)⟩, ⟨areaIndex (0,3,9), true, (96879/200000)⟩, ⟨areaIndex (0,2,7), true, (71303/500000)⟩, ⟨areaIndex (3,5,6), true, (54343/500000)⟩, ⟨areaIndex (4,1,6), false, (283901/500000)⟩, ⟨areaIndex (4,5,6), false, (74043/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 69, [23, 15, 46], ⟨areaIndex (2,4,9), true, (551629/1000000)⟩⟩, ⟨.polynomial 70, [26, 6, 472], ⟨areaIndex (5,1,6), false, (2897/6250)⟩⟩, ⟨.polynomial 44, [466, 463, 20], ⟨areaIndex (4,5,6), true, (73327/250000)⟩⟩, ⟨.polynomial 71, [464, 49, 17], ⟨areaIndex (4,6,9), true, (192557/500000)⟩⟩, ⟨.polynomial 72, [500, 475, 61, 9, 29], ⟨areaIndex (0,3,6), true, (15547/125000)⟩⟩, ⟨.polynomial 74, [40, 476, 482, 10, 30], ⟨areaIndex (3,4,6), true, (40049/250000)⟩⟩, ⟨.polynomial 89, [482, 473, 40, 474, 19], ⟨areaIndex (3,8,9), true, (3037/20000)⟩⟩, ⟨.polynomial 77, [509, 469, 499, 8, 455], ⟨areaIndex (2,4,7), true, (47503/500000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,4,7), true, (47503/500000)⟩, ⟨areaIndex (3,8,9), true, (3037/20000)⟩, ⟨areaIndex (3,4,6), true, (40049/250000)⟩, ⟨areaIndex (0,3,6), true, (15547/125000)⟩, ⟨areaIndex (4,6,9), true, (192557/500000)⟩, ⟨areaIndex (4,5,6), true, (73327/250000)⟩, ⟨areaIndex (5,1,6), false, (2897/6250)⟩, ⟨areaIndex (2,4,9), true, (551629/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 78, [43, 64, 485, 471, 445], ⟨areaIndex (4,5,1), true, (155317/1000000)⟩⟩, ⟨.polynomial 45, [153, 465, 37, 472, 403], ⟨areaIndex (0,5,9), true, (21083/125000)⟩⟩, ⟨.polynomial 46, [12, 466, 491, 473, 404], ⟨areaIndex (2,5,9), true, (43607/200000)⟩⟩, ⟨.polynomial 7, [46, 467, 485, 474, 405], ⟨areaIndex (3,5,9), true, (33251/125000)⟩⟩, ⟨.polynomial 8, [512, 489, 54, 39, 452], ⟨areaIndex (0,3,1), true, (299101/1000000)⟩⟩, ⟨.polynomial 48, [490, 469, 45, 4, 38], ⟨areaIndex (4,1,9), true, (38223/200000)⟩⟩, ⟨.polynomial 79, [470, 9, 46, 34, 2, 43, 39], ⟨areaIndex (0,6,9), true, (134603/500000)⟩⟩, ⟨.polynomial 51, [486, 14, 482, 16, 47, 498, 458], ⟨areaIndex (1,6,9), true, (109127/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (1,6,9), true, (109127/500000)⟩, ⟨areaIndex (0,6,9), true, (134603/500000)⟩, ⟨areaIndex (4,1,9), true, (38223/200000)⟩, ⟨areaIndex (0,3,1), true, (299101/1000000)⟩, ⟨areaIndex (3,5,9), true, (33251/125000)⟩, ⟨areaIndex (2,5,9), true, (43607/200000)⟩, ⟨areaIndex (0,5,9), true, (21083/125000)⟩, ⟨areaIndex (4,5,1), true, (155317/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 81, [484, 15, 9, 499, 483, 16, 459], ⟨areaIndex (6,8,9), true, (71877/500000)⟩⟩, ⟨.polynomial 11, [59, 489, 479, 513, 509, 491, 456], ⟨areaIndex (0,1,7), true, (32169/100000)⟩⟩, ⟨.polynomial 13, [49, 490, 479, 492, 480, 23, 457], ⟨areaIndex (1,6,7), true, (211891/1000000)⟩⟩, ⟨.polynomial 54, [21, 490, 16, 46, 502, 493, 45], ⟨areaIndex (2,5,6), true, (234983/1000000)⟩⟩, ⟨.polynomial 82, [503, 52, 16, 47, 19, 491, 46], ⟨areaIndex (2,6,9), true, (141109/500000)⟩⟩, ⟨.polynomial 83, [477, 68, 7, 493, 484, 54, 415], ⟨areaIndex (3,7,9), true, (112113/500000)⟩⟩, ⟨.polynomial 90, [524, 489, 505, 25, 31, 56, 463], ⟨areaIndex (0,4,6), true, (148919/1000000)⟩⟩, ⟨.polynomial 91, [3, 485, 41, 24, 45, 14, 29], ⟨areaIndex (2,5,7), true, (45601/250000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (2,5,7), true, (45601/250000)⟩, ⟨areaIndex (0,4,6), true, (148919/1000000)⟩, ⟨areaIndex (3,7,9), true, (112113/500000)⟩, ⟨areaIndex (2,6,9), true, (141109/500000)⟩, ⟨areaIndex (2,5,6), true, (234983/1000000)⟩, ⟨areaIndex (1,6,7), true, (211891/1000000)⟩, ⟨areaIndex (0,1,7), true, (32169/100000)⟩, ⟨areaIndex (6,8,9), true, (71877/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 16, [498, 485, 495, 488, 29, 486, 22], ⟨areaIndex (3,4,7), true, (148903/1000000)⟩⟩, ⟨.polynomial 57, [481, 0, 57, 489, 13, 487, 50], ⟨areaIndex (4,7,9), true, (57173/500000)⟩⟩, ⟨.polynomial 20, [21, 45, 495], ⟨areaIndex (0,3,7), true, (359883/1000000)⟩⟩, ⟨.polynomial 86, [22, 12, 494], ⟨areaIndex (0,3,9), true, (243291/500000)⟩⟩, ⟨.polynomial 22, [520, 10, 490], ⟨areaIndex (0,4,1), true, (50769/100000)⟩⟩, ⟨.polynomial 23, [6, 518, 53], ⟨areaIndex (0,4,8), true, (372619/1000000)⟩⟩, ⟨.polynomial 24, [522, 47, 4], ⟨areaIndex (0,4,9), true, (507961/1000000)⟩⟩, ⟨.polynomial 25, [52, 514, 25], ⟨areaIndex (2,3,4), true, (1561/4000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,3,4), true, (1561/4000)⟩, ⟨areaIndex (0,4,9), true, (507961/1000000)⟩, ⟨areaIndex (0,4,8), true, (372619/1000000)⟩, ⟨areaIndex (0,4,1), true, (50769/100000)⟩, ⟨areaIndex (0,3,9), true, (243291/500000)⟩, ⟨areaIndex (0,3,7), true, (359883/1000000)⟩, ⟨areaIndex (4,7,9), true, (57173/500000)⟩, ⟨areaIndex (3,4,7), true, (148903/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 61, [53, 11, 499], ⟨areaIndex (2,3,9), true, (32017/62500)⟩⟩, ⟨.polynomial 87, [25, 49, 495], ⟨areaIndex (2,4,1), true, (594369/1000000)⟩⟩, ⟨.polynomial 62, [26, 49, 8], ⟨areaIndex (2,4,9), true, (552141/1000000)⟩⟩, ⟨.polynomial 27, [10, 507, 499], ⟨areaIndex (3,4,5), true, (334903/1000000)⟩⟩, ⟨.polynomial 28, [11, 14, 10], ⟨areaIndex (3,4,9), true, (19499/40000)⟩⟩, ⟨.polynomial 29, [508, 506, 18], ⟨areaIndex (3,1,7), true, (397891/1000000)⟩⟩, ⟨.polynomial 30, [509, 505, 22], ⟨areaIndex (3,1,9), true, (202127/500000)⟩⟩, ⟨.polynomial 31, [501, 500, 20], ⟨areaIndex (4,1,6), true, (397891/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (4,1,6), true, (397891/1000000)⟩, ⟨areaIndex (3,1,9), true, (202127/500000)⟩, ⟨areaIndex (3,1,7), true, (397891/1000000)⟩, ⟨areaIndex (3,4,9), true, (19499/40000)⟩, ⟨areaIndex (3,4,5), true, (334903/1000000)⟩, ⟨areaIndex (2,4,9), true, (552141/1000000)⟩, ⟨areaIndex (2,4,1), true, (594369/1000000)⟩, ⟨areaIndex (2,3,9), true, (32017/62500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 63, [501, 14, 54], ⟨areaIndex (4,6,9), true, (385527/1000000)⟩⟩, ⟨.polynomial 64, [12, 47], ⟨areaIndex (0,1,6), true, (225903/1000000)⟩⟩, ⟨.polynomial 35, [10], ⟨areaIndex (2,3,1), true, (1561/4000)⟩⟩, ⟨.polynomial 36, [34], ⟨areaIndex (3,4,1), false, (844683/1000000)⟩⟩, ⟨.polynomial 37, [8], ⟨areaIndex (3,5,1), false, (665097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [496, 514, 64, 40, 15, 521, 503], ⟨areaIndex (4,6,8), true, (130867/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [494, 508, 28, 538, 548, 12], ⟨areaIndex (2,4,7), true, (47509/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [493, 21, 64, 539, 56, 530, 26], ⟨areaIndex (2,6,7), true, (115917/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,6,7), true, (115917/1000000)⟩, ⟨areaIndex (2,4,7), true, (47509/500000)⟩, ⟨areaIndex (4,6,8), true, (130867/1000000)⟩, ⟨areaIndex (3,5,1), false, (665097/1000000)⟩, ⟨areaIndex (3,4,1), false, (844683/1000000)⟩, ⟨areaIndex (2,3,1), true, (1561/4000)⟩, ⟨areaIndex (0,1,6), true, (225903/1000000)⟩, ⟨areaIndex (4,6,9), true, (385527/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [492, 31, 33, 537, 551, 533, 15], ⟨areaIndex (2,3,6), true, (68743/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [492, 43, 532, 0, 550, 545, 193], ⟨areaIndex (0,5,6), true, (267349/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [493, 44, 533, 1, 54, 23, 542], ⟨areaIndex (0,6,7), true, (142647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,7, true⟩, [492, 518, 30, 2, 27, 523, 61], ⟨areaIndex (5,6,7), true, (107513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [491, 516, 524, 27, 24, 21, 42], ⟨areaIndex (0,7,9), true, (75417/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [492, 517, 525, 28, 10, 19, 534], ⟨areaIndex (2,1,7), true, (81349/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [493, 518, 526, 29, 21, 19, 43], ⟨areaIndex (2,7,9), true, (86299/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [494, 519, 527, 30, 522, 14, 66], ⟨areaIndex (6,7,9), true, (178559/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (6,7,9), true, (178559/1000000)⟩, ⟨areaIndex (2,7,9), true, (86299/250000)⟩, ⟨areaIndex (2,1,7), true, (81349/200000)⟩, ⟨areaIndex (0,7,9), true, (75417/250000)⟩, ⟨areaIndex (5,6,7), true, (107513/1000000)⟩, ⟨areaIndex (0,6,7), true, (142647/1000000)⟩, ⟨areaIndex (0,5,6), true, (267349/1000000)⟩, ⟨areaIndex (2,3,6), true, (68743/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [12, 16, 527, 50, 12], ⟨areaIndex (3,4,6), false, (5528/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [13, 17, 528, 51, 531, 48], ⟨areaIndex (5,1,6), true, (135843/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [14, 18, 529, 52, 46, 521, 514], ⟨areaIndex (5,6,9), true, (5453/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [15, 521, 21, 34, 47, 522, 515], ⟨areaIndex (5,7,9), true, (7003/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 2, 531, 65, 563, 561, 560], ⟨areaIndex (0,2,6), true, (104461/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [16, 3, 532, 66, 557, 48], ⟨areaIndex (0,3,6), true, (15573/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 4, 533, 67, 501, 456], ⟨areaIndex (4,5,6), false, (370193/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [18, 5, 534, 68, 19, 54], ⟨areaIndex (4,1,6), false, (566821/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (4,1,6), false, (566821/1000000)⟩, ⟨areaIndex (4,5,6), false, (370193/1000000)⟩, ⟨areaIndex (0,3,6), true, (15573/125000)⟩, ⟨areaIndex (0,2,6), true, (104461/1000000)⟩, ⟨areaIndex (5,7,9), true, (7003/62500)⟩, ⟨areaIndex (5,6,9), true, (5453/31250)⟩, ⟨areaIndex (5,1,6), true, (135843/500000)⟩, ⟨areaIndex (3,4,6), false, (5528/15625)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [500, 48, 531, 535, 538, 52], ⟨areaIndex (3,5,6), true, (108697/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [2, 13, 526, 529, 567, 566, 4], ⟨areaIndex (0,2,7), true, (142649/1000000)⟩⟩, ⟨.polynomial 88, [4, 51, 533], ⟨areaIndex (0,3,9), true, (48679/100000)⟩⟩, ⟨.polynomial 67, [20, 43, 531], ⟨areaIndex (2,4,5), true, (185211/500000)⟩⟩, ⟨.polynomial 42, [21, 14, 530], ⟨areaIndex (2,4,1), true, (594763/1000000)⟩⟩, ⟨.polynomial 68, [552, 548, 23], ⟨areaIndex (2,4,8), true, (316867/1000000)⟩⟩, ⟨.polynomial 69, [23, 15, 44], ⟨areaIndex (2,4,9), true, (1733/3125)⟩⟩, ⟨.polynomial 70, [26, 6, 542], ⟨areaIndex (5,1,6), false, (2317/5000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (5,1,6), false, (2317/5000)⟩, ⟨areaIndex (2,4,9), true, (1733/3125)⟩, ⟨areaIndex (2,4,8), true, (316867/1000000)⟩, ⟨areaIndex (2,4,1), true, (594763/1000000)⟩, ⟨areaIndex (2,4,5), true, (185211/500000)⟩, ⟨areaIndex (0,3,9), true, (48679/100000)⟩, ⟨areaIndex (0,2,7), true, (142649/1000000)⟩, ⟨areaIndex (3,5,6), true, (108697/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 44, [536, 533, 20], ⟨areaIndex (4,5,6), true, (293513/1000000)⟩⟩, ⟨.polynomial 71, [534, 47, 17], ⟨areaIndex (4,6,9), true, (77181/200000)⟩⟩, ⟨.polynomial 72, [570, 545, 61, 9, 29], ⟨areaIndex (0,3,6), true, (124589/1000000)⟩⟩, ⟨.polynomial 74, [39, 546, 552, 10, 30], ⟨areaIndex (3,4,6), true, (160249/1000000)⟩⟩, ⟨.polynomial 89, [552, 543, 39, 544, 19], ⟨areaIndex (3,8,9), true, (152587/1000000)⟩⟩, ⟨.polynomial 77, [579, 539, 569, 8, 525], ⟨areaIndex (2,4,7), true, (95067/1000000)⟩⟩, ⟨.polynomial 78, [42, 64, 555, 541, 515], ⟨areaIndex (4,5,1), true, (19483/125000)⟩⟩, ⟨.polynomial 46, [11, 535, 560, 542, 473], ⟨areaIndex (2,5,9), true, (43703/200000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,5,9), true, (43703/200000)⟩, ⟨areaIndex (4,5,1), true, (19483/125000)⟩, ⟨areaIndex (2,4,7), true, (95067/1000000)⟩, ⟨areaIndex (3,8,9), true, (152587/1000000)⟩, ⟨areaIndex (3,4,6), true, (160249/1000000)⟩, ⟨areaIndex (0,3,6), true, (124589/1000000)⟩, ⟨areaIndex (4,6,9), true, (77181/200000)⟩, ⟨areaIndex (4,5,6), true, (293513/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 7, [44, 536, 554, 543, 474], ⟨areaIndex (3,5,9), true, (266041/1000000)⟩⟩, ⟨.polynomial 8, [581, 558, 52, 38, 521], ⟨areaIndex (0,3,1), true, (1873/6250)⟩⟩, ⟨.polynomial 48, [559, 538, 43, 3, 37], ⟨areaIndex (4,1,9), true, (191777/1000000)⟩⟩, ⟨.polynomial 79, [539, 8, 44, 33, 2, 41, 38], ⟨areaIndex (0,6,9), true, (270281/1000000)⟩⟩, ⟨.polynomial 51, [555, 13, 551, 15, 45, 567, 527], ⟨areaIndex (1,6,9), true, (54729/250000)⟩⟩, ⟨.polynomial 81, [553, 14, 8, 568, 552, 15, 528], ⟨areaIndex (6,8,9), true, (28859/200000)⟩⟩, ⟨.polynomial 11, [57, 558, 548, 582, 578, 560, 525], ⟨areaIndex (0,1,7), true, (80423/250000)⟩⟩, ⟨.polynomial 13, [47, 559, 548, 561, 549, 22, 526], ⟨areaIndex (1,6,7), true, (211897/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (1,6,7), true, (211897/1000000)⟩, ⟨areaIndex (0,1,7), true, (80423/250000)⟩, ⟨areaIndex (6,8,9), true, (28859/200000)⟩, ⟨areaIndex (1,6,9), true, (54729/250000)⟩, ⟨areaIndex (0,6,9), true, (270281/1000000)⟩, ⟨areaIndex (4,1,9), true, (191777/1000000)⟩, ⟨areaIndex (0,3,1), true, (1873/6250)⟩, ⟨areaIndex (3,5,9), true, (266041/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 54, [20, 559, 15, 45, 571, 562, 44], ⟨areaIndex (2,5,6), true, (235893/1000000)⟩⟩, ⟨.polynomial 82, [572, 50, 15, 46, 18, 560, 45], ⟨areaIndex (2,6,9), true, (17741/62500)⟩⟩, ⟨.polynomial 83, [546, 65, 7, 562, 553, 52, 484], ⟨areaIndex (3,7,9), true, (224467/1000000)⟩⟩, ⟨.polynomial 90, [593, 558, 574, 24, 30, 54, 532], ⟨areaIndex (0,4,6), true, (74679/500000)⟩⟩, ⟨.polynomial 91, [3, 554, 40, 23, 44, 13, 28], ⟨areaIndex (2,5,7), true, (183391/1000000)⟩⟩, ⟨.polynomial 16, [567, 554, 564, 557, 28, 555, 21], ⟨areaIndex (3,4,7), true, (148943/1000000)⟩⟩, ⟨.polynomial 57, [550, 0, 55, 558, 13, 556, 49], ⟨areaIndex (4,7,9), true, (114553/1000000)⟩⟩, ⟨.polynomial 20, [20, 44, 564], ⟨areaIndex (0,3,7), true, (90059/250000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,3,7), true, (90059/250000)⟩, ⟨areaIndex (4,7,9), true, (114553/1000000)⟩, ⟨areaIndex (3,4,7), true, (148943/1000000)⟩, ⟨areaIndex (2,5,7), true, (183391/1000000)⟩, ⟨areaIndex (0,4,6), true, (74679/500000)⟩, ⟨areaIndex (3,7,9), true, (224467/1000000)⟩, ⟨areaIndex (2,6,9), true, (17741/62500)⟩, ⟨areaIndex (2,5,6), true, (235893/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 86, [21, 12, 563], ⟨areaIndex (0,3,9), true, (48787/100000)⟩⟩, ⟨.polynomial 22, [589, 10, 559], ⟨areaIndex (0,4,1), true, (126923/250000)⟩⟩, ⟨.polynomial 23, [6, 587, 52], ⟨areaIndex (0,4,8), true, (14929/40000)⟩⟩, ⟨.polynomial 24, [591, 46, 4], ⟨areaIndex (0,4,9), true, (509221/1000000)⟩⟩, ⟨.polynomial 25, [51, 583, 24], ⟨areaIndex (2,3,4), true, (78147/200000)⟩⟩, ⟨.polynomial 61, [52, 11, 568], ⟨areaIndex (2,3,9), true, (257171/500000)⟩⟩, ⟨.polynomial 87, [24, 48, 564], ⟨areaIndex (2,4,1), true, (148703/250000)⟩⟩, ⟨.polynomial 62, [25, 48, 8], ⟨areaIndex (2,4,9), true, (8669/15625)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (2,4,9), true, (8669/15625)⟩, ⟨areaIndex (2,4,1), true, (148703/250000)⟩, ⟨areaIndex (2,3,9), true, (257171/500000)⟩, ⟨areaIndex (2,3,4), true, (78147/200000)⟩, ⟨areaIndex (0,4,9), true, (509221/1000000)⟩, ⟨areaIndex (0,4,8), true, (14929/40000)⟩, ⟨areaIndex (0,4,1), true, (126923/250000)⟩, ⟨areaIndex (0,3,9), true, (48787/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 27, [10, 576, 568], ⟨areaIndex (3,4,5), true, (334943/1000000)⟩⟩, ⟨.polynomial 28, [11, 14, 10], ⟨areaIndex (3,4,9), true, (487963/1000000)⟩⟩, ⟨.polynomial 29, [577, 575, 18], ⟨areaIndex (3,1,7), true, (397897/1000000)⟩⟩, ⟨.polynomial 30, [578, 574, 22], ⟨areaIndex (3,1,9), true, (101229/250000)⟩⟩, ⟨.polynomial 31, [570, 569, 20], ⟨areaIndex (4,1,6), true, (397897/1000000)⟩⟩, ⟨.polynomial 63, [570, 14, 53], ⟨areaIndex (4,6,9), true, (6033/15625)⟩⟩, ⟨.polynomial 64, [12, 46], ⟨areaIndex (0,1,6), true, (226391/1000000)⟩⟩, ⟨.polynomial 33, [13, 560], ⟨areaIndex (0,5,1), true, (184399/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,5,1), true, (184399/1000000)⟩, ⟨areaIndex (0,1,6), true, (226391/1000000)⟩, ⟨areaIndex (4,6,9), true, (6033/15625)⟩, ⟨areaIndex (4,1,6), true, (397897/1000000)⟩, ⟨areaIndex (3,1,9), true, (101229/250000)⟩, ⟨areaIndex (3,1,7), true, (397897/1000000)⟩, ⟨areaIndex (3,4,9), true, (487963/1000000)⟩, ⟨areaIndex (3,4,5), true, (334943/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 35, [11], ⟨areaIndex (2,3,1), true, (78147/200000)⟩⟩, ⟨.polynomial 36, [34], ⟨areaIndex (3,4,1), false, (105517/125000)⟩⟩, ⟨.polynomial 37, [9], ⟨areaIndex (3,5,1), false, (665057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [566, 584, 64, 40, 16, 591, 573], ⟨areaIndex (4,6,8), true, (130949/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [564, 578, 29, 608, 618, 13], ⟨areaIndex (2,4,7), true, (95073/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [563, 22, 64, 609, 56, 600, 27], ⟨areaIndex (2,6,7), true, (23221/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [562, 32, 34, 607, 621, 603, 16], ⟨areaIndex (2,3,6), true, (68853/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [562, 43, 602, 0, 620, 615, 263], ⟨areaIndex (0,5,6), true, (133707/500000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,5,6), true, (133707/500000)⟩, ⟨areaIndex (2,3,6), true, (68853/500000)⟩, ⟨areaIndex (2,6,7), true, (23221/200000)⟩, ⟨areaIndex (2,4,7), true, (95073/1000000)⟩, ⟨areaIndex (4,6,8), true, (130949/1000000)⟩, ⟨areaIndex (3,5,1), false, (665057/1000000)⟩, ⟨areaIndex (3,4,1), false, (105517/125000)⟩, ⟨areaIndex (2,3,1), true, (78147/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [563, 44, 603, 1, 54, 24, 612], ⟨areaIndex (0,6,7), true, (142711/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,7, true⟩, [562, 588, 31, 2, 28, 593, 61], ⟨areaIndex (5,6,7), true, (107647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [561, 586, 594, 28, 25, 22, 112], ⟨areaIndex (0,7,9), true, (37773/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [562, 587, 595, 29, 10, 20, 604], ⟨areaIndex (2,1,7), true, (406933/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [563, 588, 596, 30, 22, 20, 44], ⟨areaIndex (2,7,9), true, (173221/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [564, 589, 597, 31, 592, 15, 66], ⟨areaIndex (6,7,9), true, (44683/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [12, 17, 597, 50, 12], ⟨areaIndex (3,4,6), false, (353239/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [13, 18, 598, 51, 601, 48], ⟨areaIndex (5,1,6), true, (135963/500000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (5,1,6), true, (135963/500000)⟩, ⟨areaIndex (3,4,6), false, (353239/1000000)⟩, ⟨areaIndex (6,7,9), true, (44683/250000)⟩, ⟨areaIndex (2,7,9), true, (173221/500000)⟩, ⟨areaIndex (2,1,7), true, (406933/1000000)⟩, ⟨areaIndex (0,7,9), true, (37773/125000)⟩, ⟨areaIndex (5,6,7), true, (107647/1000000)⟩, ⟨areaIndex (0,6,7), true, (142711/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [14, 19, 599, 52, 47, 591, 584], ⟨areaIndex (5,6,9), true, (34913/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [15, 591, 22, 35, 48, 592, 585], ⟨areaIndex (5,7,9), true, (1751/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [15, 2, 601, 65, 626, 48], ⟨areaIndex (0,3,6), true, (124691/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [16, 3, 602, 66, 17, 52], ⟨areaIndex (4,1,6), false, (566333/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [568, 47, 599, 603, 606, 51], ⟨areaIndex (3,5,6), true, (54351/500000)⟩⟩, ⟨.polynomial 88, [2, 49, 600], ⟨areaIndex (0,3,9), true, (121993/250000)⟩⟩, ⟨.polynomial 67, [17, 41, 598], ⟨areaIndex (2,4,5), true, (46433/125000)⟩⟩, ⟨.polynomial 42, [18, 11, 597], ⟨areaIndex (2,4,1), true, (297503/500000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (2,4,1), true, (297503/500000)⟩, ⟨areaIndex (2,4,5), true, (46433/125000)⟩, ⟨areaIndex (0,3,9), true, (121993/250000)⟩, ⟨areaIndex (3,5,6), true, (54351/500000)⟩, ⟨areaIndex (4,1,6), false, (566333/1000000)⟩, ⟨areaIndex (0,3,6), true, (124691/1000000)⟩, ⟨areaIndex (5,7,9), true, (1751/15625)⟩, ⟨areaIndex (5,6,9), true, (34913/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 68, [619, 615, 20], ⟨areaIndex (2,4,8), true, (316949/1000000)⟩⟩, ⟨.polynomial 69, [20, 12, 42], ⟨areaIndex (2,4,9), true, (139017/250000)⟩⟩, ⟨.polynomial 70, [23, 5, 609], ⟨areaIndex (5,1,6), false, (92671/200000)⟩⟩, ⟨.polynomial 44, [603, 600, 17], ⟨areaIndex (4,5,6), true, (293647/1000000)⟩⟩, ⟨.polynomial 71, [601, 45, 14], ⟨areaIndex (4,6,9), true, (77257/200000)⟩⟩, ⟨.polynomial 72, [637, 612, 59, 8, 26], ⟨areaIndex (0,3,6), true, (124693/1000000)⟩⟩, ⟨.polynomial 74, [37, 613, 619, 9, 27], ⟨areaIndex (3,4,6), true, (16027/100000)⟩⟩, ⟨.polynomial 89, [619, 610, 37, 611, 16], ⟨areaIndex (3,8,9), true, (76477/500000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (3,8,9), true, (76477/500000)⟩, ⟨areaIndex (3,4,6), true, (16027/100000)⟩, ⟨areaIndex (0,3,6), true, (124693/1000000)⟩, ⟨areaIndex (4,6,9), true, (77257/200000)⟩, ⟨areaIndex (4,5,6), true, (293647/1000000)⟩, ⟨areaIndex (5,1,6), false, (92671/200000)⟩, ⟨areaIndex (2,4,9), true, (139017/250000)⟩, ⟨areaIndex (2,4,8), true, (316949/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 77, [646, 606, 636, 8, 592], ⟨areaIndex (2,4,7), true, (95097/1000000)⟩⟩, ⟨.polynomial 78, [40, 62, 622, 608, 582], ⟨areaIndex (4,5,1), true, (78071/500000)⟩⟩, ⟨.polynomial 45, [290, 602, 34, 609, 540], ⟨areaIndex (0,5,9), true, (33733/200000)⟩⟩, ⟨.polynomial 46, [12, 603, 628, 610, 541], ⟨areaIndex (2,5,9), true, (13677/62500)⟩⟩, ⟨.polynomial 7, [43, 604, 622, 611, 542], ⟨areaIndex (3,5,9), true, (266053/1000000)⟩⟩, ⟨.polynomial 8, [649, 626, 51, 36, 589], ⟨areaIndex (0,3,1), true, (149981/500000)⟩⟩, ⟨.polynomial 48, [627, 606, 42, 4, 35], ⟨areaIndex (4,1,9), true, (192113/1000000)⟩⟩, ⟨.polynomial 79, [607, 9, 43, 31, 2, 40, 36], ⟨areaIndex (0,6,9), true, (8463/31250)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,6,9), true, (8463/31250)⟩, ⟨areaIndex (4,1,9), true, (192113/1000000)⟩, ⟨areaIndex (0,3,1), true, (149981/500000)⟩, ⟨areaIndex (3,5,9), true, (266053/1000000)⟩, ⟨areaIndex (2,5,9), true, (13677/62500)⟩, ⟨areaIndex (0,5,9), true, (33733/200000)⟩, ⟨areaIndex (4,5,1), true, (78071/500000)⟩, ⟨areaIndex (2,4,7), true, (95097/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 51, [623, 14, 619, 16, 44, 635, 595], ⟨areaIndex (1,6,9), true, (27407/125000)⟩⟩, ⟨.polynomial 81, [621, 15, 9, 636, 620, 16, 596], ⟨areaIndex (6,8,9), true, (14457/100000)⟩⟩, ⟨.polynomial 13, [45, 626, 615, 628, 616, 21, 593], ⟨areaIndex (1,6,7), true, (211899/1000000)⟩⟩, ⟨.polynomial 54, [20, 626, 15, 42, 638, 629, 41], ⟨areaIndex (2,5,6), true, (29549/125000)⟩⟩, ⟨.polynomial 82, [639, 48, 15, 43, 18, 627, 42], ⟨areaIndex (2,6,9), true, (284677/1000000)⟩⟩, ⟨.polynomial 83, [613, 63, 6, 629, 620, 50, 551], ⟨areaIndex (3,7,9), true, (224583/1000000)⟩⟩, ⟨.polynomial 90, [660, 625, 641, 24, 97, 52, 599], ⟨areaIndex (0,4,6), true, (37393/250000)⟩⟩, ⟨.polynomial 91, [3, 621, 37, 23, 41, 13, 27], ⟨areaIndex (2,5,7), true, (183927/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,5,7), true, (183927/1000000)⟩, ⟨areaIndex (0,4,6), true, (37393/250000)⟩, ⟨areaIndex (3,7,9), true, (224583/1000000)⟩, ⟨areaIndex (2,6,9), true, (284677/1000000)⟩, ⟨areaIndex (2,5,6), true, (29549/125000)⟩, ⟨areaIndex (1,6,7), true, (211899/1000000)⟩, ⟨areaIndex (6,8,9), true, (14457/100000)⟩, ⟨areaIndex (1,6,9), true, (27407/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 16, [634, 621, 631, 624, 27, 622, 21], ⟨areaIndex (3,4,7), true, (148959/1000000)⟩⟩, ⟨.polynomial 57, [617, 0, 53, 625, 12, 623, 46], ⟨areaIndex (4,7,9), true, (3583/31250)⟩⟩, ⟨.polynomial 86, [20, 10, 629], ⟨areaIndex (0,3,9), true, (488509/1000000)⟩⟩, ⟨.polynomial 23, [4, 652, 47], ⟨areaIndex (0,4,8), true, (373521/1000000)⟩⟩, ⟨.polynomial 24, [656, 41, 2], ⟨areaIndex (0,4,9), true, (6373/12500)⟩⟩, ⟨.polynomial 25, [46, 648, 22], ⟨areaIndex (2,3,4), true, (6109/15625)⟩⟩, ⟨.polynomial 61, [47, 9, 633], ⟨areaIndex (2,3,9), true, (515383/1000000)⟩⟩, ⟨.polynomial 87, [22, 43, 629], ⟨areaIndex (2,4,1), true, (59503/100000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (2,4,1), true, (59503/100000)⟩, ⟨areaIndex (2,3,9), true, (515383/1000000)⟩, ⟨areaIndex (2,3,4), true, (6109/15625)⟩, ⟨areaIndex (0,4,9), true, (6373/12500)⟩, ⟨areaIndex (0,4,8), true, (373521/1000000)⟩, ⟨areaIndex (0,3,9), true, (488509/1000000)⟩, ⟨areaIndex (4,7,9), true, (3583/31250)⟩, ⟨areaIndex (3,4,7), true, (148959/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 62, [23, 43, 6], ⟨areaIndex (2,4,9), true, (111239/200000)⟩⟩, ⟨.polynomial 27, [8, 641, 633], ⟨areaIndex (3,4,5), true, (334959/1000000)⟩⟩, ⟨.polynomial 28, [9, 12, 8], ⟨areaIndex (3,4,9), true, (244099/500000)⟩⟩, ⟨.polynomial 29, [642, 640, 16], ⟨areaIndex (3,1,7), true, (397899/1000000)⟩⟩, ⟨.polynomial 30, [643, 639, 19], ⟨areaIndex (3,1,9), true, (50657/125000)⟩⟩, ⟨.polynomial 31, [635, 634, 18], ⟨areaIndex (4,1,6), true, (397899/1000000)⟩⟩, ⟨.polynomial 63, [635, 12, 48], ⟨areaIndex (4,6,9), true, (96597/250000)⟩⟩, ⟨.polynomial 64, [77, 43], ⟨areaIndex (0,1,6), true, (226633/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (0,1,6), true, (226633/1000000)⟩, ⟨areaIndex (4,6,9), true, (96597/250000)⟩, ⟨areaIndex (4,1,6), true, (397899/1000000)⟩, ⟨areaIndex (3,1,9), true, (50657/125000)⟩, ⟨areaIndex (3,1,7), true, (397899/1000000)⟩, ⟨areaIndex (3,4,9), true, (244099/500000)⟩, ⟨areaIndex (3,4,5), true, (334959/1000000)⟩, ⟨areaIndex (2,4,9), true, (111239/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 35, [10], ⟨areaIndex (2,3,1), true, (6109/15625)⟩⟩, ⟨.polynomial 36, [31], ⟨areaIndex (3,4,1), false, (421929/500000)⟩⟩, ⟨.polynomial 37, [8], ⟨areaIndex (3,5,1), false, (665041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [630, 648, 58, 37, 15, 655, 637], ⟨areaIndex (4,6,8), true, (130989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [628, 642, 93, 672, 682, 12], ⟨areaIndex (2,4,7), true, (951/10000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [627, 19, 58, 673, 120, 664, 24], ⟨areaIndex (2,6,7), true, (116199/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [626, 28, 30, 671, 685, 667, 15], ⟨areaIndex (2,3,6), true, (17227/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [626, 40, 666, 0, 684, 679, 327], ⟨areaIndex (0,5,6), true, (267447/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (0,5,6), true, (267447/1000000)⟩, ⟨areaIndex (2,3,6), true, (17227/125000)⟩, ⟨areaIndex (2,6,7), true, (116199/1000000)⟩, ⟨areaIndex (2,4,7), true, (951/10000)⟩, ⟨areaIndex (4,6,8), true, (130989/1000000)⟩, ⟨areaIndex (3,5,1), false, (665041/1000000)⟩, ⟨areaIndex (3,4,1), false, (421929/500000)⟩, ⟨areaIndex (2,3,1), true, (6109/15625)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 5,7, true⟩, [625, 651, 27, 1, 24, 656, 54], ⟨areaIndex (5,6,7), true, (107719/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [624, 649, 657, 24, 22, 20, 38], ⟨areaIndex (0,7,9), true, (302439/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [625, 650, 658, 25, 9, 18, 667], ⟨areaIndex (2,1,7), true, (203513/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [626, 651, 659, 26, 20, 18, 39], ⟨areaIndex (2,7,9), true, (347121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [627, 652, 660, 27, 655, 13, 59], ⟨areaIndex (6,7,9), true, (178813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [11, 15, 660, 46, 11], ⟨areaIndex (3,4,6), false, (352959/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [12, 16, 661, 47, 664, 44], ⟨areaIndex (5,1,6), true, (272047/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [13, 653, 19, 30, 42, 654, 647], ⟨areaIndex (5,7,9), true, (112071/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (5,7,9), true, (112071/1000000)⟩, ⟨areaIndex (5,1,6), true, (272047/1000000)⟩, ⟨areaIndex (3,4,6), false, (352959/1000000)⟩, ⟨areaIndex (6,7,9), true, (178813/1000000)⟩, ⟨areaIndex (2,7,9), true, (347121/1000000)⟩, ⟨areaIndex (2,1,7), true, (203513/500000)⟩, ⟨areaIndex (0,7,9), true, (302439/1000000)⟩, ⟨areaIndex (5,6,7), true, (107719/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [13, 1, 663, 59, 695, 693, 692], ⟨areaIndex (0,2,6), true, (52231/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [14, 2, 664, 60, 689, 43], ⟨areaIndex (0,3,6), true, (62371/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 3, 665, 61, 16, 48], ⟨areaIndex (4,1,6), false, (70761/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [631, 42, 662, 666, 669, 46], ⟨areaIndex (3,5,6), true, (108703/1000000)⟩⟩, ⟨.polynomial 88, [2, 44, 663], ⟨areaIndex (0,3,9), true, (244279/500000)⟩⟩, ⟨.polynomial 41, [14, 15, 666], ⟨areaIndex (2,3,7), true, (69403/200000)⟩⟩, ⟨.polynomial 67, [17, 38, 662], ⟨areaIndex (2,4,5), true, (372027/1000000)⟩⟩, ⟨.polynomial 42, [18, 12, 661], ⟨areaIndex (2,4,1), true, (297563/500000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,4,1), true, (297563/500000)⟩, ⟨areaIndex (2,4,5), true, (372027/1000000)⟩, ⟨areaIndex (2,3,7), true, (69403/200000)⟩, ⟨areaIndex (0,3,9), true, (244279/500000)⟩, ⟨areaIndex (3,5,6), true, (108703/1000000)⟩, ⟨areaIndex (4,1,6), false, (70761/125000)⟩, ⟨areaIndex (0,3,6), true, (62371/500000)⟩, ⟨areaIndex (0,2,6), true, (52231/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 68, [683, 679, 20], ⟨areaIndex (2,4,8), true, (316989/1000000)⟩⟩, ⟨.polynomial 69, [20, 13, 39], ⟨areaIndex (2,4,9), true, (556877/1000000)⟩⟩, ⟨.polynomial 70, [23, 6, 673], ⟨areaIndex (5,1,6), false, (231669/500000)⟩⟩, ⟨.polynomial 44, [667, 664, 18], ⟨areaIndex (4,5,6), true, (293719/1000000)⟩⟩, ⟨.polynomial 71, [665, 42, 15], ⟨areaIndex (4,6,9), true, (386469/1000000)⟩⟩, ⟨.polynomial 74, [35, 676, 682, 9, 26], ⟨areaIndex (3,4,6), true, (160277/1000000)⟩⟩, ⟨.polynomial 89, [682, 673, 35, 674, 16], ⟨areaIndex (3,8,9), true, (153137/1000000)⟩⟩, ⟨.polynomial 78, [37, 56, 684, 670, 644], ⟨areaIndex (4,5,1), true, (156283/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (4,5,1), true, (156283/1000000)⟩, ⟨areaIndex (3,8,9), true, (153137/1000000)⟩, ⟨areaIndex (3,4,6), true, (160277/1000000)⟩, ⟨areaIndex (4,6,9), true, (386469/1000000)⟩, ⟨areaIndex (4,5,6), true, (293719/1000000)⟩, ⟨areaIndex (5,1,6), false, (231669/500000)⟩, ⟨areaIndex (2,4,9), true, (556877/1000000)⟩, ⟨areaIndex (2,4,8), true, (316989/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 7, [38, 664, 682, 671, 602], ⟨areaIndex (3,5,9), true, (133029/500000)⟩⟩, ⟨.polynomial 48, [686, 665, 36, 1, 30], ⟨areaIndex (4,1,9), true, (192283/1000000)⟩⟩, ⟨.polynomial 79, [666, 16, 37, 26, 1, 34, 31], ⟨areaIndex (0,6,9), true, (54217/200000)⟩⟩, ⟨.polynomial 51, [682, 9, 678, 11, 38, 694, 654], ⟨areaIndex (1,6,9), true, (43887/200000)⟩⟩, ⟨.polynomial 81, [680, 10, 5, 695, 679, 11, 655], ⟨areaIndex (6,8,9), true, (36179/250000)⟩⟩, ⟨.polynomial 13, [39, 685, 674, 687, 675, 17, 652], ⟨areaIndex (1,6,7), true, (2119/10000)⟩⟩, ⟨.polynomial 54, [15, 685, 10, 37, 697, 688, 36], ⟨areaIndex (2,5,6), true, (236649/1000000)⟩⟩, ⟨.polynomial 82, [698, 42, 10, 38, 13, 686, 37], ⟨areaIndex (2,6,9), true, (285093/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (2,6,9), true, (285093/1000000)⟩, ⟨areaIndex (2,5,6), true, (236649/1000000)⟩, ⟨areaIndex (1,6,7), true, (2119/10000)⟩, ⟨areaIndex (6,8,9), true, (36179/250000)⟩, ⟨areaIndex (1,6,9), true, (43887/200000)⟩, ⟨areaIndex (0,6,9), true, (54217/200000)⟩, ⟨areaIndex (4,1,9), true, (192283/1000000)⟩, ⟨areaIndex (3,5,9), true, (133029/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 83, [672, 55, 6, 688, 679, 44, 610], ⟨areaIndex (3,7,9), true, (702/3125)⟩⟩, ⟨.polynomial 90, [719, 684, 700, 20, 24, 46, 658], ⟨areaIndex (0,4,6), true, (74839/500000)⟩⟩, ⟨.polynomial 91, [3, 680, 33, 18, 36, 10, 23], ⟨areaIndex (2,5,7), true, (92101/500000)⟩⟩, ⟨.polynomial 16, [693, 680, 690, 683, 23, 681, 16], ⟨areaIndex (3,4,7), true, (29793/200000)⟩⟩, ⟨.polynomial 57, [676, 0, 47, 684, 11, 682, 41], ⟨areaIndex (4,7,9), true, (28677/250000)⟩⟩, ⟨.polynomial 23, [3, 710, 41], ⟨areaIndex (0,4,8), true, (373667/1000000)⟩⟩, ⟨.polynomial 25, [39, 705, 16], ⟨areaIndex (2,3,4), true, (391093/1000000)⟩⟩, ⟨.polynomial 60, [40, 8, 27], ⟨areaIndex (2,3,5), true, (15099/31250)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (2,3,5), true, (15099/31250)⟩, ⟨areaIndex (2,3,4), true, (391093/1000000)⟩, ⟨areaIndex (0,4,8), true, (373667/1000000)⟩, ⟨areaIndex (4,7,9), true, (28677/250000)⟩, ⟨areaIndex (3,4,7), true, (29793/200000)⟩, ⟨areaIndex (2,5,7), true, (92101/500000)⟩, ⟨areaIndex (0,4,6), true, (74839/500000)⟩, ⟨areaIndex (3,7,9), true, (702/3125)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 61, [41, 8, 691], ⟨areaIndex (2,3,9), true, (515909/1000000)⟩⟩, ⟨.polynomial 27, [5, 697, 689], ⟨areaIndex (3,4,5), true, (66993/200000)⟩⟩, ⟨.polynomial 28, [6, 9, 5], ⟨areaIndex (3,4,9), true, (488313/1000000)⟩⟩, ⟨.polynomial 29, [698, 696, 13], ⟨areaIndex (3,1,7), true, (3979/10000)⟩⟩, ⟨.polynomial 30, [699, 695, 16], ⟨areaIndex (3,1,9), true, (81087/200000)⟩⟩, ⟨.polynomial 31, [691, 690, 15], ⟨areaIndex (4,1,6), true, (3979/10000)⟩⟩, ⟨.polynomial 36, [22], ⟨areaIndex (3,4,1), false, (843717/1000000)⟩⟩, ⟨.polynomial 37, [5], ⟨areaIndex (3,5,1), false, (133007/200000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (3,5,1), false, (133007/200000)⟩, ⟨areaIndex (3,4,1), false, (843717/1000000)⟩, ⟨areaIndex (4,1,6), true, (3979/10000)⟩, ⟨areaIndex (3,1,9), true, (81087/200000)⟩, ⟨areaIndex (3,1,7), true, (3979/10000)⟩, ⟨areaIndex (3,4,9), true, (488313/1000000)⟩, ⟨areaIndex (3,4,5), true, (66993/200000)⟩, ⟨areaIndex (2,3,9), true, (515909/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [678, 11, 46, 724, 39, 715, 16], ⟨areaIndex (2,6,7), true, (58123/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [677, 20, 22, 722, 736, 718, 8], ⟨areaIndex (2,3,6), true, (8617/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,7, true⟩, [675, 701, 18, 0, 15, 706, 42], ⟨areaIndex (5,6,7), true, (26939/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [674, 699, 707, 15, 6, 25, 691], ⟨areaIndex (1,7,9), true, (176321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [5, 6, 707, 30, 710, 28], ⟨areaIndex (5,1,6), true, (272109/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [6, 699, 9, 17, 28, 700, 693], ⟨areaIndex (5,7,9), true, (4483/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [6, 1, 709, 42, 12, 715], ⟨areaIndex (3,4,6), true, (160279/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [7, 2, 710, 43, 678, 633], ⟨areaIndex (4,5,6), false, (18509/50000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (4,5,6), false, (18509/50000)⟩, ⟨areaIndex (3,4,6), true, (160279/1000000)⟩, ⟨areaIndex (5,7,9), true, (4483/40000)⟩, ⟨areaIndex (5,1,6), true, (272109/1000000)⟩, ⟨areaIndex (1,7,9), true, (176321/1000000)⟩, ⟨areaIndex (5,6,7), true, (26939/250000)⟩, ⟨areaIndex (2,3,6), true, (8617/62500)⟩, ⟨areaIndex (2,6,7), true, (58123/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [8, 3, 711, 44, 8], ⟨areaIndex (5,1,6), false, (115833/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [677, 29, 708, 712, 715, 32], ⟨areaIndex (3,5,6), true, (3397/31250)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,5, true⟩, [2, 7, 703, 706, 2], ⟨areaIndex (4,5,7), false, (10589/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, true⟩, [3, 8, 704, 707, 637, 2], ⟨areaIndex (5,1,7), false, (75283/250000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (5,1,7), false, (75283/250000)⟩, ⟨areaIndex (4,5,7), false, (10589/62500)⟩, ⟨areaIndex (3,5,6), true, (3397/31250)⟩, ⟨areaIndex (5,1,6), false, (115833/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-373667/1000000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-126923/250000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-391093/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-15099/31250),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-515909/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [((133007/200000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-488313/1000000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-133029/500000),[])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((133007/200000),[])]
def factor11 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-81087/200000),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-192283/1000000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((706281/1000000),[]), (1,[3, 6])]
def factor15 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-160279/1000000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-29793/200000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-26939/250000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-236649/1000000),[])]
def factor20 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-3397/31250),[])]
def factor23 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5]),(-1,[3])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] false
end CoordinateRelation27
def factor27 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[11]), (1,[3, 10]), (-1,[0, 10])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] false
end CoordinateRelation29
def factor29 : Polynomial := [((32/125),[]), (-1,[1]), (-1,[3, 4]), (-1,[11]), (1,[1, 11]), (1,[3, 10])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (3,4,5,6) [7] false
end CoordinateRelation30
def factor30 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 7]), (-1,[2, 7]), (-1,[6])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation32
def terms : SignedPoly := earSupportTerms (5,9,1,7,4) true (106028209/100000000)
end CoordinateRelation32
def factor32 : Polynomial := [((10589/62500),[4, 13]), ((89085809/100000000),[3, 4]), ((89085809/100000000),[13]), ((-10589/62500),[12]), ((-89085809/100000000),[]), ((-89085809/100000000),[3, 12]), ((-106028209/100000000),[8, 13]), ((106028209/100000000),[8]), ((106028209/100000000),[9, 12]), ((-106028209/100000000),[4, 9])]
def factor33 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-69403/200000),[])]
def factor38 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor40 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-4483/40000),[])]
def factor41 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((75283/250000),[])]
def factor42 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-58123/500000),[])]
def factor43 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-3979/10000),[])]
def factor44 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor45 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
namespace CoordinateRelation46
def rel : Relation := Relation.quad (0,8,4,7) [6] false
end CoordinateRelation46
def factor46 : Polynomial := [(1,[9]), (-1,[3, 8]), (1,[0, 8]), (-1,[11]), (1,[3, 10]), (-1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation47
def rel : Relation := Relation.quad (2,8,4,7) [6] false
end CoordinateRelation47
def factor47 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (-1,[11]), (1,[1, 11]), (1,[3, 10]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,8), true, (373667/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((373667/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (126923/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((126923/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (391093/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((391093/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (15099/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((15099/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,9), true, (515909/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((515909/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), true, (66993/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((66993/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,9), true, (488313/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((488313/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,9), true, (133029/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((133029/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,1), false, (133007/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((133007/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,9), true, (81087/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((81087/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (192283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((192283/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (293719/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((293719/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), true, (160279/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((160279/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), true, (29793/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((29793/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (26939/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((26939/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (236649/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((236649/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,6), true, (3397/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((3397/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,8,4,5) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,8,4,5) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,4,5,6) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 7 4 true (3049/10000) (4199/10000) (3049/10000) (106028209/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,9,1), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,7) true (4199/10000) (176321/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (9,1,7), true, (176321/1000000)⟩) (by decide +kernel)))
      (square_floor hs (1,7,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (1,7,4), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (4,5,7), false, (10589/62500)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,7)) ≤ (((10589/62500):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,5,9)) :=
      Bracket.read_sound (b := (4,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (69403/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((69403/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (4483/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((4483/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), false, (75283/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((75283/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (58123/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((58123/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (3979/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((3979/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,8,4,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation46.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation46.rel.index facts true).getD [] = (CoordinateRelation46.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation46.rel.terms) hs (by decide +kernel) hr
    unfold factor46
    norm_num [CoordinateRelation46.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,8,4,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation47.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation47.rel.index facts true).getD [] = (CoordinateRelation47.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation47.rel.terms) hs (by decide +kernel) hr
    unfold factor47
    norm_num [CoordinateRelation47.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((75733/500000),(28413/125000)), ((30547/200000),(34893/200000)), ((709063/1000000),(747929/1000000)), ((320071/500000),(644317/1000000)), ((320071/500000),(644317/1000000)), ((145621/200000),(380181/500000)), ((282111/500000),(295509/500000)), ((230467/1000000),(125753/500000)), ((733961/1000000),(768361/1000000)), ((558001/1000000),(614709/1000000)), ((948039/1000000),1), ((156251/1000000),(126831/500000)), ((256233/1000000),(151137/500000)), ((980571/1000000),1)]

def box0 : Box := [((31/251),(368803/1000000)), ((31/251),(180293/500000)), ((606673/1000000),(220/251)), ((540159/1000000),(220/251)), ((540159/1000000),(220/251)), ((631197/1000000),(220/251)), ((89223/200000),(189449/250000)), ((43301/200000),(487313/1000000)), ((594491/1000000),(220/251)), ((232101/500000),(156699/200000)), ((713153/1000000),1), ((31/251),(125707/250000)), ((31/251),(31657/55000)), ((711059/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(125707/250000)⟩, ⟨1,0,false,(368803/1000000)⟩, ⟨1,5,true,(631197/1000000)⟩, ⟨2,1,false,(430293/1000000)⟩, ⟨2,2,true,(569707/1000000)⟩, ⟨3,1,false,(393327/1000000)⟩, ⟨3,2,true,(606673/1000000)⟩, ⟨4,1,false,(180293/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(368803/1000000)), ((31/251),(180293/500000)), ((319707/500000),(220/251)), ((118217/200000),(220/251)), ((540159/1000000),(340003/500000)), ((631197/1000000),(220/251)), ((89223/200000),(189449/250000)), ((43301/200000),(487313/1000000)), ((594491/1000000),(220/251)), ((232101/500000),(156699/200000)), ((99541/125000),1), ((31/251),(125707/250000)), ((130199/1000000),(237793/500000)), ((711059/1000000),1)]
def cutGroup1 : List Cut := [⟨4,2,true,(319707/500000)⟩, ⟨5,10,true,(99541/125000)⟩, ⟨6,4,false,(686847/1000000)⟩, ⟨7,12,false,(49369/100000)⟩, ⟨8,3,true,(118217/200000)⟩, ⟨9,12,false,(237793/500000)⟩, ⟨10,4,false,(340003/500000)⟩, ⟨11,12,true,(130199/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(368803/1000000)), ((31/251),(180293/500000)), ((319707/500000),(220/251)), ((118217/200000),(220/251)), ((540159/1000000),(340003/500000)), ((631197/1000000),(16617/20000)), ((89223/200000),(4727/6250)), ((43301/200000),(444889/1000000)), ((594491/1000000),(865359/1000000)), ((232101/500000),(156699/200000)), ((99541/125000),1), ((31/251),(125707/250000)), ((130199/1000000),(427839/1000000)), ((419287/500000),1)]
def cutGroup2 : List Cut := [⟨11,13,true,(751273/1000000)⟩, ⟨12,13,true,(804403/1000000)⟩, ⟨13,5,false,(16617/20000)⟩, ⟨13,12,false,(427839/1000000)⟩, ⟨13,13,true,(419287/500000)⟩, ⟨14,7,false,(444889/1000000)⟩, ⟨15,6,false,(4727/6250)⟩, ⟨16,8,false,(865359/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(368803/1000000)), ((31/251),(180293/500000)), ((319707/500000),(220/251)), ((118217/200000),(220/251)), ((540159/1000000),(340003/500000)), ((631197/1000000),(16617/20000)), ((225181/500000),(343179/500000)), ((43301/200000),(444889/1000000)), ((327629/500000),(865359/1000000)), ((125827/250000),(777349/1000000)), ((99541/125000),1), ((31/251),(125707/250000)), ((130199/1000000),(427839/1000000)), ((419287/500000),1)]
def cutGroup3 : List Cut := [⟨17,6,false,(754719/1000000)⟩, ⟨18,8,true,(306689/500000)⟩, ⟨19,6,true,(225181/500000)⟩, ⟨20,9,false,(777349/1000000)⟩, ⟨21,9,true,(125827/250000)⟩, ⟨22,6,false,(2901/4000)⟩, ⟨23,8,true,(327629/500000)⟩, ⟨24,6,false,(343179/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(368803/1000000)), ((31/251),(1983/6250)), ((319707/500000),(220/251)), ((118217/200000),(340003/500000)), ((118217/200000),(340003/500000)), ((631197/1000000),(16617/20000)), ((225181/500000),(85411/125000)), ((43301/200000),(444889/1000000)), ((327629/500000),(865359/1000000)), ((125827/250000),(777349/1000000)), ((403113/500000),1), ((31/251),(468411/1000000)), ((130199/1000000),(427839/1000000)), ((419287/500000),1)]
def cutGroup4 : List Cut := [⟨25,3,false,(16617/20000)⟩, ⟨26,3,false,(340003/500000)⟩, ⟨26,4,true,(118217/200000)⟩, ⟨27,11,false,(241781/500000)⟩, ⟨28,1,false,(1983/6250)⟩, ⟨28,10,true,(403113/500000)⟩, ⟨29,11,false,(468411/1000000)⟩, ⟨30,6,false,(85411/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((136469/1000000),(161579/500000)), ((33483/250000),(1983/6250)), ((319707/500000),(804979/1000000)), ((118217/200000),(340003/500000)), ((118217/200000),(340003/500000)), ((644161/1000000),(16617/20000)), ((225181/500000),(85411/125000)), ((43301/200000),(444889/1000000)), ((327629/500000),(865359/1000000)), ((125827/250000),(731139/1000000)), ((403113/500000),1), ((31/251),(306339/1000000)), ((33483/250000),(427839/1000000)), ((419287/500000),1)]
def cutGroup5 : List Cut := [⟨31,2,false,(804979/1000000)⟩, ⟨32,9,false,(731139/1000000)⟩, ⟨33,0,true,(136469/1000000)⟩, ⟨34,1,true,(33483/250000)⟩, ⟨0,11,false,(306339/1000000)⟩, ⟨1,0,false,(161579/500000)⟩, ⟨1,5,true,(644161/1000000)⟩, ⟨35,12,true,(33483/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((136469/1000000),(161579/500000)), ((33483/250000),(28731/125000)), ((709063/1000000),(804979/1000000)), ((79731/125000),(340003/500000)), ((118217/200000),(644317/1000000)), ((145621/200000),(16617/20000)), ((225181/500000),(85411/125000)), ((43301/200000),(444889/1000000)), ((327629/500000),(865359/1000000)), ((125827/250000),(731139/1000000)), ((905121/1000000),1), ((138589/1000000),(306339/1000000)), ((33483/250000),(418807/1000000)), ((419287/500000),1)]
def cutGroup6 : List Cut := [⟨36,11,true,(138589/1000000)⟩, ⟨2,1,false,(28731/125000)⟩, ⟨2,2,true,(709063/1000000)⟩, ⟨5,10,true,(905121/1000000)⟩, ⟨6,4,false,(644317/1000000)⟩, ⟨7,12,false,(418807/1000000)⟩, ⟨8,3,true,(79731/125000)⟩, ⟨8,5,true,(145621/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((136469/1000000),(161579/500000)), ((33483/250000),(28731/125000)), ((709063/1000000),(804979/1000000)), ((79731/125000),(340003/500000)), ((149569/250000),(644317/1000000)), ((145621/200000),(380181/500000)), ((225181/500000),(85411/125000)), ((43301/200000),(444889/1000000)), ((327629/500000),(865359/1000000)), ((125827/250000),(731139/1000000)), ((905121/1000000),1), ((138589/1000000),(306339/1000000)), ((256233/1000000),(151137/500000)), ((980571/1000000),1)]
def cutGroup7 : List Cut := [⟨9,12,false,(80839/200000)⟩, ⟨11,12,true,(256233/1000000)⟩, ⟨11,13,true,(108271/125000)⟩, ⟨12,13,true,(441953/500000)⟩, ⟨13,4,true,(149569/250000)⟩, ⟨13,5,false,(380181/500000)⟩, ⟨13,12,false,(151137/500000)⟩, ⟨13,13,true,(980571/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((136469/1000000),(161579/500000)), ((33483/250000),(28731/125000)), ((709063/1000000),(804979/1000000)), ((79731/125000),(340003/500000)), ((149569/250000),(644317/1000000)), ((145621/200000),(380181/500000)), ((225181/500000),(165999/250000)), ((43301/200000),(201099/500000)), ((327629/500000),(201081/250000)), ((519491/1000000),(360433/500000)), ((905121/1000000),1), ((138589/1000000),(306339/1000000)), ((256233/1000000),(151137/500000)), ((980571/1000000),1)]
def cutGroup8 : List Cut := [⟨14,6,false,(165999/250000)⟩, ⟨14,7,false,(201099/500000)⟩, ⟨37,9,true,(129281/250000)⟩, ⟨38,8,false,(83719/100000)⟩, ⟨39,9,false,(728689/1000000)⟩, ⟨40,9,false,(360433/500000)⟩, ⟨16,8,false,(201081/250000)⟩, ⟨41,9,true,(519491/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((136469/1000000),(150481/500000)), ((33483/250000),(28731/125000)), ((709063/1000000),(804979/1000000)), ((79731/125000),(340003/500000)), ((149569/250000),(644317/1000000)), ((145621/200000),(380181/500000)), ((471113/1000000),(165999/250000)), ((230467/1000000),(162303/500000)), ((327629/500000),(768361/1000000)), ((558001/1000000),(614709/1000000)), ((905121/1000000),1), ((138589/1000000),(306339/1000000)), ((256233/1000000),(151137/500000)), ((980571/1000000),1)]
def cutGroup9 : List Cut := [⟨42,6,true,(90353/200000)⟩, ⟨19,6,true,(471113/1000000)⟩, ⟨43,7,false,(162303/500000)⟩, ⟨20,9,false,(614709/1000000)⟩, ⟨21,0,false,(150481/500000)⟩, ⟨21,8,false,(768361/1000000)⟩, ⟨21,9,true,(558001/1000000)⟩, ⟨44,7,true,(230467/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((136469/1000000),(150481/500000)), ((33483/250000),(34893/200000)), ((709063/1000000),(399173/500000)), ((320071/500000),(340003/500000)), ((149569/250000),(644317/1000000)), ((145621/200000),(380181/500000)), ((282111/500000),(295509/500000)), ((230467/1000000),(125753/500000)), ((733961/1000000),(768361/1000000)), ((558001/1000000),(614709/1000000)), ((905121/1000000),1), ((138589/1000000),(306339/1000000)), ((256233/1000000),(151137/500000)), ((980571/1000000),1)]
def cutGroup10 : List Cut := [⟨22,6,false,(41203/62500)⟩, ⟨23,2,false,(399173/500000)⟩, ⟨23,8,true,(733961/1000000)⟩, ⟨24,6,false,(295509/500000)⟩, ⟨45,1,false,(34893/200000)⟩, ⟨45,3,true,(320071/500000)⟩, ⟨45,6,true,(282111/500000)⟩, ⟨45,7,false,(125753/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((75733/500000),(150481/500000)), ((33483/250000),(34893/200000)), ((709063/1000000),(747929/1000000)), ((320071/500000),(644317/1000000)), ((320071/500000),(644317/1000000)), ((145621/200000),(380181/500000)), ((282111/500000),(295509/500000)), ((230467/1000000),(125753/500000)), ((733961/1000000),(768361/1000000)), ((558001/1000000),(614709/1000000)), ((948039/1000000),1), ((138589/1000000),(126831/500000)), ((256233/1000000),(151137/500000)), ((980571/1000000),1)]
def cutGroup11 : List Cut := [⟨26,3,false,(644317/1000000)⟩, ⟨26,4,true,(320071/500000)⟩, ⟨46,11,false,(300817/1000000)⟩, ⟨47,11,false,(73549/250000)⟩, ⟨31,2,false,(747929/1000000)⟩, ⟨31,10,true,(948039/1000000)⟩, ⟨31,11,false,(126831/500000)⟩, ⟨33,0,true,(75733/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨34,0,false,(28413/125000)⟩, ⟨34,1,true,(30547/200000)⟩, ⟨36,11,true,(156251/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hbox hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor2.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor2 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : False := by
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
  exact coordinate_false p hbox hs hstate84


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
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc hEHP hEHQ hAEP hAEQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAEP hAEQ hAPR hCFP hCFQ hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rppmpmpmm
