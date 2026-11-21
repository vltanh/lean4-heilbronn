module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEFBoundsRppmpp

/-! The scalar contradiction of the BC/EF route Rppmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rppmppmp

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

open MixedSigns.BC_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) true, Bracket.fact (6,5,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-20458672127/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    apply Bracket.fact_intro (0,5,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-867744099/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-103728186083/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((88033534219/1100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-45168620521/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((853931329671/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-116417/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-9307748949/110000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((158230927/6875000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,4)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (2,7,4) false
    exact h
  let tb10 := (Bracket.fact (2,7,4) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,7,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb11 := (Bracket.fact (7,0,5) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb13 := (Bracket.fact (6,9,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,8,5) true) :: tb13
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
  have hf16 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb17 := (Bracket.fact (6,5,3) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (6,9,2) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb19 := (Bracket.fact (6,9,3) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb20 := (Bracket.fact (7,9,4) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb21 := (Bracket.fact (2,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,5,6), false, (123499041457/250000000000)⟩, ⟨areaIndex (3,5,8), false, (24975095029/55000000000)⟩, ⟨areaIndex (3,5,6), false, (260537/500000)⟩, ⟨areaIndex (3,4,5), false, (116142108813/250000000000)⟩, ⟨areaIndex (2,1,8), false, (461485435261/550000000000)⟩, ⟨areaIndex (2,5,8), false, (3291235917/4000000000)⟩, ⟨areaIndex (2,4,8), false, (325747069713/500000000000)⟩, ⟨areaIndex (2,4,5), false, (132002001137/200000000000)⟩, ⟨areaIndex (2,3,1), false, (32916387197/50000000000)⟩, ⟨areaIndex (2,3,5), false, (751327/1000000)⟩, ⟨areaIndex (2,3,4), false, (164337003383/250000000000)⟩, ⟨areaIndex (0,5,8), false, (43604685521/50000000000)⟩, ⟨areaIndex (0,4,1), false, (18811/25000)⟩, ⟨areaIndex (0,4,5), false, (329957932103/500000000000)⟩, ⟨areaIndex (0,3,8), false, (773395611137/1375000000000)⟩, ⟨areaIndex (0,3,5), false, (218729/250000)⟩, ⟨areaIndex (0,3,4), false, (103045225049/125000000000)⟩, ⟨areaIndex (0,2,8), false, (142802822291/275000000000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (28467926487/125000000000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (26769296433/50000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (531091/1000000)⟩, ⟨areaIndex (3,4,5), true, (31271/250000)⟩, ⟨areaIndex (2,7,8), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (45168620521/200000000000)⟩, ⟨areaIndex (2,5,8), true, (347/500)⟩, ⟨areaIndex (2,5,1), true, (67997998863/200000000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (531091/1000000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (347/500)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,3,4), true, (354338798861/1000000000000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,6) true (123499041457/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((123499041457/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (24975095029/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((24975095029/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (260537/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((260537/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (116142108813/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((116142108813/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (461485435261/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((461485435261/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (3291235917/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((3291235917/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (325747069713/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((325747069713/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (132002001137/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((132002001137/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (32916387197/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((32916387197/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (751327/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((751327/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (164337003383/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((164337003383/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (43604685521/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((43604685521/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (18811/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((18811/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (329957932103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((329957932103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (773395611137/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((773395611137/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (218729/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((218729/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (103045225049/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((103045225049/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (142802822291/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((142802822291/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (28467926487/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-28467926487/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26769296433/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26769296433/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (531091/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-531091/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31271/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31271/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (45168620521/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-45168620521/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (67997998863/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-67997998863/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (531091/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-531091/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (354338798861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-354338798861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,1,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,2,3,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,2,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 0 7 2 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨2,3,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 3 6 2 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 6 7 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,2,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,3,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨6,2,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 2 7 0 3 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,2,3,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,0,5,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨2,0,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,0,2,3,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,2,3,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,2,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C81

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 51, 27], ⟨areaIndex (0,5,6), false, (125729/250000)⟩⟩, ⟨.polynomial 1, [10, 45, 28], ⟨areaIndex (2,5,6), false, (379327/1000000)⟩⟩, ⟨.polynomial 2, [11, 45, 28], ⟨areaIndex (2,5,7), false, (379327/1000000)⟩⟩, ⟨.polynomial 3, [60, 41, 58, 43, 7], ⟨areaIndex (0,2,4), true, (103759/500000)⟩⟩, ⟨.polynomial 4, [61, 40, 59, 41, 8], ⟨areaIndex (0,2,5), true, (47493/250000)⟩⟩, ⟨.polynomial 5, [62, 37, 60, 40, 9], ⟨areaIndex (0,2,7), true, (106019/1000000)⟩⟩, ⟨.polynomial 6, [47, 39, 45, 42, 12], ⟨areaIndex (2,5,6), true, (69447/500000)⟩⟩, ⟨.polynomial 7, [65, 34, 58, 52, 22], ⟨areaIndex (2,3,6), true, (4137/40000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,6), true, (4137/40000)⟩, ⟨areaIndex (2,5,6), true, (69447/500000)⟩, ⟨areaIndex (0,2,7), true, (106019/1000000)⟩, ⟨areaIndex (0,2,5), true, (47493/250000)⟩, ⟨areaIndex (0,2,4), true, (103759/500000)⟩, ⟨areaIndex (2,5,7), false, (379327/1000000)⟩, ⟨areaIndex (2,5,6), false, (379327/1000000)⟩, ⟨areaIndex (0,5,6), false, (125729/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 37, 58, 39, 24], ⟨areaIndex (3,5,8), true, (120627/1000000)⟩⟩, ⟨.polynomial 9, [61, 38, 59, 39, 25], ⟨areaIndex (3,1,8), true, (211219/1000000)⟩⟩, ⟨.polynomial 10, [6, 34, 59, 49, 17], ⟨areaIndex (0,4,6), true, (25407/200000)⟩⟩, ⟨.polynomial 11, [6, 38, 64, 4, 20], ⟨areaIndex (0,5,6), true, (198841/1000000)⟩⟩, ⟨.polynomial 12, [65, 30, 0, 38, 14], ⟨areaIndex (0,5,7), true, (19919/125000)⟩⟩, ⟨.polynomial 13, [58, 31, 6, 39, 15], ⟨areaIndex (2,5,7), true, (37163/250000)⟩⟩, ⟨.polynomial 14, [7, 5, 50, 41, 23], ⟨areaIndex (5,6,8), true, (280011/1000000)⟩⟩, ⟨.polynomial 15, [1, 6, 51, 41, 24], ⟨areaIndex (5,7,8), true, (10977/100000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (5,7,8), true, (10977/100000)⟩, ⟨areaIndex (5,6,8), true, (280011/1000000)⟩, ⟨areaIndex (2,5,7), true, (37163/250000)⟩, ⟨areaIndex (0,5,7), true, (19919/125000)⟩, ⟨areaIndex (0,5,6), true, (198841/1000000)⟩, ⟨areaIndex (0,4,6), true, (25407/200000)⟩, ⟨areaIndex (3,1,8), true, (211219/1000000)⟩, ⟨areaIndex (3,5,8), true, (120627/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 1, 62, 43, 15], ⟨areaIndex (3,6,8), true, (103373/1000000)⟩⟩, ⟨.polynomial 17, [9, 41, 56, 44, 15], ⟨areaIndex (3,4,6), true, (144473/1000000)⟩⟩, ⟨.polynomial 18, [52, 2, 50, 36, 15], ⟨areaIndex (6,7,8), true, (19063/200000)⟩⟩, ⟨.polynomial 19, [60, 70, 43, 77, 58, 72, 35], ⟨areaIndex (2,5,6), true, (141243/1000000)⟩⟩, ⟨.polynomial 20, [47, 67, 38, 74, 46, 9, 33], ⟨areaIndex (3,6,7), true, (107157/1000000)⟩⟩, ⟨.polynomial 21, [43, 15, 57, 68, 59, 8, 28], ⟨areaIndex (0,7,8), true, (180089/1000000)⟩⟩, ⟨.polynomial 22, [75, 61, 49, 18, 73, 63, 32], ⟨areaIndex (0,5,6), true, (45147/200000)⟩⟩, ⟨.polynomial 23, [75, 62, 48, 19, 74, 63, 33], ⟨areaIndex (0,1,6), true, (4499/31250)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,1,6), true, (4499/31250)⟩, ⟨areaIndex (0,5,6), true, (45147/200000)⟩, ⟨areaIndex (0,7,8), true, (180089/1000000)⟩, ⟨areaIndex (3,6,7), true, (107157/1000000)⟩, ⟨areaIndex (2,5,6), true, (141243/1000000)⟩, ⟨areaIndex (6,7,8), true, (19063/200000)⟩, ⟨areaIndex (3,4,6), true, (144473/1000000)⟩, ⟨areaIndex (3,6,8), true, (103373/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [20, 51, 63, 77, 80, 55, 33], ⟨areaIndex (0,4,6), true, (178447/1000000)⟩⟩, ⟨.polynomial 25, [64, 15, 58, 55, 63, 50, 33], ⟨areaIndex (4,6,8), true, (144277/1000000)⟩⟩, ⟨.polynomial 26, [21, 46, 62, 73, 81, 49, 37], ⟨areaIndex (2,4,7), true, (124019/1000000)⟩⟩, ⟨.polynomial 27, [75, 45, 48, 4, 74, 46, 27], ⟨areaIndex (0,1,7), true, (17237/125000)⟩⟩, ⟨.polynomial 28, [79, 3, 10], ⟨areaIndex (0,3,4), true, (5199/12500)⟩⟩, ⟨.polynomial 29, [80, 5, 54], ⟨areaIndex (0,3,1), true, (20623/62500)⟩⟩, ⟨.polynomial 30, [81, 76, 13], ⟨areaIndex (0,3,8), true, (289373/1000000)⟩⟩, ⟨.polynomial 31, [78, 18, 54], ⟨areaIndex (0,4,5), true, (43169/125000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,5), true, (43169/125000)⟩, ⟨areaIndex (0,3,8), true, (289373/1000000)⟩, ⟨areaIndex (0,3,1), true, (20623/62500)⟩, ⟨areaIndex (0,3,4), true, (5199/12500)⟩, ⟨areaIndex (0,1,7), true, (17237/125000)⟩, ⟨areaIndex (2,4,7), true, (124019/1000000)⟩, ⟨areaIndex (4,6,8), true, (144277/1000000)⟩, ⟨areaIndex (0,4,6), true, (178447/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [79, 4, 53], ⟨areaIndex (0,4,1), true, (40487/125000)⟩⟩, ⟨.polynomial 33, [42, 25, 13], ⟨areaIndex (3,5,6), false, (506659/1000000)⟩⟩, ⟨.polynomial 34, [43, 20, 60], ⟨areaIndex (2,3,7), false, (20387/40000)⟩⟩, ⟨.polynomial 35, [27, 69, 14], ⟨areaIndex (2,3,7), true, (151791/500000)⟩⟩, ⟨.polynomial 36, [9, 22, 59], ⟨areaIndex (2,4,5), true, (365671/1000000)⟩⟩, ⟨.polynomial 37, [76, 70, 11], ⟨areaIndex (2,4,8), true, (330277/1000000)⟩⟩, ⟨.polynomial 38, [64, 17, 56], ⟨areaIndex (3,5,6), true, (293157/1000000)⟩⟩, ⟨.polynomial 39, [57, 23, 20], ⟨areaIndex (5,6,8), true, (59617/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,6,8), true, (59617/200000)⟩, ⟨areaIndex (3,5,6), true, (293157/1000000)⟩, ⟨areaIndex (2,4,8), true, (330277/1000000)⟩, ⟨areaIndex (2,4,5), true, (365671/1000000)⟩, ⟨areaIndex (2,3,7), true, (151791/500000)⟩, ⟨areaIndex (2,3,7), false, (20387/40000)⟩, ⟨areaIndex (3,5,6), false, (506659/1000000)⟩, ⟨areaIndex (0,4,1), true, (40487/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [7, 53], ⟨areaIndex (0,5,1), true, (114957/1000000)⟩⟩, ⟨.polynomial 41, [65, 7], ⟨areaIndex (3,4,5), true, (7041/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 75, 88, 98, 89, 15, 62], ⟨areaIndex (4,6,7), true, (19711/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [58, 4, 20, 94, 58], ⟨areaIndex (0,5,6), false, (488759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [59, 5, 21, 95, 102, 89], ⟨areaIndex (2,3,6), true, (10493/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [60, 6, 22, 96, 16, 3], ⟨areaIndex (3,4,6), true, (15433/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [61, 7, 23, 97, 15, 37], ⟨areaIndex (3,6,8), true, (54891/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [60, 70, 34, 94, 103, 86, 27], ⟨areaIndex (2,6,7), true, (49899/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,6,7), true, (49899/500000)⟩, ⟨areaIndex (3,6,8), true, (54891/500000)⟩, ⟨areaIndex (3,4,6), true, (15433/100000)⟩, ⟨areaIndex (2,3,6), true, (10493/100000)⟩, ⟨areaIndex (0,5,6), false, (488759/1000000)⟩, ⟨areaIndex (4,6,7), true, (19711/200000)⟩, ⟨areaIndex (3,4,5), true, (7041/50000)⟩, ⟨areaIndex (0,5,1), true, (114957/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [61, 71, 35, 95, 94, 22, 8], ⟨areaIndex (6,7,8), true, (33571/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 3, 88, 4, 44, 102, 17], ⟨areaIndex (0,5,6), true, (286083/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [60, 4, 89, 5, 107, 20, 17], ⟨areaIndex (0,1,6), true, (81691/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,5, true⟩, [61, 5, 90, 6, 96, 14], ⟨areaIndex (2,5,6), true, (39139/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [61, 13, 0, 7, 61], ⟨areaIndex (3,5,6), false, (489841/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [62, 14, 1, 8, 15, 82, 75], ⟨areaIndex (4,6,8), true, (92791/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [63, 80, 40, 18, 16, 83, 76], ⟨areaIndex (4,7,8), true, (12237/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [64, 81, 41, 19, 92, 83], ⟨areaIndex (5,1,7), true, (148011/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,1,7), true, (148011/1000000)⟩, ⟨areaIndex (4,7,8), true, (12237/100000)⟩, ⟨areaIndex (4,6,8), true, (92791/500000)⟩, ⟨areaIndex (3,5,6), false, (489841/1000000)⟩, ⟨areaIndex (2,5,6), true, (39139/250000)⟩, ⟨areaIndex (0,1,6), true, (81691/500000)⟩, ⟨areaIndex (0,5,6), true, (286083/1000000)⟩, ⟨areaIndex (6,7,8), true, (33571/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [21, 35, 8, 11, 101, 42], ⟨areaIndex (2,5,6), true, (83247/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 5,1, false⟩, [22, 36, 9, 12, 94, 85, 1], ⟨areaIndex (5,1,6), true, (8257/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,4, true⟩, [64, 4, 91, 97, 68, 87], ⟨areaIndex (3,4,6), false, (228201/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [64, 19, 92, 2, 64], ⟨areaIndex (5,6,8), false, (112663/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 78, 39, 86, 113, 10], ⟨areaIndex (0,5,7), true, (46519/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [8, 79, 40, 87, 31, 20, 10], ⟨areaIndex (0,1,7), true, (41243/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [9, 80, 41, 88, 107, 5], ⟨areaIndex (2,5,7), true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [3, 14, 47, 81, 58, 119, 118], ⟨areaIndex (0,2,7), true, (146823/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,2,7), true, (146823/1000000)⟩, ⟨areaIndex (2,5,7), true, (163371/1000000)⟩, ⟨areaIndex (0,1,7), true, (41243/250000)⟩, ⟨areaIndex (0,5,7), true, (46519/250000)⟩, ⟨areaIndex (5,6,8), false, (112663/200000)⟩, ⟨areaIndex (3,4,6), false, (228201/500000)⟩, ⟨areaIndex (5,1,6), true, (8257/31250)⟩, ⟨areaIndex (2,5,6), true, (83247/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 3,4, true⟩, [4, 15, 48, 82, 67, 5, 93], ⟨areaIndex (3,4,7), false, (185463/500000)⟩⟩, ⟨.polynomial 42, [116, 14, 90], ⟨areaIndex (0,3,1), true, (174691/500000)⟩⟩, ⟨.polynomial 43, [117, 112, 19], ⟨areaIndex (0,3,8), true, (147891/500000)⟩⟩, ⟨.polynomial 44, [114, 5, 88], ⟨areaIndex (0,4,1), true, (87743/250000)⟩⟩, ⟨.polynomial 45, [7, 46, 52], ⟨areaIndex (0,5,8), true, (95187/200000)⟩⟩, ⟨.polynomial 1, [78, 24, 12], ⟨areaIndex (3,5,6), false, (479903/1000000)⟩⟩, ⟨.polynomial 2, [79, 7, 96], ⟨areaIndex (2,3,7), false, (123739/250000)⟩⟩, ⟨.polynomial 46, [44, 8, 94], ⟨areaIndex (2,4,5), true, (38039/100000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,4,5), true, (38039/100000)⟩, ⟨areaIndex (2,3,7), false, (123739/250000)⟩, ⟨areaIndex (3,5,6), false, (479903/1000000)⟩, ⟨areaIndex (0,5,8), true, (95187/200000)⟩, ⟨areaIndex (0,4,1), true, (87743/250000)⟩, ⟨areaIndex (0,3,8), true, (147891/500000)⟩, ⟨areaIndex (0,3,1), true, (174691/500000)⟩, ⟨areaIndex (3,4,7), false, (185463/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [111, 105, 18], ⟨areaIndex (2,4,8), true, (185791/500000)⟩⟩, ⟨.polynomial 48, [96, 30, 91], ⟨areaIndex (4,5,6), true, (56911/200000)⟩⟩, ⟨.polynomial 49, [92, 58, 25], ⟨areaIndex (5,6,8), true, (168527/500000)⟩⟩, ⟨.polynomial 50, [120, 27, 30, 12, 4], ⟨areaIndex (2,5,6), true, (34913/200000)⟩⟩, ⟨.polynomial 8, [129, 105, 9, 34, 92], ⟨areaIndex (3,5,8), true, (128819/1000000)⟩⟩, ⟨.polynomial 51, [11, 0, 10, 105, 92], ⟨areaIndex (3,1,8), true, (116219/500000)⟩⟩, ⟨.polynomial 12, [131, 96, 28, 104, 8], ⟨areaIndex (0,5,7), true, (189929/1000000)⟩⟩, ⟨.polynomial 13, [124, 97, 3, 105, 9], ⟨areaIndex (2,5,7), true, (84159/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,5,7), true, (84159/500000)⟩, ⟨areaIndex (0,5,7), true, (189929/1000000)⟩, ⟨areaIndex (3,1,8), true, (116219/500000)⟩, ⟨areaIndex (3,5,8), true, (128819/1000000)⟩, ⟨areaIndex (2,5,6), true, (34913/200000)⟩, ⟨areaIndex (5,6,8), true, (168527/500000)⟩, ⟨areaIndex (4,5,6), true, (56911/200000)⟩, ⟨areaIndex (2,4,8), true, (185791/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 15, [0, 3, 116, 106, 89], ⟨areaIndex (5,7,8), true, (114763/1000000)⟩⟩, ⟨.polynomial 16, [132, 6, 127, 42, 37], ⟨areaIndex (3,6,8), true, (23983/200000)⟩⟩, ⟨.polynomial 52, [10, 15, 104, 140, 9, 135, 87], ⟨areaIndex (0,3,4), true, (92133/200000)⟩⟩, ⟨.polynomial 20, [44, 130, 101, 0, 109, 58, 96], ⟨areaIndex (3,6,7), true, (131381/1000000)⟩⟩, ⟨.polynomial 21, [106, 20, 120, 131, 11, 5, 91], ⟨areaIndex (0,7,8), true, (112703/500000)⟩⟩, ⟨.polynomial 53, [13, 3, 107, 40, 12, 46, 90], ⟨areaIndex (3,4,6), true, (199687/1000000)⟩⟩, ⟨.polynomial 54, [81, 32, 17, 125, 141, 12, 91], ⟨areaIndex (0,4,6), true, (24141/125000)⟩⟩, ⟨.polynomial 26, [82, 32, 123, 134, 142, 110, 98], ⟨areaIndex (2,4,7), true, (130417/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,4,7), true, (130417/1000000)⟩, ⟨areaIndex (0,4,6), true, (24141/125000)⟩, ⟨areaIndex (3,4,6), true, (199687/1000000)⟩, ⟨areaIndex (0,7,8), true, (112703/500000)⟩, ⟨areaIndex (3,6,7), true, (131381/1000000)⟩, ⟨areaIndex (0,3,4), true, (92133/200000)⟩, ⟨areaIndex (3,6,8), true, (23983/200000)⟩, ⟨areaIndex (5,7,8), true, (114763/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [141, 33, 11, 135, 21, 111, 99], ⟨areaIndex (3,4,7), true, (142659/1000000)⟩⟩, ⟨.polynomial 27, [21, 107, 110, 39, 136, 31, 89], ⟨areaIndex (0,1,7), true, (6787/40000)⟩⟩, ⟨.polynomial 56, [148, 108, 143, 42, 85, 6, 99], ⟨areaIndex (0,6,7), true, (68457/500000)⟩⟩, ⟨.polynomial 57, [142, 0, 7], ⟨areaIndex (0,3,7), true, (72259/200000)⟩⟩, ⟨.polynomial 30, [143, 138, 10], ⟨areaIndex (0,3,8), true, (61183/200000)⟩⟩, ⟨.polynomial 33, [102, 48, 17], ⟨areaIndex (3,5,6), false, (58979/125000)⟩⟩, ⟨.polynomial 34, [103, 14, 120], ⟨areaIndex (2,3,7), false, (490009/1000000)⟩⟩, ⟨.polynomial 35, [50, 47, 11], ⟨areaIndex (2,3,7), true, (336109/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,3,7), true, (336109/1000000)⟩, ⟨areaIndex (2,3,7), false, (490009/1000000)⟩, ⟨areaIndex (3,5,6), false, (58979/125000)⟩, ⟨areaIndex (0,3,8), true, (61183/200000)⟩, ⟨areaIndex (0,3,7), true, (72259/200000)⟩, ⟨areaIndex (0,6,7), true, (68457/500000)⟩, ⟨areaIndex (0,1,7), true, (6787/40000)⟩, ⟨areaIndex (3,4,7), true, (142659/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 38, [122, 12, 114], ⟨areaIndex (3,5,6), true, (317381/1000000)⟩⟩, ⟨.polynomial 39, [115, 16, 48], ⟨areaIndex (5,6,8), true, (342047/1000000)⟩⟩, ⟨.polynomial 41, [24, 4], ⟨areaIndex (3,4,5), true, (153311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [114, 2, 49, 150, 114], ⟨areaIndex (0,5,6), false, (92907/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [115, 3, 50, 151, 158, 145], ⟨areaIndex (2,3,6), true, (21501/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [116, 4, 51, 152, 8, 24], ⟨areaIndex (3,6,8), true, (24933/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [116, 0, 148, 153, 149, 13, 47], ⟨areaIndex (4,6,7), true, (53033/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [116, 126, 24, 150, 159, 142, 27], ⟨areaIndex (2,6,7), true, (52247/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,6,7), true, (52247/500000)⟩, ⟨areaIndex (4,6,7), true, (53033/500000)⟩, ⟨areaIndex (3,6,8), true, (24933/200000)⟩, ⟨areaIndex (2,3,6), true, (21501/200000)⟩, ⟨areaIndex (0,5,6), false, (92907/200000)⟩, ⟨areaIndex (3,4,5), true, (153311/1000000)⟩, ⟨areaIndex (5,6,8), true, (342047/1000000)⟩, ⟨areaIndex (3,5,6), true, (317381/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [117, 127, 25, 151, 159, 31, 140], ⟨areaIndex (2,7,8), true, (36413/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [118, 128, 26, 152, 151, 51, 7], ⟨areaIndex (6,7,8), true, (154743/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [118, 127, 16, 153, 13, 135, 28], ⟨areaIndex (3,7,8), true, (2731/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [117, 21, 146, 6, 43, 15, 154], ⟨areaIndex (0,6,7), true, (147307/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [117, 11, 32, 7, 35, 137, 130], ⟨areaIndex (4,6,8), true, (5267/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [118, 135, 29, 13, 167, 124], ⟨areaIndex (0,3,7), false, (279551/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [119, 136, 30, 14, 152, 115], ⟨areaIndex (2,7,8), false, (103159/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [120, 137, 31, 15, 38, 140, 133], ⟨areaIndex (4,7,8), true, (127483/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,7,8), true, (127483/1000000)⟩, ⟨areaIndex (2,7,8), false, (103159/200000)⟩, ⟨areaIndex (0,3,7), false, (279551/500000)⟩, ⟨areaIndex (4,6,8), true, (5267/25000)⟩, ⟨areaIndex (0,6,7), true, (147307/1000000)⟩, ⟨areaIndex (3,7,8), true, (2731/20000)⟩, ⟨areaIndex (6,7,8), true, (154743/1000000)⟩, ⟨areaIndex (2,7,8), true, (36413/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,5, true⟩, [17, 28, 8, 11, 107, 165, 33], ⟨areaIndex (0,5,6), true, (297433/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [18, 29, 9, 12, 158, 33], ⟨areaIndex (2,5,6), true, (92461/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [119, 16, 147, 0, 123, 37], ⟨areaIndex (3,5,6), false, (468599/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [120, 17, 148, 1, 120], ⟨areaIndex (5,6,8), false, (544887/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 3,4, true⟩, [5, 10, 149, 12, 126, 51, 145], ⟨areaIndex (3,4,6), false, (226847/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [2, 135, 33, 143, 170, 4], ⟨areaIndex (0,5,7), true, (196763/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [3, 136, 34, 144, 163, 4], ⟨areaIndex (2,5,7), true, (87217/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [3, 13, 38, 137, 114, 175, 174], ⟨areaIndex (0,2,7), true, (30457/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,7), true, (30457/200000)⟩, ⟨areaIndex (2,5,7), true, (87217/500000)⟩, ⟨areaIndex (0,5,7), true, (196763/1000000)⟩, ⟨areaIndex (3,4,6), false, (226847/500000)⟩, ⟨areaIndex (5,6,8), false, (544887/1000000)⟩, ⟨areaIndex (3,5,6), false, (468599/1000000)⟩, ⟨areaIndex (2,5,6), true, (92461/500000)⟩, ⟨areaIndex (0,5,6), true, (297433/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 3,4, true⟩, [4, 14, 39, 138, 123, 3, 149], ⟨areaIndex (3,4,7), false, (183557/500000)⟩⟩, ⟨.polynomial 0, [172, 8, 24], ⟨areaIndex (0,3,5), true, (353907/500000)⟩⟩, ⟨.polynomial 43, [173, 168, 20], ⟨areaIndex (0,3,8), true, (62133/200000)⟩⟩, ⟨.polynomial 45, [5, 38, 42], ⟨areaIndex (0,5,8), true, (134233/250000)⟩⟩, ⟨.polynomial 1, [133, 23, 10], ⟨areaIndex (3,5,6), false, (4589/10000)⟩⟩, ⟨.polynomial 2, [134, 6, 151], ⟨areaIndex (2,3,7), false, (483893/1000000)⟩⟩, ⟨.polynomial 46, [38, 7, 149], ⟨areaIndex (2,4,5), true, (397851/1000000)⟩⟩, ⟨.polynomial 47, [166, 160, 18], ⟨areaIndex (2,4,8), true, (9917/25000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,4,8), true, (9917/25000)⟩, ⟨areaIndex (2,4,5), true, (397851/1000000)⟩, ⟨areaIndex (2,3,7), false, (483893/1000000)⟩, ⟨areaIndex (3,5,6), false, (4589/10000)⟩, ⟨areaIndex (0,5,8), true, (134233/250000)⟩, ⟨areaIndex (0,3,8), true, (62133/200000)⟩, ⟨areaIndex (0,3,5), true, (353907/500000)⟩, ⟨areaIndex (3,4,7), false, (183557/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 48, [151, 25, 146], ⟨areaIndex (4,5,6), true, (146033/500000)⟩⟩, ⟨.polynomial 49, [147, 48, 23], ⟨areaIndex (5,6,8), true, (181253/500000)⟩⟩, ⟨.polynomial 50, [175, 26, 29, 11, 4], ⟨areaIndex (2,5,6), true, (94309/500000)⟩⟩, ⟨.polynomial 8, [9, 160, 8, 32, 147], ⟨areaIndex (3,5,8), true, (137627/1000000)⟩⟩, ⟨.polynomial 12, [10, 150, 19, 158, 7], ⟨areaIndex (0,5,7), true, (203721/1000000)⟩⟩, ⟨.polynomial 13, [178, 151, 2, 159, 8], ⟨areaIndex (2,5,7), true, (17887/100000)⟩⟩, ⟨.polynomial 16, [185, 4, 180, 37, 34], ⟨areaIndex (3,6,8), true, (136113/1000000)⟩⟩, ⟨.polynomial 58, [1, 28, 30, 161, 9], ⟨areaIndex (5,7,8), true, (60229/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (5,7,8), true, (60229/500000)⟩, ⟨areaIndex (3,6,8), true, (136113/1000000)⟩, ⟨areaIndex (2,5,7), true, (17887/100000)⟩, ⟨areaIndex (0,5,7), true, (203721/1000000)⟩, ⟨areaIndex (3,5,8), true, (137627/1000000)⟩, ⟨areaIndex (2,5,6), true, (94309/500000)⟩, ⟨areaIndex (5,6,8), true, (181253/500000)⟩, ⟨areaIndex (4,5,6), true, (146033/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 52, [9, 13, 158, 194, 8, 14, 141], ⟨areaIndex (0,3,4), true, (501967/1000000)⟩⟩, ⟨.polynomial 20, [40, 184, 155, 0, 163, 50, 150], ⟨areaIndex (3,6,7), true, (28537/200000)⟩⟩, ⟨.polynomial 21, [160, 18, 174, 185, 10, 5, 145], ⟨areaIndex (0,7,8), true, (30211/125000)⟩⟩, ⟨.polynomial 53, [12, 4, 161, 38, 11, 42, 144], ⟨areaIndex (3,4,6), true, (3609/15625)⟩⟩, ⟨.polynomial 54, [135, 31, 16, 179, 195, 11, 145], ⟨areaIndex (0,4,6), true, (52091/250000)⟩⟩, ⟨.polynomial 26, [136, 29, 177, 188, 196, 164, 152], ⟨areaIndex (2,4,7), true, (13153/100000)⟩⟩, ⟨.polynomial 55, [20, 30, 10, 189, 19, 165, 153], ⟨areaIndex (3,4,7), true, (75637/500000)⟩⟩, ⟨.polynomial 57, [194, 35, 5], ⟨areaIndex (0,3,7), true, (23937/62500)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,7), true, (23937/62500)⟩, ⟨areaIndex (3,4,7), true, (75637/500000)⟩, ⟨areaIndex (2,4,7), true, (13153/100000)⟩, ⟨areaIndex (0,4,6), true, (52091/250000)⟩, ⟨areaIndex (3,4,6), true, (3609/15625)⟩, ⟨areaIndex (0,7,8), true, (30211/125000)⟩, ⟨areaIndex (3,6,7), true, (28537/200000)⟩, ⟨areaIndex (0,3,4), true, (501967/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [195, 190, 9], ⟨areaIndex (0,3,8), true, (322113/1000000)⟩⟩, ⟨.polynomial 33, [154, 44, 14], ⟨areaIndex (3,5,6), false, (113801/250000)⟩⟩, ⟨.polynomial 34, [155, 12, 172], ⟨areaIndex (2,3,7), false, (479457/1000000)⟩⟩, ⟨.polynomial 35, [46, 43, 9], ⟨areaIndex (2,3,7), true, (88671/250000)⟩⟩, ⟨.polynomial 38, [174, 10, 166], ⟨areaIndex (3,5,6), true, (65737/200000)⟩⟩, ⟨.polynomial 39, [167, 13, 43], ⟨areaIndex (5,6,8), true, (368201/1000000)⟩⟩, ⟨.polynomial 59, [5, 40], ⟨areaIndex (3,7,8), true, (36517/250000)⟩⟩, ⟨.polynomial 41, [22, 5], ⟨areaIndex (3,4,5), true, (32421/200000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,4,5), true, (32421/200000)⟩, ⟨areaIndex (3,7,8), true, (36517/250000)⟩, ⟨areaIndex (5,6,8), true, (368201/1000000)⟩, ⟨areaIndex (3,5,6), true, (65737/200000)⟩, ⟨areaIndex (2,3,7), true, (88671/250000)⟩, ⟨areaIndex (2,3,7), false, (479457/1000000)⟩, ⟨areaIndex (3,5,6), false, (113801/250000)⟩, ⟨areaIndex (0,3,8), true, (322113/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [167, 3, 39, 203, 167], ⟨areaIndex (0,5,6), false, (453231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [168, 4, 40, 204, 211, 198], ⟨areaIndex (2,3,6), true, (108707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [168, 19, 200, 205, 201, 11, 42], ⟨areaIndex (4,6,7), true, (6771/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [168, 178, 22, 202, 211, 194, 24], ⟨areaIndex (2,6,7), true, (4259/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [169, 179, 23, 203, 211, 28, 192], ⟨areaIndex (2,7,8), true, (373813/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [170, 180, 24, 204, 203, 48, 7], ⟨areaIndex (6,7,8), true, (168111/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [168, 18, 197, 4, 38, 14, 205], ⟨areaIndex (0,6,7), true, (77429/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [168, 10, 28, 5, 168], ⟨areaIndex (3,5,6), false, (227001/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,5,6), false, (227001/500000)⟩, ⟨areaIndex (0,6,7), true, (77429/500000)⟩, ⟨areaIndex (6,7,8), true, (168111/1000000)⟩, ⟨areaIndex (2,7,8), true, (373813/1000000)⟩, ⟨areaIndex (2,6,7), true, (4259/40000)⟩, ⟨areaIndex (4,6,7), true, (6771/62500)⟩, ⟨areaIndex (2,3,6), true, (108707/1000000)⟩, ⟨areaIndex (0,5,6), false, (453231/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [169, 11, 29, 6, 32, 189, 182], ⟨areaIndex (4,6,8), true, (225851/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [170, 187, 27, 13, 219, 176], ⟨areaIndex (0,3,7), false, (273407/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [171, 188, 28, 14, 204, 167], ⟨areaIndex (2,7,8), false, (502933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [172, 189, 29, 15, 35, 192, 185], ⟨areaIndex (4,7,8), true, (130589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,5, true⟩, [17, 26, 8, 10, 159, 42, 31], ⟨areaIndex (0,5,6), true, (38511/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [18, 27, 9, 11, 210, 31], ⟨areaIndex (2,5,6), true, (97337/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [171, 16, 199, 0, 171], ⟨areaIndex (5,6,8), false, (107027/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 3,4, true⟩, [4, 9, 200, 11, 177, 46, 196], ⟨areaIndex (3,4,6), false, (17793/40000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,4,6), false, (17793/40000)⟩, ⟨areaIndex (5,6,8), false, (107027/200000)⟩, ⟨areaIndex (2,5,6), true, (97337/500000)⟩, ⟨areaIndex (0,5,6), true, (38511/125000)⟩, ⟨areaIndex (4,7,8), true, (130589/1000000)⟩, ⟨areaIndex (2,7,8), false, (502933/1000000)⟩, ⟨areaIndex (0,3,7), false, (273407/500000)⟩, ⟨areaIndex (4,6,8), true, (225851/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 186, 30, 194, 46, 3], ⟨areaIndex (0,5,7), true, (104051/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [9, 187, 31, 195, 214, 3], ⟨areaIndex (2,5,7), true, (4551/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [10, 188, 32, 196, 18, 41], ⟨areaIndex (4,5,7), true, (46517/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [4, 13, 35, 189, 166, 227, 226], ⟨areaIndex (0,2,7), true, (38947/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,4, true⟩, [5, 14, 36, 190, 175, 4, 201], ⟨areaIndex (3,4,7), false, (181613/500000)⟩⟩, ⟨.polynomial 0, [224, 8, 24], ⟨areaIndex (0,3,5), true, (729773/1000000)⟩⟩, ⟨.polynomial 45, [5, 35, 38], ⟨areaIndex (0,5,8), true, (71281/125000)⟩⟩, ⟨.polynomial 1, [184, 21, 9], ⟨areaIndex (3,5,6), false, (223973/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,5,6), false, (223973/500000)⟩, ⟨areaIndex (0,5,8), true, (71281/125000)⟩, ⟨areaIndex (0,3,5), true, (729773/1000000)⟩, ⟨areaIndex (3,4,7), false, (181613/500000)⟩, ⟨areaIndex (0,2,7), true, (38947/250000)⟩, ⟨areaIndex (4,5,7), true, (46517/500000)⟩, ⟨areaIndex (2,5,7), true, (4551/25000)⟩, ⟨areaIndex (0,5,7), true, (104051/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 2, [185, 6, 202], ⟨areaIndex (2,3,7), false, (476287/1000000)⟩⟩, ⟨.polynomial 46, [35, 7, 6], ⟨areaIndex (2,4,5), true, (101651/250000)⟩⟩, ⟨.polynomial 47, [217, 211, 17], ⟨areaIndex (2,4,8), true, (411851/1000000)⟩⟩, ⟨.polynomial 48, [8, 24, 197], ⟨areaIndex (4,5,6), true, (29437/100000)⟩⟩, ⟨.polynomial 49, [198, 44, 22], ⟨areaIndex (5,6,8), true, (381569/1000000)⟩⟩, ⟨.polynomial 50, [226, 25, 27, 11, 4], ⟨areaIndex (2,5,6), true, (196693/1000000)⟩⟩, ⟨.polynomial 8, [8, 211, 37, 30, 198], ⟨areaIndex (3,5,8), true, (14567/100000)⟩⟩, ⟨.polynomial 12, [9, 201, 18, 209, 7], ⟨areaIndex (0,5,7), true, (107737/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,5,7), true, (107737/500000)⟩, ⟨areaIndex (3,5,8), true, (14567/100000)⟩, ⟨areaIndex (2,5,6), true, (196693/1000000)⟩, ⟨areaIndex (5,6,8), true, (381569/1000000)⟩, ⟨areaIndex (4,5,6), true, (29437/100000)⟩, ⟨areaIndex (2,4,8), true, (411851/1000000)⟩, ⟨areaIndex (2,4,5), true, (101651/250000)⟩, ⟨areaIndex (2,3,7), false, (476287/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 13, [229, 202, 2, 210, 8], ⟨areaIndex (2,5,7), true, (4623/25000)⟩⟩, ⟨.polynomial 60, [33, 203, 211, 5, 9], ⟨areaIndex (4,5,7), true, (9477/100000)⟩⟩, ⟨.polynomial 16, [237, 5, 232, 37, 33], ⟨areaIndex (3,6,8), true, (145739/1000000)⟩⟩, ⟨.polynomial 61, [5, 0, 220, 38, 20], ⟨areaIndex (2,3,6), true, (3459/31250)⟩⟩, ⟨.polynomial 58, [3, 37, 31, 214, 11], ⟨areaIndex (5,7,8), true, (64851/500000)⟩⟩, ⟨.polynomial 52, [11, 44, 211, 247, 10, 15, 194], ⟨areaIndex (0,3,4), true, (534971/1000000)⟩⟩, ⟨.polynomial 20, [41, 237, 208, 0, 216, 49, 203], ⟨areaIndex (3,6,7), true, (37769/250000)⟩⟩, ⟨.polynomial 53, [13, 4, 213, 3, 12, 42, 196], ⟨areaIndex (3,4,6), true, (4981/20000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,4,6), true, (4981/20000)⟩, ⟨areaIndex (3,6,7), true, (37769/250000)⟩, ⟨areaIndex (0,3,4), true, (534971/1000000)⟩, ⟨areaIndex (5,7,8), true, (64851/500000)⟩, ⟨areaIndex (2,3,6), true, (3459/31250)⟩, ⟨areaIndex (3,6,8), true, (145739/1000000)⟩, ⟨areaIndex (4,5,7), true, (9477/100000)⟩, ⟨areaIndex (2,5,7), true, (4623/25000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 54, [187, 31, 17, 231, 247, 12, 197], ⟨areaIndex (0,4,6), true, (108207/500000)⟩⟩, ⟨.polynomial 26, [188, 29, 229, 240, 248, 7, 204], ⟨areaIndex (2,4,7), true, (132773/1000000)⟩⟩, ⟨.polynomial 55, [20, 30, 11, 241, 49, 8, 205], ⟨areaIndex (3,4,7), true, (31963/200000)⟩⟩, ⟨.polynomial 62, [33, 242, 22], ⟨areaIndex (0,3,4), false, (10213/12500)⟩⟩, ⟨.polynomial 57, [247, 37, 5], ⟨areaIndex (0,3,7), true, (199467/500000)⟩⟩, ⟨.polynomial 30, [248, 243, 10], ⟨areaIndex (0,3,8), true, (331739/1000000)⟩⟩, ⟨.polynomial 33, [207, 10, 16], ⟨areaIndex (3,5,6), false, (221973/500000)⟩⟩, ⟨.polynomial 34, [208, 14, 225], ⟨areaIndex (2,3,7), false, (473407/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,3,7), false, (473407/1000000)⟩, ⟨areaIndex (3,5,6), false, (221973/500000)⟩, ⟨areaIndex (0,3,8), true, (331739/1000000)⟩, ⟨areaIndex (0,3,7), true, (199467/500000)⟩, ⟨areaIndex (0,3,4), false, (10213/12500)⟩, ⟨areaIndex (3,4,7), true, (31963/200000)⟩, ⟨areaIndex (2,4,7), true, (132773/1000000)⟩, ⟨areaIndex (0,4,6), true, (108207/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [12, 44, 9], ⟨areaIndex (2,3,7), true, (368239/1000000)⟩⟩, ⟨.polynomial 38, [227, 10, 219], ⟨areaIndex (3,5,6), true, (84269/250000)⟩⟩, ⟨.polynomial 63, [16, 47, 220], ⟨areaIndex (4,5,6), true, (148053/500000)⟩⟩, ⟨.polynomial 39, [221, 14, 45], ⟨areaIndex (5,6,8), true, (390813/1000000)⟩⟩, ⟨.polynomial 59, [6, 42], ⟨areaIndex (3,7,8), true, (154417/1000000)⟩⟩, ⟨.polynomial 41, [2, 6], ⟨areaIndex (3,4,5), true, (83803/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [221, 4, 41, 257, 221], ⟨areaIndex (0,5,6), false, (11121/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [221, 20, 253, 258, 254, 12, 43], ⟨areaIndex (4,6,7), true, (55131/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,6,7), true, (55131/500000)⟩, ⟨areaIndex (0,5,6), false, (11121/25000)⟩, ⟨areaIndex (3,4,5), true, (83803/500000)⟩, ⟨areaIndex (3,7,8), true, (154417/1000000)⟩, ⟨areaIndex (5,6,8), true, (390813/1000000)⟩, ⟨areaIndex (4,5,6), true, (148053/500000)⟩, ⟨areaIndex (3,5,6), true, (84269/250000)⟩, ⟨areaIndex (2,3,7), true, (368239/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [221, 22, 24, 255, 264, 247, 26], ⟨areaIndex (2,6,7), true, (107613/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [222, 23, 25, 256, 264, 30, 245], ⟨areaIndex (2,7,8), true, (190431/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [223, 24, 26, 257, 256, 49, 6], ⟨areaIndex (6,7,8), true, (44587/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [221, 19, 250, 23, 39, 14, 258], ⟨areaIndex (0,6,7), true, (160071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [221, 10, 30, 24, 33, 241, 234], ⟨areaIndex (4,6,8), true, (236049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [222, 239, 28, 12, 271, 228], ⟨areaIndex (0,3,7), false, (539769/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [223, 240, 29, 13, 256, 219], ⟨areaIndex (2,7,8), false, (247779/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [224, 241, 30, 14, 36, 244, 237], ⟨areaIndex (4,7,8), true, (132467/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (4,7,8), true, (132467/1000000)⟩, ⟨areaIndex (2,7,8), false, (247779/500000)⟩, ⟨areaIndex (0,3,7), false, (539769/1000000)⟩, ⟨areaIndex (4,6,8), true, (236049/1000000)⟩, ⟨areaIndex (0,6,7), true, (160071/1000000)⟩, ⟨areaIndex (6,7,8), true, (44587/250000)⟩, ⟨areaIndex (2,7,8), true, (190431/500000)⟩, ⟨areaIndex (2,6,7), true, (107613/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,5, true⟩, [16, 25, 7, 28, 211, 42, 32], ⟨areaIndex (0,5,6), true, (3983/12500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [17, 26, 8, 29, 262, 32], ⟨areaIndex (2,5,6), true, (200993/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [223, 14, 251, 0, 223], ⟨areaIndex (5,6,8), false, (33051/62500)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 3,7, true⟩, [4, 8, 252, 10, 19, 14], ⟨areaIndex (3,6,7), false, (248229/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [21, 238, 29, 246, 22, 231, 266], ⟨areaIndex (0,7,8), false, (417737/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [22, 239, 30, 247, 266, 3], ⟨areaIndex (2,5,7), true, (187487/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [23, 240, 31, 248, 16, 19], ⟨areaIndex (4,5,7), true, (4857/50000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [4, 12, 34, 241, 218, 279, 278], ⟨areaIndex (0,2,7), true, (31683/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,2,7), true, (31683/200000)⟩, ⟨areaIndex (4,5,7), true, (4857/50000)⟩, ⟨areaIndex (2,5,7), true, (187487/1000000)⟩, ⟨areaIndex (0,7,8), false, (417737/1000000)⟩, ⟨areaIndex (3,6,7), false, (248229/1000000)⟩, ⟨areaIndex (5,6,8), false, (33051/62500)⟩, ⟨areaIndex (2,5,6), true, (200993/1000000)⟩, ⟨areaIndex (0,5,6), true, (3983/12500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 0, [275, 7, 22], ⟨areaIndex (0,3,5), true, (187179/250000)⟩⟩, ⟨.polynomial 64, [276, 13, 34], ⟨areaIndex (0,3,7), true, (404147/1000000)⟩⟩, ⟨.polynomial 1, [235, 38, 8], ⟨areaIndex (3,5,6), false, (219823/500000)⟩⟩, ⟨.polynomial 2, [236, 5, 253], ⟨areaIndex (2,3,7), false, (11771/25000)⟩⟩, ⟨.polynomial 46, [34, 6, 5], ⟨areaIndex (2,4,5), true, (2087/5000)⟩⟩, ⟨.polynomial 47, [268, 262, 16], ⟨areaIndex (2,4,8), true, (422049/1000000)⟩⟩, ⟨.polynomial 65, [8, 20, 41], ⟨areaIndex (2,5,8), true, (698051/1000000)⟩⟩, ⟨.polynomial 49, [249, 42, 20], ⟨areaIndex (5,6,8), true, (8021/20000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (5,6,8), true, (8021/20000)⟩, ⟨areaIndex (2,5,8), true, (698051/1000000)⟩, ⟨areaIndex (2,4,8), true, (422049/1000000)⟩, ⟨areaIndex (2,4,5), true, (2087/5000)⟩, ⟨areaIndex (2,3,7), false, (11771/25000)⟩, ⟨areaIndex (3,5,6), false, (219823/500000)⟩, ⟨areaIndex (0,3,7), true, (404147/1000000)⟩, ⟨areaIndex (0,3,5), true, (187179/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 4, [289, 1, 287, 269, 236], ⟨areaIndex (0,2,5), true, (190421/1000000)⟩⟩, ⟨.polynomial 50, [278, 24, 45, 11, 5], ⟨areaIndex (2,5,6), true, (202693/1000000)⟩⟩, ⟨.polynomial 8, [9, 263, 36, 28, 38], ⟨areaIndex (3,5,8), true, (6131/40000)⟩⟩, ⟨.polynomial 12, [10, 253, 18, 261, 8], ⟨areaIndex (0,5,7), true, (225781/1000000)⟩⟩, ⟨.polynomial 13, [281, 254, 2, 262, 9], ⟨areaIndex (2,5,7), true, (2371/12500)⟩⟩, ⟨.polynomial 16, [288, 5, 283, 35, 30], ⟨areaIndex (3,6,8), true, (30863/200000)⟩⟩, ⟨.polynomial 61, [4, 0, 271, 36, 19], ⟨areaIndex (2,3,6), true, (29607/250000)⟩⟩, ⟨.polynomial 66, [13, 23, 286, 34, 18], ⟨areaIndex (3,4,7), true, (32507/200000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,4,7), true, (32507/200000)⟩, ⟨areaIndex (2,3,6), true, (29607/250000)⟩, ⟨areaIndex (3,6,8), true, (30863/200000)⟩, ⟨areaIndex (2,5,7), true, (2371/12500)⟩, ⟨areaIndex (0,5,7), true, (225781/1000000)⟩, ⟨areaIndex (3,5,8), true, (6131/40000)⟩, ⟨areaIndex (2,5,6), true, (202693/1000000)⟩, ⟨areaIndex (0,2,5), true, (190421/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 58, [3, 35, 30, 266, 12], ⟨areaIndex (5,7,8), true, (27487/200000)⟩⟩, ⟨.polynomial 67, [1, 259, 267, 33, 21], ⟨areaIndex (4,5,7), true, (25551/250000)⟩⟩, ⟨.polynomial 52, [13, 44, 264, 300, 12, 17, 247], ⟨areaIndex (0,3,4), true, (281421/500000)⟩⟩, ⟨.polynomial 20, [41, 290, 261, 0, 269, 50, 256], ⟨areaIndex (3,6,7), true, (157321/1000000)⟩⟩, ⟨.polynomial 21, [266, 20, 13, 291, 14, 8, 23], ⟨areaIndex (2,4,5), true, (13087/31250)⟩⟩, ⟨.polynomial 68, [20, 36, 43, 21, 296, 8, 17], ⟨areaIndex (0,5,6), true, (160999/500000)⟩⟩, ⟨.polynomial 53, [1, 8, 268, 7, 16, 44, 251], ⟨areaIndex (3,4,6), true, (10593/40000)⟩⟩, ⟨.polynomial 55, [22, 31, 12, 294, 49, 5, 258], ⟨areaIndex (3,4,7), true, (168949/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,4,7), true, (168949/1000000)⟩, ⟨areaIndex (3,4,6), true, (10593/40000)⟩, ⟨areaIndex (0,5,6), true, (160999/500000)⟩, ⟨areaIndex (2,4,5), true, (13087/31250)⟩, ⟨areaIndex (3,6,7), true, (157321/1000000)⟩, ⟨areaIndex (0,3,4), true, (281421/500000)⟩, ⟨areaIndex (4,5,7), true, (25551/250000)⟩, ⟨areaIndex (5,7,8), true, (27487/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 69, [299, 2, 46], ⟨areaIndex (0,3,5), true, (376037/500000)⟩⟩, ⟨.polynomial 57, [300, 37, 5], ⟨areaIndex (0,3,7), true, (51299/125000)⟩⟩, ⟨.polynomial 30, [301, 296, 12], ⟨areaIndex (0,3,8), true, (68063/200000)⟩⟩, ⟨.polynomial 33, [260, 12, 17], ⟨areaIndex (3,5,6), false, (215103/500000)⟩⟩, ⟨.polynomial 34, [261, 15, 278], ⟨areaIndex (2,3,7), false, (468647/1000000)⟩⟩, ⟨.polynomial 35, [14, 44, 9], ⟨areaIndex (2,3,7), true, (191681/500000)⟩⟩, ⟨.polynomial 70, [17, 44, 13], ⟨areaIndex (2,5,8), true, (707977/1000000)⟩⟩, ⟨.polynomial 38, [281, 11, 273], ⟨areaIndex (3,5,6), true, (343321/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,5,6), true, (343321/1000000)⟩, ⟨areaIndex (2,5,8), true, (707977/1000000)⟩, ⟨areaIndex (2,3,7), true, (191681/500000)⟩, ⟨areaIndex (2,3,7), false, (468647/1000000)⟩, ⟨areaIndex (3,5,6), false, (215103/500000)⟩, ⟨areaIndex (0,3,8), true, (68063/200000)⟩, ⟨areaIndex (0,3,7), true, (51299/125000)⟩, ⟨areaIndex (0,3,5), true, (376037/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 39, [274, 15, 45], ⟨areaIndex (5,6,8), true, (408783/1000000)⟩⟩, ⟨.polynomial 59, [6, 43], ⟨areaIndex (3,7,8), true, (160753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [273, 2, 12, 309, 273], ⟨areaIndex (0,5,6), false, (87719/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [273, 21, 305, 310, 306, 11, 43], ⟨areaIndex (4,6,7), true, (112083/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [273, 18, 24, 307, 316, 299, 26], ⟨areaIndex (2,6,7), true, (54229/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [274, 19, 25, 308, 316, 31, 6], ⟨areaIndex (2,7,8), true, (97099/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [275, 20, 26, 309, 308, 49, 5], ⟨areaIndex (6,7,8), true, (46611/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [273, 16, 302, 24, 39, 13, 310], ⟨areaIndex (0,6,7), true, (164257/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,6,7), true, (164257/1000000)⟩, ⟨areaIndex (6,7,8), true, (46611/250000)⟩, ⟨areaIndex (2,7,8), true, (97099/250000)⟩, ⟨areaIndex (2,6,7), true, (54229/500000)⟩, ⟨areaIndex (4,6,7), true, (112083/1000000)⟩, ⟨areaIndex (0,5,6), false, (87719/200000)⟩, ⟨areaIndex (3,7,8), true, (160753/1000000)⟩, ⟨areaIndex (5,6,8), true, (408783/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [273, 8, 30, 25, 34, 293, 286], ⟨areaIndex (4,6,8), true, (243359/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [274, 291, 28, 11, 323, 280], ⟨areaIndex (0,3,7), false, (267113/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,5, false⟩, [275, 292, 29, 12, 275], ⟨areaIndex (2,5,7), false, (54993/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [276, 293, 30, 13, 37, 296, 289], ⟨areaIndex (4,7,8), true, (13373/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,5, true⟩, [15, 24, 7, 29, 35, 19, 32], ⟨areaIndex (0,5,6), true, (164669/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [16, 25, 8, 30, 314, 32], ⟨areaIndex (2,5,6), true, (208543/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [275, 13, 303, 0, 275], ⟨areaIndex (5,6,8), false, (260633/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [19, 289, 27, 297, 20, 282, 317], ⟨areaIndex (0,7,8), false, (100343/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,7,8), false, (100343/250000)⟩, ⟨areaIndex (5,6,8), false, (260633/500000)⟩, ⟨areaIndex (2,5,6), true, (208543/1000000)⟩, ⟨areaIndex (0,5,6), true, (164669/500000)⟩, ⟨areaIndex (4,7,8), true, (13373/100000)⟩, ⟨areaIndex (2,5,7), false, (54993/200000)⟩, ⟨areaIndex (0,3,7), false, (267113/500000)⟩, ⟨areaIndex (4,6,8), true, (243359/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [20, 290, 28, 298, 317, 2], ⟨areaIndex (2,5,7), true, (195107/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [2, 10, 32, 291, 40, 329, 328], ⟨areaIndex (0,2,7), true, (161029/1000000)⟩⟩, ⟨.polynomial 0, [325, 5, 18], ⟨areaIndex (0,3,5), true, (765659/1000000)⟩⟩, ⟨.polynomial 64, [326, 11, 31], ⟨areaIndex (0,3,7), true, (207289/500000)⟩⟩, ⟨.polynomial 1, [285, 37, 6], ⟨areaIndex (3,5,6), false, (106089/250000)⟩⟩, ⟨.polynomial 2, [286, 4, 303], ⟨areaIndex (2,3,7), false, (23161/50000)⟩⟩, ⟨.polynomial 71, [39, 17, 34], ⟨areaIndex (2,3,7), true, (384207/1000000)⟩⟩, ⟨.polynomial 71, [1, 18, 35], ⟨areaIndex (2,3,6), false, (197441/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,3,6), false, (197441/1000000)⟩, ⟨areaIndex (2,3,7), true, (384207/1000000)⟩, ⟨areaIndex (2,3,7), false, (23161/50000)⟩, ⟨areaIndex (3,5,6), false, (106089/250000)⟩, ⟨areaIndex (0,3,7), true, (207289/500000)⟩, ⟨areaIndex (0,3,5), true, (765659/1000000)⟩, ⟨areaIndex (0,2,7), true, (161029/1000000)⟩, ⟨areaIndex (2,5,7), true, (195107/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 71, [2, 41, 19], ⟨areaIndex (3,6,7), false, (118167/500000)⟩⟩, ⟨.polynomial 47, [320, 314, 16], ⟨areaIndex (2,4,8), true, (429359/1000000)⟩⟩, ⟨.polynomial 65, [9, 20, 41], ⟨areaIndex (2,5,8), true, (360469/500000)⟩⟩, ⟨.polynomial 49, [301, 42, 20], ⟨areaIndex (5,6,8), true, (416879/1000000)⟩⟩, ⟨.polynomial 4, [341, 1, 339, 321, 288], ⟨areaIndex (0,2,5), true, (96479/500000)⟩⟩, ⟨.polynomial 50, [330, 24, 46, 12, 7], ⟨areaIndex (2,5,6), true, (106187/500000)⟩⟩, ⟨.polynomial 7, [301, 6, 337, 331, 30], ⟨areaIndex (0,2,3), false, (78791/250000)⟩⟩, ⟨.polynomial 72, [36, 332, 0, 288, 302], ⟨areaIndex (2,3,8), true, (10637/100000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,3,8), true, (10637/100000)⟩, ⟨areaIndex (0,2,3), false, (78791/250000)⟩, ⟨areaIndex (2,5,6), true, (106187/500000)⟩, ⟨areaIndex (0,2,5), true, (96479/500000)⟩, ⟨areaIndex (5,6,8), true, (416879/1000000)⟩, ⟨areaIndex (2,5,8), true, (360469/500000)⟩, ⟨areaIndex (2,4,8), true, (429359/1000000)⟩, ⟨areaIndex (3,6,7), false, (118167/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 12, [13, 306, 19, 314, 11], ⟨areaIndex (0,5,7), true, (119987/500000)⟩⟩, ⟨.polynomial 13, [334, 307, 3, 315, 12], ⟨areaIndex (2,5,7), true, (49659/250000)⟩⟩, ⟨.polynomial 73, [21, 323, 336, 4, 19], ⟨areaIndex (0,2,6), true, (96647/1000000)⟩⟩, ⟨.polynomial 16, [342, 7, 337, 35, 32], ⟨areaIndex (3,6,8), true, (161193/1000000)⟩⟩, ⟨.polynomial 61, [6, 0, 325, 36, 21], ⟨areaIndex (2,3,6), true, (5077/40000)⟩⟩, ⟨.polynomial 66, [17, 25, 340, 35, 21], ⟨areaIndex (3,4,7), true, (175377/1000000)⟩⟩, ⟨.polynomial 74, [15, 312, 33, 320, 27], ⟨areaIndex (3,6,7), true, (166631/1000000)⟩⟩, ⟨.polynomial 58, [5, 37, 33, 321, 17], ⟨areaIndex (5,7,8), true, (146911/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,7,8), true, (146911/1000000)⟩, ⟨areaIndex (3,6,7), true, (166631/1000000)⟩, ⟨areaIndex (3,4,7), true, (175377/1000000)⟩, ⟨areaIndex (2,3,6), true, (5077/40000)⟩, ⟨areaIndex (3,6,8), true, (161193/1000000)⟩, ⟨areaIndex (0,2,6), true, (96647/1000000)⟩, ⟨areaIndex (2,5,7), true, (49659/250000)⟩, ⟨areaIndex (0,5,7), true, (119987/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 18, [35, 0, 34, 314, 29], ⟨areaIndex (6,7,8), true, (189313/1000000)⟩⟩, ⟨.polynomial 67, [3, 315, 323, 37, 16], ⟨areaIndex (4,5,7), true, (56559/500000)⟩⟩, ⟨.polynomial 68, [23, 37, 42, 24, 349, 8, 20], ⟨areaIndex (0,5,6), true, (338499/1000000)⟩⟩, ⟨.polynomial 75, [8, 345, 332], ⟨areaIndex (0,2,8), true, (282647/1000000)⟩⟩, ⟨.polynomial 30, [351, 346, 8], ⟨areaIndex (0,3,8), true, (347193/1000000)⟩⟩, ⟨.polynomial 34, [310, 11, 327], ⟨areaIndex (2,3,7), false, (459691/1000000)⟩⟩, ⟨.polynomial 35, [9, 41, 7], ⟨areaIndex (2,3,7), true, (201007/500000)⟩⟩, ⟨.polynomial 70, [13, 41, 7], ⟨areaIndex (2,5,8), true, (733943/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,5,8), true, (733943/1000000)⟩, ⟨areaIndex (2,3,7), true, (201007/500000)⟩, ⟨areaIndex (2,3,7), false, (459691/1000000)⟩, ⟨areaIndex (0,3,8), true, (347193/1000000)⟩, ⟨areaIndex (0,2,8), true, (282647/1000000)⟩, ⟨areaIndex (0,5,6), true, (338499/1000000)⟩, ⟨areaIndex (4,5,7), true, (56559/500000)⟩, ⟨areaIndex (6,7,8), true, (189313/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 38, [330, 9, 322], ⟨areaIndex (3,5,6), true, (352631/1000000)⟩⟩, ⟨.polynomial 39, [323, 9, 8], ⟨areaIndex (5,6,8), true, (53653/125000)⟩⟩, ⟨.polynomial 59, [5, 40], ⟨areaIndex (3,7,8), true, (165883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [322, 2, 8, 358, 322], ⟨areaIndex (0,5,6), false, (85857/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [321, 10, 19, 355, 17, 347, 22], ⟨areaIndex (2,6,7), true, (6903/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [322, 11, 20, 356, 9, 27, 5], ⟨areaIndex (2,7,8), true, (399597/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [323, 12, 21, 357, 356, 45, 4], ⟨areaIndex (6,7,8), true, (9753/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,5, false⟩, [320, 6, 25, 18, 320], ⟨areaIndex (2,5,6), false, (271771/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,5,6), false, (271771/1000000)⟩, ⟨areaIndex (6,7,8), true, (9753/50000)⟩, ⟨areaIndex (2,7,8), true, (399597/1000000)⟩, ⟨areaIndex (2,6,7), true, (6903/62500)⟩, ⟨areaIndex (0,5,6), false, (85857/200000)⟩, ⟨areaIndex (3,7,8), true, (165883/1000000)⟩, ⟨areaIndex (5,6,8), true, (53653/125000)⟩, ⟨areaIndex (3,5,6), true, (352631/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [321, 338, 22, 9, 24, 317], ⟨areaIndex (2,7,8), false, (95061/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,5, true⟩, [322, 339, 23, 10, 322], ⟨areaIndex (3,5,7), false, (150677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [12, 19, 5, 21, 359, 24], ⟨areaIndex (2,5,6), true, (221589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,8, true⟩, [13, 20, 6, 22, 27, 2], ⟨areaIndex (2,6,8), false, (81629/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, true⟩, [14, 21, 7, 23, 325, 2], ⟨areaIndex (3,5,6), false, (101241/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [322, 11, 350, 2, 32, 17], ⟨areaIndex (0,2,6), true, (12241/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [323, 12, 351, 3, 323], ⟨areaIndex (5,6,8), false, (25411/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [2, 337, 24, 345, 364, 4], ⟨areaIndex (2,5,7), true, (42053/200000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,5,7), true, (42053/200000)⟩, ⟨areaIndex (5,6,8), false, (25411/50000)⟩, ⟨areaIndex (0,2,6), true, (12241/125000)⟩, ⟨areaIndex (3,5,6), false, (101241/250000)⟩, ⟨areaIndex (2,6,8), false, (81629/500000)⟩, ⟨areaIndex (2,5,6), true, (221589/1000000)⟩, ⟨areaIndex (3,5,7), false, (150677/1000000)⟩, ⟨areaIndex (2,7,8), false, (95061/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 2,8, true⟩, [3, 338, 25, 346, 32, 325, 4], ⟨areaIndex (2,7,8), false, (228979/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 6,8, true⟩, [4, 339, 26, 347, 29, 2], ⟨areaIndex (6,7,8), false, (237777/1000000)⟩⟩, ⟨.polynomial 76, [4, 368, 355], ⟨areaIndex (0,2,8), true, (35491/125000)⟩⟩, ⟨.polynomial 2, [20, 3, 349], ⟨areaIndex (2,3,5), true, (705279/1000000)⟩⟩, ⟨.polynomial 2, [333, 4, 350], ⟨areaIndex (2,3,7), false, (224031/500000)⟩⟩, ⟨.polynomial 71, [32, 16, 30], ⟨areaIndex (2,3,7), true, (101001/250000)⟩⟩, ⟨.polynomial 71, [1, 33, 17], ⟨areaIndex (3,6,7), false, (210689/1000000)⟩⟩, ⟨.polynomial 65, [7, 17, 31], ⟨areaIndex (2,5,8), true, (756773/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,5,8), true, (756773/1000000)⟩, ⟨areaIndex (3,6,7), false, (210689/1000000)⟩, ⟨areaIndex (2,3,7), true, (101001/250000)⟩, ⟨areaIndex (2,3,7), false, (224031/500000)⟩, ⟨areaIndex (2,3,5), true, (705279/1000000)⟩, ⟨areaIndex (0,2,8), true, (35491/125000)⟩, ⟨areaIndex (6,7,8), false, (237777/1000000)⟩, ⟨areaIndex (2,7,8), false, (228979/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 49, [346, 32, 17], ⟨areaIndex (5,6,8), true, (434971/1000000)⟩⟩, ⟨.polynomial 4, [386, 1, 6, 366, 333], ⟨areaIndex (0,2,5), true, (99463/500000)⟩⟩, ⟨.polynomial 77, [0, 20, 7, 10, 335], ⟨areaIndex (0,2,7), true, (42291/250000)⟩⟩, ⟨.polynomial 78, [0, 364, 8, 22, 10], ⟨areaIndex (0,2,6), true, (102829/1000000)⟩⟩, ⟨.polynomial 50, [8, 23, 39, 12, 7], ⟨areaIndex (2,5,6), true, (46683/200000)⟩⟩, ⟨.polynomial 79, [1, 28, 384, 0, 25], ⟨areaIndex (2,3,6), true, (67517/500000)⟩⟩, ⟨.polynomial 16, [385, 5, 380, 29, 26], ⟨areaIndex (3,6,8), true, (273/1600)⟩⟩, ⟨.polynomial 80, [1, 353, 26, 30, 23], ⟨areaIndex (3,6,7), true, (94759/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,6,7), true, (94759/500000)⟩, ⟨areaIndex (3,6,8), true, (273/1600)⟩, ⟨areaIndex (2,3,6), true, (67517/500000)⟩, ⟨areaIndex (2,5,6), true, (46683/200000)⟩, ⟨areaIndex (0,2,6), true, (102829/1000000)⟩, ⟨areaIndex (0,2,7), true, (42291/250000)⟩, ⟨areaIndex (0,2,5), true, (99463/500000)⟩, ⟨areaIndex (5,6,8), true, (434971/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 81, [27, 1, 369, 0, 14], ⟨areaIndex (2,3,6), true, (7669/50000)⟩⟩, ⟨.polynomial 74, [11, 355, 28, 363, 10], ⟨areaIndex (2,5,7), true, (227083/1000000)⟩⟩, ⟨.polynomial 58, [0, 31, 28, 364, 13], ⟨areaIndex (5,7,8), true, (167011/1000000)⟩⟩, ⟨.polynomial 18, [30, 0, 29, 357, 17], ⟨areaIndex (2,5,7), true, (58467/250000)⟩⟩, ⟨.polynomial 34, [349, 0, 366], ⟨areaIndex (2,3,7), false, (424459/1000000)⟩⟩, ⟨.polynomial 35, [0, 32, 5], ⟨areaIndex (2,3,6), false, (124493/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,3,6), false, (124493/1000000)⟩, ⟨areaIndex (2,3,7), false, (424459/1000000)⟩, ⟨areaIndex (2,5,7), true, (58467/250000)⟩, ⟨areaIndex (5,7,8), true, (167011/1000000)⟩, ⟨areaIndex (2,5,7), true, (227083/1000000)⟩, ⟨areaIndex (2,3,6), true, (7669/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAEQ hAPR hBPR hCFQ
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
  exact false_of_endpoints (index := areaIndex (2,3,6))
    (l := 5) (u := 0) (low := (7669/50000)) (high := (124493/1000000))
    hstate42 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRppmpp.bounds_hold p hc hEHQ hACP hAEP hAEQ hAPR
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAEQ hAPR hBPR hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rppmppmp
