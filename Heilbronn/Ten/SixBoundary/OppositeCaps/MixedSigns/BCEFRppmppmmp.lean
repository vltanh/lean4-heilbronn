module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEFBoundsRppmpp

/-! The scalar contradiction of the BC/EF route Rppmppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rppmppmmp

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

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,5,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf14 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb15 := (Bracket.fact (7,8,2) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb16 := (Bracket.fact (6,5,3) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (6,9,2) true) :: tb16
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

def seeds : List Endpoint := [⟨areaIndex (4,5,8), false, (95362143163/250000000000)⟩, ⟨areaIndex (4,5,1), false, (468909/1000000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,8), false, (24975095029/55000000000)⟩, ⟨areaIndex (3,4,8), false, (161291466167/500000000000)⟩, ⟨areaIndex (3,4,1), false, (109435233687/125000000000)⟩, ⟨areaIndex (3,4,5), false, (116142108813/250000000000)⟩, ⟨areaIndex (2,1,8), false, (461485435261/550000000000)⟩, ⟨areaIndex (2,5,8), false, (3291235917/4000000000)⟩, ⟨areaIndex (2,4,5), false, (132002001137/200000000000)⟩, ⟨areaIndex (2,3,8), false, (23784758839/55000000000)⟩, ⟨areaIndex (2,3,7), false, (588008796029/1000000000000)⟩, ⟨areaIndex (2,3,1), false, (32916387197/50000000000)⟩, ⟨areaIndex (2,3,5), false, (751327/1000000)⟩, ⟨areaIndex (2,3,4), false, (164337003383/250000000000)⟩, ⟨areaIndex (0,5,8), false, (43604685521/50000000000)⟩, ⟨areaIndex (0,4,5), false, (329957932103/500000000000)⟩, ⟨areaIndex (0,3,1), false, (4114511219/6250000000)⟩, ⟨areaIndex (0,3,5), false, (218729/250000)⟩, ⟨areaIndex (0,3,4), false, (103045225049/125000000000)⟩, ⟨areaIndex (0,2,8), false, (142802822291/275000000000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (69005065329/275000000000)⟩, ⟨areaIndex (5,1,6), true, (28467926487/125000000000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (26769296433/50000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (531091/1000000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (347/500)⟩, ⟨areaIndex (2,5,1), true, (67997998863/200000000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (531091/1000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (274788011131/500000000000)⟩, ⟨areaIndex (0,3,4), true, (354338798861/1000000000000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (95362143163/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((95362143163/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (468909/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((468909/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (24975095029/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((24975095029/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (161291466167/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((161291466167/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (109435233687/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((109435233687/125000000000))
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
    cap_seed hs (2,4,5) true (132002001137/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((132002001137/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (23784758839/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((23784758839/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (588008796029/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((588008796029/1000000000000))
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
    cap_seed hs (0,4,5) true (329957932103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((329957932103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (4114511219/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((4114511219/6250000000))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (69005065329/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-69005065329/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (28467926487/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-28467926487/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (67997998863/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-67997998863/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (531091/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-531091/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (274788011131/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-274788011131/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 6 3 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 5 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 4 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 3 5 8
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
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (8,2,0,7,4) false (529/400)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨2,0,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨2,5,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 0 7 2 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 2 8 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 2 8 3 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨2,0,1,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 2 8 3 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,2,3,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 5 8 2 3 4 7
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.six 2 8 3 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,2,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C92

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 8 2 0 7 4 false (66/125) (159/500) (38/125) (529/400) (by decide +kernel) (by norm_num)
      (square_floor hs (8,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,7) false (159/500) (50670656003/500000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,0,7) false (50670656003/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 0 7 true
              [(-1,[1, 9]), (-1,[0, 8]), (1,[0, 1])] ((-50670656003/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (0,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    signed_clause hs C79.terms (by
      have h := p.upper_area.1
      norm_num [C79.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 38, 32], ⟨areaIndex (3,4,7), false, (278569/1000000)⟩⟩, ⟨.polynomial 1, [4, 39, 22], ⟨areaIndex (3,7,8), false, (268093/1000000)⟩⟩, ⟨.polynomial 2, [68, 49, 66, 52, 9], ⟨areaIndex (0,2,4), true, (103759/500000)⟩⟩, ⟨.polynomial 3, [69, 48, 67, 49, 10], ⟨areaIndex (0,2,5), true, (47493/250000)⟩⟩, ⟨.polynomial 4, [67, 40, 64, 45, 21], ⟨areaIndex (3,4,6), true, (125083/1000000)⟩⟩, ⟨.polynomial 5, [66, 42, 64, 44, 23], ⟨areaIndex (3,1,8), true, (259697/1000000)⟩⟩, ⟨.polynomial 6, [69, 34, 63, 47, 5], ⟨areaIndex (0,4,1), true, (295599/1000000)⟩⟩, ⟨.polynomial 7, [70, 33, 64, 47, 6], ⟨areaIndex (0,4,8), true, (149343/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,8), true, (149343/1000000)⟩, ⟨areaIndex (0,4,1), true, (295599/1000000)⟩, ⟨areaIndex (3,1,8), true, (259697/1000000)⟩, ⟨areaIndex (3,4,6), true, (125083/1000000)⟩, ⟨areaIndex (0,2,5), true, (47493/250000)⟩, ⟨areaIndex (0,2,4), true, (103759/500000)⟩, ⟨areaIndex (3,7,8), false, (268093/1000000)⟩, ⟨areaIndex (3,4,7), false, (278569/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 39, 66, 53, 17], ⟨areaIndex (0,5,8), true, (40017/125000)⟩⟩, ⟨.polynomial 9, [71, 30, 0, 47, 12], ⟨areaIndex (0,5,7), true, (4453/25000)⟩⟩, ⟨.polynomial 10, [63, 31, 55, 48, 13], ⟨areaIndex (2,5,7), true, (99637/500000)⟩⟩, ⟨.polynomial 11, [50, 32, 49, 35, 14], ⟨areaIndex (5,1,7), true, (2013/12500)⟩⟩, ⟨.polynomial 12, [73, 35, 68, 51, 14], ⟨areaIndex (0,5,1), true, (21953/200000)⟩⟩, ⟨.polynomial 13, [74, 62, 49, 10, 73, 63, 27], ⟨areaIndex (0,1,6), true, (4499/31250)⟩⟩, ⟨.polynomial 14, [52, 61, 35, 68, 51, 62, 23], ⟨areaIndex (3,7,8), true, (117939/1000000)⟩⟩, ⟨.polynomial 15, [56, 80, 8, 67, 76, 64, 34], ⟨areaIndex (2,1,6), true, (124737/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,1,6), true, (124737/1000000)⟩, ⟨areaIndex (3,7,8), true, (117939/1000000)⟩, ⟨areaIndex (0,1,6), true, (4499/31250)⟩, ⟨areaIndex (0,5,1), true, (21953/200000)⟩, ⟨areaIndex (5,1,7), true, (2013/12500)⟩, ⟨areaIndex (2,5,7), true, (99637/500000)⟩, ⟨areaIndex (0,5,7), true, (4453/25000)⟩, ⟨areaIndex (0,5,8), true, (40017/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 59, 37, 68, 53, 60, 14], ⟨areaIndex (2,5,6), true, (32261/200000)⟩⟩, ⟨.polynomial 17, [56, 81, 4, 68, 78, 62, 35], ⟨areaIndex (2,1,8), true, (403703/1000000)⟩⟩, ⟨.polynomial 18, [57, 61, 43, 69, 54, 63, 25], ⟨areaIndex (3,5,6), true, (5047/31250)⟩⟩, ⟨.polynomial 19, [12, 57, 47, 81, 76, 58, 25], ⟨areaIndex (0,1,7), true, (17273/62500)⟩⟩, ⟨.polynomial 20, [77, 57, 46, 82, 12, 58, 26], ⟨areaIndex (0,7,8), true, (39153/200000)⟩⟩, ⟨.polynomial 21, [70, 58, 64, 63, 68, 2, 34], ⟨areaIndex (4,6,8), true, (129043/1000000)⟩⟩, ⟨.polynomial 22, [51, 60, 49, 61, 50, 3, 28], ⟨areaIndex (1,6,7), true, (195359/1000000)⟩⟩, ⟨.polynomial 23, [50, 60, 49, 4, 1, 61, 29], ⟨areaIndex (6,7,8), true, (22803/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,7,8), true, (22803/200000)⟩, ⟨areaIndex (1,6,7), true, (195359/1000000)⟩, ⟨areaIndex (4,6,8), true, (129043/1000000)⟩, ⟨areaIndex (0,7,8), true, (39153/200000)⟩, ⟨areaIndex (0,1,7), true, (17273/62500)⟩, ⟨areaIndex (3,5,6), true, (5047/31250)⟩, ⟨areaIndex (2,1,8), true, (403703/1000000)⟩, ⟨areaIndex (2,5,6), true, (32261/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [73, 18, 67, 65, 71, 60, 36], ⟨areaIndex (4,6,8), true, (1209/8000)⟩⟩, ⟨.polynomial 25, [21, 0, 16, 74, 89, 58, 33], ⟨areaIndex (0,4,6), true, (2071/12500)⟩⟩, ⟨.polynomial 26, [22, 52, 71, 83, 90, 58, 41], ⟨areaIndex (2,4,7), true, (124019/1000000)⟩⟩, ⟨.polynomial 27, [89, 53, 64, 84, 86, 59, 42], ⟨areaIndex (3,4,7), true, (118111/1000000)⟩⟩, ⟨.polynomial 28, [88, 2, 23], ⟨areaIndex (0,3,4), true, (383763/1000000)⟩⟩, ⟨.polynomial 29, [89, 15, 65], ⟨areaIndex (0,3,1), true, (20623/62500)⟩⟩, ⟨.polynomial 30, [87, 10, 58], ⟨areaIndex (0,4,1), true, (14449/31250)⟩⟩, ⟨.polynomial 31, [21, 10, 52], ⟨areaIndex (0,5,8), true, (93377/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,5,8), true, (93377/200000)⟩, ⟨areaIndex (0,4,1), true, (14449/31250)⟩, ⟨areaIndex (0,3,1), true, (20623/62500)⟩, ⟨areaIndex (0,3,4), true, (383763/1000000)⟩, ⟨areaIndex (3,4,7), true, (118111/1000000)⟩, ⟨areaIndex (2,4,7), true, (124019/1000000)⟩, ⟨areaIndex (0,4,6), true, (2071/12500)⟩, ⟨areaIndex (4,6,8), true, (1209/8000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [84, 81, 27], ⟨areaIndex (2,3,4), true, (311083/1000000)⟩⟩, ⟨.polynomial 33, [85, 16, 14], ⟨areaIndex (2,3,5), true, (415809/1000000)⟩⟩, ⟨.polynomial 34, [83, 77, 9], ⟨areaIndex (2,4,8), true, (2697/8000)⟩⟩, ⟨.polynomial 35, [24, 43, 56], ⟨areaIndex (2,7,8), false, (106107/200000)⟩⟩, ⟨.polynomial 36, [74, 21, 57], ⟨areaIndex (3,5,8), true, (303939/1000000)⟩⟩, ⟨.polynomial 37, [59, 58, 13], ⟨areaIndex (5,6,8), true, (60003/200000)⟩⟩, ⟨.polynomial 38, [7, 54], ⟨areaIndex (0,5,1), true, (20513/125000)⟩⟩, ⟨.polynomial 39, [6], ⟨areaIndex (2,3,1), true, (311083/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,1), true, (311083/1000000)⟩, ⟨areaIndex (0,5,1), true, (20513/125000)⟩, ⟨areaIndex (5,6,8), true, (60003/200000)⟩, ⟨areaIndex (3,5,8), true, (303939/1000000)⟩, ⟨areaIndex (2,7,8), false, (106107/200000)⟩, ⟨areaIndex (2,4,8), true, (2697/8000)⟩, ⟨areaIndex (2,3,5), true, (415809/1000000)⟩, ⟨areaIndex (2,3,4), true, (311083/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 83, 95, 105, 97, 13, 66], ⟨areaIndex (4,6,7), true, (19711/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [58, 77, 27, 101, 12, 82], ⟨areaIndex (3,4,6), true, (129239/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [58, 74, 32, 99, 107, 91, 25], ⟨areaIndex (2,6,7), true, (51313/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [59, 75, 33, 100, 107, 8, 88], ⟨areaIndex (2,7,8), true, (353173/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [60, 76, 34, 101, 103, 84, 7], ⟨areaIndex (3,7,8), true, (148939/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [61, 77, 35, 102, 100, 20, 7], ⟨areaIndex (6,7,8), true, (68931/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [60, 4, 95, 98, 112, 16, 15], ⟨areaIndex (0,1,6), true, (89391/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [59, 83, 31, 99, 36, 85, 35], ⟨areaIndex (5,6,7), true, (14703/125000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,6,7), true, (14703/125000)⟩, ⟨areaIndex (0,1,6), true, (89391/500000)⟩, ⟨areaIndex (6,7,8), true, (68931/500000)⟩, ⟨areaIndex (3,7,8), true, (148939/1000000)⟩, ⟨areaIndex (2,7,8), true, (353173/1000000)⟩, ⟨areaIndex (2,6,7), true, (51313/500000)⟩, ⟨areaIndex (3,4,6), true, (129239/1000000)⟩, ⟨areaIndex (4,6,7), true, (19711/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 5,1, false⟩, [59, 83, 5, 100, 94, 87, 36], ⟨areaIndex (5,1,6), true, (127339/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,5, false⟩, [57, 70, 5, 38, 57], ⟨areaIndex (2,5,7), false, (94159/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,5, true⟩, [14, 4, 93, 7, 39, 95], ⟨areaIndex (2,5,6), true, (84589/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [57, 83, 89, 23, 11, 101, 97], ⟨areaIndex (2,1,7), true, (181237/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,2, false⟩, [55, 73, 7, 90, 119, 48, 116], ⟨areaIndex (0,2,7), true, (162899/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [56, 74, 8, 91, 115, 21], ⟨areaIndex (0,5,7), true, (8327/40000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,3, true⟩, [57, 75, 9, 92, 67, 64], ⟨areaIndex (2,3,7), false, (106429/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [58, 76, 10, 93, 21, 100], ⟨areaIndex (2,5,7), true, (227293/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,5,7), true, (227293/1000000)⟩, ⟨areaIndex (2,3,7), false, (106429/200000)⟩, ⟨areaIndex (0,5,7), true, (8327/40000)⟩, ⟨areaIndex (0,2,7), true, (162899/1000000)⟩, ⟨areaIndex (2,1,7), true, (181237/500000)⟩, ⟨areaIndex (2,5,6), true, (84589/500000)⟩, ⟨areaIndex (2,5,7), false, (94159/250000)⟩, ⟨areaIndex (5,1,6), true, (127339/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,8, true⟩, [59, 77, 11, 94, 107, 64], ⟨areaIndex (2,7,8), false, (233367/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [60, 78, 12, 95, 63, 97], ⟨areaIndex (3,4,7), false, (255231/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 4,8, false⟩, [61, 79, 13, 96, 62, 58], ⟨areaIndex (4,7,8), false, (291271/1000000)⟩⟩, ⟨.polynomial 40, [2, 0], ⟨areaIndex (2,4,8), false, (149641/250000)⟩⟩, ⟨.polynomial 41, [120, 13, 96], ⟨areaIndex (0,3,1), true, (182391/500000)⟩⟩, ⟨.polynomial 42, [7, 40, 82], ⟨areaIndex (0,5,8), true, (24847/50000)⟩⟩, ⟨.polynomial 43, [114, 11, 43], ⟨areaIndex (2,3,5), true, (211841/500000)⟩⟩, ⟨.polynomial 44, [115, 20, 98], ⟨areaIndex (2,3,7), true, (144313/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,7), true, (144313/500000)⟩, ⟨areaIndex (2,3,5), true, (211841/500000)⟩, ⟨areaIndex (0,5,8), true, (24847/50000)⟩, ⟨areaIndex (0,3,1), true, (182391/500000)⟩, ⟨areaIndex (2,4,8), false, (149641/250000)⟩, ⟨areaIndex (4,7,8), false, (291271/1000000)⟩, ⟨areaIndex (3,4,7), false, (255231/1000000)⟩, ⟨areaIndex (2,7,8), false, (233367/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [37, 12, 92], ⟨areaIndex (2,4,1), true, (579493/1000000)⟩⟩, ⟨.polynomial 1, [103, 20, 86], ⟨areaIndex (3,5,8), true, (334939/1000000)⟩⟩, ⟨.polynomial 46, [94, 25, 43], ⟨areaIndex (4,1,6), true, (193457/500000)⟩⟩, ⟨.polynomial 47, [19, 88, 21], ⟨areaIndex (5,6,8), true, (174243/500000)⟩⟩, ⟨.polynomial 48, [15, 111, 132, 25, 11], ⟨areaIndex (0,2,6), true, (18761/200000)⟩⟩, ⟨.polynomial 49, [13, 112, 114, 26, 12], ⟨areaIndex (2,5,6), true, (197887/1000000)⟩⟩, ⟨.polynomial 50, [18, 113, 52, 27, 13], ⟨areaIndex (2,1,6), true, (5031/31250)⟩⟩, ⟨.polynomial 5, [10, 5, 130, 110, 89], ⟨areaIndex (3,1,8), true, (2483/8000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,1,8), true, (2483/8000)⟩, ⟨areaIndex (2,1,6), true, (5031/31250)⟩, ⟨areaIndex (2,5,6), true, (197887/1000000)⟩, ⟨areaIndex (0,2,6), true, (18761/200000)⟩, ⟨areaIndex (5,6,8), true, (174243/500000)⟩, ⟨areaIndex (4,1,6), true, (193457/500000)⟩, ⟨areaIndex (3,5,8), true, (334939/1000000)⟩, ⟨areaIndex (2,4,1), true, (579493/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 9, [134, 93, 10, 110, 75], ⟨areaIndex (0,5,7), true, (21433/100000)⟩⟩, ⟨.polynomial 10, [10, 94, 118, 111, 76], ⟨areaIndex (2,5,7), true, (45781/200000)⟩⟩, ⟨.polynomial 51, [10, 95, 30, 112, 24], ⟨areaIndex (3,7,8), true, (79237/500000)⟩⟩, ⟨.polynomial 52, [106, 22, 120, 132, 40, 2, 84], ⟨areaIndex (0,7,8), true, (11511/50000)⟩⟩, ⟨.polynomial 17, [115, 140, 37, 127, 15, 121, 94], ⟨areaIndex (2,1,8), true, (477523/1000000)⟩⟩, ⟨.polynomial 18, [116, 120, 28, 128, 113, 122, 84], ⟨areaIndex (3,5,6), true, (16449/100000)⟩⟩, ⟨.polynomial 53, [117, 34, 66, 129, 116, 1, 86], ⟨areaIndex (3,1,7), true, (150989/500000)⟩⟩, ⟨.polynomial 54, [1, 35, 31, 130, 117, 122, 87], ⟨areaIndex (3,6,7), true, (9441/100000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,6,7), true, (9441/100000)⟩, ⟨areaIndex (3,1,7), true, (150989/500000)⟩, ⟨areaIndex (3,5,6), true, (16449/100000)⟩, ⟨areaIndex (2,1,8), true, (477523/1000000)⟩, ⟨areaIndex (0,7,8), true, (11511/50000)⟩, ⟨areaIndex (3,7,8), true, (79237/500000)⟩, ⟨areaIndex (2,5,7), true, (45781/200000)⟩, ⟨areaIndex (0,5,7), true, (21433/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [49, 118, 108, 142, 137, 119, 86], ⟨areaIndex (0,1,7), true, (309753/1000000)⟩⟩, ⟨.polynomial 22, [14, 119, 40, 120, 109, 3, 87], ⟨areaIndex (1,6,7), true, (223961/1000000)⟩⟩, ⟨.polynomial 24, [131, 10, 125, 123, 47, 118, 94], ⟨areaIndex (4,6,8), true, (5203/31250)⟩⟩, ⟨.polynomial 55, [40, 11, 39, 119, 126, 4, 95], ⟨areaIndex (6,7,8), true, (28187/200000)⟩⟩, ⟨.polynomial 27, [146, 110, 18, 141, 143, 116, 99], ⟨areaIndex (3,4,7), true, (124077/1000000)⟩⟩, ⟨.polynomial 56, [24, 111, 13, 142, 144, 113, 27], ⟨areaIndex (0,1,8), true, (347671/1000000)⟩⟩, ⟨.polynomial 57, [125, 141, 47, 120, 25, 18, 104], ⟨areaIndex (1,6,8), true, (3432/15625)⟩⟩, ⟨.polynomial 58, [18, 142, 130], ⟨areaIndex (0,2,8), true, (55961/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,2,8), true, (55961/200000)⟩, ⟨areaIndex (1,6,8), true, (3432/15625)⟩, ⟨areaIndex (0,1,8), true, (347671/1000000)⟩, ⟨areaIndex (3,4,7), true, (124077/1000000)⟩, ⟨areaIndex (6,7,8), true, (28187/200000)⟩, ⟨areaIndex (4,6,8), true, (5203/31250)⟩, ⟨areaIndex (1,6,7), true, (223961/1000000)⟩, ⟨areaIndex (0,1,7), true, (309753/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [145, 7, 116], ⟨areaIndex (0,4,1), true, (495753/1000000)⟩⟩, ⟨.polynomial 31, [16, 13, 110], ⟨areaIndex (0,5,8), true, (10751/20000)⟩⟩, ⟨.polynomial 33, [142, 20, 12], ⟨areaIndex (2,3,5), true, (455377/1000000)⟩⟩, ⟨.polynomial 59, [143, 20, 127], ⟨areaIndex (2,3,1), true, (21687/62500)⟩⟩, ⟨.polynomial 34, [141, 135, 9], ⟨areaIndex (2,4,8), true, (22031/62500)⟩⟩, ⟨.polynomial 60, [8, 131, 125], ⟨areaIndex (3,4,5), true, (310077/1000000)⟩⟩, ⟨.polynomial 36, [132, 19, 115], ⟨areaIndex (3,5,8), true, (172237/500000)⟩⟩, ⟨.polynomial 61, [123, 54, 13], ⟨areaIndex (4,1,6), true, (103879/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,1,6), true, (103879/250000)⟩, ⟨areaIndex (3,5,8), true, (172237/500000)⟩, ⟨areaIndex (3,4,5), true, (310077/1000000)⟩, ⟨areaIndex (2,4,8), true, (22031/62500)⟩, ⟨areaIndex (2,3,1), true, (21687/62500)⟩, ⟨areaIndex (2,3,5), true, (455377/1000000)⟩, ⟨areaIndex (0,5,8), true, (10751/20000)⟩, ⟨areaIndex (0,4,1), true, (495753/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [48, 117, 12], ⟨areaIndex (5,6,8), true, (351559/1000000)⟩⟩, ⟨.polynomial 38, [8, 113], ⟨areaIndex (0,5,1), true, (175953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [114, 130, 25, 155, 29, 147, 28], ⟨areaIndex (2,6,7), true, (53947/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [115, 131, 26, 156, 11, 6, 144], ⟨areaIndex (2,7,8), true, (72357/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [116, 132, 27, 157, 155, 17, 3], ⟨areaIndex (6,7,8), true, (38327/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [113, 137, 30, 153, 27, 139, 89], ⟨areaIndex (5,6,7), true, (12181/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 5,1, false⟩, [47, 22, 3, 154, 148, 141, 90], ⟨areaIndex (5,1,6), true, (16793/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [43, 20, 146, 152, 169, 14, 17], ⟨areaIndex (0,1,6), true, (39029/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,1,6), true, (39029/200000)⟩, ⟨areaIndex (5,1,6), true, (16793/62500)⟩, ⟨areaIndex (5,6,7), true, (12181/100000)⟩, ⟨areaIndex (6,7,8), true, (38327/250000)⟩, ⟨areaIndex (2,7,8), true, (72357/200000)⟩, ⟨areaIndex (2,6,7), true, (53947/500000)⟩, ⟨areaIndex (0,5,1), true, (175953/1000000)⟩, ⟨areaIndex (5,6,8), true, (351559/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 2,5, false⟩, [112, 125, 4, 30, 112], ⟨areaIndex (2,5,7), false, (46003/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, false⟩, [113, 126, 5, 31, 156, 10], ⟨areaIndex (3,7,8), true, (6479/40000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [49, 5, 149, 7, 53, 18], ⟨areaIndex (0,2,6), true, (4857/50000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,5, true⟩, [50, 6, 150, 8, 33, 152], ⟨areaIndex (2,5,6), true, (206041/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [51, 7, 151, 9, 56, 31], ⟨areaIndex (2,1,6), true, (182613/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 3,5, true⟩, [52, 8, 152, 10, 122, 147, 14], ⟨areaIndex (3,5,6), false, (13191/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [116, 142, 148, 25, 18, 45, 156], ⟨areaIndex (2,1,7), true, (48667/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [114, 132, 5, 149, 173, 21], ⟨areaIndex (0,5,7), true, (222647/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,5,7), true, (222647/1000000)⟩, ⟨areaIndex (2,1,7), true, (48667/125000)⟩, ⟨areaIndex (3,5,6), false, (13191/40000)⟩, ⟨areaIndex (2,1,6), true, (182613/1000000)⟩, ⟨areaIndex (2,5,6), true, (206041/1000000)⟩, ⟨areaIndex (0,2,6), true, (4857/50000)⟩, ⟨areaIndex (3,7,8), true, (6479/40000)⟩, ⟨areaIndex (2,5,7), false, (46003/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [115, 133, 6, 150, 21, 157], ⟨areaIndex (2,5,7), true, (235397/1000000)⟩⟩, ⟨.polynomial 62, [6, 168, 156], ⟨areaIndex (0,2,8), true, (14157/50000)⟩⟩, ⟨.polynomial 41, [174, 10, 150], ⟨areaIndex (0,3,1), true, (76229/200000)⟩⟩, ⟨.polynomial 42, [3, 39, 136], ⟨areaIndex (0,5,8), true, (545867/1000000)⟩⟩, ⟨.polynomial 43, [168, 8, 38], ⟨areaIndex (2,3,5), true, (463531/1000000)⟩⟩, ⟨.polynomial 44, [169, 18, 37], ⟨areaIndex (2,3,7), true, (36913/125000)⟩⟩, ⟨.polynomial 63, [91, 5, 150], ⟨areaIndex (2,4,5), true, (7069/15625)⟩⟩, ⟨.polynomial 64, [10, 162, 32], ⟨areaIndex (2,1,8), true, (495261/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,1,8), true, (495261/1000000)⟩, ⟨areaIndex (2,4,5), true, (7069/15625)⟩, ⟨areaIndex (2,3,7), true, (36913/125000)⟩, ⟨areaIndex (2,3,5), true, (463531/1000000)⟩, ⟨areaIndex (0,5,8), true, (545867/1000000)⟩, ⟨areaIndex (0,3,1), true, (76229/200000)⟩, ⟨areaIndex (0,2,8), true, (14157/50000)⟩, ⟨areaIndex (2,5,7), true, (235397/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [158, 14, 141], ⟨areaIndex (3,5,8), true, (13919/40000)⟩⟩, ⟨.polynomial 47, [19, 142, 20], ⟨areaIndex (5,6,8), true, (184059/500000)⟩⟩, ⟨.polynomial 3, [188, 167, 8, 168, 129], ⟨areaIndex (0,2,5), true, (3833/20000)⟩⟩, ⟨.polynomial 65, [189, 23, 9, 12, 130], ⟨areaIndex (0,2,7), true, (171479/1000000)⟩⟩, ⟨.polynomial 48, [0, 167, 10, 25, 67], ⟨areaIndex (0,2,6), true, (99621/1000000)⟩⟩, ⟨.polynomial 49, [12, 168, 170, 26, 68], ⟨areaIndex (2,5,6), true, (41467/200000)⟩⟩, ⟨.polynomial 50, [15, 169, 6, 27, 69], ⟨areaIndex (2,1,6), true, (96033/500000)⟩⟩, ⟨.polynomial 5, [12, 6, 186, 166, 145], ⟨areaIndex (3,1,8), true, (161159/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,1,8), true, (161159/500000)⟩, ⟨areaIndex (2,1,6), true, (96033/500000)⟩, ⟨areaIndex (2,5,6), true, (41467/200000)⟩, ⟨areaIndex (0,2,6), true, (99621/1000000)⟩, ⟨areaIndex (0,2,7), true, (171479/1000000)⟩, ⟨areaIndex (0,2,5), true, (3833/20000)⟩, ⟨areaIndex (5,6,8), true, (184059/500000)⟩, ⟨areaIndex (3,5,8), true, (13919/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [190, 149, 12, 166, 131], ⟨areaIndex (0,5,7), true, (224351/1000000)⟩⟩, ⟨.polynomial 10, [12, 150, 174, 167, 132], ⟨areaIndex (2,5,7), true, (237067/1000000)⟩⟩, ⟨.polynomial 66, [11, 153, 176, 160, 131], ⟨areaIndex (2,5,9), true, (3929/25000)⟩⟩, ⟨.polynomial 67, [37, 154, 170, 161, 132], ⟨areaIndex (3,5,9), true, (83841/500000)⟩⟩, ⟨.polynomial 51, [14, 153, 32, 170, 27], ⟨areaIndex (3,7,8), true, (83023/500000)⟩⟩, ⟨.polynomial 52, [164, 9, 178, 190, 40, 4, 142], ⟨areaIndex (0,7,8), true, (60443/250000)⟩⟩, ⟨.polynomial 18, [173, 177, 31, 185, 170, 179, 141], ⟨areaIndex (3,5,6), true, (166043/1000000)⟩⟩, ⟨.polynomial 53, [174, 35, 123, 186, 173, 15, 143], ⟨areaIndex (3,1,7), true, (154793/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,1,7), true, (154793/500000)⟩, ⟨areaIndex (3,5,6), true, (166043/1000000)⟩, ⟨areaIndex (0,7,8), true, (60443/250000)⟩, ⟨areaIndex (3,7,8), true, (83023/500000)⟩, ⟨areaIndex (3,5,9), true, (83841/500000)⟩, ⟨areaIndex (2,5,9), true, (3929/25000)⟩, ⟨areaIndex (2,5,7), true, (237067/1000000)⟩, ⟨areaIndex (0,5,7), true, (224351/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 68, [172, 36, 54, 187, 0, 179, 143], ⟨areaIndex (3,6,7), true, (24809/250000)⟩⟩, ⟨.polynomial 19, [48, 175, 165, 199, 194, 176, 143], ⟨areaIndex (0,1,7), true, (79109/250000)⟩⟩, ⟨.polynomial 22, [42, 176, 97, 177, 166, 3, 144], ⟨areaIndex (1,6,7), true, (114999/500000)⟩⟩, ⟨.polynomial 24, [188, 11, 182, 180, 46, 175, 151], ⟨areaIndex (4,6,8), true, (85177/500000)⟩⟩, ⟨.polynomial 26, [17, 166, 185, 197, 26, 172, 155], ⟨areaIndex (2,4,7), true, (124639/1000000)⟩⟩, ⟨.polynomial 27, [203, 167, 20, 198, 200, 173, 156], ⟨areaIndex (3,4,7), true, (125467/1000000)⟩⟩, ⟨.polynomial 56, [27, 168, 14, 199, 201, 170, 84], ⟨areaIndex (0,1,8), true, (71597/200000)⟩⟩, ⟨.polynomial 57, [182, 198, 45, 177, 28, 21, 161], ⟨areaIndex (1,6,8), true, (235977/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (1,6,8), true, (235977/1000000)⟩, ⟨areaIndex (0,1,8), true, (71597/200000)⟩, ⟨areaIndex (3,4,7), true, (125467/1000000)⟩, ⟨areaIndex (2,4,7), true, (124639/1000000)⟩, ⟨areaIndex (4,6,8), true, (85177/500000)⟩, ⟨areaIndex (1,6,7), true, (114999/500000)⟩, ⟨areaIndex (0,1,7), true, (79109/250000)⟩, ⟨areaIndex (3,6,7), true, (24809/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 58, [19, 199, 187], ⟨areaIndex (0,2,8), true, (285621/1000000)⟩⟩, ⟨.polynomial 30, [202, 7, 173], ⟨areaIndex (0,4,1), true, (125609/250000)⟩⟩, ⟨.polynomial 31, [17, 12, 167], ⟨areaIndex (0,5,8), true, (559123/1000000)⟩⟩, ⟨.polynomial 33, [199, 21, 12], ⟨areaIndex (2,3,5), true, (233189/500000)⟩⟩, ⟨.polynomial 59, [200, 21, 184], ⟨areaIndex (2,3,1), true, (189033/500000)⟩⟩, ⟨.polynomial 69, [8, 38, 177], ⟨areaIndex (2,4,1), true, (24279/40000)⟩⟩, ⟨.polynomial 34, [199, 193, 10], ⟨areaIndex (2,4,8), true, (178177/500000)⟩⟩, ⟨.polynomial 70, [159, 194, 29], ⟨areaIndex (2,5,6), false, (361691/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,5,6), false, (361691/1000000)⟩, ⟨areaIndex (2,4,8), true, (178177/500000)⟩, ⟨areaIndex (2,4,1), true, (24279/40000)⟩, ⟨areaIndex (2,3,1), true, (189033/500000)⟩, ⟨areaIndex (2,3,5), true, (233189/500000)⟩, ⟨areaIndex (0,5,8), true, (559123/1000000)⟩, ⟨areaIndex (0,4,1), true, (125609/250000)⟩, ⟨areaIndex (0,2,8), true, (285621/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 71, [25, 195, 8], ⟨areaIndex (2,1,8), true, (521043/1000000)⟩⟩, ⟨.polynomial 72, [192, 43, 189], ⟨areaIndex (5,1,6), true, (29861/100000)⟩⟩, ⟨.polynomial 36, [192, 21, 175], ⟨areaIndex (3,5,8), true, (176023/500000)⟩⟩, ⟨.polynomial 38, [9, 171], ⟨areaIndex (0,5,1), true, (7133/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [176, 199, 211, 31, 213, 15, 182], ⟨areaIndex (4,6,7), true, (49333/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [173, 189, 28, 214, 32, 206, 31], ⟨areaIndex (2,6,7), true, (22009/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [174, 190, 29, 215, 13, 7, 203], ⟨areaIndex (2,7,8), true, (367219/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [175, 191, 30, 216, 214, 19, 37], ⟨areaIndex (6,7,8), true, (158069/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (6,7,8), true, (158069/1000000)⟩, ⟨areaIndex (2,7,8), true, (367219/1000000)⟩, ⟨areaIndex (2,6,7), true, (22009/200000)⟩, ⟨areaIndex (4,6,7), true, (49333/500000)⟩, ⟨areaIndex (0,5,1), true, (7133/40000)⟩, ⟨areaIndex (3,5,8), true, (176023/500000)⟩, ⟨areaIndex (5,1,6), true, (29861/100000)⟩, ⟨areaIndex (2,1,8), true, (521043/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [172, 196, 33, 212, 30, 198, 148], ⟨areaIndex (5,6,7), true, (122963/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,5, false⟩, [169, 182, 2, 31, 169], ⟨areaIndex (2,5,7), false, (36259/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, false⟩, [170, 183, 3, 32, 213, 7], ⟨areaIndex (3,7,8), true, (167629/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [106, 3, 206, 5, 39, 18], ⟨areaIndex (0,2,6), true, (101511/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [107, 4, 207, 6, 230, 26, 21], ⟨areaIndex (0,1,6), true, (99999/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,5, true⟩, [108, 5, 208, 7, 35, 210], ⟨areaIndex (2,5,6), true, (105433/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [109, 6, 209, 8, 55, 13], ⟨areaIndex (2,1,6), true, (200427/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 3,5, true⟩, [110, 7, 210, 9, 180, 205, 12], ⟨areaIndex (3,5,6), false, (16147/50000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,5,6), false, (16147/50000)⟩, ⟨areaIndex (2,1,6), true, (200427/1000000)⟩, ⟨areaIndex (2,5,6), true, (105433/500000)⟩, ⟨areaIndex (0,1,6), true, (99999/500000)⟩, ⟨areaIndex (0,2,6), true, (101511/1000000)⟩, ⟨areaIndex (3,7,8), true, (167629/1000000)⟩, ⟨areaIndex (2,5,7), false, (36259/100000)⟩, ⟨areaIndex (5,6,7), true, (122963/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [174, 200, 206, 26, 19, 18, 214], ⟨areaIndex (2,1,7), true, (200529/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [174, 197, 33, 27, 37, 199, 192], ⟨areaIndex (5,7,9), true, (100933/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [173, 191, 7, 208, 232, 23], ⟨areaIndex (0,5,7), true, (113533/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [174, 192, 8, 209, 23, 216], ⟨areaIndex (2,5,7), true, (4753/20000)⟩⟩, ⟨.polynomial 62, [8, 227, 215], ⟨areaIndex (0,2,8), true, (287511/1000000)⟩⟩, ⟨.polynomial 41, [233, 8, 209], ⟨areaIndex (0,3,1), true, (192999/500000)⟩⟩, ⟨.polynomial 42, [3, 40, 195], ⟨areaIndex (0,5,8), true, (280919/500000)⟩⟩, ⟨.polynomial 43, [227, 9, 40], ⟨areaIndex (2,3,5), true, (469909/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,3,5), true, (469909/1000000)⟩, ⟨areaIndex (0,5,8), true, (280919/500000)⟩, ⟨areaIndex (0,3,1), true, (192999/500000)⟩, ⟨areaIndex (0,2,8), true, (287511/1000000)⟩, ⟨areaIndex (2,5,7), true, (4753/20000)⟩, ⟨areaIndex (0,5,7), true, (113533/500000)⟩, ⟨areaIndex (5,7,9), true, (100933/1000000)⟩, ⟨areaIndex (2,1,7), true, (200529/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 44, [228, 18, 39], ⟨areaIndex (2,3,7), true, (302281/1000000)⟩⟩, ⟨.polynomial 63, [36, 5, 209], ⟨areaIndex (2,4,5), true, (455289/1000000)⟩⟩, ⟨.polynomial 73, [6, 19, 199], ⟨areaIndex (2,5,8), true, (697869/1000000)⟩⟩, ⟨.polynomial 64, [12, 222, 35], ⟨areaIndex (2,1,8), true, (132351/250000)⟩⟩, ⟨.polynomial 1, [218, 17, 201], ⟨areaIndex (3,5,8), true, (353629/1000000)⟩⟩, ⟨.polynomial 74, [213, 24, 20], ⟨areaIndex (4,5,6), true, (314629/1000000)⟩⟩, ⟨.polynomial 46, [210, 25, 43], ⟨areaIndex (4,1,6), true, (13177/31250)⟩⟩, ⟨.polynomial 47, [22, 204, 23], ⟨areaIndex (5,6,8), true, (23377/62500)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (5,6,8), true, (23377/62500)⟩, ⟨areaIndex (4,1,6), true, (13177/31250)⟩, ⟨areaIndex (4,5,6), true, (314629/1000000)⟩, ⟨areaIndex (3,5,8), true, (353629/1000000)⟩, ⟨areaIndex (2,1,8), true, (132351/250000)⟩, ⟨areaIndex (2,5,8), true, (697869/1000000)⟩, ⟨areaIndex (2,4,5), true, (455289/1000000)⟩, ⟨areaIndex (2,3,7), true, (302281/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 3, [250, 5, 11, 230, 191], ⟨areaIndex (0,2,5), true, (3877/20000)⟩⟩, ⟨.polynomial 65, [251, 26, 12, 16, 192], ⟨areaIndex (0,2,7), true, (89063/500000)⟩⟩, ⟨.polynomial 48, [0, 229, 13, 28, 129], ⟨areaIndex (0,2,6), true, (103281/1000000)⟩⟩, ⟨.polynomial 49, [15, 230, 8, 29, 130], ⟨areaIndex (2,5,6), true, (105947/500000)⟩⟩, ⟨.polynomial 50, [19, 231, 8, 30, 131], ⟨areaIndex (2,1,6), true, (102367/500000)⟩⟩, ⟨.polynomial 5, [15, 8, 248, 228, 207], ⟨areaIndex (3,1,8), true, (326743/1000000)⟩⟩, ⟨.polynomial 9, [252, 211, 15, 228, 193], ⟨areaIndex (0,5,7), true, (113811/500000)⟩⟩, ⟨.polynomial 10, [15, 212, 12, 229, 194], ⟨areaIndex (2,5,7), true, (47833/200000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,5,7), true, (47833/200000)⟩, ⟨areaIndex (0,5,7), true, (113811/500000)⟩, ⟨areaIndex (3,1,8), true, (326743/1000000)⟩, ⟨areaIndex (2,1,6), true, (102367/500000)⟩, ⟨areaIndex (2,5,6), true, (105947/500000)⟩, ⟨areaIndex (0,2,6), true, (103281/1000000)⟩, ⟨areaIndex (0,2,7), true, (89063/500000)⟩, ⟨areaIndex (0,2,5), true, (3877/20000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 75, [16, 22, 61, 230, 30], ⟨areaIndex (3,5,9), true, (42779/250000)⟩⟩, ⟨.polynomial 66, [15, 216, 239, 223, 194], ⟨areaIndex (2,5,9), true, (157729/1000000)⟩⟩, ⟨.polynomial 76, [243, 10, 237, 12, 42], ⟨areaIndex (4,6,8), true, (11067/62500)⟩⟩, ⟨.polynomial 51, [18, 216, 36, 233, 33], ⟨areaIndex (3,7,8), true, (85859/500000)⟩⟩, ⟨.polynomial 52, [227, 10, 17, 253, 45, 5, 205], ⟨areaIndex (0,7,8), true, (246331/1000000)⟩⟩, ⟨.polynomial 77, [238, 240, 14, 248, 233, 46, 204], ⟨areaIndex (3,4,6), true, (72549/500000)⟩⟩, ⟨.polynomial 18, [237, 241, 44, 249, 234, 19, 205], ⟨areaIndex (3,5,6), true, (42447/250000)⟩⟩, ⟨.polynomial 53, [238, 40, 187, 250, 237, 19, 207], ⟨areaIndex (3,1,7), true, (316981/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,1,7), true, (316981/1000000)⟩, ⟨areaIndex (3,5,6), true, (42447/250000)⟩, ⟨areaIndex (3,4,6), true, (72549/500000)⟩, ⟨areaIndex (0,7,8), true, (246331/1000000)⟩, ⟨areaIndex (3,7,8), true, (85859/500000)⟩, ⟨areaIndex (4,6,8), true, (11067/62500)⟩, ⟨areaIndex (2,5,9), true, (157729/1000000)⟩, ⟨areaIndex (3,5,9), true, (42779/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 68, [236, 41, 61, 251, 0, 243, 207], ⟨areaIndex (3,6,7), true, (101327/1000000)⟩⟩, ⟨.polynomial 19, [55, 239, 229, 263, 258, 240, 207], ⟨areaIndex (0,1,7), true, (158887/500000)⟩⟩, ⟨.polynomial 22, [19, 240, 45, 241, 230, 3, 208], ⟨areaIndex (1,6,7), true, (116053/500000)⟩⟩, ⟨.polynomial 26, [18, 229, 24, 260, 30, 235, 218], ⟨areaIndex (2,4,7), true, (15719/125000)⟩⟩, ⟨.polynomial 27, [266, 230, 23, 261, 263, 236, 219], ⟨areaIndex (3,4,7), true, (12607/100000)⟩⟩, ⟨.polynomial 56, [31, 231, 15, 262, 264, 233, 147], ⟨areaIndex (0,1,8), true, (180683/500000)⟩⟩, ⟨.polynomial 57, [245, 261, 50, 240, 32, 22, 224], ⟨areaIndex (1,6,8), true, (240881/1000000)⟩⟩, ⟨.polynomial 58, [20, 262, 250], ⟨areaIndex (0,2,8), true, (289281/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,2,8), true, (289281/1000000)⟩, ⟨areaIndex (1,6,8), true, (240881/1000000)⟩, ⟨areaIndex (0,1,8), true, (180683/500000)⟩, ⟨areaIndex (3,4,7), true, (12607/100000)⟩, ⟨areaIndex (2,4,7), true, (15719/125000)⟩, ⟨areaIndex (1,6,7), true, (116053/500000)⟩, ⟨areaIndex (0,1,7), true, (158887/500000)⟩, ⟨areaIndex (3,6,7), true, (101327/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 30, [265, 6, 236], ⟨areaIndex (0,4,1), true, (251887/500000)⟩⟩, ⟨.polynomial 31, [18, 12, 230], ⟨areaIndex (0,5,8), true, (566953/1000000)⟩⟩, ⟨.polynomial 32, [262, 259, 12], ⟨areaIndex (2,3,4), true, (165549/500000)⟩⟩, ⟨.polynomial 33, [263, 23, 12], ⟨areaIndex (2,3,5), true, (237341/500000)⟩⟩, ⟨.polynomial 59, [264, 23, 248], ⟨areaIndex (2,3,1), true, (195367/500000)⟩⟩, ⟨.polynomial 69, [9, 44, 241], ⟨areaIndex (2,4,1), true, (61981/100000)⟩⟩, ⟨.polynomial 34, [263, 257, 19], ⟨areaIndex (2,4,8), true, (5673/15625)⟩⟩, ⟨.polynomial 70, [223, 258, 31], ⟨areaIndex (2,5,6), false, (355777/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,5,6), false, (355777/1000000)⟩, ⟨areaIndex (2,4,8), true, (5673/15625)⟩, ⟨areaIndex (2,4,1), true, (61981/100000)⟩, ⟨areaIndex (2,3,1), true, (195367/500000)⟩, ⟨areaIndex (2,3,5), true, (237341/500000)⟩, ⟨areaIndex (2,3,4), true, (165549/500000)⟩, ⟨areaIndex (0,5,8), true, (566953/1000000)⟩, ⟨areaIndex (0,4,1), true, (251887/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [24, 57, 237], ⟨areaIndex (2,5,8), true, (87423/125000)⟩⟩, ⟨.polynomial 71, [28, 260, 10], ⟨areaIndex (2,1,8), true, (107723/200000)⟩⟩, ⟨.polynomial 78, [13, 18, 246], ⟨areaIndex (3,4,1), true, (536051/1000000)⟩⟩, ⟨.polynomial 72, [258, 51, 255], ⟨areaIndex (5,1,6), true, (61089/200000)⟩⟩, ⟨.polynomial 36, [258, 24, 241], ⟨areaIndex (3,5,8), true, (178859/500000)⟩⟩, ⟨.polynomial 38, [12, 237], ⟨areaIndex (0,5,1), true, (178799/1000000)⟩⟩, ⟨.polynomial 79, [3], ⟨areaIndex (4,5,1), false, (463949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [243, 266, 278, 36, 280, 19, 249], ⟨areaIndex (4,6,7), true, (19773/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,6,7), true, (19773/200000)⟩, ⟨areaIndex (4,5,1), false, (463949/1000000)⟩, ⟨areaIndex (0,5,1), true, (178799/1000000)⟩, ⟨areaIndex (3,5,8), true, (178859/500000)⟩, ⟨areaIndex (5,1,6), true, (61089/200000)⟩, ⟨areaIndex (3,4,1), true, (536051/1000000)⟩, ⟨areaIndex (2,1,8), true, (107723/200000)⟩, ⟨areaIndex (2,5,8), true, (87423/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [240, 256, 33, 281, 37, 273, 36], ⟨areaIndex (2,6,7), true, (27801/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [241, 257, 34, 282, 17, 10, 8], ⟨areaIndex (2,7,8), true, (23283/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [242, 258, 35, 283, 281, 31, 42], ⟨areaIndex (6,7,8), true, (161603/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [239, 263, 38, 279, 35, 265, 215], ⟨areaIndex (5,6,7), true, (6163/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,5, false⟩, [236, 249, 2, 36, 236], ⟨areaIndex (2,5,7), false, (357281/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, false⟩, [237, 250, 3, 37, 280, 8], ⟨areaIndex (3,7,8), true, (43117/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [173, 3, 273, 5, 44, 22], ⟨areaIndex (0,2,6), true, (3263/31250)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,5, true⟩, [174, 4, 274, 6, 46, 40, 21], ⟨areaIndex (0,5,6), true, (144737/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,5,6), true, (144737/500000)⟩, ⟨areaIndex (0,2,6), true, (3263/31250)⟩, ⟨areaIndex (3,7,8), true, (43117/250000)⟩, ⟨areaIndex (2,5,7), false, (357281/1000000)⟩, ⟨areaIndex (5,6,7), true, (6163/50000)⟩, ⟨areaIndex (6,7,8), true, (161603/1000000)⟩, ⟨areaIndex (2,7,8), true, (23283/62500)⟩, ⟨areaIndex (2,6,7), true, (27801/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [175, 5, 275, 7, 298, 30, 26], ⟨areaIndex (0,1,6), true, (3152/15625)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,5, true⟩, [176, 6, 276, 8, 41, 16], ⟨areaIndex (2,5,6), true, (21429/100000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [177, 7, 277, 9, 65, 16], ⟨areaIndex (2,1,6), true, (208243/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 3,5, true⟩, [178, 8, 278, 10, 248, 273, 14], ⟨areaIndex (3,5,6), false, (318849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [242, 268, 274, 31, 23, 22, 282], ⟨areaIndex (2,1,7), true, (101541/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [242, 265, 37, 32, 44, 267, 260], ⟨areaIndex (5,7,9), true, (50649/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [241, 259, 8, 276, 300, 28], ⟨areaIndex (0,5,7), true, (228669/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [242, 260, 9, 277, 27, 22], ⟨areaIndex (2,5,7), true, (240453/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,5,7), true, (240453/1000000)⟩, ⟨areaIndex (0,5,7), true, (228669/1000000)⟩, ⟨areaIndex (5,7,9), true, (50649/500000)⟩, ⟨areaIndex (2,1,7), true, (101541/250000)⟩, ⟨areaIndex (3,5,6), false, (318849/1000000)⟩, ⟨areaIndex (2,1,6), true, (208243/1000000)⟩, ⟨areaIndex (2,5,6), true, (21429/100000)⟩, ⟨areaIndex (0,1,6), true, (3152/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [9, 295, 283], ⟨areaIndex (0,2,8), true, (18151/62500)⟩⟩, ⟨.polynomial 80, [301, 9, 42], ⟨areaIndex (0,3,5), true, (276131/500000)⟩⟩, ⟨.polynomial 41, [302, 9, 278], ⟨areaIndex (0,3,1), true, (24233/62500)⟩⟩, ⟨.polynomial 42, [4, 46, 264], ⟨areaIndex (0,5,8), true, (71/125)⟩⟩, ⟨.polynomial 43, [296, 10, 45], ⟨areaIndex (2,3,5), true, (238539/500000)⟩⟩, ⟨.polynomial 44, [297, 20, 44], ⟨areaIndex (2,3,7), true, (305531/1000000)⟩⟩, ⟨.polynomial 63, [42, 6, 278], ⟨areaIndex (2,4,5), true, (91841/200000)⟩⟩, ⟨.polynomial 73, [7, 21, 268], ⟨areaIndex (2,5,8), true, (705981/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,5,8), true, (705981/1000000)⟩, ⟨areaIndex (2,4,5), true, (91841/200000)⟩, ⟨areaIndex (2,3,7), true, (305531/1000000)⟩, ⟨areaIndex (2,3,5), true, (238539/500000)⟩, ⟨areaIndex (0,5,8), true, (71/125)⟩, ⟨areaIndex (0,3,1), true, (24233/62500)⟩, ⟨areaIndex (0,3,5), true, (276131/500000)⟩, ⟨areaIndex (0,2,8), true, (18151/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 64, [13, 291, 41], ⟨areaIndex (2,1,8), true, (135531/250000)⟩⟩, ⟨.polynomial 1, [287, 19, 270], ⟨areaIndex (3,5,8), true, (89617/250000)⟩⟩, ⟨.polynomial 74, [282, 26, 22], ⟨areaIndex (4,5,6), true, (2521/8000)⟩⟩, ⟨.polynomial 46, [279, 27, 48], ⟨areaIndex (4,1,6), true, (423971/1000000)⟩⟩, ⟨.polynomial 47, [24, 273, 25], ⟨areaIndex (5,6,8), true, (377863/1000000)⟩⟩, ⟨.polynomial 3, [319, 5, 12, 299, 260], ⟨areaIndex (0,2,5), true, (97963/500000)⟩⟩, ⟨.polynomial 65, [320, 28, 13, 17, 261], ⟨areaIndex (0,2,7), true, (181871/1000000)⟩⟩, ⟨.polynomial 48, [0, 298, 14, 30, 198], ⟨areaIndex (0,2,6), true, (105433/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,2,6), true, (105433/1000000)⟩, ⟨areaIndex (0,2,7), true, (181871/1000000)⟩, ⟨areaIndex (0,2,5), true, (97963/500000)⟩, ⟨areaIndex (5,6,8), true, (377863/1000000)⟩, ⟨areaIndex (4,1,6), true, (423971/1000000)⟩, ⟨areaIndex (4,5,6), true, (2521/8000)⟩, ⟨areaIndex (3,5,8), true, (89617/250000)⟩, ⟨areaIndex (2,1,8), true, (135531/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 49, [16, 299, 8, 31, 199], ⟨areaIndex (2,5,6), true, (108059/500000)⟩⟩, ⟨.polynomial 50, [20, 300, 8, 32, 200], ⟨areaIndex (2,1,6), true, (210097/1000000)⟩⟩, ⟨.polynomial 5, [15, 8, 317, 297, 276], ⟨areaIndex (3,1,8), true, (164793/500000)⟩⟩, ⟨.polynomial 9, [17, 280, 15, 297, 262], ⟨areaIndex (0,5,7), true, (114717/500000)⟩⟩, ⟨.polynomial 10, [15, 281, 12, 298, 263], ⟨areaIndex (2,5,7), true, (48459/200000)⟩⟩, ⟨.polynomial 75, [16, 23, 67, 299, 32], ⟨areaIndex (3,5,9), true, (551/3125)⟩⟩, ⟨.polynomial 66, [15, 285, 308, 292, 39], ⟨areaIndex (2,5,9), true, (160201/1000000)⟩⟩, ⟨.polynomial 76, [312, 10, 306, 12, 47], ⟨areaIndex (4,6,8), true, (90573/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,6,8), true, (90573/500000)⟩, ⟨areaIndex (2,5,9), true, (160201/1000000)⟩, ⟨areaIndex (3,5,9), true, (551/3125)⟩, ⟨areaIndex (2,5,7), true, (48459/200000)⟩, ⟨areaIndex (0,5,7), true, (114717/500000)⟩, ⟨areaIndex (3,1,8), true, (164793/500000)⟩, ⟨areaIndex (2,1,6), true, (210097/1000000)⟩, ⟨areaIndex (2,5,6), true, (108059/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 51, [18, 285, 38, 302, 35], ⟨areaIndex (3,7,8), true, (88249/500000)⟩⟩, ⟨.polynomial 52, [296, 10, 17, 322, 50, 5, 274], ⟨areaIndex (0,7,8), true, (62829/250000)⟩⟩, ⟨.polynomial 77, [47, 309, 14, 317, 302, 51, 273], ⟨areaIndex (3,4,6), true, (18331/125000)⟩⟩, ⟨.polynomial 18, [306, 310, 47, 318, 303, 19, 274], ⟨areaIndex (3,5,6), true, (34289/200000)⟩⟩, ⟨.polynomial 53, [307, 42, 256, 319, 306, 19, 276], ⟨areaIndex (3,1,7), true, (321873/1000000)⟩⟩, ⟨.polynomial 68, [305, 43, 66, 320, 0, 312, 276], ⟨areaIndex (3,6,7), true, (102691/1000000)⟩⟩, ⟨.polynomial 19, [61, 308, 298, 28, 327, 309, 276], ⟨areaIndex (0,1,7), true, (15929/50000)⟩⟩, ⟨.polynomial 22, [19, 309, 47, 310, 299, 3, 277], ⟨areaIndex (1,6,7), true, (233129/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,6,7), true, (233129/1000000)⟩, ⟨areaIndex (0,1,7), true, (15929/50000)⟩, ⟨areaIndex (3,6,7), true, (102691/1000000)⟩, ⟨areaIndex (3,1,7), true, (321873/1000000)⟩, ⟨areaIndex (3,5,6), true, (34289/200000)⟩, ⟨areaIndex (3,4,6), true, (18331/125000)⟩, ⟨areaIndex (0,7,8), true, (62829/250000)⟩, ⟨areaIndex (3,7,8), true, (88249/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 26, [18, 298, 24, 329, 31, 304, 287], ⟨areaIndex (2,4,7), true, (127149/1000000)⟩⟩, ⟨.polynomial 56, [30, 299, 14, 330, 332, 301, 215], ⟨areaIndex (0,1,8), true, (45379/125000)⟩⟩, ⟨.polynomial 81, [63, 295, 1, 24, 28, 305, 282], ⟨areaIndex (3,4,7), true, (2547/20000)⟩⟩, ⟨.polynomial 57, [314, 330, 53, 309, 32, 22, 293], ⟨areaIndex (1,6,8), true, (30421/125000)⟩⟩, ⟨.polynomial 58, [20, 331, 319], ⟨areaIndex (0,2,8), true, (291433/1000000)⟩⟩, ⟨.polynomial 82, [337, 45, 9], ⟨areaIndex (0,3,5), true, (553919/1000000)⟩⟩, ⟨.polynomial 30, [335, 7, 306], ⟨areaIndex (0,4,1), true, (25229/50000)⟩⟩, ⟨.polynomial 31, [19, 13, 300], ⟨areaIndex (0,5,8), true, (459/800)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,5,8), true, (459/800)⟩, ⟨areaIndex (0,4,1), true, (25229/50000)⟩, ⟨areaIndex (0,3,5), true, (553919/1000000)⟩, ⟨areaIndex (0,2,8), true, (291433/1000000)⟩, ⟨areaIndex (1,6,8), true, (30421/125000)⟩, ⟨areaIndex (3,4,7), true, (2547/20000)⟩, ⟨areaIndex (0,1,8), true, (45379/125000)⟩, ⟨areaIndex (2,4,7), true, (127149/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 32, [332, 329, 13], ⟨areaIndex (2,3,4), true, (41581/125000)⟩⟩, ⟨.polynomial 33, [333, 24, 13], ⟨areaIndex (2,3,5), true, (480563/1000000)⟩⟩, ⟨.polynomial 59, [334, 24, 318], ⟨areaIndex (2,3,1), true, (396097/1000000)⟩⟩, ⟨.polynomial 69, [10, 46, 311], ⟨areaIndex (2,4,1), true, (626313/1000000)⟩⟩, ⟨.polynomial 34, [333, 327, 20], ⟨areaIndex (2,4,8), true, (183573/500000)⟩⟩, ⟨.polynomial 70, [293, 328, 32], ⟨areaIndex (2,5,6), false, (175973/500000)⟩⟩, ⟨.polynomial 35, [25, 60, 307], ⟨areaIndex (2,5,8), true, (707823/1000000)⟩⟩, ⟨.polynomial 71, [29, 330, 11], ⟨areaIndex (2,1,8), true, (109293/200000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,1,8), true, (109293/200000)⟩, ⟨areaIndex (2,5,8), true, (707823/1000000)⟩, ⟨areaIndex (2,5,6), false, (175973/500000)⟩, ⟨areaIndex (2,4,8), true, (183573/500000)⟩, ⟨areaIndex (2,4,1), true, (626313/1000000)⟩, ⟨areaIndex (2,3,1), true, (396097/1000000)⟩, ⟨areaIndex (2,3,5), true, (480563/1000000)⟩, ⟨areaIndex (2,3,4), true, (41581/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 78, [13, 19, 316], ⟨areaIndex (3,4,1), true, (542223/1000000)⟩⟩, ⟨.polynomial 72, [328, 53, 325], ⟨areaIndex (5,1,6), true, (9673/31250)⟩⟩, ⟨.polynomial 36, [328, 25, 311], ⟨areaIndex (3,5,8), true, (181249/500000)⟩⟩, ⟨.polynomial 38, [12, 307], ⟨areaIndex (0,5,1), true, (89543/500000)⟩⟩, ⟨.polynomial 79, [3], ⟨areaIndex (4,5,1), false, (457777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [313, 336, 348, 37, 350, 20, 319], ⟨areaIndex (4,6,7), true, (19823/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [312, 26, 62, 354, 353, 3], ⟨areaIndex (3,6,8), true, (93203/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [311, 327, 35, 352, 39, 344, 38], ⟨areaIndex (2,6,7), true, (56051/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,6,7), true, (56051/500000)⟩, ⟨areaIndex (3,6,8), true, (93203/1000000)⟩, ⟨areaIndex (4,6,7), true, (19823/200000)⟩, ⟨areaIndex (4,5,1), false, (457777/1000000)⟩, ⟨areaIndex (0,5,1), true, (89543/500000)⟩, ⟨areaIndex (3,5,8), true, (181249/500000)⟩, ⟨areaIndex (5,1,6), true, (9673/31250)⟩, ⟨areaIndex (3,4,1), true, (542223/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [312, 328, 36, 353, 19, 11, 9], ⟨areaIndex (2,7,8), true, (94109/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [313, 329, 37, 354, 352, 33, 44], ⟨areaIndex (6,7,8), true, (16379/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [310, 334, 40, 350, 37, 336, 286], ⟨areaIndex (5,6,7), true, (61851/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,5, false⟩, [307, 320, 2, 38, 307], ⟨areaIndex (2,5,7), false, (353373/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [243, 2, 343, 4, 45, 23], ⟨areaIndex (0,2,6), true, (26559/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,5, true⟩, [244, 3, 344, 5, 47, 41, 21], ⟨areaIndex (0,5,6), true, (293349/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [245, 4, 345, 6, 368, 31, 28], ⟨areaIndex (0,1,6), true, (40561/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,5, true⟩, [246, 5, 346, 7, 42, 16], ⟨areaIndex (2,5,6), true, (109143/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,5,6), true, (109143/500000)⟩, ⟨areaIndex (0,1,6), true, (40561/200000)⟩, ⟨areaIndex (0,5,6), true, (293349/1000000)⟩, ⟨areaIndex (0,2,6), true, (26559/250000)⟩, ⟨areaIndex (2,5,7), false, (353373/1000000)⟩, ⟨areaIndex (5,6,7), true, (61851/500000)⟩, ⟨areaIndex (6,7,8), true, (16379/100000)⟩, ⟨areaIndex (2,7,8), true, (94109/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [247, 6, 347, 8, 67, 16], ⟨areaIndex (2,1,6), true, (212183/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 3,5, true⟩, [248, 7, 348, 9, 318, 343, 14], ⟨areaIndex (3,5,6), false, (315567/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [312, 338, 344, 31, 23, 22, 352], ⟨areaIndex (2,1,7), true, (408539/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [312, 335, 38, 32, 45, 337, 330], ⟨areaIndex (5,7,9), true, (2037/20000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [311, 329, 43, 346, 30, 28], ⟨areaIndex (0,5,7), true, (230951/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [312, 330, 44, 347, 27, 22], ⟨areaIndex (2,5,7), true, (121693/500000)⟩⟩, ⟨.polynomial 62, [9, 365, 353], ⟨areaIndex (0,2,8), true, (73059/250000)⟩⟩, ⟨.polynomial 80, [371, 9, 43], ⟨areaIndex (0,3,5), true, (278897/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,3,5), true, (278897/500000)⟩, ⟨areaIndex (0,2,8), true, (73059/250000)⟩, ⟨areaIndex (2,5,7), true, (121693/500000)⟩, ⟨areaIndex (0,5,7), true, (230951/1000000)⟩, ⟨areaIndex (5,7,9), true, (2037/20000)⟩, ⟨areaIndex (2,1,7), true, (408539/1000000)⟩, ⟨areaIndex (3,5,6), false, (315567/1000000)⟩, ⟨areaIndex (2,1,6), true, (212183/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 41, [372, 9, 348], ⟨areaIndex (0,3,1), true, (77761/200000)⟩⟩, ⟨.polynomial 83, [373, 368, 18], ⟨areaIndex (0,3,8), true, (279203/1000000)⟩⟩, ⟨.polynomial 42, [5, 48, 335], ⟨areaIndex (0,5,8), true, (575267/1000000)⟩⟩, ⟨.polynomial 43, [367, 11, 47], ⟨areaIndex (2,3,5), true, (482731/1000000)⟩⟩, ⟨.polynomial 44, [368, 20, 46], ⟨areaIndex (2,3,7), true, (307793/1000000)⟩⟩, ⟨.polynomial 63, [44, 7, 349], ⟨areaIndex (2,4,5), true, (92707/200000)⟩⟩, ⟨.polynomial 73, [8, 21, 339], ⟨areaIndex (2,5,8), true, (356411/500000)⟩⟩, ⟨.polynomial 64, [14, 362, 43], ⟨areaIndex (2,1,8), true, (548551/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,1,8), true, (548551/1000000)⟩, ⟨areaIndex (2,5,8), true, (356411/500000)⟩, ⟨areaIndex (2,4,5), true, (92707/200000)⟩, ⟨areaIndex (2,3,7), true, (307793/1000000)⟩, ⟨areaIndex (2,3,5), true, (482731/1000000)⟩, ⟨areaIndex (0,5,8), true, (575267/1000000)⟩, ⟨areaIndex (0,3,8), true, (279203/1000000)⟩, ⟨areaIndex (0,3,1), true, (77761/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 74, [352, 26, 21], ⟨areaIndex (4,5,6), true, (315817/1000000)⟩⟩, ⟨.polynomial 46, [349, 27, 49], ⟨areaIndex (4,1,6), true, (106311/250000)⟩⟩, ⟨.polynomial 47, [23, 343, 24], ⟨areaIndex (5,6,8), true, (95123/250000)⟩⟩, ⟨.polynomial 3, [389, 4, 12, 369, 330], ⟨areaIndex (0,2,5), true, (197421/1000000)⟩⟩, ⟨.polynomial 65, [390, 27, 13, 17, 331], ⟨areaIndex (0,2,7), true, (46003/250000)⟩⟩, ⟨.polynomial 48, [0, 368, 14, 29, 268], ⟨areaIndex (0,2,6), true, (13357/125000)⟩⟩, ⟨.polynomial 49, [16, 369, 7, 30, 269], ⟨areaIndex (2,5,6), true, (27463/125000)⟩⟩, ⟨.polynomial 50, [20, 370, 7, 31, 270], ⟨areaIndex (2,1,6), true, (213157/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,1,6), true, (213157/1000000)⟩, ⟨areaIndex (2,5,6), true, (27463/125000)⟩, ⟨areaIndex (0,2,6), true, (13357/125000)⟩, ⟨areaIndex (0,2,7), true, (46003/250000)⟩, ⟨areaIndex (0,2,5), true, (197421/1000000)⟩, ⟨areaIndex (5,6,8), true, (95123/250000)⟩, ⟨areaIndex (4,1,6), true, (106311/250000)⟩, ⟨areaIndex (4,5,6), true, (315817/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 5, [15, 37, 14, 367, 346], ⟨areaIndex (3,1,8), true, (331943/1000000)⟩⟩, ⟨.polynomial 84, [389, 38, 15, 61, 347], ⟨areaIndex (3,6,8), true, (93243/1000000)⟩⟩, ⟨.polynomial 9, [18, 351, 15, 368, 333], ⟨areaIndex (0,5,7), true, (46411/200000)⟩⟩, ⟨.polynomial 10, [15, 352, 12, 369, 334], ⟨areaIndex (2,5,7), true, (122427/500000)⟩⟩, ⟨.polynomial 75, [16, 24, 69, 370, 32], ⟨areaIndex (3,5,9), true, (36259/200000)⟩⟩, ⟨.polynomial 66, [15, 356, 379, 363, 40], ⟨areaIndex (2,5,9), true, (4081/25000)⟩⟩, ⟨.polynomial 76, [383, 11, 377, 13, 48], ⟨areaIndex (4,6,8), true, (45999/250000)⟩⟩, ⟨.polynomial 51, [18, 356, 38, 373, 35], ⟨areaIndex (3,7,8), true, (90037/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,7,8), true, (90037/500000)⟩, ⟨areaIndex (4,6,8), true, (45999/250000)⟩, ⟨areaIndex (2,5,9), true, (4081/25000)⟩, ⟨areaIndex (3,5,9), true, (36259/200000)⟩, ⟨areaIndex (2,5,7), true, (122427/500000)⟩, ⟨areaIndex (0,5,7), true, (46411/200000)⟩, ⟨areaIndex (3,6,8), true, (93243/1000000)⟩, ⟨areaIndex (3,1,8), true, (331943/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 52, [367, 11, 17, 393, 51, 5, 345], ⟨areaIndex (0,7,8), true, (7983/31250)⟩⟩, ⟨.polynomial 77, [48, 380, 15, 388, 373, 52, 344], ⟨areaIndex (3,4,6), true, (5917/40000)⟩⟩, ⟨.polynomial 18, [377, 381, 48, 389, 374, 19, 345], ⟨areaIndex (3,5,6), true, (10791/62500)⟩⟩, ⟨.polynomial 53, [378, 42, 327, 390, 377, 19, 347], ⟨areaIndex (3,1,7), true, (162571/500000)⟩⟩, ⟨.polynomial 68, [376, 43, 68, 391, 0, 383, 347], ⟨areaIndex (3,6,7), true, (259/2500)⟩⟩, ⟨.polynomial 19, [62, 379, 369, 29, 398, 380, 347], ⟨areaIndex (0,1,7), true, (39981/125000)⟩⟩, ⟨.polynomial 26, [18, 368, 23, 399, 31, 374, 357], ⟨areaIndex (2,4,7), true, (16029/125000)⟩⟩, ⟨.polynomial 56, [30, 369, 14, 400, 29, 371, 285], ⟨areaIndex (0,1,8), true, (364357/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,1,8), true, (364357/1000000)⟩, ⟨areaIndex (2,4,7), true, (16029/125000)⟩, ⟨areaIndex (0,1,7), true, (39981/125000)⟩, ⟨areaIndex (3,6,7), true, (259/2500)⟩, ⟨areaIndex (3,1,7), true, (162571/500000)⟩, ⟨areaIndex (3,5,6), true, (10791/62500)⟩, ⟨areaIndex (3,4,6), true, (5917/40000)⟩, ⟨areaIndex (0,7,8), true, (7983/31250)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 81, [63, 365, 1, 53, 27, 375, 352], ⟨areaIndex (3,4,7), true, (128881/1000000)⟩⟩, ⟨.polynomial 57, [384, 400, 53, 15, 32, 22, 363], ⟨areaIndex (1,6,8), true, (122541/500000)⟩⟩, ⟨.polynomial 58, [20, 401, 389], ⟨areaIndex (0,2,8), true, (36607/125000)⟩⟩, ⟨.polynomial 82, [407, 45, 8], ⟨areaIndex (0,3,5), true, (111801/200000)⟩⟩, ⟨.polynomial 85, [408, 403, 18], ⟨areaIndex (0,3,8), true, (279243/1000000)⟩⟩, ⟨.polynomial 30, [406, 7, 377], ⟨areaIndex (0,4,1), true, (63231/125000)⟩⟩, ⟨.polynomial 31, [19, 13, 371], ⟨areaIndex (0,5,8), true, (580511/1000000)⟩⟩, ⟨.polynomial 32, [403, 400, 13], ⟨areaIndex (2,3,4), true, (13357/40000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,3,4), true, (13357/40000)⟩, ⟨areaIndex (0,5,8), true, (580511/1000000)⟩, ⟨areaIndex (0,4,1), true, (63231/125000)⟩, ⟨areaIndex (0,3,8), true, (279243/1000000)⟩, ⟨areaIndex (0,3,5), true, (111801/200000)⟩, ⟨areaIndex (0,2,8), true, (36607/125000)⟩, ⟨areaIndex (1,6,8), true, (122541/500000)⟩, ⟨areaIndex (3,4,7), true, (128881/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [404, 25, 13], ⟨areaIndex (2,3,5), true, (6067/12500)⟩⟩, ⟨.polynomial 59, [405, 25, 389], ⟨areaIndex (2,3,1), true, (399157/1000000)⟩⟩, ⟨.polynomial 69, [11, 47, 382], ⟨areaIndex (2,4,1), true, (629771/1000000)⟩⟩, ⟨.polynomial 34, [404, 398, 20], ⟨areaIndex (2,4,8), true, (92499/250000)⟩⟩, ⟨.polynomial 70, [364, 399, 33], ⟨areaIndex (2,5,6), false, (349317/1000000)⟩⟩, ⟨.polynomial 35, [25, 60, 378], ⟨areaIndex (2,5,8), true, (71429/100000)⟩⟩, ⟨.polynomial 71, [30, 401, 12], ⟨areaIndex (2,1,8), true, (551239/1000000)⟩⟩, ⟨.polynomial 60, [14, 397, 391], ⟨areaIndex (3,4,5), true, (314881/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,4,5), true, (314881/1000000)⟩, ⟨areaIndex (2,1,8), true, (551239/1000000)⟩, ⟨areaIndex (2,5,8), true, (71429/100000)⟩, ⟨areaIndex (2,5,6), false, (349317/1000000)⟩, ⟨areaIndex (2,4,8), true, (92499/250000)⟩, ⟨areaIndex (2,4,1), true, (629771/1000000)⟩, ⟨areaIndex (2,3,1), true, (399157/1000000)⟩, ⟨areaIndex (2,3,5), true, (6067/12500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 78, [15, 20, 388], ⟨areaIndex (3,4,1), true, (547023/1000000)⟩⟩, ⟨.polynomial 72, [400, 55, 397], ⟨areaIndex (5,1,6), true, (156409/500000)⟩⟩, ⟨.polynomial 36, [400, 26, 383], ⟨areaIndex (3,5,8), true, (183037/500000)⟩⟩, ⟨.polynomial 79, [2], ⟨areaIndex (4,5,1), false, (452977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [384, 407, 419, 38, 421, 21, 390], ⟨areaIndex (4,6,7), true, (99309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [383, 26, 63, 425, 16, 2], ⟨areaIndex (3,6,8), true, (47009/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [382, 398, 35, 423, 40, 415, 39], ⟨areaIndex (2,6,7), true, (14101/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [383, 399, 36, 424, 20, 11, 9], ⟨areaIndex (2,7,8), true, (379373/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,7,8), true, (379373/1000000)⟩, ⟨areaIndex (2,6,7), true, (14101/125000)⟩, ⟨areaIndex (3,6,8), true, (47009/500000)⟩, ⟨areaIndex (4,6,7), true, (99309/1000000)⟩, ⟨areaIndex (4,5,1), false, (452977/1000000)⟩, ⟨areaIndex (3,5,8), true, (183037/500000)⟩, ⟨areaIndex (5,1,6), true, (156409/500000)⟩, ⟨areaIndex (3,4,1), true, (547023/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [384, 400, 37, 425, 423, 33, 45], ⟨areaIndex (6,7,8), true, (165513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [381, 405, 41, 421, 37, 407, 357], ⟨areaIndex (5,6,7), true, (124063/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,5, false⟩, [378, 391, 2, 38, 378], ⟨areaIndex (2,5,7), false, (87609/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [314, 2, 414, 4, 46, 24], ⟨areaIndex (0,2,6), true, (107447/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,5, true⟩, [315, 3, 415, 5, 48, 41, 21], ⟨areaIndex (0,5,6), true, (296913/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [316, 4, 416, 6, 439, 31, 29], ⟨areaIndex (0,1,6), true, (203787/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,5, true⟩, [317, 5, 417, 7, 42, 16], ⟨areaIndex (2,5,6), true, (22143/100000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [318, 6, 418, 8, 68, 16], ⟨areaIndex (2,1,6), true, (53659/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,1,6), true, (53659/250000)⟩, ⟨areaIndex (2,5,6), true, (22143/100000)⟩, ⟨areaIndex (0,1,6), true, (203787/1000000)⟩, ⟨areaIndex (0,5,6), true, (296913/1000000)⟩, ⟨areaIndex (0,2,6), true, (107447/1000000)⟩, ⟨areaIndex (2,5,7), false, (87609/250000)⟩, ⟨areaIndex (5,6,7), true, (124063/1000000)⟩, ⟨areaIndex (6,7,8), true, (165513/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 3,5, true⟩, [319, 7, 419, 9, 389, 414, 13], ⟨areaIndex (3,5,6), false, (313017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [383, 409, 415, 32, 23, 22, 423], ⟨areaIndex (2,1,7), true, (102461/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [383, 406, 38, 33, 45, 408, 401], ⟨areaIndex (5,7,9), true, (102379/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [382, 400, 43, 417, 31, 28], ⟨areaIndex (0,5,7), true, (233377/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [383, 401, 44, 418, 27, 22], ⟨areaIndex (2,5,7), true, (245693/1000000)⟩⟩, ⟨.polynomial 62, [9, 436, 424], ⟨areaIndex (0,2,8), true, (293447/1000000)⟩⟩, ⟨.polynomial 80, [442, 9, 43], ⟨areaIndex (0,3,5), true, (562569/1000000)⟩⟩, ⟨.polynomial 41, [443, 9, 419], ⟨areaIndex (0,3,1), true, (389787/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,3,1), true, (389787/1000000)⟩, ⟨areaIndex (0,3,5), true, (562569/1000000)⟩, ⟨areaIndex (0,2,8), true, (293447/1000000)⟩, ⟨areaIndex (2,5,7), true, (245693/1000000)⟩, ⟨areaIndex (0,5,7), true, (233377/1000000)⟩, ⟨areaIndex (5,7,9), true, (102379/1000000)⟩, ⟨areaIndex (2,1,7), true, (102461/250000)⟩, ⟨areaIndex (3,5,6), false, (313017/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 83, [444, 439, 18], ⟨areaIndex (0,3,8), true, (140009/500000)⟩⟩, ⟨.polynomial 42, [5, 48, 406], ⟨areaIndex (0,5,8), true, (581833/1000000)⟩⟩, ⟨.polynomial 43, [438, 11, 47], ⟨areaIndex (2,3,5), true, (243543/500000)⟩⟩, ⟨.polynomial 44, [439, 20, 46], ⟨areaIndex (2,3,7), true, (9669/31250)⟩⟩, ⟨.polynomial 63, [45, 7, 420], ⟨areaIndex (2,4,5), true, (18677/40000)⟩⟩, ⟨.polynomial 73, [8, 21, 410], ⟨areaIndex (2,5,8), true, (359033/500000)⟩⟩, ⟨.polynomial 64, [14, 433, 44], ⟨areaIndex (2,1,8), true, (276359/500000)⟩⟩, ⟨.polynomial 74, [423, 26, 21], ⟨areaIndex (4,5,6), true, (79093/250000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (4,5,6), true, (79093/250000)⟩, ⟨areaIndex (2,1,8), true, (276359/500000)⟩, ⟨areaIndex (2,5,8), true, (359033/500000)⟩, ⟨areaIndex (2,4,5), true, (18677/40000)⟩, ⟨areaIndex (2,3,7), true, (9669/31250)⟩, ⟨areaIndex (2,3,5), true, (243543/500000)⟩, ⟨areaIndex (0,5,8), true, (581833/1000000)⟩, ⟨areaIndex (0,3,8), true, (140009/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [22, 413, 23], ⟨areaIndex (5,6,8), true, (23911/62500)⟩⟩, ⟨.polynomial 3, [459, 3, 11, 439, 400], ⟨areaIndex (0,2,5), true, (198493/1000000)⟩⟩, ⟨.polynomial 65, [460, 26, 12, 16, 401], ⟨areaIndex (0,2,7), true, (23173/125000)⟩⟩, ⟨.polynomial 48, [0, 438, 13, 28, 338], ⟨areaIndex (0,2,6), true, (13483/125000)⟩⟩, ⟨.polynomial 49, [15, 439, 6, 29, 339], ⟨areaIndex (2,5,6), true, (22251/100000)⟩⟩, ⟨.polynomial 50, [19, 440, 6, 30, 340], ⟨areaIndex (2,1,6), true, (107627/500000)⟩⟩, ⟨.polynomial 5, [14, 35, 13, 437, 416], ⟨areaIndex (3,1,8), true, (334441/1000000)⟩⟩, ⟨.polynomial 84, [459, 36, 14, 60, 417], ⟨areaIndex (3,6,8), true, (9417/100000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (3,6,8), true, (9417/100000)⟩, ⟨areaIndex (3,1,8), true, (334441/1000000)⟩, ⟨areaIndex (2,1,6), true, (107627/500000)⟩, ⟨areaIndex (2,5,6), true, (22251/100000)⟩, ⟨areaIndex (0,2,6), true, (13483/125000)⟩, ⟨areaIndex (0,2,7), true, (23173/125000)⟩, ⟨areaIndex (0,2,5), true, (198493/1000000)⟩, ⟨areaIndex (5,6,8), true, (23911/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 9, [17, 421, 14, 438, 403], ⟨areaIndex (0,5,7), true, (117189/500000)⟩⟩, ⟨.polynomial 10, [14, 422, 11, 439, 404], ⟨areaIndex (2,5,7), true, (246819/1000000)⟩⟩, ⟨.polynomial 75, [15, 23, 68, 440, 31], ⟨areaIndex (3,5,9), true, (92811/500000)⟩⟩, ⟨.polynomial 66, [14, 426, 449, 433, 39], ⟨areaIndex (2,5,9), true, (82833/500000)⟩⟩, ⟨.polynomial 76, [453, 11, 447, 12, 47], ⟨areaIndex (4,6,8), true, (186083/1000000)⟩⟩, ⟨.polynomial 51, [17, 426, 37, 443, 34], ⟨areaIndex (3,7,8), true, (182791/1000000)⟩⟩, ⟨.polynomial 52, [437, 11, 16, 463, 50, 5, 415], ⟨areaIndex (0,7,8), true, (64673/250000)⟩⟩, ⟨.polynomial 86, [47, 450, 15, 458, 68, 51, 415], ⟨areaIndex (3,4,6), true, (148987/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,4,6), true, (148987/1000000)⟩, ⟨areaIndex (0,7,8), true, (64673/250000)⟩, ⟨areaIndex (3,7,8), true, (182791/1000000)⟩, ⟨areaIndex (4,6,8), true, (186083/1000000)⟩, ⟨areaIndex (2,5,9), true, (82833/500000)⟩, ⟨areaIndex (3,5,9), true, (92811/500000)⟩, ⟨areaIndex (2,5,7), true, (246819/1000000)⟩, ⟨areaIndex (0,5,7), true, (117189/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 18, [447, 451, 46, 459, 444, 18, 415], ⟨areaIndex (3,5,6), true, (173601/1000000)⟩⟩, ⟨.polynomial 53, [448, 41, 397, 460, 447, 18, 417], ⟨areaIndex (3,1,7), true, (81881/250000)⟩⟩, ⟨.polynomial 54, [1, 42, 40, 461, 448, 453, 418], ⟨areaIndex (3,6,7), true, (1634/15625)⟩⟩, ⟨.polynomial 19, [61, 449, 439, 28, 468, 450, 417], ⟨areaIndex (0,1,7), true, (160529/500000)⟩⟩, ⟨.polynomial 26, [18, 438, 22, 469, 30, 444, 427], ⟨areaIndex (2,4,7), true, (64517/500000)⟩⟩, ⟨.polynomial 56, [29, 439, 14, 470, 28, 441, 355], ⟨areaIndex (0,1,8), true, (182961/500000)⟩⟩, ⟨.polynomial 81, [62, 435, 1, 51, 26, 445, 422], ⟨areaIndex (3,4,7), true, (65061/500000)⟩⟩, ⟨.polynomial 87, [52, 41, 29, 451, 30, 53, 433], ⟨areaIndex (1,6,8), true, (24723/100000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (1,6,8), true, (24723/100000)⟩, ⟨areaIndex (3,4,7), true, (65061/500000)⟩, ⟨areaIndex (0,1,8), true, (182961/500000)⟩, ⟨areaIndex (2,4,7), true, (64517/500000)⟩, ⟨areaIndex (0,1,7), true, (160529/500000)⟩, ⟨areaIndex (3,6,7), true, (1634/15625)⟩, ⟨areaIndex (3,1,7), true, (81881/250000)⟩, ⟨areaIndex (3,5,6), true, (173601/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 58, [20, 471, 459], ⟨areaIndex (0,2,8), true, (36733/125000)⟩⟩, ⟨.polynomial 82, [477, 44, 8], ⟨areaIndex (0,3,5), true, (281757/500000)⟩⟩, ⟨.polynomial 85, [478, 473, 18], ⟨areaIndex (0,3,8), true, (28017/100000)⟩⟩, ⟨.polynomial 30, [476, 7, 447], ⟨areaIndex (0,4,1), true, (253529/500000)⟩⟩, ⟨.polynomial 31, [19, 13, 441], ⟨areaIndex (0,5,8), true, (58607/100000)⟩⟩, ⟨.polynomial 32, [473, 470, 13], ⟨areaIndex (2,3,4), true, (334987/1000000)⟩⟩, ⟨.polynomial 33, [474, 25, 13], ⟨areaIndex (2,3,5), true, (489111/1000000)⟩⟩, ⟨.polynomial 59, [475, 25, 459], ⟨areaIndex (2,3,1), true, (200627/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,3,1), true, (200627/500000)⟩, ⟨areaIndex (2,3,5), true, (489111/1000000)⟩, ⟨areaIndex (2,3,4), true, (334987/1000000)⟩, ⟨areaIndex (0,5,8), true, (58607/100000)⟩, ⟨areaIndex (0,4,1), true, (253529/500000)⟩, ⟨areaIndex (0,3,8), true, (28017/100000)⟩, ⟨areaIndex (0,3,5), true, (281757/500000)⟩, ⟨areaIndex (0,2,8), true, (36733/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 69, [11, 46, 452], ⟨areaIndex (2,4,1), true, (315939/500000)⟩⟩, ⟨.polynomial 34, [474, 468, 20], ⟨areaIndex (2,4,8), true, (372083/1000000)⟩⟩, ⟨.polynomial 70, [434, 469, 33], ⟨areaIndex (2,5,6), false, (347233/1000000)⟩⟩, ⟨.polynomial 35, [25, 59, 448], ⟨areaIndex (2,5,8), true, (89899/125000)⟩⟩, ⟨.polynomial 71, [30, 471, 12], ⟨areaIndex (2,1,8), true, (138871/250000)⟩⟩, ⟨.polynomial 60, [14, 467, 461], ⟨areaIndex (3,4,5), true, (158061/500000)⟩⟩, ⟨.polynomial 78, [15, 20, 458], ⟨areaIndex (3,4,1), true, (275323/500000)⟩⟩, ⟨.polynomial 72, [470, 54, 467], ⟨areaIndex (5,1,6), true, (39421/125000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (5,1,6), true, (39421/125000)⟩, ⟨areaIndex (3,4,1), true, (275323/500000)⟩, ⟨areaIndex (3,4,5), true, (158061/500000)⟩, ⟨areaIndex (2,1,8), true, (138871/250000)⟩, ⟨areaIndex (2,5,8), true, (89899/125000)⟩, ⟨areaIndex (2,5,6), false, (347233/1000000)⟩, ⟨areaIndex (2,4,8), true, (372083/1000000)⟩, ⟨areaIndex (2,4,1), true, (315939/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 36, [470, 26, 453], ⟨areaIndex (3,5,8), true, (368791/1000000)⟩⟩, ⟨.polynomial 79, [2], ⟨areaIndex (4,5,1), false, (224677/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [454, 477, 489, 38, 491, 21, 460], ⟨areaIndex (4,6,7), true, (99453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [453, 26, 62, 495, 16, 2], ⟨areaIndex (3,6,8), true, (11849/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [452, 468, 35, 493, 40, 485, 39], ⟨areaIndex (2,6,7), true, (56673/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [453, 469, 36, 494, 20, 11, 9], ⟨areaIndex (2,7,8), true, (23849/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [454, 470, 37, 495, 493, 33, 45], ⟨areaIndex (6,7,8), true, (41717/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [451, 475, 41, 491, 37, 477, 427], ⟨areaIndex (5,6,7), true, (124341/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (5,6,7), true, (124341/1000000)⟩, ⟨areaIndex (6,7,8), true, (41717/250000)⟩, ⟨areaIndex (2,7,8), true, (23849/62500)⟩, ⟨areaIndex (2,6,7), true, (56673/500000)⟩, ⟨areaIndex (3,6,8), true, (11849/125000)⟩, ⟨areaIndex (4,6,7), true, (99453/1000000)⟩, ⟨areaIndex (4,5,1), false, (224677/500000)⟩, ⟨areaIndex (3,5,8), true, (368791/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 2,5, false⟩, [448, 461, 2, 38, 448], ⟨areaIndex (2,5,7), false, (13929/40000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [384, 2, 484, 4, 46, 24], ⟨areaIndex (0,2,6), true, (108303/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,5, true⟩, [385, 3, 485, 5, 48, 41, 21], ⟨areaIndex (0,5,6), true, (149883/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [386, 4, 486, 6, 509, 31, 29], ⟨areaIndex (0,1,6), true, (204721/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,5, true⟩, [387, 5, 487, 7, 42, 16], ⟨areaIndex (2,5,6), true, (44767/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [388, 6, 488, 8, 67, 16], ⟨areaIndex (2,1,6), true, (216563/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 3,5, true⟩, [389, 7, 489, 9, 459, 484, 13], ⟨areaIndex (3,5,6), false, (31107/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [453, 479, 485, 32, 23, 22, 493], ⟨areaIndex (2,1,7), true, (205343/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,1,7), true, (205343/500000)⟩, ⟨areaIndex (3,5,6), false, (31107/100000)⟩, ⟨areaIndex (2,1,6), true, (216563/1000000)⟩, ⟨areaIndex (2,5,6), true, (44767/200000)⟩, ⟨areaIndex (0,1,6), true, (204721/1000000)⟩, ⟨areaIndex (0,5,6), true, (149883/500000)⟩, ⟨areaIndex (0,2,6), true, (108303/1000000)⟩, ⟨areaIndex (2,5,7), false, (13929/40000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [453, 476, 38, 33, 45, 478, 471], ⟨areaIndex (5,7,9), true, (51419/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [452, 470, 43, 487, 31, 28], ⟨areaIndex (0,5,7), true, (235439/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [453, 471, 44, 488, 27, 22], ⟨areaIndex (2,5,7), true, (49493/200000)⟩⟩, ⟨.polynomial 62, [9, 506, 494], ⟨areaIndex (0,2,8), true, (294303/1000000)⟩⟩, ⟨.polynomial 80, [512, 9, 43], ⟨areaIndex (0,3,5), true, (566367/1000000)⟩⟩, ⟨.polynomial 41, [513, 9, 489], ⟨areaIndex (0,3,1), true, (390721/1000000)⟩⟩, ⟨.polynomial 83, [514, 509, 18], ⟨areaIndex (0,3,8), true, (35099/125000)⟩⟩, ⟨.polynomial 42, [5, 48, 476], ⟨areaIndex (0,5,8), true, (587131/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,5,8), true, (587131/1000000)⟩, ⟨areaIndex (0,3,8), true, (35099/125000)⟩, ⟨areaIndex (0,3,1), true, (390721/1000000)⟩, ⟨areaIndex (0,3,5), true, (566367/1000000)⟩, ⟨areaIndex (0,2,8), true, (294303/1000000)⟩, ⟨areaIndex (2,5,7), true, (49493/200000)⟩, ⟨areaIndex (0,5,7), true, (235439/1000000)⟩, ⟨areaIndex (5,7,9), true, (51419/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 43, [508, 11, 47], ⟨areaIndex (2,3,5), true, (122609/250000)⟩⟩, ⟨.polynomial 44, [509, 20, 46], ⟨areaIndex (2,3,7), true, (155461/500000)⟩⟩, ⟨.polynomial 63, [45, 7, 490], ⟨areaIndex (2,4,5), true, (469499/1000000)⟩⟩, ⟨.polynomial 73, [8, 21, 480], ⟨areaIndex (2,5,8), true, (722049/1000000)⟩⟩, ⟨.polynomial 64, [14, 503, 44], ⟨areaIndex (2,1,8), true, (556793/1000000)⟩⟩, ⟨.polynomial 74, [493, 26, 21], ⟨areaIndex (4,5,6), true, (158397/500000)⟩⟩, ⟨.polynomial 47, [22, 483, 23], ⟨areaIndex (5,6,8), true, (384209/1000000)⟩⟩, ⟨.polynomial 3, [529, 3, 11, 509, 470], ⟨areaIndex (0,2,5), true, (99641/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,2,5), true, (99641/500000)⟩, ⟨areaIndex (5,6,8), true, (384209/1000000)⟩, ⟨areaIndex (4,5,6), true, (158397/500000)⟩, ⟨areaIndex (2,1,8), true, (556793/1000000)⟩, ⟨areaIndex (2,5,8), true, (722049/1000000)⟩, ⟨areaIndex (2,4,5), true, (469499/1000000)⟩, ⟨areaIndex (2,3,7), true, (155461/500000)⟩, ⟨areaIndex (2,3,5), true, (122609/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 65, [530, 26, 12, 16, 471], ⟨areaIndex (0,2,7), true, (93171/500000)⟩⟩, ⟨.polynomial 48, [0, 508, 13, 28, 408], ⟨areaIndex (0,2,6), true, (108601/1000000)⟩⟩, ⟨.polynomial 49, [15, 509, 6, 29, 409], ⟨areaIndex (2,5,6), true, (112329/500000)⟩⟩, ⟨.polynomial 50, [19, 510, 6, 30, 410], ⟨areaIndex (2,1,6), true, (27131/125000)⟩⟩, ⟨.polynomial 5, [14, 35, 13, 507, 486], ⟨areaIndex (3,1,8), true, (336519/1000000)⟩⟩, ⟨.polynomial 84, [529, 36, 14, 60, 487], ⟨areaIndex (3,6,8), true, (18983/200000)⟩⟩, ⟨.polynomial 9, [17, 491, 14, 508, 473], ⟨areaIndex (0,5,7), true, (236241/1000000)⟩⟩, ⟨.polynomial 10, [14, 492, 11, 509, 474], ⟨areaIndex (2,5,7), true, (248321/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,5,7), true, (248321/1000000)⟩, ⟨areaIndex (0,5,7), true, (236241/1000000)⟩, ⟨areaIndex (3,6,8), true, (18983/200000)⟩, ⟨areaIndex (3,1,8), true, (336519/1000000)⟩, ⟨areaIndex (2,1,6), true, (27131/125000)⟩, ⟨areaIndex (2,5,6), true, (112329/500000)⟩, ⟨areaIndex (0,2,6), true, (108601/1000000)⟩, ⟨areaIndex (0,2,7), true, (93171/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 75, [15, 23, 68, 510, 31], ⟨areaIndex (3,5,9), true, (4727/25000)⟩⟩, ⟨.polynomial 66, [14, 496, 519, 503, 39], ⟨areaIndex (2,5,9), true, (83767/500000)⟩⟩, ⟨.polynomial 76, [523, 11, 517, 12, 47], ⟨areaIndex (4,6,8), true, (751/4000)⟩⟩, ⟨.polynomial 51, [17, 496, 37, 513, 34], ⟨areaIndex (3,7,8), true, (92473/500000)⟩⟩, ⟨.polynomial 52, [507, 11, 16, 533, 50, 5, 485], ⟨areaIndex (0,7,8), true, (13059/50000)⟩⟩, ⟨.polynomial 86, [47, 520, 15, 528, 68, 51, 485], ⟨areaIndex (3,4,6), true, (150041/1000000)⟩⟩, ⟨.polynomial 18, [517, 521, 46, 529, 514, 18, 485], ⟨areaIndex (3,5,6), true, (6973/40000)⟩⟩, ⟨.polynomial 53, [518, 41, 467, 530, 517, 18, 487], ⟨areaIndex (3,1,7), true, (20589/62500)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (3,1,7), true, (20589/62500)⟩, ⟨areaIndex (3,5,6), true, (6973/40000)⟩, ⟨areaIndex (3,4,6), true, (150041/1000000)⟩, ⟨areaIndex (0,7,8), true, (13059/50000)⟩, ⟨areaIndex (3,7,8), true, (92473/500000)⟩, ⟨areaIndex (4,6,8), true, (751/4000)⟩, ⟨areaIndex (2,5,9), true, (83767/500000)⟩, ⟨areaIndex (3,5,9), true, (4727/25000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 54, [1, 42, 40, 531, 518, 523, 488], ⟨areaIndex (3,6,7), true, (10541/100000)⟩⟩, ⟨.polynomial 19, [61, 519, 509, 28, 538, 520, 487], ⟨areaIndex (0,1,7), true, (322061/1000000)⟩⟩, ⟨.polynomial 26, [18, 508, 22, 539, 30, 514, 497], ⟨areaIndex (2,4,7), true, (25927/200000)⟩⟩, ⟨.polynomial 56, [29, 509, 14, 540, 28, 511, 425], ⟨areaIndex (0,1,8), true, (183651/500000)⟩⟩, ⟨.polynomial 81, [62, 505, 1, 51, 26, 515, 492], ⟨areaIndex (3,4,7), true, (131109/1000000)⟩⟩, ⟨.polynomial 87, [52, 41, 29, 521, 30, 53, 503], ⟨areaIndex (1,6,8), true, (49983/200000)⟩⟩, ⟨.polynomial 58, [20, 541, 529], ⟨areaIndex (0,2,8), true, (294601/1000000)⟩⟩, ⟨.polynomial 82, [547, 44, 8], ⟨areaIndex (0,3,5), true, (567091/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,3,5), true, (567091/1000000)⟩, ⟨areaIndex (0,2,8), true, (294601/1000000)⟩, ⟨areaIndex (1,6,8), true, (49983/200000)⟩, ⟨areaIndex (3,4,7), true, (131109/1000000)⟩, ⟨areaIndex (0,1,8), true, (183651/500000)⟩, ⟨areaIndex (2,4,7), true, (25927/200000)⟩, ⟨areaIndex (0,1,7), true, (322061/1000000)⟩, ⟨areaIndex (3,6,7), true, (10541/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 85, [548, 543, 18], ⟨areaIndex (0,3,8), true, (56183/200000)⟩⟩, ⟨.polynomial 30, [546, 7, 517], ⟨areaIndex (0,4,1), true, (508061/1000000)⟩⟩, ⟨.polynomial 31, [19, 13, 511], ⟨areaIndex (0,5,8), true, (590421/1000000)⟩⟩, ⟨.polynomial 32, [543, 540, 13], ⟨areaIndex (2,3,4), true, (336041/1000000)⟩⟩, ⟨.polynomial 33, [544, 25, 13], ⟨areaIndex (2,3,5), true, (491983/1000000)⟩⟩, ⟨.polynomial 59, [545, 25, 529], ⟨areaIndex (2,3,1), true, (50381/125000)⟩⟩, ⟨.polynomial 69, [11, 46, 522], ⟨areaIndex (2,4,1), true, (633321/1000000)⟩⟩, ⟨.polynomial 34, [544, 538, 20], ⟨areaIndex (2,4,8), true, (299/800)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,4,8), true, (299/800)⟩, ⟨areaIndex (2,4,1), true, (633321/1000000)⟩, ⟨areaIndex (2,3,1), true, (50381/125000)⟩, ⟨areaIndex (2,3,5), true, (491983/1000000)⟩, ⟨areaIndex (2,3,4), true, (336041/1000000)⟩, ⟨areaIndex (0,5,8), true, (590421/1000000)⟩, ⟨areaIndex (0,4,1), true, (508061/1000000)⟩, ⟨areaIndex (0,3,8), true, (56183/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 70, [504, 539, 33], ⟨areaIndex (2,5,6), false, (216/625)⟩⟩, ⟨.polynomial 35, [25, 59, 518], ⟨areaIndex (2,5,8), true, (144581/200000)⟩⟩, ⟨.polynomial 71, [30, 541, 12], ⟨areaIndex (2,1,8), true, (559963/1000000)⟩⟩, ⟨.polynomial 78, [14, 19, 527], ⟨areaIndex (3,4,1), true, (553533/1000000)⟩⟩, ⟨.polynomial 72, [539, 53, 536], ⟨areaIndex (5,1,6), true, (63463/200000)⟩⟩, ⟨.polynomial 36, [539, 25, 522], ⟨areaIndex (3,5,8), true, (185473/500000)⟩⟩, ⟨.polynomial 79, [2], ⟨areaIndex (4,5,1), false, (446467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [523, 546, 558, 37, 560, 20, 529], ⟨areaIndex (4,6,7), true, (99561/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (4,6,7), true, (99561/1000000)⟩, ⟨areaIndex (4,5,1), false, (446467/1000000)⟩, ⟨areaIndex (3,5,8), true, (185473/500000)⟩, ⟨areaIndex (5,1,6), true, (63463/200000)⟩, ⟨areaIndex (3,4,1), true, (553533/1000000)⟩, ⟨areaIndex (2,1,8), true, (559963/1000000)⟩, ⟨areaIndex (2,5,8), true, (144581/200000)⟩, ⟨areaIndex (2,5,6), false, (216/625)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [522, 25, 61, 564, 15, 2], ⟨areaIndex (3,6,8), true, (95401/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [521, 537, 34, 562, 39, 554, 38], ⟨areaIndex (2,6,7), true, (14219/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [522, 538, 35, 563, 19, 10, 8], ⟨areaIndex (2,7,8), true, (191647/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [523, 539, 36, 564, 562, 32, 44], ⟨areaIndex (6,7,8), true, (83979/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [520, 544, 40, 560, 36, 546, 496], ⟨areaIndex (5,6,7), true, (124553/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,5, false⟩, [517, 530, 2, 37, 517], ⟨areaIndex (2,5,7), false, (69303/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [453, 2, 553, 4, 45, 23], ⟨areaIndex (0,2,6), true, (108929/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,5, true⟩, [454, 3, 554, 5, 47, 40, 20], ⟨areaIndex (0,5,6), true, (150987/500000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,5,6), true, (150987/500000)⟩, ⟨areaIndex (0,2,6), true, (108929/1000000)⟩, ⟨areaIndex (2,5,7), false, (69303/200000)⟩, ⟨areaIndex (5,6,7), true, (124553/1000000)⟩, ⟨areaIndex (6,7,8), true, (83979/500000)⟩, ⟨areaIndex (2,7,8), true, (191647/500000)⟩, ⟨areaIndex (2,6,7), true, (14219/125000)⟩, ⟨areaIndex (3,6,8), true, (95401/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [455, 4, 555, 6, 578, 30, 28], ⟨areaIndex (0,1,6), true, (102747/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,5, true⟩, [456, 5, 556, 7, 41, 15], ⟨areaIndex (2,5,6), true, (45133/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [457, 6, 557, 8, 66, 15], ⟨areaIndex (2,1,6), true, (43661/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 3,5, true⟩, [458, 7, 558, 9, 528, 553, 13], ⟨areaIndex (3,5,6), false, (30957/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [522, 548, 554, 31, 22, 21, 562], ⟨areaIndex (2,1,7), true, (205667/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [522, 545, 37, 32, 44, 547, 540], ⟨areaIndex (5,7,9), true, (51603/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [521, 539, 42, 556, 30, 27], ⟨areaIndex (0,5,7), true, (237063/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [522, 540, 43, 557, 26, 21], ⟨areaIndex (2,5,7), true, (248813/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,5,7), true, (248813/1000000)⟩, ⟨areaIndex (0,5,7), true, (237063/1000000)⟩, ⟨areaIndex (5,7,9), true, (51603/500000)⟩, ⟨areaIndex (2,1,7), true, (205667/500000)⟩, ⟨areaIndex (3,5,6), false, (30957/100000)⟩, ⟨areaIndex (2,1,6), true, (43661/200000)⟩, ⟨areaIndex (2,5,6), true, (45133/200000)⟩, ⟨areaIndex (0,1,6), true, (102747/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 62, [9, 575, 563], ⟨areaIndex (0,2,8), true, (294929/1000000)⟩⟩, ⟨.polynomial 80, [581, 9, 42], ⟨areaIndex (0,3,5), true, (569299/1000000)⟩⟩, ⟨.polynomial 41, [582, 9, 558], ⟨areaIndex (0,3,1), true, (195747/500000)⟩⟩, ⟨.polynomial 83, [583, 578, 18], ⟨areaIndex (0,3,8), true, (281401/1000000)⟩⟩, ⟨.polynomial 42, [5, 47, 545], ⟨areaIndex (0,5,8), true, (591243/1000000)⟩⟩, ⟨.polynomial 43, [577, 11, 46], ⟨areaIndex (2,3,5), true, (49299/100000)⟩⟩, ⟨.polynomial 44, [578, 20, 45], ⟨areaIndex (2,3,7), true, (156081/500000)⟩⟩, ⟨.polynomial 63, [44, 7, 559], ⟨areaIndex (2,4,5), true, (58931/125000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (2,4,5), true, (58931/125000)⟩, ⟨areaIndex (2,3,7), true, (156081/500000)⟩, ⟨areaIndex (2,3,5), true, (49299/100000)⟩, ⟨areaIndex (0,5,8), true, (591243/1000000)⟩, ⟨areaIndex (0,3,8), true, (281401/1000000)⟩, ⟨areaIndex (0,3,1), true, (195747/500000)⟩, ⟨areaIndex (0,3,5), true, (569299/1000000)⟩, ⟨areaIndex (0,2,8), true, (294929/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 73, [8, 21, 549], ⟨areaIndex (2,5,8), true, (725107/1000000)⟩⟩, ⟨.polynomial 64, [14, 572, 43], ⟨areaIndex (2,1,8), true, (28061/50000)⟩⟩, ⟨.polynomial 74, [562, 26, 21], ⟨areaIndex (4,5,6), true, (158557/500000)⟩⟩, ⟨.polynomial 47, [22, 552, 23], ⟨areaIndex (5,6,8), true, (385511/1000000)⟩⟩, ⟨.polynomial 3, [598, 3, 11, 578, 539], ⟨areaIndex (0,2,5), true, (99937/500000)⟩⟩, ⟨.polynomial 65, [599, 26, 12, 16, 540], ⟨areaIndex (0,2,7), true, (93533/500000)⟩⟩, ⟨.polynomial 48, [0, 577, 13, 28, 477], ⟨areaIndex (0,2,6), true, (54577/500000)⟩⟩, ⟨.polynomial 49, [15, 578, 6, 29, 478], ⟨areaIndex (2,5,6), true, (2263/10000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (2,5,6), true, (2263/10000)⟩, ⟨areaIndex (0,2,6), true, (54577/500000)⟩, ⟨areaIndex (0,2,7), true, (93533/500000)⟩, ⟨areaIndex (0,2,5), true, (99937/500000)⟩, ⟨areaIndex (5,6,8), true, (385511/1000000)⟩, ⟨areaIndex (4,5,6), true, (158557/500000)⟩, ⟨areaIndex (2,1,8), true, (28061/50000)⟩, ⟨areaIndex (2,5,8), true, (725107/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 50, [19, 579, 6, 30, 479], ⟨areaIndex (2,1,6), true, (218741/1000000)⟩⟩, ⟨.polynomial 5, [14, 35, 13, 576, 555], ⟨areaIndex (3,1,8), true, (169091/500000)⟩⟩, ⟨.polynomial 84, [598, 36, 14, 59, 556], ⟨areaIndex (3,6,8), true, (47749/500000)⟩⟩, ⟨.polynomial 9, [17, 560, 14, 577, 542], ⟨areaIndex (0,5,7), true, (237683/1000000)⟩⟩, ⟨.polynomial 10, [14, 561, 11, 578, 543], ⟨areaIndex (2,5,7), true, (249471/1000000)⟩⟩, ⟨.polynomial 75, [15, 23, 67, 579, 31], ⟨areaIndex (3,5,9), true, (38359/200000)⟩⟩, ⟨.polynomial 66, [14, 565, 588, 572, 39], ⟨areaIndex (2,5,9), true, (2641/15625)⟩⟩, ⟨.polynomial 76, [592, 11, 586, 12, 46], ⟨areaIndex (4,6,8), true, (94537/500000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (4,6,8), true, (94537/500000)⟩, ⟨areaIndex (2,5,9), true, (2641/15625)⟩, ⟨areaIndex (3,5,9), true, (38359/200000)⟩, ⟨areaIndex (2,5,7), true, (249471/1000000)⟩, ⟨areaIndex (0,5,7), true, (237683/1000000)⟩, ⟨areaIndex (3,6,8), true, (47749/500000)⟩, ⟨areaIndex (3,1,8), true, (169091/500000)⟩, ⟨areaIndex (2,1,6), true, (218741/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 51, [17, 565, 37, 582, 34], ⟨areaIndex (3,7,8), true, (186651/1000000)⟩⟩, ⟨.polynomial 88, [39, 566, 38, 36, 35], ⟨areaIndex (6,7,8), true, (84151/500000)⟩⟩, ⟨.polynomial 52, [577, 12, 17, 603, 50, 6, 555], ⟨areaIndex (0,7,8), true, (131563/500000)⟩⟩, ⟨.polynomial 18, [586, 590, 46, 598, 583, 18, 554], ⟨areaIndex (3,5,6), true, (1093/6250)⟩⟩, ⟨.polynomial 53, [587, 41, 536, 599, 586, 18, 556], ⟨areaIndex (3,1,7), true, (331037/1000000)⟩⟩, ⟨.polynomial 54, [1, 42, 40, 600, 587, 592, 557], ⟨areaIndex (3,6,7), true, (53027/500000)⟩⟩, ⟨.polynomial 19, [60, 588, 578, 28, 607, 589, 556], ⟨areaIndex (0,1,7), true, (10089/31250)⟩⟩, ⟨.polynomial 26, [18, 577, 22, 608, 30, 583, 566], ⟨areaIndex (2,4,7), true, (130091/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,4,7), true, (130091/1000000)⟩, ⟨areaIndex (0,1,7), true, (10089/31250)⟩, ⟨areaIndex (3,6,7), true, (53027/500000)⟩, ⟨areaIndex (3,1,7), true, (331037/1000000)⟩, ⟨areaIndex (3,5,6), true, (1093/6250)⟩, ⟨areaIndex (0,7,8), true, (131563/500000)⟩, ⟨areaIndex (6,7,8), true, (84151/500000)⟩, ⟨areaIndex (3,7,8), true, (186651/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 56, [29, 578, 14, 609, 28, 580, 494], ⟨areaIndex (0,1,8), true, (368411/1000000)⟩⟩, ⟨.polynomial 81, [61, 574, 1, 51, 26, 584, 561], ⟨areaIndex (3,4,7), true, (131913/1000000)⟩⟩, ⟨.polynomial 87, [52, 41, 29, 590, 30, 53, 572], ⟨areaIndex (1,6,8), true, (25203/100000)⟩⟩, ⟨.polynomial 58, [20, 610, 598], ⟨areaIndex (0,2,8), true, (147577/500000)⟩⟩, ⟨.polynomial 82, [616, 44, 8], ⟨areaIndex (0,3,5), true, (284927/500000)⟩⟩, ⟨.polynomial 85, [617, 612, 18], ⟨areaIndex (0,3,8), true, (140749/500000)⟩⟩, ⟨.polynomial 30, [615, 7, 586], ⟨areaIndex (0,4,1), true, (31803/62500)⟩⟩, ⟨.polynomial 31, [19, 12, 580], ⟨areaIndex (0,5,8), true, (593809/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,5,8), true, (593809/1000000)⟩, ⟨areaIndex (0,4,1), true, (31803/62500)⟩, ⟨areaIndex (0,3,8), true, (140749/500000)⟩, ⟨areaIndex (0,3,5), true, (284927/500000)⟩, ⟨areaIndex (0,2,8), true, (147577/500000)⟩, ⟨areaIndex (1,6,8), true, (25203/100000)⟩, ⟨areaIndex (3,4,7), true, (131913/1000000)⟩, ⟨areaIndex (0,1,8), true, (368411/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 33, [612, 24, 12], ⟨areaIndex (2,3,5), true, (24709/50000)⟩⟩, ⟨.polynomial 59, [613, 24, 597], ⟨areaIndex (2,3,1), true, (404741/1000000)⟩⟩, ⟨.polynomial 69, [10, 45, 590], ⟨areaIndex (2,4,1), true, (25377/40000)⟩⟩, ⟨.polynomial 34, [612, 606, 19], ⟨areaIndex (2,4,8), true, (187537/500000)⟩⟩, ⟨.polynomial 35, [23, 57, 585], ⟨areaIndex (2,5,8), true, (145153/200000)⟩⟩, ⟨.polynomial 71, [28, 608, 10], ⟨areaIndex (2,1,8), true, (563771/1000000)⟩⟩, ⟨.polynomial 72, [605, 50, 602], ⟨areaIndex (5,1,6), true, (63763/200000)⟩⟩, ⟨.polynomial 36, [605, 22, 588], ⟨areaIndex (3,5,8), true, (372651/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,5,8), true, (372651/1000000)⟩, ⟨areaIndex (5,1,6), true, (63763/200000)⟩, ⟨areaIndex (2,1,8), true, (563771/1000000)⟩, ⟨areaIndex (2,5,8), true, (145153/200000)⟩, ⟨areaIndex (2,4,8), true, (187537/500000)⟩, ⟨areaIndex (2,4,1), true, (25377/40000)⟩, ⟨areaIndex (2,3,1), true, (404741/1000000)⟩, ⟨areaIndex (2,3,5), true, (24709/50000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 37, [59, 589, 22], ⟨areaIndex (5,6,8), true, (77171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [589, 612, 624, 34, 626, 17, 595], ⟨areaIndex (4,6,7), true, (49821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [588, 22, 58, 630, 12, 2], ⟨areaIndex (3,6,8), true, (95877/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [587, 603, 31, 628, 36, 620, 35], ⟨areaIndex (2,6,7), true, (57031/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [588, 604, 32, 629, 16, 8, 7], ⟨areaIndex (2,7,8), true, (384623/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [589, 605, 33, 630, 628, 29, 4], ⟨areaIndex (6,7,8), true, (84437/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [586, 610, 37, 626, 33, 612, 562], ⟨areaIndex (5,6,7), true, (31179/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,5, false⟩, [583, 6, 618, 39, 583], ⟨areaIndex (2,5,6), false, (171977/500000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (2,5,6), false, (171977/500000)⟩, ⟨areaIndex (5,6,7), true, (31179/250000)⟩, ⟨areaIndex (6,7,8), true, (84437/500000)⟩, ⟨areaIndex (2,7,8), true, (384623/1000000)⟩, ⟨areaIndex (2,6,7), true, (57031/500000)⟩, ⟨areaIndex (3,6,8), true, (95877/1000000)⟩, ⟨areaIndex (4,6,7), true, (49821/500000)⟩, ⟨areaIndex (5,6,8), true, (77171/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 2,5, false⟩, [584, 597, 3, 35, 584], ⟨areaIndex (2,5,7), false, (172593/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [520, 3, 620, 5, 43, 21], ⟨areaIndex (0,2,6), true, (27351/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,5, true⟩, [521, 4, 621, 6, 45, 38, 18], ⟨areaIndex (0,5,6), true, (151839/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [522, 5, 622, 7, 645, 28, 26], ⟨areaIndex (0,1,6), true, (25763/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,5, true⟩, [523, 6, 623, 8, 39, 15], ⟨areaIndex (2,5,6), true, (227073/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [524, 7, 624, 9, 64, 15], ⟨areaIndex (2,1,6), true, (219737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [588, 614, 620, 28, 20, 19, 628], ⟨areaIndex (2,1,7), true, (411893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [588, 611, 34, 29, 41, 613, 606], ⟨areaIndex (5,7,9), true, (51747/500000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (5,7,9), true, (51747/500000)⟩, ⟨areaIndex (2,1,7), true, (411893/1000000)⟩, ⟨areaIndex (2,1,6), true, (219737/1000000)⟩, ⟨areaIndex (2,5,6), true, (227073/1000000)⟩, ⟨areaIndex (0,1,6), true, (25763/125000)⟩, ⟨areaIndex (0,5,6), true, (151839/500000)⟩, ⟨areaIndex (0,2,6), true, (27351/250000)⟩, ⟨areaIndex (2,5,7), false, (172593/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [587, 605, 39, 622, 27, 24], ⟨areaIndex (0,5,7), true, (119161/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [588, 606, 40, 623, 24, 20], ⟨areaIndex (2,5,7), true, (249849/1000000)⟩⟩, ⟨.polynomial 62, [8, 641, 629], ⟨areaIndex (0,2,8), true, (73851/250000)⟩⟩, ⟨.polynomial 80, [647, 8, 39], ⟨areaIndex (0,3,5), true, (285779/500000)⟩⟩, ⟨.polynomial 41, [648, 8, 624], ⟨areaIndex (0,3,1), true, (49013/125000)⟩⟩, ⟨.polynomial 83, [649, 644, 18], ⟨areaIndex (0,3,8), true, (281877/1000000)⟩⟩, ⟨.polynomial 89, [647, 5, 622], ⟨areaIndex (0,4,5), true, (212161/500000)⟩⟩, ⟨.polynomial 42, [6, 44, 612], ⟨areaIndex (0,5,8), true, (37153/62500)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,5,8), true, (37153/62500)⟩, ⟨areaIndex (0,4,5), true, (212161/500000)⟩, ⟨areaIndex (0,3,8), true, (281877/1000000)⟩, ⟨areaIndex (0,3,1), true, (49013/125000)⟩, ⟨areaIndex (0,3,5), true, (285779/500000)⟩, ⟨areaIndex (0,2,8), true, (73851/250000)⟩, ⟨areaIndex (2,5,7), true, (249849/1000000)⟩, ⟨areaIndex (0,5,7), true, (119161/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 43, [644, 11, 44], ⟨areaIndex (2,3,5), true, (494953/1000000)⟩⟩, ⟨.polynomial 44, [645, 21, 43], ⟨areaIndex (2,3,7), true, (78279/250000)⟩⟩, ⟨.polynomial 73, [8, 21, 615], ⟨areaIndex (2,5,8), true, (45467/62500)⟩⟩, ⟨.polynomial 64, [13, 638, 40], ⟨areaIndex (2,1,8), true, (564767/1000000)⟩⟩, ⟨.polynomial 74, [628, 26, 21], ⟨areaIndex (4,5,6), true, (158679/500000)⟩⟩, ⟨.polynomial 47, [22, 618, 23], ⟨areaIndex (5,6,8), true, (38659/100000)⟩⟩, ⟨.polynomial 3, [664, 3, 11, 644, 605], ⟨areaIndex (0,2,5), true, (200329/1000000)⟩⟩, ⟨.polynomial 65, [665, 26, 12, 16, 606], ⟨areaIndex (0,2,7), true, (187643/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (0,2,7), true, (187643/1000000)⟩, ⟨areaIndex (0,2,5), true, (200329/1000000)⟩, ⟨areaIndex (5,6,8), true, (38659/100000)⟩, ⟨areaIndex (4,5,6), true, (158679/500000)⟩, ⟨areaIndex (2,1,8), true, (564767/1000000)⟩, ⟨areaIndex (2,5,8), true, (45467/62500)⟩, ⟨areaIndex (2,3,7), true, (78279/250000)⟩, ⟨areaIndex (2,3,5), true, (494953/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 48, [0, 643, 13, 28, 543], ⟨areaIndex (0,2,6), true, (5479/50000)⟩⟩, ⟨.polynomial 49, [15, 644, 6, 29, 544], ⟨areaIndex (2,5,6), true, (113783/500000)⟩⟩, ⟨.polynomial 50, [19, 645, 6, 30, 545], ⟨areaIndex (2,1,6), true, (55023/250000)⟩⟩, ⟨.polynomial 84, [663, 35, 13, 55, 621], ⟨areaIndex (3,6,8), true, (95953/1000000)⟩⟩, ⟨.polynomial 9, [16, 625, 12, 642, 607], ⟨areaIndex (0,5,7), true, (119401/500000)⟩⟩, ⟨.polynomial 10, [12, 626, 10, 643, 608], ⟨areaIndex (2,5,7), true, (250357/1000000)⟩⟩, ⟨.polynomial 75, [13, 22, 63, 644, 29], ⟨areaIndex (3,5,9), true, (38787/200000)⟩⟩, ⟨.polynomial 76, [656, 9, 650, 10, 31], ⟨areaIndex (4,6,8), true, (2974/15625)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (4,6,8), true, (2974/15625)⟩, ⟨areaIndex (3,5,9), true, (38787/200000)⟩, ⟨areaIndex (2,5,7), true, (250357/1000000)⟩, ⟨areaIndex (0,5,7), true, (119401/500000)⟩, ⟨areaIndex (3,6,8), true, (95953/1000000)⟩, ⟨areaIndex (2,1,6), true, (55023/250000)⟩, ⟨areaIndex (2,5,6), true, (113783/500000)⟩, ⟨areaIndex (0,2,6), true, (5479/50000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 51, [14, 629, 35, 646, 31], ⟨areaIndex (3,7,8), true, (11749/62500)⟩⟩, ⟨.polynomial 88, [37, 630, 36, 34, 32], ⟨areaIndex (6,7,8), true, (33939/200000)⟩⟩, ⟨.polynomial 90, [19, 653, 641, 9, 18, 659, 34], ⟨areaIndex (0,4,8), true, (4767/15625)⟩⟩, ⟨.polynomial 18, [650, 654, 44, 662, 647, 16, 618], ⟨areaIndex (3,5,6), true, (175309/1000000)⟩⟩, ⟨.polynomial 54, [0, 39, 37, 663, 650, 655, 620], ⟨areaIndex (3,6,7), true, (26639/250000)⟩⟩, ⟨.polynomial 19, [54, 651, 641, 25, 670, 652, 619], ⟨areaIndex (0,1,7), true, (161729/500000)⟩⟩, ⟨.polynomial 25, [15, 6, 22, 663, 27, 17, 622], ⟨areaIndex (0,4,6), true, (227467/1000000)⟩⟩, ⟨.polynomial 26, [16, 641, 20, 672, 28, 647, 630], ⟨areaIndex (2,4,7), true, (65221/500000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (2,4,7), true, (65221/500000)⟩, ⟨areaIndex (0,4,6), true, (227467/1000000)⟩, ⟨areaIndex (0,1,7), true, (161729/500000)⟩, ⟨areaIndex (3,6,7), true, (26639/250000)⟩, ⟨areaIndex (3,5,6), true, (175309/1000000)⟩, ⟨areaIndex (0,4,8), true, (4767/15625)⟩, ⟨areaIndex (6,7,8), true, (33939/200000)⟩, ⟨areaIndex (3,7,8), true, (11749/62500)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 87, [48, 36, 24, 652, 26, 49, 634], ⟨areaIndex (1,6,8), true, (253687/1000000)⟩⟩, ⟨.polynomial 58, [16, 672, 660], ⟨areaIndex (0,2,8), true, (14779/50000)⟩⟩, ⟨.polynomial 85, [678, 673, 14], ⟨areaIndex (0,3,8), true, (281953/1000000)⟩⟩, ⟨.polynomial 30, [676, 5, 647], ⟨areaIndex (0,4,1), true, (254729/500000)⟩⟩, ⟨.polynomial 33, [672, 18, 8], ⟨areaIndex (2,3,5), true, (3967/8000)⟩⟩, ⟨.polynomial 91, [673, 49, 8], ⟨areaIndex (2,3,7), true, (156809/500000)⟩⟩, ⟨.polynomial 92, [6, 16, 654], ⟨areaIndex (2,4,5), true, (473799/1000000)⟩⟩, ⟨.polynomial 34, [672, 666, 15], ⟨areaIndex (2,4,8), true, (23521/62500)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (2,4,8), true, (23521/62500)⟩, ⟨areaIndex (2,4,5), true, (473799/1000000)⟩, ⟨areaIndex (2,3,7), true, (156809/500000)⟩, ⟨areaIndex (2,3,5), true, (3967/8000)⟩, ⟨areaIndex (0,4,1), true, (254729/500000)⟩, ⟨areaIndex (0,3,8), true, (281953/1000000)⟩, ⟨areaIndex (0,2,8), true, (14779/50000)⟩, ⟨areaIndex (1,6,8), true, (253687/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 35, [18, 51, 645], ⟨areaIndex (2,5,8), true, (36399/50000)⟩⟩, ⟨.polynomial 71, [22, 668, 8], ⟨areaIndex (2,1,8), true, (566779/1000000)⟩⟩, ⟨.polynomial 36, [664, 17, 647], ⟨areaIndex (3,5,8), true, (11687/31250)⟩⟩, ⟨.polynomial 37, [52, 648, 17], ⟨areaIndex (5,6,8), true, (387411/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [644, 660, 23, 685, 27, 677, 26], ⟨areaIndex (2,6,7), true, (1143/10000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [645, 661, 24, 686, 11, 5, 4], ⟨areaIndex (2,7,8), true, (385739/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [646, 662, 25, 687, 685, 22, 2], ⟨areaIndex (6,7,8), true, (169713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [643, 667, 28, 683, 25, 669, 619], ⟨areaIndex (5,6,7), true, (124841/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (5,6,7), true, (124841/1000000)⟩, ⟨areaIndex (6,7,8), true, (169713/1000000)⟩, ⟨areaIndex (2,7,8), true, (385739/1000000)⟩, ⟨areaIndex (2,6,7), true, (1143/10000)⟩, ⟨areaIndex (5,6,8), true, (387411/1000000)⟩, ⟨areaIndex (3,5,8), true, (11687/31250)⟩, ⟨areaIndex (2,1,8), true, (566779/1000000)⟩, ⟨areaIndex (2,5,8), true, (36399/50000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 2,5, false⟩, [640, 653, 2, 26, 640], ⟨areaIndex (2,5,7), false, (34407/100000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,5, true⟩, [576, 2, 676, 4, 27, 8], ⟨areaIndex (2,5,6), true, (114081/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [577, 3, 677, 5, 51, 8], ⟨areaIndex (2,1,6), true, (27609/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,7, false⟩, [578, 4, 678, 6, 2, 656], ⟨areaIndex (5,6,7), false, (168477/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [639, 657, 27, 674, 15, 11], ⟨areaIndex (2,5,7), true, (5013/20000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (2,5,7), true, (5013/20000)⟩, ⟨areaIndex (5,6,7), false, (168477/1000000)⟩, ⟨areaIndex (2,1,6), true, (27609/125000)⟩, ⟨areaIndex (2,5,6), true, (114081/500000)⟩, ⟨areaIndex (2,5,7), false, (34407/100000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-281953/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-49013/125000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-4767/15625),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-254729/500000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-3967/8000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-23521/62500),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-36399/50000),[])]
def factor7 : Polynomial := [((526201/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-11687/31250),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-38787/200000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-114081/500000),[])]
def factor15 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-27609/125000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-156809/500000),[])]
def factor17 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((255231/1000000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-5013/20000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((34407/100000),[])]
def factor21 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-1143/10000),[])]
def factor22 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-124841/1000000),[])]
def factor23 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((168477/1000000),[])]
def factor24 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-227467/1000000),[])]
def factor27 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,8), true, (281953/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((281953/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (49013/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((49013/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (4767/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((4767/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (254729/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((254729/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (3967/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((3967/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (23521/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((23521/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,8), true, (36399/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((36399/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,5), true, (473799/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((473799/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,8), true, (11687/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((11687/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,9), true, (38787/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((38787/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (114081/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((114081/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (27609/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((27609/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (156809/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((156809/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), false, (255231/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((255231/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (5013/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((5013/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), false, (34407/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,5,7)) ≤ (((34407/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (1143/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((1143/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (124841/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((124841/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), false, (168477/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,6,7)) ≤ (((168477/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (227467/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((227467/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((6189/50000),(39697/250000)), ((123589/1000000),(137207/1000000)), ((77433/125000),(42527/62500)), ((740273/1000000),(218729/250000)), ((265527/500000),(23959/40000)), ((12797/20000),(828927/1000000)), ((209901/500000),(215573/500000)), ((91013/500000),(48713/250000)), ((39489/62500),(152583/200000)), ((316183/500000),(771013/1000000)), ((480621/500000),1), ((137213/1000000),(9107/25000)), ((123589/1000000),(82729/200000)), ((840559/1000000),1)]

def box0 : Box := [((6189/50000),(183381/500000)), ((123589/1000000),(379041/1000000)), ((77433/125000),(218729/250000)), ((531091/1000000),(218729/250000)), ((265527/500000),(218729/250000)), ((316619/500000),(43811/50000)), ((176921/500000),(64519/100000)), ((6189/50000),(207337/500000)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((23043/31250),1), ((137213/1000000),(142457/250000)), ((123589/1000000),(31657/55000)), ((351783/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(137213/1000000)⟩, ⟨1,0,false,(428059/1000000)⟩, ⟨1,5,true,(571941/1000000)⟩, ⟨2,11,false,(142457/250000)⟩, ⟨3,0,false,(183381/500000)⟩, ⟨3,5,true,(316619/500000)⟩, ⟨4,1,false,(379041/1000000)⟩, ⟨4,2,true,(77433/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((6189/50000),(183381/500000)), ((123589/1000000),(9233/40000)), ((77433/125000),(42527/62500)), ((283309/500000),(218729/250000)), ((265527/500000),(417071/500000)), ((316619/500000),(43811/50000)), ((176921/500000),(64519/100000)), ((6189/50000),(207337/500000)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((453739/500000),1), ((137213/1000000),(9107/25000)), ((123589/1000000),(31657/55000)), ((351783/500000),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(283309/500000)⟩, ⟨5,11,false,(445511/1000000)⟩, ⟨6,1,false,(9233/40000)⟩, ⟨6,10,true,(453739/500000)⟩, ⟨6,11,false,(9107/25000)⟩, ⟨7,4,false,(417071/500000)⟩, ⟨8,2,false,(436967/500000)⟩, ⟨9,2,false,(42527/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((6189/50000),(183381/500000)), ((123589/1000000),(9233/40000)), ((77433/125000),(42527/62500)), ((283309/500000),(218729/250000)), ((265527/500000),(133443/200000)), ((316619/500000),(828927/1000000)), ((176921/500000),(215573/500000)), ((41753/250000),(207337/500000)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((480621/500000),1), ((137213/1000000),(9107/25000)), ((123589/1000000),(82729/200000)), ((840559/1000000),1)]
def cutGroup2 : List Cut := [⟨9,4,false,(133443/200000)⟩, ⟨9,10,true,(480621/500000)⟩, ⟨10,12,false,(238599/500000)⟩, ⟨11,5,false,(828927/1000000)⟩, ⟨11,12,false,(82729/200000)⟩, ⟨11,13,true,(840559/1000000)⟩, ⟨12,7,true,(41753/250000)⟩, ⟨13,6,false,(215573/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((6189/50000),(183381/500000)), ((123589/1000000),(137207/1000000)), ((77433/125000),(42527/62500)), ((283309/500000),(218729/250000)), ((265527/500000),(23959/40000)), ((12797/20000),(828927/1000000)), ((209901/500000),(215573/500000)), ((41753/250000),(48713/250000)), ((103207/200000),(436967/500000)), ((563207/1000000),(782627/1000000)), ((480621/500000),1), ((137213/1000000),(9107/25000)), ((123589/1000000),(82729/200000)), ((840559/1000000),1)]
def cutGroup3 : List Cut := [⟨13,7,false,(130593/500000)⟩, ⟨14,1,false,(137207/1000000)⟩, ⟨14,4,false,(23959/40000)⟩, ⟨14,6,true,(209901/500000)⟩, ⟨14,7,false,(48713/250000)⟩, ⟨15,5,true,(12797/20000)⟩, ⟨16,9,true,(563207/1000000)⟩, ⟨17,8,false,(436967/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((6189/50000),(183381/500000)), ((123589/1000000),(137207/1000000)), ((77433/125000),(42527/62500)), ((665019/1000000),(218729/250000)), ((265527/500000),(23959/40000)), ((12797/20000),(828927/1000000)), ((209901/500000),(215573/500000)), ((41753/250000),(48713/250000)), ((39489/62500),(152583/200000)), ((316183/500000),(771013/1000000)), ((480621/500000),1), ((137213/1000000),(9107/25000)), ((123589/1000000),(82729/200000)), ((840559/1000000),1)]
def cutGroup4 : List Cut := [⟨18,8,true,(273631/500000)⟩, ⟨19,8,true,(301863/500000)⟩, ⟨20,8,false,(84267/100000)⟩, ⟨21,9,true,(316183/500000)⟩, ⟨22,8,true,(39489/62500)⟩, ⟨23,8,false,(152583/200000)⟩, ⟨24,3,true,(665019/1000000)⟩, ⟨24,9,false,(771013/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨25,0,false,(39697/250000)⟩, ⟨25,7,true,(91013/500000)⟩, ⟨26,3,true,(740273/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor27.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor27 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAEQ hAPR hBPR hCFQ hFQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  exact coordinate_false p hbox hs hstate79


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmpp.bounds_hold p hc hEHQ hACP hAEP hAEQ hAPR
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAEQ hAPR hBPR hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rppmppmmp
