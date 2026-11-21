module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEFBoundsRppmpp

/-! The scalar contradiction of the BC/EF route Rppmpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rppmpppmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (6,5,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (4,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf13 : SFact.Holds W (Bracket.fact (4,6,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 3) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (8,4,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (4,6,2) false
    exact h
  let tb14 := (Bracket.fact (4,6,2) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,9,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,9,2) true) :: tb14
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
  have hf17 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb18 := (Bracket.fact (6,5,3) false) :: tb17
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
  have hf19 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb20 := (Bracket.fact (6,9,3) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb21 := (Bracket.fact (7,9,4) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (468909/1000000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,8), false, (24975095029/55000000000)⟩, ⟨areaIndex (3,4,5), false, (116142108813/250000000000)⟩, ⟨areaIndex (2,3,8), false, (23784758839/55000000000)⟩, ⟨areaIndex (2,3,5), false, (751327/1000000)⟩, ⟨areaIndex (2,3,4), false, (164337003383/250000000000)⟩, ⟨areaIndex (0,1,8), false, (18811/25000)⟩, ⟨areaIndex (0,5,8), false, (43604685521/50000000000)⟩, ⟨areaIndex (0,5,1), false, (4114511219/6250000000)⟩, ⟨areaIndex (0,4,1), false, (18811/25000)⟩, ⟨areaIndex (0,4,5), false, (329957932103/500000000000)⟩, ⟨areaIndex (0,3,8), false, (773395611137/1375000000000)⟩, ⟨areaIndex (0,3,1), false, (4114511219/6250000000)⟩, ⟨areaIndex (0,3,5), false, (218729/250000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (69005065329/275000000000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (7779530901/62500000000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (26769296433/50000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (531091/1000000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (279/1000)⟩, ⟨areaIndex (2,5,1), true, (67997998863/200000000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (531091/1000000)⟩, ⟨areaIndex (2,3,8), true, (279/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (274788011131/500000000000)⟩, ⟨areaIndex (0,3,4), true, (354338798861/1000000000000)⟩, ⟨areaIndex (0,2,7), true, (50670656003/500000000000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (1740250177/10000000000)⟩, ⟨areaIndex (0,2,4), true, (174119159179/1000000000000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (468909/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((468909/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (24975095029/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((24975095029/55000000000))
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
    cap_seed hs (2,3,8) true (23784758839/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((23784758839/55000000000))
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
    cap_seed hs (0,1,8) false (18811/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((18811/25000))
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
    cap_seed hs (0,5,1) true (4114511219/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((4114511219/6250000000))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (69005065329/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-69005065329/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (7779530901/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-7779530901/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (67997998863/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-67997998863/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (531091/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-531091/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,2,7) true (50670656003/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-50670656003/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (1740250177/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-1740250177/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (174119159179/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-174119159179/1000000000000))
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
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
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
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,2,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,2,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 5 4 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 5 7 2 3 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨2,0,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,2,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 3 5 0 2 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 2 6 0 3 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    signed_clause hs C73.terms (by
      have h := p.upper_area.2
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 33, 26], ⟨areaIndex (3,4,7), false, (278569/1000000)⟩⟩, ⟨.polynomial 1, [3, 34, 16], ⟨areaIndex (3,7,8), false, (268093/1000000)⟩⟩, ⟨.polynomial 2, [63, 41, 61, 45, 7], ⟨areaIndex (0,2,8), true, (99157/1000000)⟩⟩, ⟨.polynomial 3, [58, 34, 55, 39, 16], ⟨areaIndex (3,4,6), true, (125083/1000000)⟩⟩, ⟨.polynomial 4, [58, 35, 56, 38, 17], ⟨areaIndex (3,5,6), true, (15327/100000)⟩⟩, ⟨.polynomial 5, [51, 37, 48, 39, 6], ⟨areaIndex (2,3,5), true, (65859/200000)⟩⟩, ⟨.polynomial 5, [52, 38, 49, 40, 11], ⟨areaIndex (3,1,8), true, (18901/62500)⟩⟩, ⟨.polynomial 6, [62, 30, 56, 43, 6], ⟨areaIndex (0,4,1), true, (295599/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,1), true, (295599/1000000)⟩, ⟨areaIndex (3,1,8), true, (18901/62500)⟩, ⟨areaIndex (2,3,5), true, (65859/200000)⟩, ⟨areaIndex (3,5,6), true, (15327/100000)⟩, ⟨areaIndex (3,4,6), true, (125083/1000000)⟩, ⟨areaIndex (0,2,8), true, (99157/1000000)⟩, ⟨areaIndex (3,7,8), false, (268093/1000000)⟩, ⟨areaIndex (3,4,7), false, (278569/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [63, 28, 57, 43, 7], ⟨areaIndex (0,4,8), true, (149343/1000000)⟩⟩, ⟨.polynomial 8, [45, 34, 44, 36, 12], ⟨areaIndex (4,1,8), true, (65617/500000)⟩⟩, ⟨.polynomial 9, [64, 25, 58, 43, 12], ⟨areaIndex (0,5,7), true, (33939/200000)⟩⟩, ⟨.polynomial 10, [45, 26, 44, 30, 13], ⟨areaIndex (5,1,7), true, (2013/12500)⟩⟩, ⟨.polynomial 11, [56, 32, 53, 40, 11], ⟨areaIndex (2,7,8), true, (124191/1000000)⟩⟩, ⟨.polynomial 12, [57, 28, 0, 46, 11], ⟨areaIndex (2,5,7), true, (17483/125000)⟩⟩, ⟨.polynomial 13, [57, 34, 1, 49, 12], ⟨areaIndex (2,4,8), true, (17483/125000)⟩⟩, ⟨.polynomial 14, [36, 76, 53, 70, 0, 67, 27], ⟨areaIndex (2,4,6), true, (97089/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,4,6), true, (97089/1000000)⟩, ⟨areaIndex (2,4,8), true, (17483/125000)⟩, ⟨areaIndex (2,5,7), true, (17483/125000)⟩, ⟨areaIndex (2,7,8), true, (124191/1000000)⟩, ⟨areaIndex (5,1,7), true, (2013/12500)⟩, ⟨areaIndex (0,5,7), true, (33939/200000)⟩, ⟨areaIndex (4,1,8), true, (65617/500000)⟩, ⟨areaIndex (0,4,8), true, (149343/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [32, 77, 54, 70, 55, 68, 28], ⟨areaIndex (2,5,6), true, (183129/1000000)⟩⟩, ⟨.polynomial 16, [50, 8, 32, 72, 49, 66, 28], ⟨areaIndex (3,7,8), true, (110301/1000000)⟩⟩, ⟨.polynomial 17, [71, 2, 49, 78, 70, 60, 24], ⟨areaIndex (0,1,6), true, (140979/1000000)⟩⟩, ⟨.polynomial 18, [56, 57, 44, 64, 54, 2, 21], ⟨areaIndex (2,4,6), true, (28423/250000)⟩⟩, ⟨.polynomial 19, [45, 64, 52, 61, 55, 6, 23], ⟨areaIndex (2,7,8), true, (69851/500000)⟩⟩, ⟨.polynomial 20, [73, 0, 51, 18, 72, 59, 25], ⟨areaIndex (0,6,7), true, (111367/1000000)⟩⟩, ⟨.polynomial 21, [82, 17, 2, 76, 79, 59, 27], ⟨areaIndex (0,4,6), true, (153217/1000000)⟩⟩, ⟨.polynomial 22, [15, 56, 46, 77, 72, 57, 26], ⟨areaIndex (0,1,7), true, (17273/62500)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,1,7), true, (17273/62500)⟩, ⟨areaIndex (0,4,6), true, (153217/1000000)⟩, ⟨areaIndex (0,6,7), true, (111367/1000000)⟩, ⟨areaIndex (2,7,8), true, (69851/500000)⟩, ⟨areaIndex (2,4,6), true, (28423/250000)⟩, ⟨areaIndex (0,1,6), true, (140979/1000000)⟩, ⟨areaIndex (3,7,8), true, (110301/1000000)⟩, ⟨areaIndex (2,5,6), true, (183129/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [73, 56, 44, 78, 15, 57, 27], ⟨areaIndex (0,7,8), true, (39153/200000)⟩⟩, ⟨.polynomial 24, [66, 57, 45, 19, 10, 58, 28], ⟨areaIndex (2,7,8), true, (14977/100000)⟩⟩, ⟨.polynomial 25, [48, 58, 46, 21, 47, 59, 29], ⟨areaIndex (6,7,8), true, (105151/1000000)⟩⟩, ⟨.polynomial 26, [81, 47, 59, 76, 77, 53, 35], ⟨areaIndex (3,4,7), true, (118111/1000000)⟩⟩, ⟨.polynomial 27, [74, 48, 21, 69, 71, 51, 27], ⟨areaIndex (2,1,8), true, (287249/1000000)⟩⟩, ⟨.polynomial 28, [75, 44, 0, 62, 72, 17, 30], ⟨areaIndex (2,5,7), true, (35359/250000)⟩⟩, ⟨.polynomial 29, [91, 46, 84, 68, 89, 59, 35], ⟨areaIndex (0,6,8), true, (62051/500000)⟩⟩, ⟨.polynomial 30, [83, 8, 27], ⟨areaIndex (0,3,4), true, (3713/10000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,4), true, (3713/10000)⟩, ⟨areaIndex (0,6,8), true, (62051/500000)⟩, ⟨areaIndex (2,5,7), true, (35359/250000)⟩, ⟨areaIndex (2,1,8), true, (287249/1000000)⟩, ⟨areaIndex (3,4,7), true, (118111/1000000)⟩, ⟨areaIndex (6,7,8), true, (105151/1000000)⟩, ⟨areaIndex (2,7,8), true, (14977/100000)⟩, ⟨areaIndex (0,7,8), true, (39153/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [84, 13, 63], ⟨areaIndex (0,3,1), true, (326979/1000000)⟩⟩, ⟨.polynomial 32, [85, 11, 63], ⟨areaIndex (0,3,7), true, (297367/1000000)⟩⟩, ⟨.polynomial 33, [86, 3, 63], ⟨areaIndex (0,3,8), true, (155051/500000)⟩⟩, ⟨.polynomial 34, [84, 11, 58], ⟨areaIndex (0,4,1), true, (14449/31250)⟩⟩, ⟨.polynomial 35, [25, 11, 51], ⟨areaIndex (0,5,8), true, (22923/50000)⟩⟩, ⟨.polynomial 36, [82, 17, 33], ⟨areaIndex (2,3,4), true, (13271/40000)⟩⟩, ⟨.polynomial 37, [83, 21, 33], ⟨areaIndex (2,3,5), true, (429399/1000000)⟩⟩, ⟨.polynomial 38, [9, 13, 54], ⟨areaIndex (2,5,8), true, (192103/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,8), true, (192103/500000)⟩, ⟨areaIndex (2,3,5), true, (429399/1000000)⟩, ⟨areaIndex (2,3,4), true, (13271/40000)⟩, ⟨areaIndex (0,5,8), true, (22923/50000)⟩, ⟨areaIndex (0,4,1), true, (14449/31250)⟩, ⟨areaIndex (0,3,8), true, (155051/500000)⟩, ⟨areaIndex (0,3,7), true, (297367/1000000)⟩, ⟨areaIndex (0,3,1), true, (326979/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [12, 73, 66], ⟨areaIndex (3,4,5), true, (304111/1000000)⟩⟩, ⟨.polynomial 40, [74, 23, 56], ⟨areaIndex (3,5,8), true, (296301/1000000)⟩⟩, ⟨.polynomial 41, [59, 57, 15], ⟨areaIndex (5,6,8), true, (291151/1000000)⟩⟩, ⟨.polynomial 42, [87, 47], ⟨areaIndex (2,7,8), true, (161059/1000000)⟩⟩, ⟨.polynomial 43, [6], ⟨areaIndex (2,3,1), true, (13271/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 2,5, false⟩, [58, 76, 26, 97, 104, 50, 85], ⟨areaIndex (2,5,6), false, (116609/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [59, 77, 27, 98, 14, 82], ⟨areaIndex (3,4,6), true, (127479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [60, 78, 28, 99, 38, 82, 37], ⟨areaIndex (4,6,8), true, (2659/25000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,6,8), true, (2659/25000)⟩, ⟨areaIndex (3,4,6), true, (127479/1000000)⟩, ⟨areaIndex (2,5,6), false, (116609/250000)⟩, ⟨areaIndex (2,3,1), true, (13271/40000)⟩, ⟨areaIndex (2,7,8), true, (161059/1000000)⟩, ⟨areaIndex (5,6,8), true, (291151/1000000)⟩, ⟨areaIndex (3,5,8), true, (296301/1000000)⟩, ⟨areaIndex (3,4,5), true, (304111/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [61, 79, 29, 100, 37, 81, 36], ⟨areaIndex (5,6,7), true, (56723/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [60, 75, 38, 98, 14, 84, 7], ⟨areaIndex (3,7,8), true, (76123/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [61, 76, 39, 99, 19, 2, 7], ⟨areaIndex (6,7,8), true, (67451/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [57, 4, 31, 96, 109, 18, 15], ⟨areaIndex (0,1,6), true, (7429/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,8, false⟩, [57, 47, 35, 97, 95, 10], ⟨areaIndex (3,6,8), true, (11699/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [57, 0, 91, 98, 113, 21, 44], ⟨areaIndex (0,4,6), true, (202437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [58, 1, 92, 99, 113, 108, 17], ⟨areaIndex (0,5,6), true, (315957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [59, 2, 93, 100, 111, 21, 30], ⟨areaIndex (0,6,7), true, (163803/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,6,7), true, (163803/1000000)⟩, ⟨areaIndex (0,5,6), true, (315957/1000000)⟩, ⟨areaIndex (0,4,6), true, (202437/1000000)⟩, ⟨areaIndex (3,6,8), true, (11699/125000)⟩, ⟨areaIndex (0,1,6), true, (7429/40000)⟩, ⟨areaIndex (6,7,8), true, (67451/500000)⟩, ⟨areaIndex (3,7,8), true, (76123/500000)⟩, ⟨areaIndex (5,6,7), true, (56723/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [59, 82, 89, 28, 117, 116, 115], ⟨areaIndex (0,2,7), true, (64919/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [60, 83, 90, 29, 12, 99, 97], ⟨areaIndex (2,1,7), true, (373763/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [60, 73, 8, 91, 112, 21], ⟨areaIndex (0,5,7), true, (206449/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [61, 74, 9, 92, 20, 19], ⟨areaIndex (2,5,7), true, (166629/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [62, 75, 10, 93, 63, 95], ⟨areaIndex (3,4,7), false, (255231/1000000)⟩⟩, ⟨.polynomial 44, [113, 7, 14], ⟨areaIndex (0,3,4), true, (105729/250000)⟩⟩, ⟨.polynomial 45, [114, 7, 57], ⟨areaIndex (0,3,5), true, (562227/1000000)⟩⟩, ⟨.polynomial 46, [115, 11, 94], ⟨areaIndex (0,3,1), true, (14869/40000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,1), true, (14869/40000)⟩, ⟨areaIndex (0,3,5), true, (562227/1000000)⟩, ⟨areaIndex (0,3,4), true, (105729/250000)⟩, ⟨areaIndex (3,4,7), false, (255231/1000000)⟩, ⟨areaIndex (2,5,7), true, (166629/1000000)⟩, ⟨areaIndex (0,5,7), true, (206449/1000000)⟩, ⟨areaIndex (2,1,7), true, (373763/1000000)⟩, ⟨areaIndex (0,2,7), true, (64919/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 47, [116, 8, 94], ⟨areaIndex (0,3,7), true, (349803/1000000)⟩⟩, ⟨.polynomial 48, [117, 34, 12], ⟨areaIndex (0,3,8), true, (155347/500000)⟩⟩, ⟨.polynomial 49, [7, 41, 81], ⟨areaIndex (0,5,8), true, (247607/500000)⟩⟩, ⟨.polynomial 50, [112, 47, 20], ⟨areaIndex (2,3,4), true, (334171/1000000)⟩⟩, ⟨.polynomial 51, [113, 106, 15], ⟨areaIndex (2,3,8), true, (34949/125000)⟩⟩, ⟨.polynomial 52, [110, 11, 92], ⟨areaIndex (2,4,1), true, (559763/1000000)⟩⟩, ⟨.polynomial 53, [10, 26, 85], ⟨areaIndex (2,5,8), true, (26293/62500)⟩⟩, ⟨.polynomial 1, [104, 21, 86], ⟨areaIndex (3,5,8), true, (169123/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,5,8), true, (169123/500000)⟩, ⟨areaIndex (2,5,8), true, (26293/62500)⟩, ⟨areaIndex (2,4,1), true, (559763/1000000)⟩, ⟨areaIndex (2,3,8), true, (34949/125000)⟩, ⟨areaIndex (2,3,4), true, (334171/1000000)⟩, ⟨areaIndex (0,5,8), true, (247607/500000)⟩, ⟨areaIndex (0,3,8), true, (155347/500000)⟩, ⟨areaIndex (0,3,7), true, (349803/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 54, [23, 87, 21], ⟨areaIndex (5,6,8), true, (85337/250000)⟩⟩, ⟨.polynomial 55, [132, 111, 130, 2, 27], ⟨areaIndex (0,2,8), true, (7411/62500)⟩⟩, ⟨.polynomial 3, [12, 105, 126, 110, 87], ⟨areaIndex (3,4,6), true, (13477/100000)⟩⟩, ⟨.polynomial 4, [12, 106, 127, 109, 88], ⟨areaIndex (3,5,6), true, (155057/1000000)⟩⟩, ⟨.polynomial 5, [31, 4, 7, 110, 81], ⟨areaIndex (3,1,8), true, (174299/500000)⟩⟩, ⟨.polynomial 56, [122, 5, 8, 1, 82], ⟨areaIndex (3,6,8), true, (99569/1000000)⟩⟩, ⟨.polynomial 7, [16, 98, 127, 113, 17], ⟨areaIndex (0,4,8), true, (187987/1000000)⟩⟩, ⟨.polynomial 57, [11, 99, 120, 114, 18], ⟨areaIndex (2,4,8), true, (3113/20000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,4,8), true, (3113/20000)⟩, ⟨areaIndex (0,4,8), true, (187987/1000000)⟩, ⟨areaIndex (3,6,8), true, (99569/1000000)⟩, ⟨areaIndex (3,1,8), true, (174299/500000)⟩, ⟨areaIndex (3,5,6), true, (155057/1000000)⟩, ⟨areaIndex (3,4,6), true, (13477/100000)⟩, ⟨areaIndex (0,2,8), true, (7411/62500)⟩, ⟨areaIndex (5,6,8), true, (85337/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 9, [17, 95, 13, 113, 82], ⟨areaIndex (0,5,7), true, (27071/125000)⟩⟩, ⟨.polynomial 58, [42, 96, 10, 114, 83], ⟨areaIndex (2,5,7), true, (174101/1000000)⟩⟩, ⟨.polynomial 59, [19, 120, 10, 139, 15, 127, 94], ⟨areaIndex (2,5,6), true, (115383/500000)⟩⟩, ⟨.polynomial 18, [42, 121, 108, 128, 118, 0, 85], ⟨areaIndex (2,4,6), true, (128591/1000000)⟩⟩, ⟨.polynomial 60, [141, 12, 122, 21, 10, 8, 89], ⟨areaIndex (0,6,8), true, (33983/250000)⟩⟩, ⟨.polynomial 22, [49, 118, 108, 22, 134, 119, 88], ⟨areaIndex (0,1,7), true, (156143/500000)⟩⟩, ⟨.polynomial 23, [135, 14, 106, 23, 7, 119, 89], ⟨areaIndex (0,7,8), true, (108947/500000)⟩⟩, ⟨.polynomial 24, [128, 15, 107, 48, 7, 120, 90], ⟨areaIndex (2,7,8), true, (18483/100000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,7,8), true, (18483/100000)⟩, ⟨areaIndex (0,7,8), true, (108947/500000)⟩, ⟨areaIndex (0,1,7), true, (156143/500000)⟩, ⟨areaIndex (0,6,8), true, (33983/250000)⟩, ⟨areaIndex (2,4,6), true, (128591/1000000)⟩, ⟨areaIndex (2,5,6), true, (115383/500000)⟩, ⟨areaIndex (2,5,7), true, (174101/1000000)⟩, ⟨areaIndex (0,5,7), true, (27071/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 26, [25, 108, 16, 137, 22, 114, 96], ⟨areaIndex (3,4,7), true, (64579/500000)⟩⟩, ⟨.polynomial 61, [25, 109, 12, 138, 23, 112, 28], ⟨areaIndex (0,1,8), true, (375677/1000000)⟩⟩, ⟨.polynomial 30, [142, 36, 15], ⟨areaIndex (0,3,4), true, (430207/1000000)⟩⟩, ⟨.polynomial 62, [143, 36, 15], ⟨areaIndex (0,3,5), true, (282007/500000)⟩⟩, ⟨.polynomial 33, [144, 7, 14], ⟨areaIndex (0,3,8), true, (328501/1000000)⟩⟩, ⟨.polynomial 34, [142, 7, 116], ⟨areaIndex (0,4,1), true, (249143/500000)⟩⟩, ⟨.polynomial 35, [13, 7, 109], ⟨areaIndex (0,5,8), true, (263731/500000)⟩⟩, ⟨.polynomial 36, [140, 11, 20], ⟨areaIndex (2,3,4), true, (356361/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,3,4), true, (356361/1000000)⟩, ⟨areaIndex (0,5,8), true, (263731/500000)⟩, ⟨areaIndex (0,4,1), true, (249143/500000)⟩, ⟨areaIndex (0,3,8), true, (328501/1000000)⟩, ⟨areaIndex (0,3,5), true, (282007/500000)⟩, ⟨areaIndex (0,3,4), true, (430207/1000000)⟩, ⟨areaIndex (0,1,8), true, (375677/1000000)⟩, ⟨areaIndex (3,4,7), true, (64579/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [141, 13, 20], ⟨areaIndex (2,3,5), true, (478823/1000000)⟩⟩, ⟨.polynomial 63, [142, 135, 19], ⟨areaIndex (2,3,8), true, (285569/1000000)⟩⟩, ⟨.polynomial 38, [16, 10, 113], ⟨areaIndex (2,5,8), true, (451931/1000000)⟩⟩, ⟨.polynomial 43, [3], ⟨areaIndex (2,3,1), true, (356361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [113, 131, 48, 152, 9, 136], ⟨areaIndex (3,4,6), true, (679/5000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [114, 132, 49, 153, 9, 135], ⟨areaIndex (3,5,6), true, (15531/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [115, 133, 50, 154, 23, 137, 92], ⟨areaIndex (4,6,8), true, (111819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [116, 134, 51, 155, 22, 136, 91], ⟨areaIndex (5,6,7), true, (30017/250000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,6,7), true, (30017/250000)⟩, ⟨areaIndex (4,6,8), true, (111819/1000000)⟩, ⟨areaIndex (3,5,6), true, (15531/100000)⟩, ⟨areaIndex (3,4,6), true, (679/5000)⟩, ⟨areaIndex (2,3,1), true, (356361/1000000)⟩, ⟨areaIndex (2,5,8), true, (451931/1000000)⟩, ⟨areaIndex (2,3,8), true, (285569/1000000)⟩, ⟨areaIndex (2,3,5), true, (478823/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [115, 130, 23, 153, 11, 139, 32], ⟨areaIndex (3,7,8), true, (643/4000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [116, 131, 24, 154, 20, 2, 32], ⟨areaIndex (6,7,8), true, (36891/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,8, false⟩, [111, 4, 23, 151, 8, 34], ⟨areaIndex (3,6,8), true, (100899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [111, 0, 145, 152, 167, 16, 28], ⟨areaIndex (0,4,6), true, (116087/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [112, 1, 146, 153, 167, 16, 13], ⟨areaIndex (0,5,6), true, (333901/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [113, 2, 147, 154, 167, 45, 19], ⟨areaIndex (0,1,6), true, (213731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [114, 3, 148, 155, 53, 45, 23], ⟨areaIndex (0,6,7), true, (196079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [114, 137, 144, 22, 172, 171, 170], ⟨areaIndex (0,2,7), true, (26353/200000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,7), true, (26353/200000)⟩, ⟨areaIndex (0,6,7), true, (196079/1000000)⟩, ⟨areaIndex (0,1,6), true, (213731/1000000)⟩, ⟨areaIndex (0,5,6), true, (333901/1000000)⟩, ⟨areaIndex (0,4,6), true, (116087/500000)⟩, ⟨areaIndex (3,6,8), true, (100899/1000000)⟩, ⟨areaIndex (6,7,8), true, (36891/250000)⟩, ⟨areaIndex (3,7,8), true, (643/4000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [115, 138, 145, 23, 12, 42, 152], ⟨areaIndex (2,1,7), true, (193631/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [115, 128, 8, 146, 21, 18], ⟨areaIndex (0,5,7), true, (111769/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [116, 129, 9, 147, 17, 15], ⟨areaIndex (2,5,7), true, (95311/500000)⟩⟩, ⟨.polynomial 44, [167, 7, 14], ⟨areaIndex (0,3,4), true, (230487/500000)⟩⟩, ⟨.polynomial 45, [168, 7, 14], ⟨areaIndex (0,3,5), true, (582211/1000000)⟩⟩, ⟨.polynomial 46, [169, 7, 148], ⟨areaIndex (0,3,1), true, (399731/1000000)⟩⟩, ⟨.polynomial 47, [170, 7, 148], ⟨areaIndex (0,3,7), true, (382079/1000000)⟩⟩, ⟨.polynomial 48, [171, 34, 12], ⟨areaIndex (0,3,8), true, (329831/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,8), true, (329831/1000000)⟩, ⟨areaIndex (0,3,7), true, (382079/1000000)⟩, ⟨areaIndex (0,3,1), true, (399731/1000000)⟩, ⟨areaIndex (0,3,5), true, (582211/1000000)⟩, ⟨areaIndex (0,3,4), true, (230487/500000)⟩, ⟨areaIndex (2,5,7), true, (95311/500000)⟩, ⟨areaIndex (0,5,7), true, (111769/500000)⟩, ⟨areaIndex (2,1,7), true, (193631/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 49, [6, 33, 135], ⟨areaIndex (0,5,8), true, (16701/31250)⟩⟩, ⟨.polynomial 50, [166, 37, 20], ⟨areaIndex (2,3,4), true, (357391/1000000)⟩⟩, ⟨.polynomial 64, [167, 39, 20], ⟨areaIndex (2,3,5), true, (119769/250000)⟩⟩, ⟨.polynomial 51, [168, 161, 16], ⟨areaIndex (2,3,8), true, (286899/1000000)⟩⟩, ⟨.polynomial 52, [165, 11, 147], ⟨areaIndex (2,4,1), true, (286631/500000)⟩⟩, ⟨.polynomial 53, [10, 37, 140], ⟨areaIndex (2,5,8), true, (117113/250000)⟩⟩, ⟨.polynomial 1, [159, 21, 141], ⟨areaIndex (3,5,8), true, (1387/4000)⟩⟩, ⟨.polynomial 54, [23, 142, 21], ⟨areaIndex (5,6,8), true, (45079/125000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,6,8), true, (45079/125000)⟩, ⟨areaIndex (3,5,8), true, (1387/4000)⟩, ⟨areaIndex (2,5,8), true, (117113/250000)⟩, ⟨areaIndex (2,4,1), true, (286631/500000)⟩, ⟨areaIndex (2,3,8), true, (286899/1000000)⟩, ⟨areaIndex (2,3,5), true, (119769/250000)⟩, ⟨areaIndex (2,3,4), true, (357391/1000000)⟩, ⟨areaIndex (0,5,8), true, (16701/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 55, [187, 166, 185, 2, 82], ⟨areaIndex (0,2,8), true, (128099/1000000)⟩⟩, ⟨.polynomial 3, [13, 160, 181, 165, 142], ⟨areaIndex (3,4,6), true, (140147/1000000)⟩⟩, ⟨.polynomial 4, [13, 161, 182, 164, 143], ⟨areaIndex (3,5,6), true, (157881/1000000)⟩⟩, ⟨.polynomial 65, [13, 164, 12, 165, 145], ⟨areaIndex (3,1,7), true, (138147/500000)⟩⟩, ⟨.polynomial 66, [184, 0, 13, 163, 145], ⟨areaIndex (3,6,7), true, (93007/1000000)⟩⟩, ⟨.polynomial 5, [33, 6, 9, 167, 138], ⟨areaIndex (3,1,8), true, (368907/1000000)⟩⟩, ⟨.polynomial 7, [18, 154, 183, 169, 73], ⟨areaIndex (0,4,8), true, (100927/500000)⟩⟩, ⟨.polynomial 57, [13, 155, 176, 170, 74], ⟨areaIndex (2,4,8), true, (164111/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,4,8), true, (164111/1000000)⟩, ⟨areaIndex (0,4,8), true, (100927/500000)⟩, ⟨areaIndex (3,1,8), true, (368907/1000000)⟩, ⟨areaIndex (3,6,7), true, (93007/1000000)⟩, ⟨areaIndex (3,1,7), true, (138147/500000)⟩, ⟨areaIndex (3,5,6), true, (157881/1000000)⟩, ⟨areaIndex (3,4,6), true, (140147/1000000)⟩, ⟨areaIndex (0,2,8), true, (128099/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [19, 151, 15, 169, 138], ⟨areaIndex (0,5,7), true, (57173/250000)⟩⟩, ⟨.polynomial 58, [14, 152, 11, 170, 139], ⟨areaIndex (2,5,7), true, (194057/1000000)⟩⟩, ⟨.polynomial 67, [183, 10, 176, 7, 92], ⟨areaIndex (3,6,8), true, (103383/1000000)⟩⟩, ⟨.polynomial 59, [22, 177, 12, 196, 18, 184, 151], ⟨areaIndex (2,5,6), true, (6049/25000)⟩⟩, ⟨.polynomial 68, [22, 178, 6, 197, 50, 185, 152], ⟨areaIndex (2,1,6), true, (189203/1000000)⟩⟩, ⟨.polynomial 60, [198, 14, 179, 24, 12, 10, 146], ⟨areaIndex (0,6,8), true, (28381/200000)⟩⟩, ⟨.polynomial 22, [48, 175, 165, 25, 191, 176, 145], ⟨areaIndex (0,1,7), true, (80869/250000)⟩⟩, ⟨.polynomial 23, [192, 16, 163, 26, 8, 176, 146], ⟨areaIndex (0,7,8), true, (226373/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,7,8), true, (226373/1000000)⟩, ⟨areaIndex (0,1,7), true, (80869/250000)⟩, ⟨areaIndex (0,6,8), true, (28381/200000)⟩, ⟨areaIndex (2,1,6), true, (189203/1000000)⟩, ⟨areaIndex (2,5,6), true, (6049/25000)⟩, ⟨areaIndex (3,6,8), true, (103383/1000000)⟩, ⟨areaIndex (2,5,7), true, (194057/1000000)⟩, ⟨areaIndex (0,5,7), true, (57173/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [185, 17, 164, 21, 8, 177, 147], ⟨areaIndex (2,7,8), true, (198171/1000000)⟩⟩, ⟨.polynomial 61, [27, 165, 11, 194, 25, 168, 84], ⟨areaIndex (0,1,8), true, (80051/200000)⟩⟩, ⟨.polynomial 61, [28, 166, 12, 195, 26, 169, 153], ⟨areaIndex (3,4,7), true, (16971/125000)⟩⟩, ⟨.polynomial 30, [199, 39, 17], ⟨areaIndex (0,3,4), true, (465321/1000000)⟩⟩, ⟨.polynomial 62, [200, 39, 17], ⟨areaIndex (0,3,5), true, (292391/500000)⟩⟩, ⟨.polynomial 32, [201, 38, 16], ⟨areaIndex (0,3,7), true, (191043/500000)⟩⟩, ⟨.polynomial 33, [202, 8, 11], ⟨areaIndex (0,3,8), true, (21143/62500)⟩⟩, ⟨.polynomial 34, [200, 8, 174], ⟨areaIndex (0,4,1), true, (127369/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,1), true, (127369/250000)⟩, ⟨areaIndex (0,3,8), true, (21143/62500)⟩, ⟨areaIndex (0,3,7), true, (191043/500000)⟩, ⟨areaIndex (0,3,5), true, (292391/500000)⟩, ⟨areaIndex (0,3,4), true, (465321/1000000)⟩, ⟨areaIndex (3,4,7), true, (16971/125000)⟩, ⟨areaIndex (0,1,8), true, (80051/200000)⟩, ⟨areaIndex (2,7,8), true, (198171/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 35, [15, 8, 167], ⟨areaIndex (0,5,8), true, (109613/200000)⟩⟩, ⟨.polynomial 37, [198, 13, 22], ⟨areaIndex (2,3,5), true, (492841/1000000)⟩⟩, ⟨.polynomial 69, [199, 13, 185], ⟨areaIndex (2,3,1), true, (375203/1000000)⟩⟩, ⟨.polynomial 63, [200, 193, 16], ⟨areaIndex (2,3,8), true, (289383/1000000)⟩⟩, ⟨.polynomial 38, [18, 11, 171], ⟨areaIndex (2,5,8), true, (121307/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [170, 188, 47, 209, 9, 193], ⟨areaIndex (3,4,6), true, (140761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [171, 189, 48, 210, 9, 192], ⟨areaIndex (3,5,6), true, (39561/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,7, false⟩, [172, 190, 49, 211, 9, 27], ⟨areaIndex (3,6,7), true, (5813/62500)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,6,7), true, (5813/62500)⟩, ⟨areaIndex (3,5,6), true, (39561/250000)⟩, ⟨areaIndex (3,4,6), true, (140761/1000000)⟩, ⟨areaIndex (2,5,8), true, (121307/250000)⟩, ⟨areaIndex (2,3,8), true, (289383/1000000)⟩, ⟨areaIndex (2,3,1), true, (375203/1000000)⟩, ⟨areaIndex (2,3,5), true, (492841/1000000)⟩, ⟨areaIndex (0,5,8), true, (109613/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [173, 191, 50, 212, 25, 195, 150], ⟨areaIndex (4,6,8), true, (56889/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [174, 192, 51, 213, 24, 194, 149], ⟨areaIndex (5,6,7), true, (6089/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [173, 188, 25, 211, 11, 197, 35], ⟨areaIndex (3,7,8), true, (163327/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [174, 189, 26, 212, 21, 2, 35], ⟨areaIndex (6,7,8), true, (15253/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,8, false⟩, [169, 5, 24, 209, 8, 37], ⟨areaIndex (3,6,8), true, (10387/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [169, 0, 203, 210, 225, 17, 30], ⟨areaIndex (0,4,6), true, (242707/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [170, 1, 204, 211, 225, 17, 13], ⟨areaIndex (0,5,6), true, (171399/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [171, 2, 205, 212, 225, 49, 21], ⟨areaIndex (0,1,6), true, (225039/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,1,6), true, (225039/1000000)⟩, ⟨areaIndex (0,5,6), true, (171399/500000)⟩, ⟨areaIndex (0,4,6), true, (242707/1000000)⟩, ⟨areaIndex (3,6,8), true, (10387/100000)⟩, ⟨areaIndex (6,7,8), true, (15253/100000)⟩, ⟨areaIndex (3,7,8), true, (163327/1000000)⟩, ⟨areaIndex (5,6,7), true, (6089/50000)⟩, ⟨areaIndex (4,6,8), true, (56889/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [172, 3, 206, 213, 56, 18, 24], ⟨areaIndex (0,6,7), true, (205943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [172, 195, 202, 22, 230, 229, 228], ⟨areaIndex (0,2,7), true, (66459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [173, 196, 203, 23, 15, 45, 210], ⟨areaIndex (2,1,7), true, (49217/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [173, 186, 8, 204, 22, 18], ⟨areaIndex (0,5,7), true, (232011/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [174, 187, 9, 205, 18, 15], ⟨areaIndex (2,5,7), true, (25039/125000)⟩⟩, ⟨.polynomial 44, [225, 7, 15], ⟨areaIndex (0,3,4), true, (119117/250000)⟩⟩, ⟨.polynomial 45, [226, 7, 15], ⟨areaIndex (0,3,5), true, (297021/500000)⟩⟩, ⟨.polynomial 46, [227, 7, 206], ⟨areaIndex (0,3,1), true, (411039/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,1), true, (411039/1000000)⟩, ⟨areaIndex (0,3,5), true, (297021/500000)⟩, ⟨areaIndex (0,3,4), true, (119117/250000)⟩, ⟨areaIndex (2,5,7), true, (25039/125000)⟩, ⟨areaIndex (0,5,7), true, (232011/1000000)⟩, ⟨areaIndex (2,1,7), true, (49217/125000)⟩, ⟨areaIndex (0,2,7), true, (66459/500000)⟩, ⟨areaIndex (0,6,7), true, (205943/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 47, [228, 7, 16], ⟨areaIndex (0,3,7), true, (391951/1000000)⟩⟩, ⟨.polynomial 48, [229, 35, 12], ⟨areaIndex (0,3,8), true, (13551/40000)⟩⟩, ⟨.polynomial 49, [6, 34, 193], ⟨areaIndex (0,5,8), true, (68923/125000)⟩⟩, ⟨.polynomial 64, [224, 39, 20], ⟨areaIndex (2,3,5), true, (123301/250000)⟩⟩, ⟨.polynomial 51, [225, 218, 15], ⟨areaIndex (2,3,8), true, (28987/100000)⟩⟩, ⟨.polynomial 52, [222, 10, 204], ⟨areaIndex (2,4,1), true, (72467/125000)⟩⟩, ⟨.polynomial 53, [9, 37, 197], ⟨areaIndex (2,5,8), true, (491483/1000000)⟩⟩, ⟨.polynomial 1, [216, 20, 198], ⟨areaIndex (3,5,8), true, (349327/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,5,8), true, (349327/1000000)⟩, ⟨areaIndex (2,5,8), true, (491483/1000000)⟩, ⟨areaIndex (2,4,1), true, (72467/125000)⟩, ⟨areaIndex (2,3,8), true, (28987/100000)⟩, ⟨areaIndex (2,3,5), true, (123301/250000)⟩, ⟨areaIndex (0,5,8), true, (68923/125000)⟩, ⟨areaIndex (0,3,8), true, (13551/40000)⟩, ⟨areaIndex (0,3,7), true, (391951/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 54, [22, 199, 20], ⟨areaIndex (5,6,8), true, (36731/100000)⟩⟩, ⟨.polynomial 55, [244, 223, 242, 2, 139], ⟨areaIndex (0,2,8), true, (132691/1000000)⟩⟩, ⟨.polynomial 3, [12, 217, 238, 222, 199], ⟨areaIndex (3,4,6), true, (2224/15625)⟩⟩, ⟨.polynomial 4, [12, 218, 239, 221, 200], ⟨areaIndex (3,5,6), true, (2493/15625)⟩⟩, ⟨.polynomial 65, [12, 221, 11, 222, 202], ⟨areaIndex (3,1,7), true, (283537/1000000)⟩⟩, ⟨.polynomial 66, [241, 0, 12, 220, 202], ⟨areaIndex (3,6,7), true, (3817/40000)⟩⟩, ⟨.polynomial 5, [35, 6, 9, 224, 195], ⟨areaIndex (3,1,8), true, (381007/1000000)⟩⟩, ⟨.polynomial 70, [251, 214, 240, 9, 201], ⟨areaIndex (2,4,7), true, (46587/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,7), true, (46587/500000)⟩, ⟨areaIndex (3,1,8), true, (381007/1000000)⟩, ⟨areaIndex (3,6,7), true, (3817/40000)⟩, ⟨areaIndex (3,1,7), true, (283537/1000000)⟩, ⟨areaIndex (3,5,6), true, (2493/15625)⟩, ⟨areaIndex (3,4,6), true, (2224/15625)⟩, ⟨areaIndex (0,2,8), true, (132691/1000000)⟩, ⟨areaIndex (5,6,8), true, (36731/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 7, [18, 212, 241, 227, 131], ⟨areaIndex (0,4,8), true, (83/400)⟩⟩, ⟨.polynomial 9, [18, 208, 14, 226, 195], ⟨areaIndex (0,5,7), true, (234587/1000000)⟩⟩, ⟨.polynomial 58, [14, 209, 11, 227, 196], ⟨areaIndex (2,5,7), true, (201667/1000000)⟩⟩, ⟨.polynomial 67, [240, 10, 233, 7, 149], ⟨areaIndex (3,6,8), true, (105047/1000000)⟩⟩, ⟨.polynomial 13, [15, 216, 51, 231, 194], ⟨areaIndex (2,4,8), true, (84649/500000)⟩⟩, ⟨.polynomial 59, [22, 235, 13, 254, 18, 242, 209], ⟨areaIndex (2,5,6), true, (49429/200000)⟩⟩, ⟨.polynomial 68, [22, 236, 7, 255, 52, 243, 210], ⟨areaIndex (2,1,6), true, (197137/1000000)⟩⟩, ⟨.polynomial 60, [256, 15, 237, 24, 13, 11, 204], ⟨areaIndex (0,6,8), true, (144949/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,6,8), true, (144949/1000000)⟩, ⟨areaIndex (2,1,6), true, (197137/1000000)⟩, ⟨areaIndex (2,5,6), true, (49429/200000)⟩, ⟨areaIndex (2,4,8), true, (84649/500000)⟩, ⟨areaIndex (3,6,8), true, (105047/1000000)⟩, ⟨areaIndex (2,5,7), true, (201667/1000000)⟩, ⟨areaIndex (0,5,7), true, (234587/1000000)⟩, ⟨areaIndex (0,4,8), true, (83/400)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 22, [48, 233, 223, 25, 249, 234, 203], ⟨areaIndex (0,1,7), true, (65617/200000)⟩⟩, ⟨.polynomial 23, [250, 17, 221, 26, 8, 234, 204], ⟨areaIndex (0,7,8), true, (230387/1000000)⟩⟩, ⟨.polynomial 24, [10, 18, 222, 22, 5, 235, 205], ⟨areaIndex (2,7,8), true, (50671/250000)⟩⟩, ⟨.polynomial 61, [27, 223, 12, 252, 25, 226, 142], ⟨areaIndex (0,1,8), true, (412043/1000000)⟩⟩, ⟨.polynomial 61, [28, 224, 13, 253, 26, 227, 211], ⟨areaIndex (3,4,7), true, (139767/1000000)⟩⟩, ⟨.polynomial 30, [257, 39, 18], ⟨areaIndex (0,3,4), true, (478043/1000000)⟩⟩, ⟨.polynomial 62, [258, 39, 18], ⟨areaIndex (0,3,5), true, (11907/20000)⟩⟩, ⟨.polynomial 32, [259, 38, 17], ⟨areaIndex (0,3,7), true, (6162/15625)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,7), true, (6162/15625)⟩, ⟨areaIndex (0,3,5), true, (11907/20000)⟩, ⟨areaIndex (0,3,4), true, (478043/1000000)⟩, ⟨areaIndex (3,4,7), true, (139767/1000000)⟩, ⟨areaIndex (0,1,8), true, (412043/1000000)⟩, ⟨areaIndex (2,7,8), true, (50671/250000)⟩, ⟨areaIndex (0,7,8), true, (230387/1000000)⟩, ⟨areaIndex (0,1,7), true, (65617/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [260, 8, 12], ⟨areaIndex (0,3,8), true, (85749/250000)⟩⟩, ⟨.polynomial 34, [258, 8, 232], ⟨areaIndex (0,4,1), true, (102817/200000)⟩⟩, ⟨.polynomial 35, [16, 8, 225], ⟨areaIndex (0,5,8), true, (278987/500000)⟩⟩, ⟨.polynomial 37, [256, 13, 23], ⟨areaIndex (2,3,5), true, (499697/1000000)⟩⟩, ⟨.polynomial 69, [257, 13, 243], ⟨areaIndex (2,3,1), true, (383137/1000000)⟩⟩, ⟨.polynomial 63, [258, 251, 17], ⟨areaIndex (2,3,8), true, (291047/1000000)⟩⟩, ⟨.polynomial 71, [22, 43, 237], ⟨areaIndex (2,4,1), true, (57991/100000)⟩⟩, ⟨.polynomial 38, [20, 12, 230], ⟨areaIndex (2,5,8), true, (497351/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,5,8), true, (497351/1000000)⟩, ⟨areaIndex (2,4,1), true, (57991/100000)⟩, ⟨areaIndex (2,3,8), true, (291047/1000000)⟩, ⟨areaIndex (2,3,1), true, (383137/1000000)⟩, ⟨areaIndex (2,3,5), true, (499697/1000000)⟩, ⟨areaIndex (0,5,8), true, (278987/500000)⟩, ⟨areaIndex (0,4,1), true, (102817/200000)⟩, ⟨areaIndex (0,3,8), true, (85749/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [229, 247, 48, 268, 10, 252], ⟨areaIndex (3,4,6), true, (71279/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [230, 248, 49, 269, 10, 251], ⟨areaIndex (3,5,6), true, (159737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,7, false⟩, [231, 249, 50, 270, 10, 29], ⟨areaIndex (3,6,7), true, (47883/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [232, 250, 51, 271, 26, 254, 209], ⟨areaIndex (4,6,8), true, (7161/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [233, 251, 52, 272, 26, 253, 208], ⟨areaIndex (5,6,7), true, (122613/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [232, 247, 27, 270, 12, 256, 37], ⟨areaIndex (3,7,8), true, (82177/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [233, 248, 28, 271, 22, 2, 37], ⟨areaIndex (6,7,8), true, (154473/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [233, 246, 22, 272, 283, 8], ⟨areaIndex (2,4,7), true, (23299/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,4,7), true, (23299/250000)⟩, ⟨areaIndex (6,7,8), true, (154473/1000000)⟩, ⟨areaIndex (3,7,8), true, (82177/500000)⟩, ⟨areaIndex (5,6,7), true, (122613/1000000)⟩, ⟨areaIndex (4,6,8), true, (7161/62500)⟩, ⟨areaIndex (3,6,7), true, (47883/500000)⟩, ⟨areaIndex (3,5,6), true, (159737/1000000)⟩, ⟨areaIndex (3,4,6), true, (71279/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 3,8, false⟩, [229, 6, 26, 269, 10, 40], ⟨areaIndex (3,6,8), true, (52559/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [229, 0, 263, 270, 285, 19, 32], ⟨areaIndex (0,4,6), true, (246657/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [230, 1, 264, 271, 285, 19, 15], ⟨areaIndex (0,5,6), true, (173601/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [231, 2, 265, 272, 285, 51, 23], ⟨areaIndex (0,1,6), true, (115003/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [232, 3, 266, 273, 58, 20, 26], ⟨areaIndex (0,6,7), true, (26263/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [232, 255, 262, 24, 290, 289, 288], ⟨areaIndex (0,2,7), true, (26723/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [233, 256, 263, 25, 17, 15, 270], ⟨areaIndex (2,1,7), true, (79331/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [233, 246, 9, 264, 24, 20], ⟨areaIndex (0,5,7), true, (47241/200000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,5,7), true, (47241/200000)⟩, ⟨areaIndex (2,1,7), true, (79331/200000)⟩, ⟨areaIndex (0,2,7), true, (26723/200000)⟩, ⟨areaIndex (0,6,7), true, (26263/125000)⟩, ⟨areaIndex (0,1,6), true, (115003/500000)⟩, ⟨areaIndex (0,5,6), true, (173601/500000)⟩, ⟨areaIndex (0,4,6), true, (246657/1000000)⟩, ⟨areaIndex (3,6,8), true, (52559/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [234, 247, 10, 265, 20, 16], ⟨areaIndex (2,5,7), true, (204199/1000000)⟩⟩, ⟨.polynomial 44, [285, 7, 16], ⟨areaIndex (0,3,4), true, (96443/200000)⟩⟩, ⟨.polynomial 45, [286, 7, 16], ⟨areaIndex (0,3,5), true, (599939/1000000)⟩⟩, ⟨.polynomial 46, [287, 7, 266], ⟨areaIndex (0,3,1), true, (208003/500000)⟩⟩, ⟨.polynomial 47, [288, 7, 17], ⟨areaIndex (0,3,7), true, (39887/100000)⟩⟩, ⟨.polynomial 48, [289, 37, 12], ⟨areaIndex (0,3,8), true, (343067/1000000)⟩⟩, ⟨.polynomial 49, [6, 36, 253], ⟨areaIndex (0,5,8), true, (69949/125000)⟩⟩, ⟨.polynomial 64, [284, 41, 21], ⟨areaIndex (2,3,5), true, (249941/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,3,5), true, (249941/500000)⟩, ⟨areaIndex (0,5,8), true, (69949/125000)⟩, ⟨areaIndex (0,3,8), true, (343067/1000000)⟩, ⟨areaIndex (0,3,7), true, (39887/100000)⟩, ⟨areaIndex (0,3,1), true, (208003/500000)⟩, ⟨areaIndex (0,3,5), true, (599939/1000000)⟩, ⟨areaIndex (0,3,4), true, (96443/200000)⟩, ⟨areaIndex (2,5,7), true, (204199/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [285, 278, 15], ⟨areaIndex (2,3,8), true, (145559/500000)⟩⟩, ⟨.polynomial 52, [17, 10, 264], ⟨areaIndex (2,4,1), true, (582851/1000000)⟩⟩, ⟨.polynomial 53, [9, 39, 257], ⟨areaIndex (2,5,8), true, (499883/1000000)⟩⟩, ⟨.polynomial 1, [276, 21, 258], ⟨areaIndex (3,5,8), true, (175177/500000)⟩⟩, ⟨.polynomial 54, [23, 259, 21], ⟨areaIndex (5,6,8), true, (185043/500000)⟩⟩, ⟨.polynomial 55, [304, 283, 302, 2, 199], ⟨areaIndex (0,2,8), true, (67183/500000)⟩⟩, ⟨.polynomial 3, [12, 277, 298, 282, 259], ⟨areaIndex (3,4,6), true, (35787/250000)⟩⟩, ⟨.polynomial 4, [12, 278, 299, 281, 260], ⟨areaIndex (3,5,6), true, (32077/200000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,5,6), true, (32077/200000)⟩, ⟨areaIndex (3,4,6), true, (35787/250000)⟩, ⟨areaIndex (0,2,8), true, (67183/500000)⟩, ⟨areaIndex (5,6,8), true, (185043/500000)⟩, ⟨areaIndex (3,5,8), true, (175177/500000)⟩, ⟨areaIndex (2,5,8), true, (499883/1000000)⟩, ⟨areaIndex (2,4,1), true, (582851/1000000)⟩, ⟨areaIndex (2,3,8), true, (145559/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 65, [12, 281, 11, 282, 262], ⟨areaIndex (3,1,7), true, (288299/1000000)⟩⟩, ⟨.polynomial 66, [301, 0, 12, 280, 262], ⟨areaIndex (3,6,7), true, (3883/40000)⟩⟩, ⟨.polynomial 5, [37, 6, 9, 284, 255], ⟨areaIndex (3,1,8), true, (96527/250000)⟩⟩, ⟨.polynomial 70, [311, 274, 300, 9, 261], ⟨areaIndex (2,4,7), true, (93559/1000000)⟩⟩, ⟨.polynomial 7, [18, 272, 301, 287, 191], ⟨areaIndex (0,4,8), true, (104797/500000)⟩⟩, ⟨.polynomial 9, [18, 268, 14, 286, 255], ⟨areaIndex (0,5,7), true, (59369/250000)⟩⟩, ⟨.polynomial 58, [14, 269, 11, 287, 256], ⟨areaIndex (2,5,7), true, (40951/200000)⟩⟩, ⟨.polynomial 67, [300, 10, 293, 7, 209], ⟨areaIndex (3,6,8), true, (105767/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,6,8), true, (105767/1000000)⟩, ⟨areaIndex (2,5,7), true, (40951/200000)⟩, ⟨areaIndex (0,5,7), true, (59369/250000)⟩, ⟨areaIndex (0,4,8), true, (104797/500000)⟩, ⟨areaIndex (2,4,7), true, (93559/1000000)⟩, ⟨areaIndex (3,1,8), true, (96527/250000)⟩, ⟨areaIndex (3,6,7), true, (3883/40000)⟩, ⟨areaIndex (3,1,7), true, (288299/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 13, [15, 276, 53, 291, 254], ⟨areaIndex (2,4,8), true, (171297/1000000)⟩⟩, ⟨.polynomial 59, [22, 295, 13, 314, 18, 302, 269], ⟨areaIndex (2,5,6), true, (249647/1000000)⟩⟩, ⟨.polynomial 68, [22, 296, 7, 315, 54, 303, 270], ⟨areaIndex (2,1,6), true, (200751/1000000)⟩⟩, ⟨.polynomial 60, [316, 15, 297, 24, 13, 11, 264], ⟨areaIndex (0,6,8), true, (146311/1000000)⟩⟩, ⟨.polynomial 22, [50, 293, 283, 25, 309, 294, 263], ⟨areaIndex (0,1,7), true, (82547/250000)⟩⟩, ⟨.polynomial 23, [310, 17, 281, 26, 8, 294, 264], ⟨areaIndex (0,7,8), true, (3628/15625)⟩⟩, ⟨.polynomial 24, [10, 18, 282, 22, 5, 295, 265], ⟨areaIndex (2,7,8), true, (204917/1000000)⟩⟩, ⟨.polynomial 61, [27, 283, 12, 312, 25, 286, 202], ⟨areaIndex (0,1,8), true, (104319/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,1,8), true, (104319/250000)⟩, ⟨areaIndex (2,7,8), true, (204917/1000000)⟩, ⟨areaIndex (0,7,8), true, (3628/15625)⟩, ⟨areaIndex (0,1,7), true, (82547/250000)⟩, ⟨areaIndex (0,6,8), true, (146311/1000000)⟩, ⟨areaIndex (2,1,6), true, (200751/1000000)⟩, ⟨areaIndex (2,5,6), true, (249647/1000000)⟩, ⟨areaIndex (2,4,8), true, (171297/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 61, [28, 284, 13, 313, 26, 287, 271], ⟨areaIndex (3,4,7), true, (141541/1000000)⟩⟩, ⟨.polynomial 30, [317, 39, 18], ⟨areaIndex (0,3,4), true, (96561/200000)⟩⟩, ⟨.polynomial 62, [318, 39, 18], ⟨areaIndex (0,3,5), true, (600587/1000000)⟩⟩, ⟨.polynomial 32, [319, 38, 17], ⟨areaIndex (0,3,7), true, (400179/1000000)⟩⟩, ⟨.polynomial 33, [320, 8, 12], ⟨areaIndex (0,3,8), true, (172539/500000)⟩⟩, ⟨.polynomial 34, [318, 8, 292], ⟨areaIndex (0,4,1), true, (129047/250000)⟩⟩, ⟨.polynomial 35, [16, 8, 285], ⟨areaIndex (0,5,8), true, (140667/250000)⟩⟩, ⟨.polynomial 37, [316, 13, 23], ⟨areaIndex (2,3,5), true, (62879/125000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,3,5), true, (62879/125000)⟩, ⟨areaIndex (0,5,8), true, (140667/250000)⟩, ⟨areaIndex (0,4,1), true, (129047/250000)⟩, ⟨areaIndex (0,3,8), true, (172539/500000)⟩, ⟨areaIndex (0,3,7), true, (400179/1000000)⟩, ⟨areaIndex (0,3,5), true, (600587/1000000)⟩, ⟨areaIndex (0,3,4), true, (96561/200000)⟩, ⟨areaIndex (3,4,7), true, (141541/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 69, [317, 13, 303], ⟨areaIndex (2,3,1), true, (386751/1000000)⟩⟩, ⟨.polynomial 63, [318, 311, 17], ⟨areaIndex (2,3,8), true, (291767/1000000)⟩⟩, ⟨.polynomial 71, [22, 43, 297], ⟨areaIndex (2,4,1), true, (291607/500000)⟩⟩, ⟨.polynomial 38, [20, 12, 290], ⟨areaIndex (2,5,8), true, (31417/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [289, 307, 48, 328, 10, 312], ⟨areaIndex (3,4,6), true, (143231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [290, 308, 49, 329, 10, 311], ⟨areaIndex (3,5,6), true, (40119/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,7, false⟩, [291, 309, 50, 330, 10, 29], ⟨areaIndex (3,6,7), true, (4863/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [292, 310, 51, 331, 26, 314, 269], ⟨areaIndex (4,6,8), true, (14359/125000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (4,6,8), true, (14359/125000)⟩, ⟨areaIndex (3,6,7), true, (4863/50000)⟩, ⟨areaIndex (3,5,6), true, (40119/250000)⟩, ⟨areaIndex (3,4,6), true, (143231/1000000)⟩, ⟨areaIndex (2,5,8), true, (31417/62500)⟩, ⟨areaIndex (2,4,1), true, (291607/500000)⟩, ⟨areaIndex (2,3,8), true, (291767/1000000)⟩, ⟨areaIndex (2,3,1), true, (386751/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [293, 311, 52, 332, 26, 313, 268], ⟨areaIndex (5,6,7), true, (123021/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [292, 307, 27, 330, 12, 316, 37], ⟨areaIndex (3,7,8), true, (20599/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [293, 308, 28, 331, 22, 2, 37], ⟨areaIndex (6,7,8), true, (155269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [293, 306, 22, 332, 343, 8], ⟨areaIndex (2,4,7), true, (23401/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [288, 28, 322, 329, 344, 18, 31], ⟨areaIndex (0,4,6), true, (62033/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [289, 29, 323, 330, 344, 18, 14], ⟨areaIndex (0,5,6), true, (349337/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [290, 30, 324, 331, 344, 50, 22], ⟨areaIndex (0,1,6), true, (1161/5000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [291, 31, 325, 332, 57, 19, 25], ⟨areaIndex (0,6,7), true, (212139/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,6,7), true, (212139/1000000)⟩, ⟨areaIndex (0,1,6), true, (1161/5000)⟩, ⟨areaIndex (0,5,6), true, (349337/1000000)⟩, ⟨areaIndex (0,4,6), true, (62033/250000)⟩, ⟨areaIndex (2,4,7), true, (23401/250000)⟩, ⟨areaIndex (6,7,8), true, (155269/1000000)⟩, ⟨areaIndex (3,7,8), true, (20599/125000)⟩, ⟨areaIndex (5,6,7), true, (123021/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [291, 314, 321, 23, 349, 348, 347], ⟨areaIndex (0,2,7), true, (33481/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [292, 315, 322, 24, 16, 14, 329], ⟨areaIndex (2,1,7), true, (9951/25000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [292, 305, 8, 323, 23, 19], ⟨areaIndex (0,5,7), true, (238239/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [293, 306, 9, 324, 19, 15], ⟨areaIndex (2,5,7), true, (51493/250000)⟩⟩, ⟨.polynomial 44, [344, 7, 15], ⟨areaIndex (0,3,4), true, (484363/1000000)⟩⟩, ⟨.polynomial 45, [345, 7, 15], ⟨areaIndex (0,3,5), true, (602813/1000000)⟩⟩, ⟨.polynomial 46, [346, 7, 325], ⟨areaIndex (0,3,1), true, (2091/5000)⟩⟩, ⟨.polynomial 47, [347, 7, 16], ⟨areaIndex (0,3,7), true, (402399/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,3,7), true, (402399/1000000)⟩, ⟨areaIndex (0,3,1), true, (2091/5000)⟩, ⟨areaIndex (0,3,5), true, (602813/1000000)⟩, ⟨areaIndex (0,3,4), true, (484363/1000000)⟩, ⟨areaIndex (2,5,7), true, (51493/250000)⟩, ⟨areaIndex (0,5,7), true, (238239/1000000)⟩, ⟨areaIndex (2,1,7), true, (9951/25000)⟩, ⟨areaIndex (0,2,7), true, (33481/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [5, 34, 311], ⟨areaIndex (0,5,8), true, (563431/1000000)⟩⟩, ⟨.polynomial 64, [342, 39, 19], ⟨areaIndex (2,3,5), true, (503123/1000000)⟩⟩, ⟨.polynomial 52, [14, 8, 321], ⟨areaIndex (2,4,1), true, (146161/250000)⟩⟩, ⟨.polynomial 53, [7, 36, 314], ⟨areaIndex (2,5,8), true, (503889/1000000)⟩⟩, ⟨.polynomial 1, [333, 18, 315], ⟨areaIndex (3,5,8), true, (43849/125000)⟩⟩, ⟨.polynomial 54, [20, 316, 18], ⟨areaIndex (5,6,8), true, (37129/100000)⟩⟩, ⟨.polynomial 55, [361, 340, 359, 2, 256], ⟨areaIndex (0,2,8), true, (27033/200000)⟩⟩, ⟨.polynomial 3, [10, 334, 355, 339, 316], ⟨areaIndex (3,4,6), true, (143451/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,4,6), true, (143451/1000000)⟩, ⟨areaIndex (0,2,8), true, (27033/200000)⟩, ⟨areaIndex (5,6,8), true, (37129/100000)⟩, ⟨areaIndex (3,5,8), true, (43849/125000)⟩, ⟨areaIndex (2,5,8), true, (503889/1000000)⟩, ⟨areaIndex (2,4,1), true, (146161/250000)⟩, ⟨areaIndex (2,3,5), true, (503123/1000000)⟩, ⟨areaIndex (0,5,8), true, (563431/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 4, [10, 335, 356, 338, 317], ⟨areaIndex (3,5,6), true, (160791/1000000)⟩⟩, ⟨.polynomial 65, [10, 338, 9, 339, 319], ⟨areaIndex (3,1,7), true, (72673/250000)⟩⟩, ⟨.polynomial 66, [358, 0, 10, 337, 319], ⟨areaIndex (3,6,7), true, (97911/1000000)⟩⟩, ⟨.polynomial 5, [34, 6, 33, 341, 312], ⟨areaIndex (3,1,8), true, (194241/500000)⟩⟩, ⟨.polynomial 70, [368, 331, 357, 9, 318], ⟨areaIndex (2,4,7), true, (93781/1000000)⟩⟩, ⟨.polynomial 7, [16, 329, 358, 344, 248], ⟨areaIndex (0,4,8), true, (210377/1000000)⟩⟩, ⟨.polynomial 9, [16, 325, 13, 343, 312], ⟨areaIndex (0,5,7), true, (238851/1000000)⟩⟩, ⟨.polynomial 58, [13, 326, 11, 344, 313], ⟨areaIndex (2,5,7), true, (1289/6250)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,5,7), true, (1289/6250)⟩, ⟨areaIndex (0,5,7), true, (238851/1000000)⟩, ⟨areaIndex (0,4,8), true, (210377/1000000)⟩, ⟨areaIndex (2,4,7), true, (93781/1000000)⟩, ⟨areaIndex (3,1,8), true, (194241/500000)⟩, ⟨areaIndex (3,6,7), true, (97911/1000000)⟩, ⟨areaIndex (3,1,7), true, (72673/250000)⟩, ⟨areaIndex (3,5,6), true, (160791/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 67, [357, 10, 350, 7, 266], ⟨areaIndex (3,6,8), true, (13261/125000)⟩⟩, ⟨.polynomial 13, [39, 333, 50, 348, 311], ⟨areaIndex (2,4,8), true, (21537/125000)⟩⟩, ⟨.polynomial 59, [20, 352, 13, 371, 17, 359, 326], ⟨areaIndex (2,5,6), true, (25083/100000)⟩⟩, ⟨.polynomial 68, [20, 353, 7, 372, 51, 360, 327], ⟨areaIndex (2,1,6), true, (50593/250000)⟩⟩, ⟨.polynomial 60, [373, 15, 354, 22, 13, 11, 321], ⟨areaIndex (0,6,8), true, (36741/250000)⟩⟩, ⟨.polynomial 22, [47, 350, 340, 23, 366, 351, 320], ⟨areaIndex (0,1,7), true, (20699/62500)⟩⟩, ⟨.polynomial 23, [367, 17, 338, 24, 8, 351, 321], ⟨areaIndex (0,7,8), true, (58253/250000)⟩⟩, ⟨.polynomial 24, [10, 18, 339, 21, 5, 352, 322], ⟨areaIndex (2,7,8), true, (103011/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,7,8), true, (103011/500000)⟩, ⟨areaIndex (0,7,8), true, (58253/250000)⟩, ⟨areaIndex (0,1,7), true, (20699/62500)⟩, ⟨areaIndex (0,6,8), true, (36741/250000)⟩, ⟨areaIndex (2,1,6), true, (50593/250000)⟩, ⟨areaIndex (2,5,6), true, (25083/100000)⟩, ⟨areaIndex (2,4,8), true, (21537/125000)⟩, ⟨areaIndex (3,6,8), true, (13261/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 61, [25, 340, 12, 369, 51, 343, 259], ⟨areaIndex (0,1,8), true, (419673/1000000)⟩⟩, ⟨.polynomial 61, [26, 341, 13, 370, 52, 344, 328], ⟨areaIndex (3,4,7), true, (28471/200000)⟩⟩, ⟨.polynomial 30, [374, 37, 18], ⟨areaIndex (0,3,4), true, (484583/1000000)⟩⟩, ⟨.polynomial 62, [375, 37, 18], ⟨areaIndex (0,3,5), true, (75391/125000)⟩⟩, ⟨.polynomial 32, [376, 36, 17], ⟨areaIndex (0,3,7), true, (8061/20000)⟩⟩, ⟨.polynomial 33, [377, 8, 12], ⟨areaIndex (0,3,8), true, (86513/250000)⟩⟩, ⟨.polynomial 34, [375, 8, 349], ⟨areaIndex (0,4,1), true, (8081/15625)⟩⟩, ⟨.polynomial 35, [16, 8, 342], ⟨areaIndex (0,5,8), true, (564863/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,5,8), true, (564863/1000000)⟩, ⟨areaIndex (0,4,1), true, (8081/15625)⟩, ⟨areaIndex (0,3,8), true, (86513/250000)⟩, ⟨areaIndex (0,3,7), true, (8061/20000)⟩, ⟨areaIndex (0,3,5), true, (75391/125000)⟩, ⟨areaIndex (0,3,4), true, (484583/1000000)⟩, ⟨areaIndex (3,4,7), true, (28471/200000)⟩, ⟨areaIndex (0,1,8), true, (419673/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 37, [373, 13, 23], ⟨areaIndex (2,3,5), true, (504621/1000000)⟩⟩, ⟨.polynomial 69, [374, 13, 360], ⟨areaIndex (2,3,1), true, (97093/250000)⟩⟩, ⟨.polynomial 63, [375, 368, 17], ⟨areaIndex (2,3,8), true, (36511/125000)⟩⟩, ⟨.polynomial 71, [22, 41, 354], ⟨areaIndex (2,4,1), true, (584821/1000000)⟩⟩, ⟨.polynomial 38, [20, 12, 347], ⟨areaIndex (2,5,8), true, (252631/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [346, 364, 46, 385, 10, 369], ⟨areaIndex (3,4,6), true, (71741/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [347, 365, 47, 386, 10, 368], ⟨areaIndex (3,5,6), true, (32167/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,7, false⟩, [348, 366, 48, 387, 10, 29], ⟨areaIndex (3,6,7), true, (98003/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,6,7), true, (98003/1000000)⟩, ⟨areaIndex (3,5,6), true, (32167/200000)⟩, ⟨areaIndex (3,4,6), true, (71741/500000)⟩, ⟨areaIndex (2,5,8), true, (252631/500000)⟩, ⟨areaIndex (2,4,1), true, (584821/1000000)⟩, ⟨areaIndex (2,3,8), true, (36511/125000)⟩, ⟨areaIndex (2,3,1), true, (97093/250000)⟩, ⟨areaIndex (2,3,5), true, (504621/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [349, 367, 49, 388, 26, 371, 326], ⟨areaIndex (4,6,8), true, (57491/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [350, 368, 50, 389, 26, 370, 325], ⟨areaIndex (5,6,7), true, (7701/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [349, 364, 27, 387, 12, 373, 37], ⟨areaIndex (3,7,8), true, (164991/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [350, 365, 28, 388, 22, 2, 37], ⟨areaIndex (6,7,8), true, (155609/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [350, 363, 22, 389, 400, 8], ⟨areaIndex (2,4,7), true, (93803/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [345, 28, 379, 386, 401, 18, 31], ⟨areaIndex (0,4,6), true, (124341/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [346, 29, 380, 387, 401, 18, 14], ⟨areaIndex (0,5,6), true, (87589/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [347, 30, 381, 388, 401, 48, 22], ⟨areaIndex (0,1,6), true, (233187/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,1,6), true, (233187/1000000)⟩, ⟨areaIndex (0,5,6), true, (87589/250000)⟩, ⟨areaIndex (0,4,6), true, (124341/500000)⟩, ⟨areaIndex (2,4,7), true, (93803/1000000)⟩, ⟨areaIndex (6,7,8), true, (155609/1000000)⟩, ⟨areaIndex (3,7,8), true, (164991/1000000)⟩, ⟨areaIndex (5,6,7), true, (7701/62500)⟩, ⟨areaIndex (4,6,8), true, (57491/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [348, 31, 382, 389, 55, 19, 25], ⟨areaIndex (0,6,7), true, (213109/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [348, 371, 378, 23, 406, 405, 404], ⟨areaIndex (0,2,7), true, (67033/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [349, 372, 379, 24, 16, 14, 386], ⟨areaIndex (2,1,7), true, (398687/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [349, 362, 8, 380, 23, 19], ⟨areaIndex (0,5,7), true, (239209/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [350, 363, 9, 381, 19, 15], ⟨areaIndex (2,5,7), true, (51707/250000)⟩⟩, ⟨.polynomial 44, [401, 7, 15], ⟨areaIndex (0,3,4), true, (121291/250000)⟩⟩, ⟨.polynomial 45, [402, 7, 15], ⟨areaIndex (0,3,5), true, (604191/1000000)⟩⟩, ⟨.polynomial 46, [403, 7, 382], ⟨areaIndex (0,3,1), true, (419187/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,3,1), true, (419187/1000000)⟩, ⟨areaIndex (0,3,5), true, (604191/1000000)⟩, ⟨areaIndex (0,3,4), true, (121291/250000)⟩, ⟨areaIndex (2,5,7), true, (51707/250000)⟩, ⟨areaIndex (0,5,7), true, (239209/1000000)⟩, ⟨areaIndex (2,1,7), true, (398687/1000000)⟩, ⟨areaIndex (0,2,7), true, (67033/500000)⟩, ⟨areaIndex (0,6,7), true, (213109/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 47, [404, 7, 16], ⟨areaIndex (0,3,7), true, (25257/62500)⟩⟩, ⟨.polynomial 49, [5, 34, 368], ⟨areaIndex (0,5,8), true, (565221/1000000)⟩⟩, ⟨.polynomial 64, [399, 39, 19], ⟨areaIndex (2,3,5), true, (100933/200000)⟩⟩, ⟨.polynomial 52, [14, 8, 378], ⟨areaIndex (2,4,1), true, (58549/100000)⟩⟩, ⟨.polynomial 53, [7, 36, 371], ⟨areaIndex (2,5,8), true, (10117/20000)⟩⟩, ⟨.polynomial 1, [390, 18, 372], ⟨areaIndex (3,5,8), true, (350991/1000000)⟩⟩, ⟨.polynomial 54, [20, 373, 18], ⟨areaIndex (5,6,8), true, (14873/40000)⟩⟩, ⟨.polynomial 55, [418, 397, 416, 2, 313], ⟨areaIndex (0,2,8), true, (33889/250000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,2,8), true, (33889/250000)⟩, ⟨areaIndex (5,6,8), true, (14873/40000)⟩, ⟨areaIndex (3,5,8), true, (350991/1000000)⟩, ⟨areaIndex (2,5,8), true, (10117/20000)⟩, ⟨areaIndex (2,4,1), true, (58549/100000)⟩, ⟨areaIndex (2,3,5), true, (100933/200000)⟩, ⟨areaIndex (0,5,8), true, (565221/1000000)⟩, ⟨areaIndex (0,3,7), true, (25257/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 3, [10, 391, 412, 396, 373], ⟨areaIndex (3,4,6), true, (35891/250000)⟩⟩, ⟨.polynomial 4, [10, 392, 413, 395, 374], ⟨areaIndex (3,5,6), true, (80493/500000)⟩⟩, ⟨.polynomial 65, [10, 395, 9, 396, 376], ⟨areaIndex (3,1,7), true, (58369/200000)⟩⟩, ⟨.polynomial 66, [415, 0, 10, 394, 376], ⟨areaIndex (3,6,7), true, (24579/250000)⟩⟩, ⟨.polynomial 5, [34, 6, 33, 398, 369], ⟨areaIndex (3,1,8), true, (38957/100000)⟩⟩, ⟨.polynomial 70, [425, 388, 414, 9, 375], ⟨areaIndex (2,4,7), true, (46943/500000)⟩⟩, ⟨.polynomial 7, [16, 386, 415, 401, 305], ⟨areaIndex (0,4,8), true, (52667/250000)⟩⟩, ⟨.polynomial 9, [16, 382, 13, 400, 369], ⟨areaIndex (0,5,7), true, (479/2000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,5,7), true, (479/2000)⟩, ⟨areaIndex (0,4,8), true, (52667/250000)⟩, ⟨areaIndex (2,4,7), true, (46943/500000)⟩, ⟨areaIndex (3,1,8), true, (38957/100000)⟩, ⟨areaIndex (3,6,7), true, (24579/250000)⟩, ⟨areaIndex (3,1,7), true, (58369/200000)⟩, ⟨areaIndex (3,5,6), true, (80493/500000)⟩, ⟨areaIndex (3,4,6), true, (35891/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 58, [13, 383, 11, 401, 370], ⟨areaIndex (2,5,7), true, (206957/1000000)⟩⟩, ⟨.polynomial 67, [414, 10, 407, 7, 323], ⟨areaIndex (3,6,8), true, (53117/500000)⟩⟩, ⟨.polynomial 13, [39, 390, 50, 405, 368], ⟨areaIndex (2,4,8), true, (172791/1000000)⟩⟩, ⟨.polynomial 59, [20, 409, 13, 428, 17, 416, 383], ⟨areaIndex (2,5,6), true, (125693/500000)⟩⟩, ⟨.polynomial 68, [20, 410, 7, 429, 51, 417, 384], ⟨areaIndex (2,1,6), true, (203111/1000000)⟩⟩, ⟨.polynomial 60, [430, 15, 411, 22, 13, 11, 378], ⟨areaIndex (0,6,8), true, (73639/500000)⟩⟩, ⟨.polynomial 22, [47, 407, 397, 23, 423, 408, 377], ⟨areaIndex (0,1,7), true, (331659/1000000)⟩⟩, ⟨.polynomial 23, [424, 17, 395, 24, 8, 408, 378], ⟨areaIndex (0,7,8), true, (116693/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,7,8), true, (116693/500000)⟩, ⟨areaIndex (0,1,7), true, (331659/1000000)⟩, ⟨areaIndex (0,6,8), true, (73639/500000)⟩, ⟨areaIndex (2,1,6), true, (203111/1000000)⟩, ⟨areaIndex (2,5,6), true, (125693/500000)⟩, ⟨areaIndex (2,4,8), true, (172791/1000000)⟩, ⟨areaIndex (3,6,8), true, (53117/500000)⟩, ⟨areaIndex (2,5,7), true, (206957/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 24, [10, 18, 396, 21, 5, 409, 379], ⟨areaIndex (2,7,8), true, (206549/1000000)⟩⟩, ⟨.polynomial 61, [25, 397, 12, 426, 51, 400, 316], ⟨areaIndex (0,1,8), true, (26299/62500)⟩⟩, ⟨.polynomial 61, [26, 398, 13, 427, 52, 401, 385], ⟨areaIndex (3,4,7), true, (142731/1000000)⟩⟩, ⟨.polynomial 30, [431, 37, 18], ⟨areaIndex (0,3,4), true, (242623/500000)⟩⟩, ⟨.polynomial 62, [432, 37, 18], ⟨areaIndex (0,3,5), true, (302171/500000)⟩⟩, ⟨.polynomial 32, [433, 36, 17], ⟨areaIndex (0,3,7), true, (16177/40000)⟩⟩, ⟨.polynomial 33, [434, 8, 12], ⟨areaIndex (0,3,8), true, (21657/62500)⟩⟩, ⟨.polynomial 34, [432, 8, 406], ⟨areaIndex (0,4,1), true, (517659/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,4,1), true, (517659/1000000)⟩, ⟨areaIndex (0,3,8), true, (21657/62500)⟩, ⟨areaIndex (0,3,7), true, (16177/40000)⟩, ⟨areaIndex (0,3,5), true, (302171/500000)⟩, ⟨areaIndex (0,3,4), true, (242623/500000)⟩, ⟨areaIndex (3,4,7), true, (142731/1000000)⟩, ⟨areaIndex (0,1,8), true, (26299/62500)⟩, ⟨areaIndex (2,7,8), true, (206549/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 35, [16, 8, 399], ⟨areaIndex (0,5,8), true, (282943/500000)⟩⟩, ⟨.polynomial 37, [430, 13, 23], ⟨areaIndex (2,3,5), true, (126343/250000)⟩⟩, ⟨.polynomial 69, [431, 13, 417], ⟨areaIndex (2,3,1), true, (389111/1000000)⟩⟩, ⟨.polynomial 63, [432, 425, 17], ⟨areaIndex (2,3,8), true, (146117/500000)⟩⟩, ⟨.polynomial 71, [22, 41, 411], ⟨areaIndex (2,4,1), true, (585573/1000000)⟩⟩, ⟨.polynomial 38, [20, 12, 404], ⟨areaIndex (2,5,8), true, (253253/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [403, 421, 46, 442, 10, 426], ⟨areaIndex (3,4,6), true, (17947/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [404, 422, 47, 443, 10, 425], ⟨areaIndex (3,5,6), true, (161007/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,5,6), true, (161007/1000000)⟩, ⟨areaIndex (3,4,6), true, (17947/125000)⟩, ⟨areaIndex (2,5,8), true, (253253/500000)⟩, ⟨areaIndex (2,4,1), true, (585573/1000000)⟩, ⟨areaIndex (2,3,8), true, (146117/500000)⟩, ⟨areaIndex (2,3,1), true, (389111/1000000)⟩, ⟨areaIndex (2,3,5), true, (126343/250000)⟩, ⟨areaIndex (0,5,8), true, (282943/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,7, false⟩, [405, 423, 48, 444, 10, 29], ⟨areaIndex (3,6,7), true, (2459/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [406, 424, 49, 445, 26, 428, 383], ⟨areaIndex (4,6,8), true, (7189/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [407, 425, 50, 446, 26, 427, 382], ⟨areaIndex (5,6,7), true, (123307/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [406, 421, 27, 444, 12, 430, 37], ⟨areaIndex (3,7,8), true, (41271/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [407, 422, 28, 445, 22, 2, 37], ⟨areaIndex (6,7,8), true, (155759/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [407, 420, 22, 446, 457, 8], ⟨areaIndex (2,4,7), true, (11737/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [402, 28, 436, 443, 458, 18, 31], ⟨areaIndex (0,4,6), true, (31111/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [403, 29, 437, 444, 458, 18, 14], ⟨areaIndex (0,5,6), true, (350837/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,5,6), true, (350837/1000000)⟩, ⟨areaIndex (0,4,6), true, (31111/125000)⟩, ⟨areaIndex (2,4,7), true, (11737/125000)⟩, ⟨areaIndex (6,7,8), true, (155759/1000000)⟩, ⟨areaIndex (3,7,8), true, (41271/250000)⟩, ⟨areaIndex (5,6,7), true, (123307/1000000)⟩, ⟨areaIndex (4,6,8), true, (7189/62500)⟩, ⟨areaIndex (3,6,7), true, (2459/25000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [404, 30, 438, 445, 458, 48, 22], ⟨areaIndex (0,1,6), true, (116819/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [405, 31, 439, 446, 55, 19, 25], ⟨areaIndex (0,6,7), true, (106783/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [405, 428, 435, 23, 463, 462, 461], ⟨areaIndex (0,2,7), true, (33533/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [406, 429, 436, 24, 16, 14, 443], ⟨areaIndex (2,1,7), true, (79797/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [406, 419, 8, 437, 23, 19], ⟨areaIndex (0,5,7), true, (239667/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [407, 420, 9, 438, 19, 15], ⟨areaIndex (2,5,7), true, (51809/250000)⟩⟩, ⟨.polynomial 44, [458, 7, 15], ⟨areaIndex (0,3,4), true, (60683/125000)⟩⟩, ⟨.polynomial 45, [459, 7, 15], ⟨areaIndex (0,3,5), true, (151211/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,3,5), true, (151211/250000)⟩, ⟨areaIndex (0,3,4), true, (60683/125000)⟩, ⟨areaIndex (2,5,7), true, (51809/250000)⟩, ⟨areaIndex (0,5,7), true, (239667/1000000)⟩, ⟨areaIndex (2,1,7), true, (79797/200000)⟩, ⟨areaIndex (0,2,7), true, (33533/250000)⟩, ⟨areaIndex (0,6,7), true, (106783/500000)⟩, ⟨areaIndex (0,1,6), true, (116819/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 46, [460, 7, 439], ⟨areaIndex (0,3,1), true, (209819/500000)⟩⟩, ⟨.polynomial 47, [461, 7, 16], ⟨areaIndex (0,3,7), true, (202463/500000)⟩⟩, ⟨.polynomial 49, [5, 34, 425], ⟨areaIndex (0,5,8), true, (566053/1000000)⟩⟩, ⟨.polynomial 64, [456, 39, 19], ⟨areaIndex (2,3,5), true, (505393/1000000)⟩⟩, ⟨.polynomial 52, [14, 8, 435], ⟨areaIndex (2,4,1), true, (585881/1000000)⟩⟩, ⟨.polynomial 53, [7, 36, 428], ⟨areaIndex (2,5,8), true, (101357/200000)⟩⟩, ⟨.polynomial 1, [447, 18, 429], ⟨areaIndex (3,5,8), true, (87771/250000)⟩⟩, ⟨.polynomial 54, [20, 430, 18], ⟨areaIndex (5,6,8), true, (186033/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (5,6,8), true, (186033/500000)⟩, ⟨areaIndex (3,5,8), true, (87771/250000)⟩, ⟨areaIndex (2,5,8), true, (101357/200000)⟩, ⟨areaIndex (2,4,1), true, (585881/1000000)⟩, ⟨areaIndex (2,3,5), true, (505393/1000000)⟩, ⟨areaIndex (0,5,8), true, (566053/1000000)⟩, ⟨areaIndex (0,3,7), true, (202463/500000)⟩, ⟨areaIndex (0,3,1), true, (209819/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 55, [475, 454, 473, 2, 370], ⟨areaIndex (0,2,8), true, (67871/500000)⟩⟩, ⟨.polynomial 3, [10, 448, 469, 453, 430], ⟨areaIndex (3,4,6), true, (71803/500000)⟩⟩, ⟨.polynomial 4, [10, 449, 470, 452, 431], ⟨areaIndex (3,5,6), true, (80539/500000)⟩⟩, ⟨.polynomial 65, [10, 452, 9, 453, 433], ⟨areaIndex (3,1,7), true, (292391/1000000)⟩⟩, ⟨.polynomial 66, [472, 0, 10, 451, 433], ⟨areaIndex (3,6,7), true, (24627/250000)⟩⟩, ⟨.polynomial 5, [34, 6, 33, 455, 426], ⟨areaIndex (3,1,8), true, (390067/1000000)⟩⟩, ⟨.polynomial 70, [482, 445, 471, 9, 432], ⟨areaIndex (2,4,7), true, (46967/500000)⟩⟩, ⟨.polynomial 7, [16, 443, 472, 458, 362], ⟨areaIndex (0,4,8), true, (105389/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,4,8), true, (105389/500000)⟩, ⟨areaIndex (2,4,7), true, (46967/500000)⟩, ⟨areaIndex (3,1,8), true, (390067/1000000)⟩, ⟨areaIndex (3,6,7), true, (24627/250000)⟩, ⟨areaIndex (3,1,7), true, (292391/1000000)⟩, ⟨areaIndex (3,5,6), true, (80539/500000)⟩, ⟨areaIndex (3,4,6), true, (71803/500000)⟩, ⟨areaIndex (0,2,8), true, (67871/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 9, [16, 439, 13, 457, 426], ⟨areaIndex (0,5,7), true, (59951/250000)⟩⟩, ⟨.polynomial 58, [13, 440, 11, 458, 427], ⟨areaIndex (2,5,7), true, (103649/500000)⟩⟩, ⟨.polynomial 67, [471, 10, 464, 7, 380], ⟨areaIndex (3,6,8), true, (1063/10000)⟩⟩, ⟨.polynomial 13, [39, 447, 50, 462, 425], ⟨areaIndex (2,4,8), true, (6921/40000)⟩⟩, ⟨.polynomial 72, [463, 447, 6, 453, 430], ⟨areaIndex (4,1,8), true, (65639/500000)⟩⟩, ⟨.polynomial 59, [21, 467, 14, 486, 18, 474, 441], ⟨areaIndex (2,5,6), true, (251647/1000000)⟩⟩, ⟨.polynomial 68, [21, 468, 8, 487, 52, 475, 442], ⟨areaIndex (2,1,6), true, (203451/1000000)⟩⟩, ⟨.polynomial 60, [488, 16, 469, 23, 14, 12, 436], ⟨areaIndex (0,6,8), true, (147427/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,6,8), true, (147427/1000000)⟩, ⟨areaIndex (2,1,6), true, (203451/1000000)⟩, ⟨areaIndex (2,5,6), true, (251647/1000000)⟩, ⟨areaIndex (4,1,8), true, (65639/500000)⟩, ⟨areaIndex (2,4,8), true, (6921/40000)⟩, ⟨areaIndex (3,6,8), true, (1063/10000)⟩, ⟨areaIndex (2,5,7), true, (103649/500000)⟩, ⟨areaIndex (0,5,7), true, (59951/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 22, [48, 465, 455, 24, 481, 466, 435], ⟨areaIndex (0,1,7), true, (66377/200000)⟩⟩, ⟨.polynomial 23, [482, 18, 453, 25, 9, 466, 436], ⟨areaIndex (0,7,8), true, (233557/1000000)⟩⟩, ⟨.polynomial 24, [11, 19, 454, 22, 6, 467, 437], ⟨areaIndex (2,7,8), true, (206797/1000000)⟩⟩, ⟨.polynomial 61, [26, 455, 13, 484, 52, 458, 374], ⟨areaIndex (0,1,8), true, (421297/1000000)⟩⟩, ⟨.polynomial 61, [27, 456, 14, 485, 53, 459, 443], ⟨areaIndex (3,4,7), true, (28581/200000)⟩⟩, ⟨.polynomial 30, [489, 38, 19], ⟨areaIndex (0,3,4), true, (242747/500000)⟩⟩, ⟨.polynomial 62, [490, 38, 19], ⟨areaIndex (0,3,5), true, (120983/200000)⟩⟩, ⟨.polynomial 32, [491, 37, 18], ⟨areaIndex (0,3,7), true, (202537/500000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,3,7), true, (202537/500000)⟩, ⟨areaIndex (0,3,5), true, (120983/200000)⟩, ⟨areaIndex (0,3,4), true, (242747/500000)⟩, ⟨areaIndex (3,4,7), true, (28581/200000)⟩, ⟨areaIndex (0,1,8), true, (421297/1000000)⟩, ⟨areaIndex (2,7,8), true, (206797/1000000)⟩, ⟨areaIndex (0,7,8), true, (233557/1000000)⟩, ⟨areaIndex (0,1,7), true, (66377/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 33, [492, 8, 13], ⟨areaIndex (0,3,8), true, (346727/1000000)⟩⟩, ⟨.polynomial 34, [490, 8, 464], ⟨areaIndex (0,4,1), true, (103577/200000)⟩⟩, ⟨.polynomial 35, [17, 8, 457], ⟨areaIndex (0,5,8), true, (566361/1000000)⟩⟩, ⟨.polynomial 37, [488, 13, 24], ⟨areaIndex (2,3,5), true, (20229/40000)⟩⟩, ⟨.polynomial 69, [489, 13, 475], ⟨areaIndex (2,3,1), true, (389451/1000000)⟩⟩, ⟨.polynomial 63, [490, 483, 18], ⟨areaIndex (2,3,8), true, (2923/10000)⟩⟩, ⟨.polynomial 71, [23, 42, 469], ⟨areaIndex (2,4,1), true, (585919/1000000)⟩⟩, ⟨.polynomial 38, [21, 12, 462], ⟨areaIndex (2,5,8), true, (101419/200000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,5,8), true, (101419/200000)⟩, ⟨areaIndex (2,4,1), true, (585919/1000000)⟩, ⟨areaIndex (2,3,8), true, (2923/10000)⟩, ⟨areaIndex (2,3,1), true, (389451/1000000)⟩, ⟨areaIndex (2,3,5), true, (20229/40000)⟩, ⟨areaIndex (0,5,8), true, (566361/1000000)⟩, ⟨areaIndex (0,4,1), true, (103577/200000)⟩, ⟨areaIndex (0,3,8), true, (346727/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [461, 479, 47, 500, 10, 484], ⟨areaIndex (3,4,6), true, (143611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [462, 480, 48, 501, 10, 483], ⟨areaIndex (3,5,6), true, (2517/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,7, false⟩, [463, 481, 49, 502, 10, 30], ⟨areaIndex (3,6,7), true, (98529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [464, 482, 50, 503, 27, 486, 22], ⟨areaIndex (4,6,8), true, (23009/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [465, 483, 51, 504, 27, 485, 440], ⟨areaIndex (5,6,7), true, (2467/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [464, 479, 28, 502, 12, 488, 38], ⟨areaIndex (3,7,8), true, (20641/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [465, 480, 29, 503, 22, 2, 38], ⟨areaIndex (6,7,8), true, (155829/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [465, 478, 22, 504, 515, 8], ⟨areaIndex (2,4,7), true, (93939/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (2,4,7), true, (93939/1000000)⟩, ⟨areaIndex (6,7,8), true, (155829/1000000)⟩, ⟨areaIndex (3,7,8), true, (20641/125000)⟩, ⟨areaIndex (5,6,7), true, (2467/20000)⟩, ⟨areaIndex (4,6,8), true, (23009/200000)⟩, ⟨areaIndex (3,6,7), true, (98529/1000000)⟩, ⟨areaIndex (3,5,6), true, (2517/15625)⟩, ⟨areaIndex (3,4,6), true, (143611/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [460, 29, 494, 501, 516, 18, 32], ⟨areaIndex (0,4,6), true, (49793/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [461, 30, 495, 502, 516, 18, 14], ⟨areaIndex (0,5,6), true, (175531/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [462, 31, 496, 503, 516, 49, 22], ⟨areaIndex (0,1,6), true, (116923/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [463, 32, 497, 504, 56, 19, 25], ⟨areaIndex (0,6,7), true, (10689/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [463, 486, 493, 23, 521, 520, 519], ⟨areaIndex (0,2,7), true, (67081/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [464, 487, 494, 24, 16, 14, 501], ⟨areaIndex (2,1,7), true, (199561/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [464, 477, 8, 495, 23, 19], ⟨areaIndex (0,5,7), true, (119941/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [465, 478, 9, 496, 19, 15], ⟨areaIndex (2,5,7), true, (207429/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,5,7), true, (207429/1000000)⟩, ⟨areaIndex (0,5,7), true, (119941/500000)⟩, ⟨areaIndex (2,1,7), true, (199561/500000)⟩, ⟨areaIndex (0,2,7), true, (67081/500000)⟩, ⟨areaIndex (0,6,7), true, (10689/50000)⟩, ⟨areaIndex (0,1,6), true, (116923/500000)⟩, ⟨areaIndex (0,5,6), true, (175531/500000)⟩, ⟨areaIndex (0,4,6), true, (49793/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 44, [516, 7, 15], ⟨areaIndex (0,3,4), true, (60697/125000)⟩⟩, ⟨.polynomial 45, [517, 7, 15], ⟨areaIndex (0,3,5), true, (12103/20000)⟩⟩, ⟨.polynomial 46, [518, 7, 497], ⟨areaIndex (0,3,1), true, (209923/500000)⟩⟩, ⟨.polynomial 47, [519, 7, 16], ⟨areaIndex (0,3,7), true, (405309/1000000)⟩⟩, ⟨.polynomial 49, [5, 34, 483], ⟨areaIndex (0,5,8), true, (566439/1000000)⟩⟩, ⟨.polynomial 64, [514, 39, 19], ⟨areaIndex (2,3,5), true, (101147/200000)⟩⟩, ⟨.polynomial 52, [14, 8, 493], ⟨areaIndex (2,4,1), true, (586061/1000000)⟩⟩, ⟨.polynomial 53, [7, 36, 486], ⟨areaIndex (2,5,8), true, (253613/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,5,8), true, (253613/500000)⟩, ⟨areaIndex (2,4,1), true, (586061/1000000)⟩, ⟨areaIndex (2,3,5), true, (101147/200000)⟩, ⟨areaIndex (0,5,8), true, (566439/1000000)⟩, ⟨areaIndex (0,3,7), true, (405309/1000000)⟩, ⟨areaIndex (0,3,1), true, (209923/500000)⟩, ⟨areaIndex (0,3,5), true, (12103/20000)⟩, ⟨areaIndex (0,3,4), true, (60697/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 1, [505, 18, 487], ⟨areaIndex (3,5,8), true, (43891/125000)⟩⟩, ⟨.polynomial 54, [20, 488, 18], ⟨areaIndex (5,6,8), true, (372179/1000000)⟩⟩, ⟨.polynomial 55, [533, 512, 531, 2, 428], ⟨areaIndex (0,2,8), true, (13583/100000)⟩⟩, ⟨.polynomial 3, [10, 506, 527, 511, 488], ⟨areaIndex (3,4,6), true, (71811/500000)⟩⟩, ⟨.polynomial 4, [10, 507, 528, 510, 489], ⟨areaIndex (3,5,6), true, (161121/1000000)⟩⟩, ⟨.polynomial 65, [10, 510, 9, 511, 491], ⟨areaIndex (3,1,7), true, (292647/1000000)⟩⟩, ⟨.polynomial 66, [530, 0, 10, 509, 491], ⟨areaIndex (3,6,7), true, (98599/1000000)⟩⟩, ⟨.polynomial 5, [34, 6, 33, 513, 484], ⟨areaIndex (3,1,8), true, (48787/125000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (3,1,8), true, (48787/125000)⟩, ⟨areaIndex (3,6,7), true, (98599/1000000)⟩, ⟨areaIndex (3,1,7), true, (292647/1000000)⟩, ⟨areaIndex (3,5,6), true, (161121/1000000)⟩, ⟨areaIndex (3,4,6), true, (71811/500000)⟩, ⟨areaIndex (0,2,8), true, (13583/100000)⟩, ⟨areaIndex (5,6,8), true, (372179/1000000)⟩, ⟨areaIndex (3,5,8), true, (43891/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 70, [540, 503, 529, 9, 490], ⟨areaIndex (2,4,7), true, (23489/250000)⟩⟩, ⟨.polynomial 7, [16, 501, 530, 516, 420], ⟨areaIndex (0,4,8), true, (210819/1000000)⟩⟩, ⟨.polynomial 9, [16, 497, 13, 515, 484], ⟨areaIndex (0,5,7), true, (119973/500000)⟩⟩, ⟨.polynomial 58, [13, 498, 11, 516, 485], ⟨areaIndex (2,5,7), true, (103729/500000)⟩⟩, ⟨.polynomial 67, [529, 10, 522, 7, 438], ⟨areaIndex (3,6,8), true, (106331/1000000)⟩⟩, ⟨.polynomial 13, [39, 505, 50, 520, 483], ⟨areaIndex (2,4,8), true, (86567/500000)⟩⟩, ⟨.polynomial 72, [521, 505, 6, 511, 488], ⟨areaIndex (4,1,8), true, (5253/40000)⟩⟩, ⟨.polynomial 59, [21, 525, 14, 544, 18, 532, 499], ⟨areaIndex (2,5,6), true, (251769/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,5,6), true, (251769/1000000)⟩, ⟨areaIndex (4,1,8), true, (5253/40000)⟩, ⟨areaIndex (2,4,8), true, (86567/500000)⟩, ⟨areaIndex (3,6,8), true, (106331/1000000)⟩, ⟨areaIndex (2,5,7), true, (103729/500000)⟩, ⟨areaIndex (0,5,7), true, (119973/500000)⟩, ⟨areaIndex (0,4,8), true, (210819/1000000)⟩, ⟨areaIndex (2,4,7), true, (23489/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 68, [21, 526, 8, 545, 52, 533, 500], ⟨areaIndex (2,1,6), true, (25451/125000)⟩⟩, ⟨.polynomial 60, [546, 16, 527, 23, 14, 12, 494], ⟨areaIndex (0,6,8), true, (147497/1000000)⟩⟩, ⟨.polynomial 22, [48, 523, 513, 24, 539, 524, 493], ⟨areaIndex (0,1,7), true, (41499/125000)⟩⟩, ⟨.polynomial 23, [540, 18, 511, 25, 9, 524, 494], ⟨areaIndex (0,7,8), true, (58409/250000)⟩⟩, ⟨.polynomial 24, [11, 19, 512, 22, 6, 525, 495], ⟨areaIndex (2,7,8), true, (206913/1000000)⟩⟩, ⟨.polynomial 61, [26, 513, 13, 542, 52, 516, 432], ⟨areaIndex (0,1,8), true, (84307/200000)⟩⟩, ⟨.polynomial 61, [27, 514, 14, 543, 53, 517, 501], ⟨areaIndex (3,4,7), true, (71493/500000)⟩⟩, ⟨.polynomial 30, [547, 38, 19], ⟨areaIndex (0,3,4), true, (485587/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,3,4), true, (485587/1000000)⟩, ⟨areaIndex (3,4,7), true, (71493/500000)⟩, ⟨areaIndex (0,1,8), true, (84307/200000)⟩, ⟨areaIndex (2,7,8), true, (206913/1000000)⟩, ⟨areaIndex (0,7,8), true, (58409/250000)⟩, ⟨areaIndex (0,1,7), true, (41499/125000)⟩, ⟨areaIndex (0,6,8), true, (147497/1000000)⟩, ⟨areaIndex (2,1,6), true, (25451/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 62, [548, 38, 19], ⟨areaIndex (0,3,5), true, (605183/1000000)⟩⟩, ⟨.polynomial 32, [549, 37, 18], ⟨areaIndex (0,3,7), true, (405379/1000000)⟩⟩, ⟨.polynomial 33, [550, 8, 13], ⟨areaIndex (0,3,8), true, (86707/250000)⟩⟩, ⟨.polynomial 34, [548, 8, 522], ⟨areaIndex (0,4,1), true, (64749/125000)⟩⟩, ⟨.polynomial 35, [17, 8, 515], ⟨areaIndex (0,5,8), true, (283291/500000)⟩⟩, ⟨.polynomial 37, [546, 13, 24], ⟨areaIndex (2,3,5), true, (50589/100000)⟩⟩, ⟨.polynomial 69, [547, 13, 533], ⟨areaIndex (2,3,1), true, (48701/125000)⟩⟩, ⟨.polynomial 63, [548, 541, 18], ⟨areaIndex (2,3,8), true, (292331/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (2,3,8), true, (292331/1000000)⟩, ⟨areaIndex (2,3,1), true, (48701/125000)⟩, ⟨areaIndex (2,3,5), true, (50589/100000)⟩, ⟨areaIndex (0,5,8), true, (283291/500000)⟩, ⟨areaIndex (0,4,1), true, (64749/125000)⟩, ⟨areaIndex (0,3,8), true, (86707/250000)⟩, ⟨areaIndex (0,3,7), true, (405379/1000000)⟩, ⟨areaIndex (0,3,5), true, (605183/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 71, [23, 42, 527], ⟨areaIndex (2,4,1), true, (293039/500000)⟩⟩, ⟨.polynomial 38, [21, 12, 520], ⟨areaIndex (2,5,8), true, (507371/1000000)⟩⟩, ⟨.polynomial 39, [11, 539, 532], ⟨areaIndex (3,4,5), true, (164493/500000)⟩⟩, ⟨.polynomial 73, [0], ⟨areaIndex (3,5,1), false, (335507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [521, 539, 49, 560, 12, 544], ⟨areaIndex (3,4,6), true, (17953/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [522, 540, 50, 561, 12, 543], ⟨areaIndex (3,5,6), true, (80563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,7, false⟩, [523, 541, 51, 562, 12, 32], ⟨areaIndex (3,6,7), true, (6163/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [524, 542, 52, 563, 29, 546, 24], ⟨areaIndex (4,6,8), true, (57529/500000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (4,6,8), true, (57529/500000)⟩, ⟨areaIndex (3,6,7), true, (6163/62500)⟩, ⟨areaIndex (3,5,6), true, (80563/500000)⟩, ⟨areaIndex (3,4,6), true, (17953/125000)⟩, ⟨areaIndex (3,5,1), false, (335507/500000)⟩, ⟨areaIndex (3,4,5), true, (164493/500000)⟩, ⟨areaIndex (2,5,8), true, (507371/1000000)⟩, ⟨areaIndex (2,4,1), true, (293039/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [525, 543, 53, 564, 29, 545, 500], ⟨areaIndex (5,6,7), true, (12337/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [524, 539, 30, 562, 14, 548, 40], ⟨areaIndex (3,7,8), true, (41287/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [525, 540, 31, 563, 24, 2, 40], ⟨areaIndex (6,7,8), true, (19483/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [525, 538, 24, 564, 575, 10], ⟨areaIndex (2,4,7), true, (46979/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,6, false⟩, [524, 531, 24, 33, 573, 28, 554], ⟨areaIndex (2,6,7), true, (67767/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [521, 32, 555, 562, 577, 21, 35], ⟨areaIndex (0,4,6), true, (248993/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [522, 33, 556, 563, 577, 21, 17], ⟨areaIndex (0,5,6), true, (351167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [523, 34, 557, 564, 577, 52, 25], ⟨areaIndex (0,1,6), true, (116971/500000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (0,1,6), true, (116971/500000)⟩, ⟨areaIndex (0,5,6), true, (351167/1000000)⟩, ⟨areaIndex (0,4,6), true, (248993/1000000)⟩, ⟨areaIndex (2,6,7), true, (67767/500000)⟩, ⟨areaIndex (2,4,7), true, (46979/500000)⟩, ⟨areaIndex (6,7,8), true, (19483/125000)⟩, ⟨areaIndex (3,7,8), true, (41287/250000)⟩, ⟨areaIndex (5,6,7), true, (12337/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [524, 35, 558, 565, 59, 22, 28], ⟨areaIndex (0,6,7), true, (5347/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [524, 547, 554, 26, 18, 16, 561], ⟨areaIndex (2,1,7), true, (199593/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [524, 537, 8, 555, 25, 21], ⟨areaIndex (0,5,7), true, (119991/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [525, 538, 9, 556, 21, 17], ⟨areaIndex (2,5,7), true, (207519/1000000)⟩⟩, ⟨.polynomial 44, [576, 6, 15], ⟨areaIndex (0,3,4), true, (485617/1000000)⟩⟩, ⟨.polynomial 45, [577, 6, 15], ⟨areaIndex (0,3,5), true, (605293/1000000)⟩⟩, ⟨.polynomial 46, [578, 6, 557], ⟨areaIndex (0,3,1), true, (209971/500000)⟩⟩, ⟨.polynomial 47, [579, 6, 16], ⟨areaIndex (0,3,7), true, (25343/62500)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,3,7), true, (25343/62500)⟩, ⟨areaIndex (0,3,1), true, (209971/500000)⟩, ⟨areaIndex (0,3,5), true, (605293/1000000)⟩, ⟨areaIndex (0,3,4), true, (485617/1000000)⟩, ⟨areaIndex (2,5,7), true, (207519/1000000)⟩, ⟨areaIndex (0,5,7), true, (119991/500000)⟩, ⟨areaIndex (2,1,7), true, (199593/500000)⟩, ⟨areaIndex (0,6,7), true, (5347/25000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 49, [5, 36, 543], ⟨areaIndex (0,5,8), true, (283309/500000)⟩⟩, ⟨.polynomial 64, [574, 41, 19], ⟨areaIndex (2,3,5), true, (101179/200000)⟩⟩, ⟨.polynomial 52, [14, 8, 553], ⟨areaIndex (2,4,1), true, (18317/31250)⟩⟩, ⟨.polynomial 53, [7, 38, 546], ⟨areaIndex (2,5,8), true, (63429/125000)⟩⟩, ⟨.polynomial 1, [565, 18, 547], ⟨areaIndex (3,5,8), true, (87787/250000)⟩⟩, ⟨.polynomial 54, [20, 548, 18], ⟨areaIndex (5,6,8), true, (186117/500000)⟩⟩, ⟨.polynomial 55, [593, 572, 591, 2, 488], ⟨areaIndex (0,2,8), true, (135871/1000000)⟩⟩, ⟨.polynomial 4, [9, 566, 587, 569, 548], ⟨areaIndex (3,5,6), true, (161141/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (3,5,6), true, (161141/1000000)⟩, ⟨areaIndex (0,2,8), true, (135871/1000000)⟩, ⟨areaIndex (5,6,8), true, (186117/500000)⟩, ⟨areaIndex (3,5,8), true, (87787/250000)⟩, ⟨areaIndex (2,5,8), true, (63429/125000)⟩, ⟨areaIndex (2,4,1), true, (18317/31250)⟩, ⟨areaIndex (2,3,5), true, (101179/200000)⟩, ⟨areaIndex (0,5,8), true, (283309/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 65, [9, 569, 8, 570, 550], ⟨areaIndex (3,1,7), true, (292767/1000000)⟩⟩, ⟨.polynomial 66, [589, 0, 9, 568, 550], ⟨areaIndex (3,6,7), true, (98641/1000000)⟩⟩, ⟨.polynomial 70, [598, 561, 587, 7, 548], ⟨areaIndex (2,4,7), true, (46983/500000)⟩⟩, ⟨.polynomial 7, [14, 559, 588, 574, 478], ⟨areaIndex (0,4,8), true, (105417/500000)⟩⟩, ⟨.polynomial 9, [14, 555, 11, 573, 542], ⟨areaIndex (0,5,7), true, (60003/250000)⟩⟩, ⟨.polynomial 58, [11, 556, 9, 574, 543], ⟨areaIndex (2,5,7), true, (207533/1000000)⟩⟩, ⟨.polynomial 74, [35, 560, 576, 566, 542], ⟨areaIndex (3,5,9), true, (171433/1000000)⟩⟩, ⟨.polynomial 75, [16, 561, 590, 577, 552], ⟨areaIndex (3,1,9), true, (134957/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (3,1,9), true, (134957/1000000)⟩, ⟨areaIndex (3,5,9), true, (171433/1000000)⟩, ⟨areaIndex (2,5,7), true, (207533/1000000)⟩, ⟨areaIndex (0,5,7), true, (60003/250000)⟩, ⟨areaIndex (0,4,8), true, (105417/500000)⟩, ⟨areaIndex (2,4,7), true, (46983/500000)⟩, ⟨areaIndex (3,6,7), true, (98641/1000000)⟩, ⟨areaIndex (3,1,7), true, (292767/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 76, [580, 562, 0, 571, 36], ⟨areaIndex (4,1,9), true, (98641/1000000)⟩⟩, ⟨.polynomial 67, [590, 11, 583, 9, 499], ⟨areaIndex (3,6,8), true, (53173/500000)⟩⟩, ⟨.polynomial 13, [42, 566, 53, 581, 544], ⟨areaIndex (2,4,8), true, (34637/200000)⟩⟩, ⟨.polynomial 59, [21, 585, 14, 604, 18, 592, 559], ⟨areaIndex (2,5,6), true, (125913/500000)⟩⟩, ⟨.polynomial 60, [605, 15, 586, 22, 13, 12, 553], ⟨areaIndex (0,6,8), true, (14753/100000)⟩⟩, ⟨.polynomial 22, [49, 582, 572, 23, 598, 583, 552], ⟨areaIndex (0,1,7), true, (166021/500000)⟩⟩, ⟨.polynomial 23, [599, 17, 570, 24, 10, 583, 553], ⟨areaIndex (0,7,8), true, (233671/1000000)⟩⟩, ⟨.polynomial 24, [12, 18, 571, 21, 4, 584, 554], ⟨areaIndex (2,7,8), true, (206967/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,7,8), true, (206967/1000000)⟩, ⟨areaIndex (0,7,8), true, (233671/1000000)⟩, ⟨areaIndex (0,1,7), true, (166021/500000)⟩, ⟨areaIndex (0,6,8), true, (14753/100000)⟩, ⟨areaIndex (2,5,6), true, (125913/500000)⟩, ⟨areaIndex (2,4,8), true, (34637/200000)⟩, ⟨areaIndex (3,6,8), true, (53173/500000)⟩, ⟨areaIndex (4,1,9), true, (98641/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 62, [604, 33, 16], ⟨areaIndex (0,3,5), true, (151327/250000)⟩⟩, ⟨.polynomial 33, [605, 4, 7], ⟨areaIndex (0,3,8), true, (86719/250000)⟩⟩, ⟨.polynomial 34, [603, 4, 577], ⟨areaIndex (0,4,1), true, (259021/500000)⟩⟩, ⟨.polynomial 37, [600, 7, 19], ⟨areaIndex (2,3,5), true, (505967/1000000)⟩⟩, ⟨.polynomial 77, [601, 39, 18], ⟨areaIndex (2,3,7), true, (13087/40000)⟩⟩, ⟨.polynomial 63, [602, 595, 11], ⟨areaIndex (2,3,8), true, (146173/500000)⟩⟩, ⟨.polynomial 38, [16, 6, 573], ⟨areaIndex (2,5,8), true, (203/400)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [572, 590, 39, 611, 6, 593], ⟨areaIndex (3,5,6), true, (161143/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,5,6), true, (161143/1000000)⟩, ⟨areaIndex (2,5,8), true, (203/400)⟩, ⟨areaIndex (2,3,8), true, (146173/500000)⟩, ⟨areaIndex (2,3,7), true, (13087/40000)⟩, ⟨areaIndex (2,3,5), true, (505967/1000000)⟩, ⟨areaIndex (0,4,1), true, (259021/500000)⟩, ⟨areaIndex (0,3,8), true, (86719/250000)⟩, ⟨areaIndex (0,3,5), true, (151327/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [573, 591, 40, 612, 19, 593, 548], ⟨areaIndex (5,6,7), true, (6169/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [572, 587, 20, 610, 7, 596, 28], ⟨areaIndex (3,7,8), true, (82579/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [564, 577, 0, 595, 6, 3], ⟨areaIndex (2,5,7), true, (103781/500000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (2,5,7), true, (103781/500000)⟩, ⟨areaIndex (3,7,8), true, (82579/500000)⟩, ⟨areaIndex (5,6,7), true, (6169/50000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-86719/250000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-209971/500000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-259021/500000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-146173/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-34637/200000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-203/400),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-87787/250000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-171433/1000000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-98641/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-125913/500000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-13087/40000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-103781/500000),[])]
def factor17 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-6169/50000),[])]
def factor18 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-14753/100000),[])]
def factor22 : Polynomial := [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-186117/500000),[])]
def factor26 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-233671/1000000),[])]
def factor27 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-161143/1000000),[])]
def factor28 : Polynomial := [(1,[5]),(-1,[3])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor36 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,8), true, (86719/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((86719/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (209971/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((209971/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (259021/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((259021/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (146173/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((146173/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (34637/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((34637/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,8), true, (203/400)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((203/400):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,8), true, (87787/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((87787/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,9), true, (171433/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((171433/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (98641/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((98641/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (125913/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((125913/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (13087/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((13087/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (103781/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((103781/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (6169/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((6169/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (14753/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((14753/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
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
  · have he := hb (⟨areaIndex (5,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,8), true, (186117/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((186117/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,8), true, (233671/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((233671/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,6), true, (161143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((161143/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((13577/100000),(179089/500000)), ((134731/1000000),(215403/1000000)), ((177361/250000),(11403/15625)), ((759757/1000000),(826033/1000000)), ((265527/500000),(658171/1000000)), ((320911/500000),(826033/1000000)), ((99447/200000),(517583/1000000)), ((152343/1000000),(100421/500000)), ((646791/1000000),(101071/125000)), ((592699/1000000),(759243/1000000)), ((949739/1000000),1), ((487497/1000000),(69927/125000)), ((134731/1000000),(271063/1000000)), ((844851/1000000),1)]

def box0 : Box := [((6189/50000),(179089/500000)), ((123589/1000000),(367003/1000000)), ((315751/500000),(218729/250000)), ((531091/1000000),(218729/250000)), ((265527/500000),(218729/250000)), ((320911/500000),(43811/50000)), ((176921/500000),(64519/100000)), ((6189/50000),(207337/500000)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((23043/31250),1), ((194553/500000),(31657/55000)), ((123589/1000000),(31657/55000)), ((351783/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(251907/1000000)⟩, ⟨1,0,false,(396241/1000000)⟩, ⟨1,5,true,(603759/1000000)⟩, ⟨2,0,false,(179089/500000)⟩, ⟨2,5,true,(320911/500000)⟩, ⟨3,1,false,(367003/1000000)⟩, ⟨3,2,true,(315751/500000)⟩, ⟨3,11,true,(194553/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((6189/50000),(179089/500000)), ((123589/1000000),(367003/1000000)), ((315751/500000),(101071/125000)), ((641481/1000000),(218729/250000)), ((265527/500000),(169023/250000)), ((320911/500000),(43811/50000)), ((176921/500000),(64519/100000)), ((6189/50000),(207337/500000)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((924833/1000000),1), ((194553/500000),(31657/55000)), ((123589/1000000),(54393/100000)), ((351783/500000),1)]
def cutGroup1 : List Cut := [⟨4,3,true,(586713/1000000)⟩, ⟨5,10,true,(197409/250000)⟩, ⟨6,2,false,(101071/125000)⟩, ⟨6,3,true,(641481/1000000)⟩, ⟨6,10,true,(901681/1000000)⟩, ⟨7,4,false,(169023/250000)⟩, ⟨7,10,true,(924833/1000000)⟩, ⟨8,12,false,(54393/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((6189/50000),(179089/500000)), ((123589/1000000),(139327/500000)), ((315751/500000),(101071/125000)), ((641481/1000000),(218729/250000)), ((265527/500000),(169023/250000)), ((320911/500000),(207919/250000)), ((176921/500000),(141187/250000)), ((13577/100000),(5511/15625)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((924833/1000000),1), ((194553/500000),(31657/55000)), ((123589/1000000),(83289/200000)), ((844851/1000000),1)]
def cutGroup2 : List Cut := [⟨9,13,true,(740277/1000000)⟩, ⟨10,5,false,(207919/250000)⟩, ⟨10,12,false,(83289/200000)⟩, ⟨10,13,true,(844851/1000000)⟩, ⟨11,7,true,(13577/100000)⟩, ⟨12,6,false,(141187/250000)⟩, ⟨12,7,false,(5511/15625)⟩, ⟨13,1,false,(139327/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((6189/50000),(179089/500000)), ((123589/1000000),(139327/500000)), ((315751/500000),(101071/125000)), ((641481/1000000),(218729/250000)), ((265527/500000),(169023/250000)), ((320911/500000),(207919/250000)), ((26921/62500),(141187/250000)), ((152343/1000000),(5511/15625)), ((306591/500000),(101071/125000)), ((33389/62500),(773639/1000000)), ((924833/1000000),1), ((194553/500000),(31657/55000)), ((123589/1000000),(83289/200000)), ((844851/1000000),1)]
def cutGroup3 : List Cut := [⟨13,6,true,(26921/62500)⟩, ⟨14,9,true,(238821/500000)⟩, ⟨15,8,false,(101071/125000)⟩, ⟨16,8,true,(525773/1000000)⟩, ⟨17,8,true,(306591/500000)⟩, ⟨18,9,false,(773639/1000000)⟩, ⟨19,7,true,(152343/1000000)⟩, ⟨20,9,true,(33389/62500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((6189/50000),(179089/500000)), ((123589/1000000),(215403/1000000)), ((315751/500000),(101071/125000)), ((641481/1000000),(218729/250000)), ((265527/500000),(658171/1000000)), ((320911/500000),(207919/250000)), ((99447/200000),(141187/250000)), ((152343/1000000),(100421/500000)), ((646791/1000000),(101071/125000)), ((33389/62500),(759243/1000000)), ((924833/1000000),1), ((487497/1000000),(31657/55000)), ((123589/1000000),(83289/200000)), ((844851/1000000),1)]
def cutGroup4 : List Cut := [⟨21,7,false,(333427/1000000)⟩, ⟨22,1,false,(215403/1000000)⟩, ⟨22,6,true,(99447/200000)⟩, ⟨22,7,false,(100421/500000)⟩, ⟨22,11,true,(487497/1000000)⟩, ⟨23,8,true,(646791/1000000)⟩, ⟨24,9,false,(759243/1000000)⟩, ⟨25,4,false,(658171/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((13577/100000),(179089/500000)), ((123589/1000000),(215403/1000000)), ((131683/200000),(11403/15625)), ((759757/1000000),(207919/250000)), ((265527/500000),(658171/1000000)), ((320911/500000),(207919/250000)), ((99447/200000),(141187/250000)), ((152343/1000000),(100421/500000)), ((646791/1000000),(101071/125000)), ((592699/1000000),(759243/1000000)), ((949739/1000000),1), ((487497/1000000),(69927/125000)), ((123589/1000000),(83289/200000)), ((844851/1000000),1)]
def cutGroup5 : List Cut := [⟨25,10,true,(949739/1000000)⟩, ⟨26,9,true,(592699/1000000)⟩, ⟨27,2,true,(131683/200000)⟩, ⟨28,3,false,(207919/250000)⟩, ⟨29,0,true,(13577/100000)⟩, ⟨30,2,false,(11403/15625)⟩, ⟨30,3,true,(759757/1000000)⟩, ⟨30,11,false,(69927/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨31,3,false,(826033/1000000)⟩, ⟨31,12,false,(271063/1000000)⟩, ⟨32,5,false,(826033/1000000)⟩, ⟨33,12,true,(134731/1000000)⟩, ⟨34,1,true,(134731/1000000)⟩, ⟨35,2,true,(177361/250000)⟩, ⟨35,6,false,(517583/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor36.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor36 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAEQ hAPR hBPR hCFQ hFQR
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
  exact coordinate_false p hbox hs hstate70


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmpp.bounds_hold p hc hEHQ hACP hAEP hAEQ hAPR
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAEQ hAPR hBPR hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rppmpppmp
