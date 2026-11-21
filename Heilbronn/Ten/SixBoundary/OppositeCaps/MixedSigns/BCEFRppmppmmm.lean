module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEFBoundsRppmpp

/-! The scalar contradiction of the BC/EF route Rppmppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rppmppmmm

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

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (1,7,8) false, Bracket.fact (6,5,3) false, Bracket.fact (7,2,8) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,8) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf11 : SFact.Holds W (Bracket.fact (7,0,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 0) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,0,8)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,0,8) true
    change 0 < sarea (W 7) (W 0) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,0,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (1,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb14 := (Bracket.fact (6,9,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,2,8)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,2,8) true) :: tb14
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
  have hf16 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 1) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 1 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,1,8)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (1,7,8) false
    exact h
  let tb17 := (Bracket.fact (1,7,8) false) :: tb16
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
  have hf20 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb21 := (Bracket.fact (6,9,3) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb22 := (Bracket.fact (7,9,4) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb23 := (Bracket.fact (2,4,6) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (5810222357/7812500000)⟩, ⟨areaIndex (4,5,8), false, (95362143163/250000000000)⟩, ⟨areaIndex (4,5,1), false, (468909/1000000)⟩, ⟨areaIndex (3,5,8), false, (24975095029/55000000000)⟩, ⟨areaIndex (3,4,9), false, (102633260399/125000000000)⟩, ⟨areaIndex (3,4,1), false, (109435233687/125000000000)⟩, ⟨areaIndex (3,4,5), false, (116142108813/250000000000)⟩, ⟨areaIndex (2,1,8), false, (461485435261/550000000000)⟩, ⟨areaIndex (2,5,8), false, (3291235917/4000000000)⟩, ⟨areaIndex (2,4,9), false, (876411/1000000)⟩, ⟨areaIndex (2,4,8), false, (325747069713/500000000000)⟩, ⟨areaIndex (2,4,1), false, (109507354993/125000000000)⟩, ⟨areaIndex (2,3,1), false, (32916387197/50000000000)⟩, ⟨areaIndex (2,3,4), false, (164337003383/250000000000)⟩, ⟨areaIndex (0,1,8), false, (18811/25000)⟩, ⟨areaIndex (0,5,8), false, (43604685521/50000000000)⟩, ⟨areaIndex (0,5,1), false, (4114511219/6250000000)⟩, ⟨areaIndex (0,4,8), false, (371683/500000)⟩, ⟨areaIndex (0,4,1), false, (18811/25000)⟩, ⟨areaIndex (0,4,5), false, (329957932103/500000000000)⟩, ⟨areaIndex (0,3,8), false, (773395611137/1375000000000)⟩, ⟨areaIndex (0,3,7), false, (43013603023667/62750000000000)⟩, ⟨areaIndex (0,3,1), false, (4114511219/6250000000)⟩, ⟨areaIndex (0,3,5), false, (218729/250000)⟩, ⟨areaIndex (0,3,4), false, (103045225049/125000000000)⟩, ⟨areaIndex (0,2,8), false, (142802822291/275000000000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (7779530901/62500000000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (26769296433/50000000000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (531091/1000000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,8), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (67997998863/200000000000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (531091/1000000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,9), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (274788011131/500000000000)⟩, ⟨areaIndex (0,3,4), true, (354338798861/1000000000000)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (1740250177/10000000000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (5810222357/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((5810222357/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (95362143163/250000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,5,8) false (24975095029/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((24975095029/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (102633260399/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((102633260399/125000000000))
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
    cap_seed hs (2,4,9) true (876411/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876411/1000000))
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
    cap_seed hs (2,4,1) true (109507354993/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((109507354993/125000000000))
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
    cap_seed hs (0,4,8) false (371683/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((371683/500000))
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
    cap_seed hs (0,3,7) true (43013603023667/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((43013603023667/62750000000000))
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
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (7779530901/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-7779530901/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26769296433/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26769296433/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (531091/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-531091/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (67997998863/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-67997998863/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (1740250177/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-1740250177/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,2,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 3 2 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 3 1 4 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 3 8 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 5 7 0 3 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 5 8 2 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 5 8 3 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 5 8 4 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,3,7,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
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
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 2 6 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 2 8 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 3 1 2 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 4 7 0 3 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 7 8 3 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.supportPent (0,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C106

namespace C107
def rel : Relation := Relation.six 2 6 0 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.six 2 6 0 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C108

namespace C109
def rel : Relation := Relation.six 3 6 0 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C113

namespace C114
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C115

namespace C116
def rel : Relation := Relation.six 4 7 0 2 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C116

namespace C117
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C120

namespace C121
def rel : Relation := Relation.six 0 7 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C121

namespace C122
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C122

namespace C123
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C123

namespace C124
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C124

namespace C125
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C125

namespace C126
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C126

namespace C127
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C127

namespace C128
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C128

namespace C129
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C129

namespace C130
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C133

namespace C134
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C134

namespace C135
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C135

namespace C136
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C136

namespace C137
def rel : Relation := Relation.six 8 9 0 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C139

namespace C140
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨5,2,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C142

namespace C143
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C143

namespace C144
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C145

namespace C146
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C146

namespace C147
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C147

namespace C148
def rel : Relation := Relation.six 7 8 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C148

namespace C149
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C149

namespace C150
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C150

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause]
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
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.2
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C101.terms (by
      have h := p.upper_area.1
      norm_num [C101.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel false (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel false (by decide) (by decide +kernel),
    equation_clause hs C109.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C111.rel false (by decide) (by decide +kernel),
    equation_clause hs C112.rel false (by decide) (by decide +kernel),
    equation_clause hs C113.rel false (by decide) (by decide +kernel),
    equation_clause hs C114.rel true (by decide) (by decide +kernel),
    equation_clause hs C115.rel false (by decide) (by decide +kernel),
    equation_clause hs C116.rel false (by decide) (by decide +kernel),
    equation_clause hs C117.rel true (by decide) (by decide +kernel),
    equation_clause hs C118.rel true (by decide) (by decide +kernel),
    equation_clause hs C119.rel false (by decide) (by decide +kernel),
    equation_clause hs C120.rel false (by decide) (by decide +kernel),
    equation_clause hs C121.rel false (by decide) (by decide +kernel),
    equation_clause hs C122.rel true (by decide) (by decide +kernel),
    equation_clause hs C123.rel true (by decide) (by decide +kernel),
    equation_clause hs C124.rel true (by decide) (by decide +kernel),
    equation_clause hs C125.rel true (by decide) (by decide +kernel),
    equation_clause hs C126.rel false (by decide) (by decide +kernel),
    equation_clause hs C127.rel false (by decide) (by decide +kernel),
    equation_clause hs C128.rel false (by decide) (by decide +kernel),
    equation_clause hs C129.rel true (by decide) (by decide +kernel),
    equation_clause hs C130.rel true (by decide) (by decide +kernel),
    equation_clause hs C131.rel true (by decide) (by decide +kernel),
    equation_clause hs C132.rel true (by decide) (by decide +kernel),
    equation_clause hs C133.rel false (by decide) (by decide +kernel),
    equation_clause hs C134.rel true (by decide) (by decide +kernel),
    equation_clause hs C135.rel true (by decide) (by decide +kernel),
    equation_clause hs C136.rel false (by decide) (by decide +kernel),
    equation_clause hs C137.rel false (by decide) (by decide +kernel),
    equation_clause hs C138.rel true (by decide) (by decide +kernel),
    equation_clause hs C139.rel true (by decide) (by decide +kernel),
    equation_clause hs C140.rel false (by decide) (by decide +kernel),
    equation_clause hs C141.rel true (by decide) (by decide +kernel),
    equation_clause hs C142.rel true (by decide) (by decide +kernel),
    equation_clause hs C143.rel false (by decide) (by decide +kernel),
    equation_clause hs C144.rel true (by decide) (by decide +kernel),
    equation_clause hs C145.rel false (by decide) (by decide +kernel),
    equation_clause hs C146.rel false (by decide) (by decide +kernel),
    equation_clause hs C147.rel true (by decide) (by decide +kernel),
    equation_clause hs C148.rel false (by decide) (by decide +kernel),
    equation_clause hs C149.rel true (by decide) (by decide +kernel),
    equation_clause hs C150.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 64, 32], ⟨areaIndex (0,1,7), false, (14161/25000)⟩⟩, ⟨.polynomial 1, [7, 42, 36], ⟨areaIndex (3,4,7), false, (278569/1000000)⟩⟩, ⟨.polynomial 1, [8, 47, 37], ⟨areaIndex (3,5,7), false, (278569/1000000)⟩⟩, ⟨.polynomial 2, [4, 38, 29], ⟨areaIndex (4,7,8), false, (195449/1000000)⟩⟩, ⟨.polynomial 3, [79, 57, 77, 60, 11], ⟨areaIndex (0,2,4), true, (103759/500000)⟩⟩, ⟨.polynomial 4, [75, 49, 72, 52, 29], ⟨areaIndex (3,5,8), true, (6257/40000)⟩⟩, ⟨.polynomial 5, [73, 49, 72, 50, 30], ⟨areaIndex (3,8,9), true, (125901/1000000)⟩⟩, ⟨.polynomial 6, [76, 1, 74, 49, 30], ⟨areaIndex (3,1,8), true, (22061/100000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,1,8), true, (22061/100000)⟩, ⟨areaIndex (3,8,9), true, (125901/1000000)⟩, ⟨areaIndex (3,5,8), true, (6257/40000)⟩, ⟨areaIndex (0,2,4), true, (103759/500000)⟩, ⟨areaIndex (4,7,8), false, (195449/1000000)⟩, ⟨areaIndex (3,5,7), false, (278569/1000000)⟩, ⟨areaIndex (3,4,7), false, (278569/1000000)⟩, ⟨areaIndex (0,1,7), false, (14161/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [79, 40, 72, 54, 6], ⟨areaIndex (0,4,1), true, (295599/1000000)⟩⟩, ⟨.polynomial 7, [80, 41, 73, 55, 27], ⟨areaIndex (3,4,7), true, (109437/1000000)⟩⟩, ⟨.polynomial 8, [56, 44, 54, 47, 16], ⟨areaIndex (4,1,8), true, (85967/250000)⟩⟩, ⟨.polynomial 9, [81, 45, 76, 5, 17], ⟨areaIndex (0,5,8), true, (211997/500000)⟩⟩, ⟨.polynomial 10, [77, 38, 0, 47, 13], ⟨areaIndex (0,5,7), true, (34279/200000)⟩⟩, ⟨.polynomial 11, [70, 40, 64, 46, 15], ⟨areaIndex (2,5,9), true, (24553/200000)⟩⟩, ⟨.polynomial 12, [56, 49, 55, 51, 20], ⟨areaIndex (5,1,7), true, (66047/500000)⟩⟩, ⟨.polynomial 13, [62, 42, 57, 48, 17], ⟨areaIndex (3,5,9), true, (161519/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,9), true, (161519/1000000)⟩, ⟨areaIndex (5,1,7), true, (66047/500000)⟩, ⟨areaIndex (2,5,9), true, (24553/200000)⟩, ⟨areaIndex (0,5,7), true, (34279/200000)⟩, ⟨areaIndex (0,5,8), true, (211997/500000)⟩, ⟨areaIndex (4,1,8), true, (85967/250000)⟩, ⟨areaIndex (3,4,7), true, (109437/1000000)⟩, ⟨areaIndex (0,4,1), true, (295599/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [63, 42, 10, 51, 17], ⟨areaIndex (3,5,7), true, (106159/1000000)⟩⟩, ⟨.polynomial 15, [11, 50, 1, 51, 23], ⟨areaIndex (5,8,9), true, (25663/200000)⟩⟩, ⟨.polynomial 16, [72, 44, 66, 53, 14], ⟨areaIndex (2,5,7), true, (177007/1000000)⟩⟩, ⟨.polynomial 17, [86, 53, 7, 63, 36], ⟨areaIndex (3,5,8), true, (78879/500000)⟩⟩, ⟨.polynomial 18, [77, 88, 56, 97, 75, 90, 44], ⟨areaIndex (2,5,6), true, (2499/20000)⟩⟩, ⟨.polynomial 19, [76, 87, 51, 98, 73, 89, 45], ⟨areaIndex (2,6,9), true, (3777/40000)⟩⟩, ⟨.polynomial 20, [91, 77, 62, 17, 90, 78, 35], ⟨areaIndex (0,1,6), true, (4499/31250)⟩⟩, ⟨.polynomial 21, [91, 75, 61, 18, 89, 78, 36], ⟨areaIndex (0,6,9), true, (108303/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,6,9), true, (108303/1000000)⟩, ⟨areaIndex (0,1,6), true, (4499/31250)⟩, ⟨areaIndex (2,6,9), true, (3777/40000)⟩, ⟨areaIndex (2,5,6), true, (2499/20000)⟩, ⟨areaIndex (3,5,8), true, (78879/500000)⟩, ⟨areaIndex (2,5,7), true, (177007/1000000)⟩, ⟨areaIndex (5,8,9), true, (25663/200000)⟩, ⟨areaIndex (3,5,7), true, (106159/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [64, 77, 63, 80, 16, 79, 37], ⟨areaIndex (1,6,8), true, (145821/1000000)⟩⟩, ⟨.polynomial 23, [71, 99, 16, 84, 94, 80, 49], ⟨areaIndex (2,1,6), true, (124737/1000000)⟩⟩, ⟨.polynomial 24, [17, 9, 58, 96, 90, 68, 32], ⟨areaIndex (0,1,7), true, (284741/1000000)⟩⟩, ⟨.polynomial 25, [91, 11, 55, 97, 90, 10, 33], ⟨areaIndex (0,7,9), true, (41221/200000)⟩⟩, ⟨.polynomial 26, [85, 20, 62, 88, 81, 70, 33], ⟨areaIndex (2,5,8), true, (164917/500000)⟩⟩, ⟨.polynomial 27, [84, 21, 78, 75, 82, 69, 41], ⟨areaIndex (4,6,8), true, (36401/250000)⟩⟩, ⟨.polynomial 28, [66, 22, 0, 72, 64, 70, 35], ⟨areaIndex (5,6,8), true, (188983/1000000)⟩⟩, ⟨.polynomial 29, [66, 23, 57, 77, 60, 73, 32], ⟨areaIndex (3,1,7), true, (313801/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,1,7), true, (313801/1000000)⟩, ⟨areaIndex (5,6,8), true, (188983/1000000)⟩, ⟨areaIndex (4,6,8), true, (36401/250000)⟩, ⟨areaIndex (2,5,8), true, (164917/500000)⟩, ⟨areaIndex (0,7,9), true, (41221/200000)⟩, ⟨areaIndex (0,1,7), true, (284741/1000000)⟩, ⟨areaIndex (2,1,6), true, (124737/1000000)⟩, ⟨areaIndex (1,6,8), true, (145821/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [88, 71, 21, 91, 85, 72, 39], ⟨areaIndex (3,4,6), true, (63951/500000)⟩⟩, ⟨.polynomial 31, [65, 100, 6, 77, 97, 25, 51], ⟨areaIndex (3,7,8), true, (6059/62500)⟩⟩, ⟨.polynomial 32, [110, 4, 22, 89, 107, 70, 42], ⟨areaIndex (0,4,6), true, (86661/500000)⟩⟩, ⟨.polynomial 33, [106, 61, 79, 22, 102, 70, 32], ⟨areaIndex (0,4,8), true, (268659/1000000)⟩⟩, ⟨.polynomial 34, [82, 62, 28, 71, 80, 21, 36], ⟨areaIndex (3,5,7), true, (110517/1000000)⟩⟩, ⟨.polynomial 35, [91, 19, 65, 8, 89, 63, 38], ⟨areaIndex (2,7,9), true, (89861/500000)⟩⟩, ⟨.polynomial 36, [28, 20, 66, 18, 81, 64, 39], ⟨areaIndex (3,7,9), true, (71649/500000)⟩⟩, ⟨.polynomial 37, [70, 21, 67, 8, 69, 65, 40], ⟨areaIndex (6,7,9), true, (145381/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (6,7,9), true, (145381/1000000)⟩, ⟨areaIndex (3,7,9), true, (71649/500000)⟩, ⟨areaIndex (2,7,9), true, (89861/500000)⟩, ⟨areaIndex (3,5,7), true, (110517/1000000)⟩, ⟨areaIndex (0,4,8), true, (268659/1000000)⟩, ⟨areaIndex (0,4,6), true, (86661/500000)⟩, ⟨areaIndex (3,7,8), true, (6059/62500)⟩, ⟨areaIndex (3,4,6), true, (63951/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [84, 16, 4, 78, 107, 70, 64], ⟨areaIndex (6,8,9), true, (17119/125000)⟩⟩, ⟨.polynomial 39, [78, 7, 83, 70, 87, 67, 47], ⟨areaIndex (1,7,8), true, (239467/1000000)⟩⟩, ⟨.polynomial 40, [110, 7, 9], ⟨areaIndex (0,3,4), true, (24639/62500)⟩⟩, ⟨.polynomial 41, [111, 20, 83], ⟨areaIndex (0,3,1), true, (20623/62500)⟩⟩, ⟨.polynomial 42, [112, 20, 82], ⟨areaIndex (0,3,9), true, (294303/1000000)⟩⟩, ⟨.polynomial 43, [109, 18, 77], ⟨areaIndex (0,4,1), true, (470741/1000000)⟩⟩, ⟨.polynomial 44, [110, 18, 74], ⟨areaIndex (0,4,9), true, (78421/200000)⟩⟩, ⟨.polynomial 45, [106, 102, 14], ⟨areaIndex (2,3,4), true, (156951/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,3,4), true, (156951/500000)⟩, ⟨areaIndex (0,4,9), true, (78421/200000)⟩, ⟨areaIndex (0,4,1), true, (470741/1000000)⟩, ⟨areaIndex (0,3,9), true, (294303/1000000)⟩, ⟨areaIndex (0,3,1), true, (20623/62500)⟩, ⟨areaIndex (0,3,4), true, (24639/62500)⟩, ⟨areaIndex (1,7,8), true, (239467/1000000)⟩, ⟨areaIndex (6,8,9), true, (17119/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [102, 29, 83], ⟨areaIndex (2,4,5), true, (363007/1000000)⟩⟩, ⟨.polynomial 47, [104, 98, 19], ⟨areaIndex (2,4,8), true, (82901/250000)⟩⟩, ⟨.polynomial 48, [104, 12, 78], ⟨areaIndex (2,4,9), true, (182861/500000)⟩⟩, ⟨.polynomial 49, [30, 100, 20], ⟨areaIndex (2,5,8), true, (406933/1000000)⟩⟩, ⟨.polynomial 50, [26, 101, 27], ⟨areaIndex (2,1,8), true, (181779/500000)⟩⟩, ⟨.polynomial 51, [102, 31, 12], ⟨areaIndex (2,8,9), true, (324377/1000000)⟩⟩, ⟨.polynomial 52, [44, 17, 89], ⟨areaIndex (3,4,5), true, (156477/500000)⟩⟩, ⟨.polynomial 53, [45, 16, 83], ⟨areaIndex (3,4,9), true, (69147/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,4,9), true, (69147/200000)⟩, ⟨areaIndex (3,4,5), true, (156477/500000)⟩, ⟨areaIndex (2,8,9), true, (324377/1000000)⟩, ⟨areaIndex (2,1,8), true, (181779/500000)⟩, ⟨areaIndex (2,5,8), true, (406933/1000000)⟩, ⟨areaIndex (2,4,9), true, (182861/500000)⟩, ⟨areaIndex (2,4,8), true, (82901/250000)⟩, ⟨areaIndex (2,4,5), true, (363007/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [88, 85, 14], ⟨areaIndex (4,1,8), true, (425467/1000000)⟩⟩, ⟨.polynomial 55, [88, 85, 17], ⟨areaIndex (4,6,9), true, (331381/1000000)⟩⟩, ⟨.polynomial 56, [12, 77], ⟨areaIndex (0,5,1), true, (6683/40000)⟩⟩, ⟨.polynomial 57, [11], ⟨areaIndex (2,3,1), true, (156951/500000)⟩⟩, ⟨.polynomial 58, [5], ⟨areaIndex (3,5,1), false, (343523/500000)⟩⟩, ⟨.polynomial 59, [], ⟨areaIndex (3,4,8), false, (249/1000)⟩⟩, ⟨.polynomial 60, [], ⟨areaIndex (0,1,9), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [88, 112, 124, 137, 17, 119, 6], ⟨areaIndex (4,1,6), true, (452491/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,1,6), true, (452491/1000000)⟩, ⟨areaIndex (0,1,9), false, (249/1000)⟩, ⟨areaIndex (3,4,8), false, (249/1000)⟩, ⟨areaIndex (3,5,1), false, (343523/500000)⟩, ⟨areaIndex (2,3,1), true, (156951/500000)⟩, ⟨areaIndex (0,5,1), true, (6683/40000)⟩, ⟨areaIndex (4,6,9), true, (331381/1000000)⟩, ⟨areaIndex (4,1,8), true, (425467/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [86, 104, 41, 132, 21, 110], ⟨areaIndex (3,4,6), true, (130717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [85, 104, 126, 133, 129, 55, 94], ⟨areaIndex (4,6,7), true, (95717/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [85, 101, 53, 130, 140, 121, 45], ⟨areaIndex (2,6,7), true, (48751/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [86, 102, 54, 131, 140, 17, 15], ⟨areaIndex (2,7,8), true, (310691/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [86, 100, 41, 132, 143, 79], ⟨areaIndex (2,1,7), false, (648007/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [87, 101, 42, 133, 141, 78, 119], ⟨areaIndex (2,7,9), false, (636777/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [88, 102, 43, 134, 27, 116], ⟨areaIndex (3,4,7), true, (57183/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,5, false⟩, [89, 103, 44, 135, 141, 77, 113], ⟨areaIndex (3,5,7), false, (215631/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,5,7), false, (215631/1000000)⟩, ⟨areaIndex (3,4,7), true, (57183/500000)⟩, ⟨areaIndex (2,7,9), false, (636777/1000000)⟩, ⟨areaIndex (2,1,7), false, (648007/1000000)⟩, ⟨areaIndex (2,7,8), true, (310691/1000000)⟩, ⟨areaIndex (2,6,7), true, (48751/500000)⟩, ⟨areaIndex (4,6,7), true, (95717/1000000)⟩, ⟨areaIndex (3,4,6), true, (130717/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [90, 104, 45, 136, 28, 77], ⟨areaIndex (3,1,7), false, (154571/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [91, 105, 46, 137, 140, 117, 65], ⟨areaIndex (3,7,8), true, (131761/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [87, 9, 129, 133, 149, 30, 28], ⟨areaIndex (0,1,6), true, (179967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [88, 10, 130, 134, 147, 30, 28], ⟨areaIndex (0,6,9), true, (40949/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [88, 116, 50, 135, 26, 120, 19], ⟨areaIndex (4,6,8), true, (173673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [89, 117, 51, 136, 63, 61, 104], ⟨areaIndex (5,6,9), true, (110187/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [90, 118, 52, 137, 10, 4, 36], ⟨areaIndex (6,7,8), true, (172253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,8, true⟩, [85, 114, 42, 8, 146, 96, 94], ⟨areaIndex (0,7,8), false, (305519/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,7,8), false, (305519/500000)⟩, ⟨areaIndex (6,7,8), true, (172253/1000000)⟩, ⟨areaIndex (5,6,9), true, (110187/1000000)⟩, ⟨areaIndex (4,6,8), true, (173673/1000000)⟩, ⟨areaIndex (0,6,9), true, (40949/250000)⟩, ⟨areaIndex (0,1,6), true, (179967/1000000)⟩, ⟨areaIndex (3,7,8), true, (131761/1000000)⟩, ⟨areaIndex (3,1,7), false, (154571/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [85, 112, 48, 9, 64, 113, 107], ⟨areaIndex (5,7,9), true, (50139/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [82, 107, 110, 116, 38, 151, 148], ⟨areaIndex (0,3,7), true, (18653/50000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [83, 108, 111, 117, 33, 30], ⟨areaIndex (2,5,7), true, (187717/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [84, 109, 112, 118, 139, 134, 30], ⟨areaIndex (2,1,7), true, (392327/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,8, true⟩, [85, 110, 113, 119, 94, 92], ⟨areaIndex (2,7,8), false, (116087/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [86, 111, 114, 120, 34, 71, 31], ⟨areaIndex (2,7,9), true, (115577/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,4, true⟩, [87, 112, 115, 121, 92, 130], ⟨areaIndex (3,4,7), false, (53841/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,5, true⟩, [88, 113, 116, 122, 32, 67], ⟨areaIndex (3,5,7), true, (114763/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,5,7), true, (114763/1000000)⟩, ⟨areaIndex (3,4,7), false, (53841/250000)⟩, ⟨areaIndex (2,7,9), true, (115577/500000)⟩, ⟨areaIndex (2,7,8), false, (116087/200000)⟩, ⟨areaIndex (2,1,7), true, (392327/1000000)⟩, ⟨areaIndex (2,5,7), true, (187717/1000000)⟩, ⟨areaIndex (0,3,7), true, (18653/50000)⟩, ⟨areaIndex (5,7,9), true, (50139/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [89, 114, 117, 123, 134, 130, 80], ⟨areaIndex (3,1,7), true, (93263/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [90, 115, 118, 124, 27, 92], ⟨areaIndex (3,7,8), false, (293379/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [91, 116, 119, 125, 34, 74, 83], ⟨areaIndex (3,7,9), true, (94091/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [92, 117, 120, 126, 33, 13, 50], ⟨areaIndex (6,7,9), true, (170641/1000000)⟩⟩, ⟨.polynomial 61, [160, 17, 132], ⟨areaIndex (0,3,1), true, (365967/1000000)⟩⟩, ⟨.polynomial 62, [161, 17, 131], ⟨areaIndex (0,3,9), true, (87449/250000)⟩⟩, ⟨.polynomial 63, [148, 11, 129], ⟨areaIndex (2,4,5), true, (373717/1000000)⟩⟩, ⟨.polynomial 64, [149, 11, 127], ⟨areaIndex (2,4,1), true, (578327/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,4,1), true, (578327/1000000)⟩, ⟨areaIndex (2,4,5), true, (373717/1000000)⟩, ⟨areaIndex (0,3,9), true, (87449/250000)⟩, ⟨areaIndex (0,3,1), true, (365967/1000000)⟩, ⟨areaIndex (6,7,9), true, (170641/1000000)⟩, ⟨areaIndex (3,7,9), true, (94091/500000)⟩, ⟨areaIndex (3,7,8), false, (293379/1000000)⟩, ⟨areaIndex (3,1,7), true, (93263/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [151, 145, 19], ⟨areaIndex (2,4,8), true, (359673/1000000)⟩⟩, ⟨.polynomial 66, [151, 11, 125], ⟨areaIndex (2,4,9), true, (208577/500000)⟩⟩, ⟨.polynomial 67, [31, 147, 19], ⟨areaIndex (2,7,8), true, (72551/200000)⟩⟩, ⟨.polynomial 1, [28, 11, 134], ⟨areaIndex (3,4,5), true, (322129/1000000)⟩⟩, ⟨.polynomial 68, [29, 11, 132], ⟨areaIndex (3,4,1), true, (290209/500000)⟩⟩, ⟨.polynomial 69, [30, 10, 129], ⟨areaIndex (3,4,9), true, (98887/250000)⟩⟩, ⟨.polynomial 70, [36, 130, 10], ⟨areaIndex (4,6,9), true, (179679/500000)⟩⟩, ⟨.polynomial 3, [178, 6, 176, 7, 110], ⟨areaIndex (0,2,4), true, (116083/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,2,4), true, (116083/500000)⟩, ⟨areaIndex (4,6,9), true, (179679/500000)⟩, ⟨areaIndex (3,4,9), true, (98887/250000)⟩, ⟨areaIndex (3,4,1), true, (290209/500000)⟩, ⟨areaIndex (3,4,5), true, (322129/1000000)⟩, ⟨areaIndex (2,7,8), true, (72551/200000)⟩, ⟨areaIndex (2,4,9), true, (208577/500000)⟩, ⟨areaIndex (2,4,8), true, (359673/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [174, 148, 171, 4, 128], ⟨areaIndex (3,5,8), true, (85511/500000)⟩⟩, ⟨.polynomial 5, [172, 3, 11, 149, 129], ⟨areaIndex (3,8,9), true, (43333/250000)⟩⟩, ⟨.polynomial 6, [13, 1, 173, 148, 129], ⟨areaIndex (3,1,8), true, (30283/125000)⟩⟩, ⟨.polynomial 71, [3, 139, 171, 11, 125], ⟨areaIndex (2,4,7), true, (4007/40000)⟩⟩, ⟨.polynomial 72, [178, 135, 49, 92, 47], ⟨areaIndex (0,5,9), true, (113669/1000000)⟩⟩, ⟨.polynomial 11, [14, 136, 160, 142, 111], ⟨areaIndex (2,5,9), true, (141551/1000000)⟩⟩, ⟨.polynomial 13, [10, 137, 152, 143, 112], ⟨areaIndex (3,5,9), true, (170073/1000000)⟩⟩, ⟨.polynomial 14, [11, 137, 6, 146, 112], ⟨areaIndex (3,5,7), true, (120233/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,5,7), true, (120233/1000000)⟩, ⟨areaIndex (3,5,9), true, (170073/1000000)⟩, ⟨areaIndex (2,5,9), true, (141551/1000000)⟩, ⟨areaIndex (0,5,9), true, (113669/1000000)⟩, ⟨areaIndex (2,4,7), true, (4007/40000)⟩, ⟨areaIndex (3,1,8), true, (30283/125000)⟩, ⟨areaIndex (3,8,9), true, (43333/250000)⟩, ⟨areaIndex (3,5,8), true, (85511/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [7, 31, 1, 138, 40], ⟨areaIndex (5,8,9), true, (38221/250000)⟩⟩, ⟨.polynomial 74, [20, 56, 67, 6, 118], ⟨areaIndex (0,1,8), true, (77029/250000)⟩⟩, ⟨.polynomial 75, [21, 141, 176, 156, 130], ⟨areaIndex (3,1,9), true, (31833/250000)⟩⟩, ⟨.polynomial 76, [14, 142, 0, 152, 54], ⟨areaIndex (4,1,9), true, (20327/200000)⟩⟩, ⟨.polynomial 77, [34, 151, 180, 4, 29], ⟨areaIndex (0,5,7), true, (213017/1000000)⟩⟩, ⟨.polynomial 78, [35, 149, 181, 28, 116], ⟨areaIndex (3,4,7), true, (122499/1000000)⟩⟩, ⟨.polynomial 16, [10, 144, 19, 153, 114], ⟨areaIndex (2,5,7), true, (110137/500000)⟩⟩, ⟨.polynomial 79, [1, 145, 45, 154, 115], ⟨areaIndex (3,5,7), true, (120983/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,5,7), true, (120983/1000000)⟩, ⟨areaIndex (2,5,7), true, (110137/500000)⟩, ⟨areaIndex (3,4,7), true, (122499/1000000)⟩, ⟨areaIndex (0,5,7), true, (213017/1000000)⟩, ⟨areaIndex (4,1,9), true, (20327/200000)⟩, ⟨areaIndex (3,1,9), true, (31833/250000)⟩, ⟨areaIndex (0,1,8), true, (77029/250000)⟩, ⟨areaIndex (5,8,9), true, (38221/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [2, 146, 46, 155, 48], ⟨areaIndex (4,7,8), true, (5483/50000)⟩⟩, ⟨.polynomial 23, [20, 195, 75, 180, 28, 176, 145], ⟨areaIndex (2,1,6), true, (2498/15625)⟩⟩, ⟨.polynomial 80, [20, 196, 75, 181, 28, 177, 146], ⟨areaIndex (2,6,9), true, (401/3125)⟩⟩, ⟨.polynomial 81, [22, 196, 77, 181, 30, 26, 130], ⟨areaIndex (0,3,4), true, (402047/1000000)⟩⟩, ⟨.polynomial 82, [23, 173, 60, 182, 164, 27, 131], ⟨areaIndex (3,4,6), true, (3087/20000)⟩⟩, ⟨.polynomial 24, [79, 5, 157, 195, 189, 167, 131], ⟨areaIndex (0,1,7), true, (42473/125000)⟩⟩, ⟨.polynomial 83, [7, 19, 152, 66, 27, 168, 53], ⟨areaIndex (2,5,8), true, (111911/250000)⟩⟩, ⟨.polynomial 84, [202, 50, 13, 182, 200, 63, 134], ⟨areaIndex (0,4,6), true, (203859/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,4,6), true, (203859/1000000)⟩, ⟨areaIndex (2,5,8), true, (111911/250000)⟩, ⟨areaIndex (0,1,7), true, (42473/125000)⟩, ⟨areaIndex (3,4,6), true, (3087/20000)⟩, ⟨areaIndex (0,3,4), true, (402047/1000000)⟩, ⟨areaIndex (2,6,9), true, (401/3125)⟩, ⟨areaIndex (2,1,6), true, (2498/15625)⟩, ⟨areaIndex (4,7,8), true, (5483/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [198, 7, 23, 192, 195, 163, 41], ⟨areaIndex (0,5,8), true, (474167/1000000)⟩⟩, ⟨.polynomial 86, [36, 8, 22, 193, 196, 161, 42], ⟨areaIndex (0,1,8), true, (5143/12500)⟩⟩, ⟨.polynomial 87, [197, 158, 24, 194, 36, 9, 43], ⟨areaIndex (0,8,9), true, (373439/1000000)⟩⟩, ⟨.polynomial 33, [7, 157, 175, 14, 198, 166, 59], ⟨areaIndex (0,4,8), true, (192801/500000)⟩⟩, ⟨.polynomial 88, [196, 19, 160, 3, 85, 158, 133], ⟨areaIndex (0,7,9), true, (248477/1000000)⟩⟩, ⟨.polynomial 35, [25, 20, 161, 6, 35, 159, 134], ⟨areaIndex (2,7,9), true, (125497/500000)⟩⟩, ⟨.polynomial 89, [178, 59, 2, 174, 201, 70, 158], ⟨areaIndex (1,6,8), true, (216947/1000000)⟩⟩, ⟨.polynomial 38, [179, 59, 3, 173, 202, 32, 159], ⟨areaIndex (6,8,9), true, (91801/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (6,8,9), true, (91801/500000)⟩, ⟨areaIndex (1,6,8), true, (216947/1000000)⟩, ⟨areaIndex (2,7,9), true, (125497/500000)⟩, ⟨areaIndex (0,7,9), true, (248477/1000000)⟩, ⟨areaIndex (0,4,8), true, (192801/500000)⟩, ⟨areaIndex (0,8,9), true, (373439/1000000)⟩, ⟨areaIndex (0,1,8), true, (5143/12500)⟩, ⟨areaIndex (0,5,8), true, (474167/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 39, [173, 62, 178, 15, 35, 162, 142], ⟨areaIndex (1,7,8), true, (27787/100000)⟩⟩, ⟨.polynomial 90, [170, 63, 26, 16, 35, 163, 143], ⟨areaIndex (7,8,9), true, (18213/125000)⟩⟩, ⟨.polynomial 40, [206, 10, 13], ⟨areaIndex (0,3,4), true, (451209/1000000)⟩⟩, ⟨.polynomial 91, [160, 203, 52], ⟨areaIndex (0,3,4), false, (5049/6250)⟩⟩, ⟨.polynomial 92, [204, 23, 175], ⟨areaIndex (0,4,5), true, (399017/1000000)⟩⟩, ⟨.polynomial 43, [205, 15, 173], ⟨areaIndex (0,4,1), true, (65723/125000)⟩⟩, ⟨.polynomial 93, [206, 62, 138], ⟨areaIndex (0,4,8), false, (713487/1000000)⟩⟩, ⟨.polynomial 44, [207, 10, 171], ⟨areaIndex (0,4,9), true, (434477/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,9), true, (434477/1000000)⟩, ⟨areaIndex (0,4,8), false, (713487/1000000)⟩, ⟨areaIndex (0,4,1), true, (65723/125000)⟩, ⟨areaIndex (0,4,5), true, (399017/1000000)⟩, ⟨areaIndex (0,3,4), false, (5049/6250)⟩, ⟨areaIndex (0,3,4), true, (451209/1000000)⟩, ⟨areaIndex (7,8,9), true, (18213/125000)⟩, ⟨areaIndex (1,7,8), true, (27787/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 94, [203, 22, 184], ⟨areaIndex (2,3,1), true, (21617/62500)⟩⟩, ⟨.polynomial 95, [37, 61, 177], ⟨areaIndex (2,4,1), true, (292751/500000)⟩⟩, ⟨.polynomial 48, [38, 12, 174], ⟨areaIndex (2,4,9), true, (444169/1000000)⟩⟩, ⟨.polynomial 50, [25, 196, 12], ⟨areaIndex (2,1,8), true, (469819/1000000)⟩⟩, ⟨.polynomial 51, [197, 25, 12], ⟨areaIndex (2,8,9), true, (202461/500000)⟩⟩, ⟨.polynomial 52, [31, 29, 184], ⟨areaIndex (3,4,5), true, (168241/500000)⟩⟩, ⟨.polynomial 96, [32, 61, 182], ⟨areaIndex (3,4,1), true, (588551/1000000)⟩⟩, ⟨.polynomial 53, [33, 60, 179], ⟨areaIndex (3,4,9), true, (403681/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,4,9), true, (403681/1000000)⟩, ⟨areaIndex (3,4,1), true, (588551/1000000)⟩, ⟨areaIndex (3,4,5), true, (168241/500000)⟩, ⟨areaIndex (2,8,9), true, (202461/500000)⟩, ⟨areaIndex (2,1,8), true, (469819/1000000)⟩, ⟨areaIndex (2,4,9), true, (444169/1000000)⟩, ⟨areaIndex (2,4,1), true, (292751/500000)⟩, ⟨areaIndex (2,3,1), true, (21617/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 97, [80, 62, 178], ⟨areaIndex (3,5,8), false, (41601/100000)⟩⟩, ⟨.polynomial 98, [188, 32, 179], ⟨areaIndex (4,5,8), true, (14783/50000)⟩⟩, ⟨.polynomial 54, [186, 33, 17], ⟨areaIndex (4,1,8), true, (48053/100000)⟩⟩, ⟨.polynomial 99, [34, 183, 17], ⟨areaIndex (4,8,9), true, (87091/250000)⟩⟩, ⟨.polynomial 56, [14, 175], ⟨areaIndex (0,5,1), true, (186611/1000000)⟩⟩, ⟨.polynomial 100, [31, 94], ⟨areaIndex (0,7,9), true, (257079/1000000)⟩⟩, ⟨.polynomial 101, [7], ⟨areaIndex (4,5,1), false, (411449/1000000)⟩⟩, ⟨.polynomial 58, [9], ⟨areaIndex (3,5,1), false, (331759/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,5,1), false, (331759/500000)⟩, ⟨areaIndex (4,5,1), false, (411449/1000000)⟩, ⟨areaIndex (0,7,9), true, (257079/1000000)⟩, ⟨areaIndex (0,5,1), true, (186611/1000000)⟩, ⟨areaIndex (4,8,9), true, (87091/250000)⟩, ⟨areaIndex (4,1,8), true, (48053/100000)⟩, ⟨areaIndex (4,5,8), true, (14783/50000)⟩, ⟨areaIndex (3,5,8), false, (41601/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [185, 209, 221, 234, 18, 14, 5], ⟨areaIndex (4,1,6), true, (253717/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [186, 210, 222, 235, 17, 14, 5], ⟨areaIndex (4,6,9), true, (23809/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [184, 202, 87, 230, 30, 206, 7], ⟨areaIndex (4,6,8), true, (189081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [183, 202, 224, 231, 227, 45, 42], ⟨areaIndex (4,6,7), true, (12579/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [184, 203, 225, 232, 55, 53, 51], ⟨areaIndex (5,6,9), true, (64739/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [183, 197, 39, 229, 184, 8], ⟨areaIndex (0,5,7), false, (473723/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [184, 198, 40, 230, 62, 20], ⟨areaIndex (2,4,7), true, (50531/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [185, 199, 41, 231, 241, 222, 45], ⟨areaIndex (2,6,7), true, (20253/200000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,6,7), true, (20253/200000)⟩, ⟨areaIndex (2,4,7), true, (50531/500000)⟩, ⟨areaIndex (0,5,7), false, (473723/1000000)⟩, ⟨areaIndex (5,6,9), true, (64739/500000)⟩, ⟨areaIndex (4,6,7), true, (12579/125000)⟩, ⟨areaIndex (4,6,8), true, (189081/1000000)⟩, ⟨areaIndex (4,6,9), true, (23809/62500)⟩, ⟨areaIndex (4,1,6), true, (253717/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [186, 200, 42, 232, 29, 17], ⟨areaIndex (3,4,7), true, (2008/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [187, 201, 43, 233, 76, 174], ⟨areaIndex (3,1,7), false, (306917/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [188, 202, 44, 234, 237, 214, 63], ⟨areaIndex (3,7,8), true, (134437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [183, 211, 49, 230, 72, 0, 34], ⟨areaIndex (6,7,8), true, (186953/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [182, 9, 221, 227, 247, 30, 42], ⟨areaIndex (0,1,6), true, (50059/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [183, 10, 222, 228, 245, 29, 42], ⟨areaIndex (0,6,9), true, (181777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [180, 209, 54, 5, 34, 197], ⟨areaIndex (0,3,7), false, (682303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [181, 210, 55, 6, 245, 34], ⟨areaIndex (0,5,7), true, (213929/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,5,7), true, (213929/1000000)⟩, ⟨areaIndex (0,3,7), false, (682303/1000000)⟩, ⟨areaIndex (0,6,9), true, (181777/1000000)⟩, ⟨areaIndex (0,1,6), true, (50059/250000)⟩, ⟨areaIndex (6,7,8), true, (186953/1000000)⟩, ⟨areaIndex (3,7,8), true, (134437/1000000)⟩, ⟨areaIndex (3,1,7), false, (306917/500000)⟩, ⟨areaIndex (3,4,7), true, (2008/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,8, true⟩, [182, 211, 56, 7, 243, 33, 191], ⟨areaIndex (0,7,8), false, (600357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [183, 212, 57, 8, 62, 61, 204], ⟨areaIndex (1,7,9), true, (102121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [183, 210, 89, 9, 67, 211, 205], ⟨areaIndex (5,7,9), true, (101187/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [180, 205, 58, 214, 40, 249, 246], ⟨areaIndex (0,3,7), true, (398771/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [181, 206, 59, 215, 34, 231, 32], ⟨areaIndex (2,1,7), true, (863/2000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [182, 207, 60, 216, 34, 71, 32], ⟨areaIndex (2,7,9), true, (279543/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,5, true⟩, [183, 208, 61, 217, 32, 77], ⟨areaIndex (3,5,7), true, (123733/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [184, 209, 62, 218, 32, 225, 76], ⟨areaIndex (3,1,7), true, (205479/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,1,7), true, (205479/500000)⟩, ⟨areaIndex (3,5,7), true, (123733/1000000)⟩, ⟨areaIndex (2,7,9), true, (279543/1000000)⟩, ⟨areaIndex (2,1,7), true, (863/2000)⟩, ⟨areaIndex (0,3,7), true, (398771/1000000)⟩, ⟨areaIndex (5,7,9), true, (101187/1000000)⟩, ⟨areaIndex (1,7,9), true, (102121/1000000)⟩, ⟨areaIndex (0,7,8), false, (600357/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [185, 210, 63, 219, 122, 31], ⟨areaIndex (3,7,8), false, (136933/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [186, 211, 64, 220, 33, 74, 79], ⟨areaIndex (3,7,9), true, (113911/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [187, 212, 65, 221, 24, 21, 50], ⟨areaIndex (6,7,9), true, (203983/1000000)⟩⟩, ⟨.polynomial 61, [255, 14, 227], ⟨areaIndex (0,3,1), true, (96559/250000)⟩⟩, ⟨.polynomial 62, [256, 14, 226], ⟨areaIndex (0,3,9), true, (367777/1000000)⟩⟩, ⟨.polynomial 102, [253, 13, 224], ⟨areaIndex (0,4,5), true, (399929/1000000)⟩⟩, ⟨.polynomial 103, [254, 32, 218], ⟨areaIndex (0,4,9), true, (443079/1000000)⟩⟩, ⟨.polynomial 63, [24, 72, 226], ⟨areaIndex (2,4,5), true, (6474/15625)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,5), true, (6474/15625)⟩, ⟨areaIndex (0,4,9), true, (443079/1000000)⟩, ⟨areaIndex (0,4,5), true, (399929/1000000)⟩, ⟨areaIndex (0,3,9), true, (367777/1000000)⟩, ⟨areaIndex (0,3,1), true, (96559/250000)⟩, ⟨areaIndex (6,7,9), true, (203983/1000000)⟩, ⟨areaIndex (3,7,9), true, (113911/500000)⟩, ⟨areaIndex (3,7,8), false, (136933/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 64, [25, 11, 224], ⟨areaIndex (2,4,1), true, (312781/500000)⟩⟩, ⟨.polynomial 65, [248, 242, 30], ⟨areaIndex (2,4,8), true, (375081/1000000)⟩⟩, ⟨.polynomial 66, [27, 12, 222], ⟨areaIndex (2,4,9), true, (94721/200000)⟩⟩, ⟨.polynomial 67, [27, 244, 23], ⟨areaIndex (2,7,8), true, (190609/500000)⟩⟩, ⟨.polynomial 1, [27, 13, 231], ⟨areaIndex (3,4,5), true, (69049/200000)⟩⟩, ⟨.polynomial 68, [28, 13, 229], ⟨areaIndex (3,4,1), true, (63247/100000)⟩⟩, ⟨.polynomial 69, [29, 12, 226], ⟨areaIndex (3,4,9), true, (224667/500000)⟩⟩, ⟨.polynomial 70, [35, 227, 12], ⟨areaIndex (4,6,9), true, (79523/200000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,6,9), true, (79523/200000)⟩, ⟨areaIndex (3,4,9), true, (224667/500000)⟩, ⟨areaIndex (3,4,1), true, (63247/100000)⟩, ⟨areaIndex (3,4,5), true, (69049/200000)⟩, ⟨areaIndex (2,7,8), true, (190609/500000)⟩, ⟨areaIndex (2,4,9), true, (94721/200000)⟩, ⟨areaIndex (2,4,8), true, (375081/1000000)⟩, ⟨areaIndex (2,4,1), true, (312781/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 3, [275, 6, 273, 7, 207], ⟨areaIndex (0,2,4), true, (12479/50000)⟩⟩, ⟨.polynomial 4, [271, 245, 268, 4, 61], ⟨areaIndex (3,5,8), true, (182503/1000000)⟩⟩, ⟨.polynomial 104, [14, 246, 269, 4, 62], ⟨areaIndex (3,1,8), true, (262897/1000000)⟩⟩, ⟨.polynomial 5, [270, 4, 14, 247, 63], ⟨areaIndex (3,8,9), true, (197523/1000000)⟩⟩, ⟨.polynomial 71, [3, 236, 268, 11, 222], ⟨areaIndex (2,4,7), true, (21633/200000)⟩⟩, ⟨.polynomial 7, [66, 237, 269, 7, 223], ⟨areaIndex (3,4,7), true, (6697/50000)⟩⟩, ⟨.polynomial 9, [276, 52, 16, 4, 212], ⟨areaIndex (0,5,8), true, (50687/100000)⟩⟩, ⟨.polynomial 105, [17, 234, 50, 240, 48], ⟨areaIndex (0,5,9), true, (5303/40000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,5,9), true, (5303/40000)⟩, ⟨areaIndex (0,5,8), true, (50687/100000)⟩, ⟨areaIndex (3,4,7), true, (6697/50000)⟩, ⟨areaIndex (2,4,7), true, (21633/200000)⟩, ⟨areaIndex (3,8,9), true, (197523/1000000)⟩, ⟨areaIndex (3,1,8), true, (262897/1000000)⟩, ⟨areaIndex (3,5,8), true, (182503/1000000)⟩, ⟨areaIndex (0,2,4), true, (12479/50000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 11, [16, 235, 259, 241, 49], ⟨areaIndex (2,5,9), true, (341/2000)⟩⟩, ⟨.polynomial 12, [251, 244, 26, 246, 215], ⟨areaIndex (5,1,7), true, (17541/125000)⟩⟩, ⟨.polynomial 13, [13, 237, 252, 243, 51], ⟨areaIndex (3,5,9), true, (199049/1000000)⟩⟩, ⟨.polynomial 14, [14, 237, 9, 246, 212], ⟨areaIndex (3,5,7), true, (32167/250000)⟩⟩, ⟨.polynomial 73, [10, 33, 1, 238, 140], ⟨areaIndex (5,8,9), true, (171489/1000000)⟩⟩, ⟨.polynomial 106, [25, 35, 275, 29, 212], ⟨areaIndex (3,1,9), true, (27421/200000)⟩⟩, ⟨.polynomial 76, [16, 241, 0, 251, 54], ⟨areaIndex (4,1,9), true, (1787/15625)⟩⟩, ⟨.polynomial 77, [35, 250, 279, 3, 128], ⟨areaIndex (0,5,7), true, (113881/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,5,7), true, (113881/500000)⟩, ⟨areaIndex (4,1,9), true, (1787/15625)⟩, ⟨areaIndex (3,1,9), true, (27421/200000)⟩, ⟨areaIndex (5,8,9), true, (171489/1000000)⟩, ⟨areaIndex (3,5,7), true, (32167/250000)⟩, ⟨areaIndex (3,5,9), true, (199049/1000000)⟩, ⟨areaIndex (5,1,7), true, (17541/125000)⟩, ⟨areaIndex (2,5,9), true, (341/2000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 16, [11, 242, 20, 251, 212], ⟨areaIndex (2,5,7), true, (232861/1000000)⟩⟩, ⟨.polynomial 79, [11, 243, 46, 252, 145], ⟨areaIndex (4,7,8), true, (28937/250000)⟩⟩, ⟨.polynomial 107, [76, 267, 63, 292, 88, 273, 75], ⟨areaIndex (2,1,6), true, (92399/500000)⟩⟩, ⟨.polynomial 108, [63, 293, 88, 274, 28, 268, 76], ⟨areaIndex (2,6,9), true, (151837/1000000)⟩⟩, ⟨.polynomial 24, [78, 8, 252, 290, 284, 262, 226], ⟨areaIndex (0,1,7), true, (5669/15625)⟩⟩, ⟨.polynomial 83, [4, 18, 247, 76, 25, 263, 51], ⟨areaIndex (2,5,8), true, (484631/1000000)⟩⟩, ⟨.polynomial 109, [80, 261, 67, 290, 90, 262, 236], ⟨areaIndex (3,4,6), true, (172037/1000000)⟩⟩, ⟨.polynomial 84, [298, 60, 93, 278, 296, 62, 230], ⟨areaIndex (0,4,6), true, (29411/125000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,4,6), true, (29411/125000)⟩, ⟨areaIndex (3,4,6), true, (172037/1000000)⟩, ⟨areaIndex (2,5,8), true, (484631/1000000)⟩, ⟨areaIndex (0,1,7), true, (5669/15625)⟩, ⟨areaIndex (2,6,9), true, (151837/1000000)⟩, ⟨areaIndex (2,1,6), true, (92399/500000)⟩, ⟨areaIndex (4,7,8), true, (28937/250000)⟩, ⟨areaIndex (2,5,7), true, (232861/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 86, [36, 6, 21, 288, 291, 256, 137], ⟨areaIndex (0,1,8), true, (441589/1000000)⟩⟩, ⟨.polynomial 87, [292, 253, 21, 289, 36, 7, 138], ⟨areaIndex (0,8,9), true, (201719/500000)⟩⟩, ⟨.polynomial 33, [87, 252, 270, 10, 293, 261, 154], ⟨areaIndex (0,4,8), true, (82633/200000)⟩⟩, ⟨.polynomial 34, [29, 253, 24, 262, 271, 17, 227], ⟨areaIndex (3,5,7), true, (16189/125000)⟩⟩, ⟨.polynomial 88, [292, 15, 256, 21, 37, 254, 229], ⟨areaIndex (0,7,9), true, (136707/500000)⟩⟩, ⟨.polynomial 35, [24, 16, 257, 7, 34, 255, 230], ⟨areaIndex (2,7,9), true, (282253/1000000)⟩⟩, ⟨.polynomial 89, [274, 57, 3, 270, 297, 69, 90], ⟨areaIndex (1,6,8), true, (49173/200000)⟩⟩, ⟨.polynomial 38, [275, 57, 4, 269, 298, 31, 91], ⟨areaIndex (6,8,9), true, (205813/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (6,8,9), true, (205813/1000000)⟩, ⟨areaIndex (1,6,8), true, (49173/200000)⟩, ⟨areaIndex (2,7,9), true, (282253/1000000)⟩, ⟨areaIndex (0,7,9), true, (136707/500000)⟩, ⟨areaIndex (3,5,7), true, (16189/125000)⟩, ⟨areaIndex (0,4,8), true, (82633/200000)⟩, ⟨areaIndex (0,8,9), true, (201719/500000)⟩, ⟨areaIndex (0,1,8), true, (441589/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 39, [269, 61, 274, 14, 34, 258, 238], ⟨areaIndex (1,7,8), true, (296023/1000000)⟩⟩, ⟨.polynomial 90, [266, 62, 22, 15, 34, 259, 239], ⟨areaIndex (7,8,9), true, (20807/125000)⟩⟩, ⟨.polynomial 40, [302, 10, 11], ⟨areaIndex (0,3,4), true, (20013/40000)⟩⟩, ⟨.polynomial 91, [60, 299, 148], ⟨areaIndex (0,3,4), false, (804667/1000000)⟩⟩, ⟨.polynomial 92, [300, 20, 271], ⟨areaIndex (0,4,5), true, (206881/500000)⟩⟩, ⟨.polynomial 43, [301, 16, 269], ⟨areaIndex (0,4,1), true, (34301/62500)⟩⟩, ⟨.polynomial 93, [302, 61, 234], ⟨areaIndex (0,4,8), false, (351403/500000)⟩⟩, ⟨.polynomial 44, [303, 10, 267], ⟨areaIndex (0,4,9), true, (229707/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,4,9), true, (229707/500000)⟩, ⟨areaIndex (0,4,8), false, (351403/500000)⟩, ⟨areaIndex (0,4,1), true, (34301/62500)⟩, ⟨areaIndex (0,4,5), true, (206881/500000)⟩, ⟨areaIndex (0,3,4), false, (804667/1000000)⟩, ⟨areaIndex (0,3,4), true, (20013/40000)⟩, ⟨areaIndex (7,8,9), true, (20807/125000)⟩, ⟨areaIndex (1,7,8), true, (296023/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 95, [35, 59, 272], ⟨areaIndex (2,4,1), true, (126533/200000)⟩⟩, ⟨.polynomial 48, [36, 11, 269], ⟨areaIndex (2,4,9), true, (241709/500000)⟩⟩, ⟨.polynomial 50, [23, 291, 11], ⟨areaIndex (2,1,8), true, (523663/1000000)⟩⟩, ⟨.polynomial 51, [292, 23, 11], ⟨areaIndex (2,8,9), true, (9013/20000)⟩⟩, ⟨.polynomial 52, [38, 16, 279], ⟨areaIndex (3,4,5), true, (89113/250000)⟩⟩, ⟨.polynomial 96, [39, 61, 277], ⟨areaIndex (3,4,1), true, (318949/500000)⟩⟩, ⟨.polynomial 53, [40, 60, 274], ⟨areaIndex (3,4,9), true, (227381/500000)⟩⟩, ⟨.polynomial 97, [175, 62, 273], ⟨areaIndex (3,5,8), false, (396497/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,5,8), false, (396497/1000000)⟩, ⟨areaIndex (3,4,9), true, (227381/500000)⟩, ⟨areaIndex (3,4,1), true, (318949/500000)⟩, ⟨areaIndex (3,4,5), true, (89113/250000)⟩, ⟨areaIndex (2,8,9), true, (9013/20000)⟩, ⟨areaIndex (2,1,8), true, (523663/1000000)⟩, ⟨areaIndex (2,4,9), true, (241709/500000)⟩, ⟨areaIndex (2,4,1), true, (126533/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 54, [280, 30, 15], ⟨areaIndex (4,1,8), true, (504771/1000000)⟩⟩, ⟨.polynomial 99, [31, 277, 15], ⟨areaIndex (4,8,9), true, (93801/250000)⟩⟩, ⟨.polynomial 110, [29, 84], ⟨areaIndex (0,5,1), true, (38961/200000)⟩⟩, ⟨.polynomial 101, [5], ⟨areaIndex (4,5,1), false, (181051/500000)⟩⟩, ⟨.polynomial 58, [7], ⟨areaIndex (3,5,1), false, (160887/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [278, 302, 314, 327, 15, 12, 4], ⟨areaIndex (4,1,6), true, (133891/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [279, 303, 315, 328, 14, 12, 4], ⟨areaIndex (4,6,9), true, (81933/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [277, 295, 82, 323, 28, 299, 6], ⟨areaIndex (4,6,8), true, (196399/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (4,6,8), true, (196399/1000000)⟩, ⟨areaIndex (4,6,9), true, (81933/200000)⟩, ⟨areaIndex (4,1,6), true, (133891/250000)⟩, ⟨areaIndex (3,5,1), false, (160887/250000)⟩, ⟨areaIndex (4,5,1), false, (181051/500000)⟩, ⟨areaIndex (0,5,1), true, (38961/200000)⟩, ⟨areaIndex (4,8,9), true, (93801/250000)⟩, ⟨areaIndex (4,1,8), true, (504771/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [276, 295, 317, 324, 320, 50, 38], ⟨areaIndex (4,6,7), true, (10353/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [277, 296, 318, 325, 49, 46, 44], ⟨areaIndex (5,6,9), true, (3/20)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [276, 290, 37, 322, 277, 7], ⟨areaIndex (0,5,7), false, (47271/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [277, 291, 38, 323, 58, 18], ⟨areaIndex (2,4,7), true, (109043/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [278, 292, 39, 324, 334, 315, 41], ⟨areaIndex (2,6,7), true, (52173/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [279, 293, 40, 325, 26, 15], ⟨areaIndex (3,4,7), true, (140681/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [280, 294, 41, 326, 329, 306, 59], ⟨areaIndex (3,7,8), true, (34247/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [275, 303, 44, 322, 67, 0, 30], ⟨areaIndex (6,7,8), true, (48489/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (6,7,8), true, (48489/250000)⟩, ⟨areaIndex (3,7,8), true, (34247/250000)⟩, ⟨areaIndex (3,4,7), true, (140681/1000000)⟩, ⟨areaIndex (2,6,7), true, (52173/500000)⟩, ⟨areaIndex (2,4,7), true, (109043/1000000)⟩, ⟨areaIndex (0,5,7), false, (47271/100000)⟩, ⟨areaIndex (5,6,9), true, (3/20)⟩, ⟨areaIndex (4,6,7), true, (10353/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [274, 8, 313, 319, 339, 26, 39], ⟨areaIndex (0,1,6), true, (207827/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [275, 9, 314, 320, 337, 25, 39], ⟨areaIndex (0,6,9), true, (189619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [272, 301, 38, 4, 30, 289], ⟨areaIndex (0,3,7), false, (680187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,8, true⟩, [273, 302, 39, 5, 334, 28, 282], ⟨areaIndex (0,7,8), false, (148617/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [274, 303, 40, 6, 54, 53, 295], ⟨areaIndex (1,7,9), true, (53893/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [274, 301, 85, 7, 58, 302, 296], ⟨areaIndex (5,7,9), true, (20853/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [271, 296, 52, 305, 35, 340, 337], ⟨areaIndex (0,3,7), true, (83013/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [272, 297, 53, 306, 31, 63, 45], ⟨areaIndex (0,7,9), true, (278299/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,7,9), true, (278299/1000000)⟩, ⟨areaIndex (0,3,7), true, (83013/200000)⟩, ⟨areaIndex (5,7,9), true, (20853/200000)⟩, ⟨areaIndex (1,7,9), true, (53893/500000)⟩, ⟨areaIndex (0,7,8), false, (148617/250000)⟩, ⟨areaIndex (0,3,7), false, (680187/1000000)⟩, ⟨areaIndex (0,6,9), true, (189619/1000000)⟩, ⟨areaIndex (0,1,6), true, (207827/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [273, 298, 54, 307, 31, 323, 29], ⟨areaIndex (2,1,7), true, (456127/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [274, 299, 55, 308, 31, 64, 29], ⟨areaIndex (2,7,9), true, (157547/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,5, true⟩, [275, 300, 56, 309, 29, 72], ⟨areaIndex (3,5,7), true, (131401/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [276, 301, 57, 310, 29, 317, 72], ⟨areaIndex (3,1,7), true, (437009/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [277, 302, 58, 311, 214, 28], ⟨areaIndex (3,7,8), false, (65967/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [278, 303, 59, 312, 30, 66, 73], ⟨areaIndex (3,7,9), true, (130351/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [279, 304, 60, 313, 23, 20, 46], ⟨areaIndex (6,7,9), true, (45383/200000)⟩⟩, ⟨.polynomial 61, [347, 14, 319], ⟨areaIndex (0,3,1), true, (393827/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,3,1), true, (393827/1000000)⟩, ⟨areaIndex (6,7,9), true, (45383/200000)⟩, ⟨areaIndex (3,7,9), true, (130351/500000)⟩, ⟨areaIndex (3,7,8), false, (65967/250000)⟩, ⟨areaIndex (3,1,7), true, (437009/1000000)⟩, ⟨areaIndex (3,5,7), true, (131401/1000000)⟩, ⟨areaIndex (2,7,9), true, (157547/500000)⟩, ⟨areaIndex (2,1,7), true, (456127/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 62, [348, 14, 318], ⟨areaIndex (0,3,9), true, (375619/1000000)⟩⟩, ⟨.polynomial 103, [345, 9, 309], ⟨areaIndex (0,4,9), true, (464299/1000000)⟩⟩, ⟨.polynomial 63, [22, 65, 317], ⟨areaIndex (2,4,5), true, (54363/125000)⟩⟩, ⟨.polynomial 64, [23, 10, 315], ⟨areaIndex (2,4,1), true, (65817/100000)⟩⟩, ⟨.polynomial 65, [339, 333, 28], ⟨areaIndex (2,4,8), true, (382399/1000000)⟩⟩, ⟨.polynomial 67, [24, 334, 21], ⟨areaIndex (2,7,8), true, (195651/500000)⟩⟩, ⟨.polynomial 1, [24, 11, 321], ⟨areaIndex (3,4,5), true, (182541/500000)⟩⟩, ⟨.polynomial 68, [25, 11, 319], ⟨areaIndex (3,4,1), true, (67069/100000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,4,1), true, (67069/100000)⟩, ⟨areaIndex (3,4,5), true, (182541/500000)⟩, ⟨areaIndex (2,7,8), true, (195651/500000)⟩, ⟨areaIndex (2,4,8), true, (382399/1000000)⟩, ⟨areaIndex (2,4,1), true, (65817/100000)⟩, ⟨areaIndex (2,4,5), true, (54363/125000)⟩, ⟨areaIndex (0,4,9), true, (464299/1000000)⟩, ⟨areaIndex (0,3,9), true, (375619/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 69, [26, 10, 316], ⟨areaIndex (3,4,9), true, (494383/1000000)⟩⟩, ⟨.polynomial 70, [32, 317, 10], ⟨areaIndex (4,6,9), true, (84689/200000)⟩⟩, ⟨.polynomial 3, [365, 5, 363, 6, 297], ⟨areaIndex (0,2,4), true, (130617/500000)⟩⟩, ⟨.polynomial 4, [361, 335, 358, 4, 55], ⟨areaIndex (3,5,8), true, (190101/1000000)⟩⟩, ⟨.polynomial 104, [12, 336, 359, 4, 56], ⟨areaIndex (3,1,8), true, (278063/1000000)⟩⟩, ⟨.polynomial 5, [360, 4, 12, 337, 57], ⟨areaIndex (3,8,9), true, (53707/250000)⟩⟩, ⟨.polynomial 71, [3, 326, 358, 10, 312], ⟨areaIndex (2,4,7), true, (28409/250000)⟩⟩, ⟨.polynomial 7, [60, 327, 359, 7, 313], ⟨areaIndex (3,4,7), true, (72367/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,4,7), true, (72367/500000)⟩, ⟨areaIndex (2,4,7), true, (28409/250000)⟩, ⟨areaIndex (3,8,9), true, (53707/250000)⟩, ⟨areaIndex (3,1,8), true, (278063/1000000)⟩, ⟨areaIndex (3,5,8), true, (190101/1000000)⟩, ⟨areaIndex (0,2,4), true, (130617/500000)⟩, ⟨areaIndex (4,6,9), true, (84689/200000)⟩, ⟨areaIndex (3,4,9), true, (494383/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 111, [9, 81, 8, 329, 300], ⟨areaIndex (4,5,1), true, (6341/50000)⟩⟩, ⟨.polynomial 105, [60, 324, 46, 330, 45], ⟨areaIndex (0,5,9), true, (1563/10000)⟩⟩, ⟨.polynomial 11, [15, 325, 349, 331, 46], ⟨areaIndex (2,5,9), true, (99509/500000)⟩⟩, ⟨.polynomial 12, [341, 334, 24, 2, 305], ⟨areaIndex (5,1,7), true, (143047/1000000)⟩⟩, ⟨.polynomial 13, [13, 327, 342, 333, 48], ⟨areaIndex (3,5,9), true, (23127/100000)⟩⟩, ⟨.polynomial 14, [14, 327, 9, 336, 302], ⟨areaIndex (3,5,7), true, (135357/1000000)⟩⟩, ⟨.polynomial 73, [10, 32, 1, 328, 230], ⟨areaIndex (5,8,9), true, (38333/200000)⟩⟩, ⟨.polynomial 112, [378, 88, 365, 19, 321], ⟨areaIndex (2,1,9), true, (23871/250000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,1,9), true, (23871/250000)⟩, ⟨areaIndex (5,8,9), true, (38333/200000)⟩, ⟨areaIndex (3,5,7), true, (135357/1000000)⟩, ⟨areaIndex (3,5,9), true, (23127/100000)⟩, ⟨areaIndex (5,1,7), true, (143047/1000000)⟩, ⟨areaIndex (2,5,9), true, (99509/500000)⟩, ⟨areaIndex (0,5,9), true, (1563/10000)⟩, ⟨areaIndex (4,5,1), true, (6341/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 106, [24, 35, 366, 28, 303], ⟨areaIndex (3,1,9), true, (146689/1000000)⟩⟩, ⟨.polynomial 76, [17, 332, 0, 8, 52], ⟨areaIndex (4,1,9), true, (125829/1000000)⟩⟩, ⟨.polynomial 77, [35, 341, 370, 4, 219], ⟨areaIndex (0,5,7), true, (237687/1000000)⟩⟩, ⟨.polynomial 113, [36, 335, 371, 29, 220], ⟨areaIndex (0,7,9), true, (145907/500000)⟩⟩, ⟨.polynomial 16, [13, 334, 22, 343, 304], ⟨areaIndex (2,5,7), true, (240263/1000000)⟩⟩, ⟨.polynomial 79, [13, 335, 46, 344, 237], ⟨areaIndex (4,7,8), true, (3797/31250)⟩⟩, ⟨.polynomial 107, [72, 359, 61, 384, 85, 365, 71], ⟨areaIndex (2,1,6), true, (197851/1000000)⟩⟩, ⟨.polynomial 108, [61, 385, 85, 366, 29, 360, 72], ⟨areaIndex (2,6,9), true, (82237/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,6,9), true, (82237/500000)⟩, ⟨areaIndex (2,1,6), true, (197851/1000000)⟩, ⟨areaIndex (4,7,8), true, (3797/31250)⟩, ⟨areaIndex (2,5,7), true, (240263/1000000)⟩, ⟨areaIndex (0,7,9), true, (145907/500000)⟩, ⟨areaIndex (0,5,7), true, (237687/1000000)⟩, ⟨areaIndex (4,1,9), true, (125829/1000000)⟩, ⟨areaIndex (3,1,9), true, (146689/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 114, [339, 17, 6, 3, 345, 39, 242], ⟨areaIndex (4,5,1), true, (130689/1000000)⟩⟩, ⟨.polynomial 24, [75, 11, 345, 383, 377, 355, 319], ⟨areaIndex (0,1,7), true, (377097/1000000)⟩⟩, ⟨.polynomial 109, [76, 353, 65, 382, 87, 354, 328], ⟨areaIndex (3,4,6), true, (181287/1000000)⟩⟩, ⟨.polynomial 115, [9, 383, 377, 0, 33, 355, 333], ⟨areaIndex (3,6,9), true, (19069/200000)⟩⟩, ⟨.polynomial 84, [391, 60, 91, 371, 389, 62, 323], ⟨areaIndex (0,4,6), true, (49759/200000)⟩⟩, ⟨.polynomial 116, [392, 7, 74, 381, 390, 349, 331], ⟨areaIndex (2,4,7), true, (4569/40000)⟩⟩, ⟨.polynomial 86, [38, 8, 25, 382, 385, 350, 231], ⟨areaIndex (0,1,8), true, (57843/125000)⟩⟩, ⟨.polynomial 87, [386, 347, 25, 383, 38, 9, 232], ⟨areaIndex (0,8,9), true, (106291/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,8,9), true, (106291/250000)⟩, ⟨areaIndex (0,1,8), true, (57843/125000)⟩, ⟨areaIndex (2,4,7), true, (4569/40000)⟩, ⟨areaIndex (0,4,6), true, (49759/200000)⟩, ⟨areaIndex (3,6,9), true, (19069/200000)⟩, ⟨areaIndex (3,4,6), true, (181287/1000000)⟩, ⟨areaIndex (0,1,7), true, (377097/1000000)⟩, ⟨areaIndex (4,5,1), true, (130689/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 33, [85, 346, 364, 13, 387, 355, 248], ⟨areaIndex (0,4,8), true, (438629/1000000)⟩⟩, ⟨.polynomial 34, [33, 347, 28, 356, 365, 21, 321], ⟨areaIndex (3,5,7), true, (8533/62500)⟩⟩, ⟨.polynomial 89, [366, 57, 1, 362, 389, 68, 86], ⟨areaIndex (1,6,8), true, (260409/1000000)⟩⟩, ⟨.polynomial 38, [367, 57, 2, 7, 390, 33, 87], ⟨areaIndex (6,8,9), true, (55177/250000)⟩⟩, ⟨.polynomial 39, [11, 61, 366, 14, 36, 350, 330], ⟨areaIndex (1,7,8), true, (39103/125000)⟩⟩, ⟨.polynomial 90, [358, 62, 24, 15, 36, 351, 331], ⟨areaIndex (7,8,9), true, (93439/500000)⟩⟩, ⟨.polynomial 40, [394, 9, 11], ⟨areaIndex (0,3,4), true, (261541/500000)⟩⟩, ⟨.polynomial 91, [60, 391, 240], ⟨areaIndex (0,3,4), false, (802551/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,3,4), false, (802551/1000000)⟩, ⟨areaIndex (0,3,4), true, (261541/500000)⟩, ⟨areaIndex (7,8,9), true, (93439/500000)⟩, ⟨areaIndex (1,7,8), true, (39103/125000)⟩, ⟨areaIndex (6,8,9), true, (55177/250000)⟩, ⟨areaIndex (1,6,8), true, (260409/1000000)⟩, ⟨areaIndex (3,5,7), true, (8533/62500)⟩, ⟨areaIndex (0,4,8), true, (438629/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 92, [392, 21, 363], ⟨areaIndex (0,4,5), true, (423687/1000000)⟩⟩, ⟨.polynomial 43, [393, 15, 361], ⟨areaIndex (0,4,1), true, (563097/1000000)⟩⟩, ⟨.polynomial 93, [394, 62, 326], ⟨areaIndex (0,4,8), false, (696917/1000000)⟩⟩, ⟨.polynomial 44, [395, 23, 359], ⟨areaIndex (0,4,9), true, (238907/500000)⟩⟩, ⟨.polynomial 95, [14, 59, 364], ⟨areaIndex (2,4,1), true, (82919/125000)⟩⟩, ⟨.polynomial 48, [15, 59, 361], ⟨areaIndex (2,4,9), true, (522319/1000000)⟩⟩, ⟨.polynomial 50, [23, 383, 11], ⟨areaIndex (2,1,8), true, (27563/50000)⟩⟩, ⟨.polynomial 51, [384, 23, 11], ⟨areaIndex (2,8,9), true, (239091/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,8,9), true, (239091/500000)⟩, ⟨areaIndex (2,1,8), true, (27563/50000)⟩, ⟨areaIndex (2,4,9), true, (522319/1000000)⟩, ⟨areaIndex (2,4,1), true, (82919/125000)⟩, ⟨areaIndex (0,4,9), true, (238907/500000)⟩, ⟨areaIndex (0,4,8), false, (696917/1000000)⟩, ⟨areaIndex (0,4,1), true, (563097/1000000)⟩, ⟨areaIndex (0,4,5), true, (423687/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 52, [40, 14, 371], ⟨areaIndex (3,4,5), true, (187131/500000)⟩⟩, ⟨.polynomial 96, [41, 61, 369], ⟨areaIndex (3,4,1), true, (674743/1000000)⟩⟩, ⟨.polynomial 53, [42, 60, 366], ⟨areaIndex (3,4,9), true, (124609/250000)⟩⟩, ⟨.polynomial 97, [267, 62, 365], ⟨areaIndex (3,5,8), false, (386499/1000000)⟩⟩, ⟨.polynomial 98, [375, 30, 366], ⟨areaIndex (4,5,8), true, (19219/62500)⟩⟩, ⟨.polynomial 54, [373, 31, 16], ⟨areaIndex (4,1,8), true, (16479/31250)⟩⟩, ⟨.polynomial 99, [32, 370, 16], ⟨areaIndex (4,8,9), true, (200691/500000)⟩⟩, ⟨.polynomial 110, [29, 84], ⟨areaIndex (0,5,1), true, (202847/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,5,1), true, (202847/1000000)⟩, ⟨areaIndex (4,8,9), true, (200691/500000)⟩, ⟨areaIndex (4,1,8), true, (16479/31250)⟩, ⟨areaIndex (4,5,8), true, (19219/62500)⟩, ⟨areaIndex (3,5,8), false, (386499/1000000)⟩, ⟨areaIndex (3,4,9), true, (124609/250000)⟩, ⟨areaIndex (3,4,1), true, (674743/1000000)⟩, ⟨areaIndex (3,4,5), true, (187131/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 101, [6], ⟨areaIndex (4,5,1), false, (325257/1000000)⟩⟩, ⟨.polynomial 58, [8], ⟨areaIndex (3,5,1), false, (312869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [371, 395, 407, 420, 16, 13, 4], ⟨areaIndex (4,1,6), true, (279047/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [372, 396, 408, 421, 15, 13, 4], ⟨areaIndex (4,6,9), true, (436729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [370, 388, 83, 416, 27, 392, 6], ⟨areaIndex (4,6,8), true, (203183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [369, 388, 410, 417, 413, 53, 39], ⟨areaIndex (4,6,7), true, (53133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [370, 389, 411, 418, 52, 49, 47], ⟨areaIndex (5,6,9), true, (174543/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [369, 383, 37, 415, 370, 7], ⟨areaIndex (0,5,7), false, (117929/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,5,7), false, (117929/250000)⟩, ⟨areaIndex (5,6,9), true, (174543/1000000)⟩, ⟨areaIndex (4,6,7), true, (53133/500000)⟩, ⟨areaIndex (4,6,8), true, (203183/1000000)⟩, ⟨areaIndex (4,6,9), true, (436729/1000000)⟩, ⟨areaIndex (4,1,6), true, (279047/500000)⟩, ⟨areaIndex (3,5,1), false, (312869/500000)⟩, ⟨areaIndex (4,5,1), false, (325257/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [370, 384, 38, 416, 61, 19], ⟨areaIndex (2,4,7), true, (28569/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [371, 385, 39, 417, 427, 408, 42], ⟨areaIndex (2,6,7), true, (105959/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [372, 386, 40, 418, 426, 363, 50], ⟨areaIndex (2,7,9), false, (63647/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [373, 387, 41, 419, 28, 17], ⟨areaIndex (3,4,7), true, (9253/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [374, 388, 42, 420, 423, 400, 63], ⟨areaIndex (3,7,8), true, (69431/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [369, 397, 46, 416, 71, 0, 32], ⟨areaIndex (6,7,8), true, (99549/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [368, 9, 407, 413, 433, 28, 39], ⟨areaIndex (0,1,6), true, (106443/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [369, 10, 408, 414, 431, 27, 39], ⟨areaIndex (0,6,9), true, (195347/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,6,9), true, (195347/1000000)⟩, ⟨areaIndex (0,1,6), true, (106443/500000)⟩, ⟨areaIndex (6,7,8), true, (99549/500000)⟩, ⟨areaIndex (3,7,8), true, (69431/500000)⟩, ⟨areaIndex (3,4,7), true, (9253/62500)⟩, ⟨areaIndex (2,7,9), false, (63647/100000)⟩, ⟨areaIndex (2,6,7), true, (105959/1000000)⟩, ⟨areaIndex (2,4,7), true, (28569/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [366, 395, 38, 4, 32, 383], ⟨areaIndex (0,3,7), false, (84813/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,8, true⟩, [367, 396, 39, 5, 428, 30, 376], ⟨areaIndex (0,7,8), false, (29509/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [368, 397, 40, 6, 57, 56, 389], ⟨areaIndex (1,7,9), true, (22679/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [364, 389, 53, 398, 36, 433, 430], ⟨areaIndex (0,3,7), true, (53087/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [365, 390, 54, 399, 32, 66, 44], ⟨areaIndex (0,7,9), true, (150119/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [366, 391, 55, 400, 32, 416, 30], ⟨areaIndex (2,1,7), true, (470337/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [367, 392, 56, 401, 32, 67, 30], ⟨areaIndex (2,7,9), true, (345903/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,5, true⟩, [368, 393, 57, 402, 30, 75], ⟨areaIndex (3,5,7), true, (27519/200000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,5,7), true, (27519/200000)⟩, ⟨areaIndex (2,7,9), true, (345903/1000000)⟩, ⟨areaIndex (2,1,7), true, (470337/1000000)⟩, ⟨areaIndex (0,7,9), true, (150119/500000)⟩, ⟨areaIndex (0,3,7), true, (53087/125000)⟩, ⟨areaIndex (1,7,9), true, (22679/200000)⟩, ⟨areaIndex (0,7,8), false, (29509/50000)⟩, ⟨areaIndex (0,3,7), false, (84813/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [369, 394, 58, 403, 30, 410, 75], ⟨areaIndex (3,1,7), true, (228371/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [370, 395, 59, 404, 307, 29], ⟨areaIndex (3,7,8), false, (51749/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [371, 396, 60, 405, 31, 69, 76], ⟨areaIndex (3,7,9), true, (289211/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [372, 397, 61, 406, 23, 20, 47], ⟨areaIndex (6,7,9), true, (249721/1000000)⟩⟩, ⟨.polynomial 61, [440, 13, 412], ⟨areaIndex (0,3,1), true, (199443/500000)⟩⟩, ⟨.polynomial 62, [441, 13, 57], ⟨areaIndex (0,3,9), true, (95923/250000)⟩⟩, ⟨.polynomial 103, [438, 9, 402], ⟨areaIndex (0,4,9), true, (243119/500000)⟩⟩, ⟨.polynomial 63, [22, 66, 410], ⟨areaIndex (2,4,5), true, (447539/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,4,5), true, (447539/1000000)⟩, ⟨areaIndex (0,4,9), true, (243119/500000)⟩, ⟨areaIndex (0,3,9), true, (95923/250000)⟩, ⟨areaIndex (0,3,1), true, (199443/500000)⟩, ⟨areaIndex (6,7,9), true, (249721/1000000)⟩, ⟨areaIndex (3,7,9), true, (289211/1000000)⟩, ⟨areaIndex (3,7,8), false, (51749/200000)⟩, ⟨areaIndex (3,1,7), true, (228371/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 64, [23, 10, 408], ⟨areaIndex (2,4,1), true, (677613/1000000)⟩⟩, ⟨.polynomial 65, [432, 426, 28], ⟨areaIndex (2,4,8), true, (389183/1000000)⟩⟩, ⟨.polynomial 67, [24, 427, 20], ⟨areaIndex (2,7,8), true, (398057/1000000)⟩⟩, ⟨.polynomial 1, [23, 11, 414], ⟨areaIndex (3,4,5), true, (378643/1000000)⟩⟩, ⟨.polynomial 68, [24, 11, 412], ⟨areaIndex (3,4,1), true, (69779/100000)⟩⟩, ⟨.polynomial 69, [25, 10, 409], ⟨areaIndex (3,4,9), true, (530259/1000000)⟩⟩, ⟨.polynomial 70, [32, 410, 10], ⟨areaIndex (4,6,9), true, (448987/1000000)⟩⟩, ⟨.polynomial 3, [458, 5, 456, 6, 390], ⟨areaIndex (0,2,4), true, (268451/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,2,4), true, (268451/1000000)⟩, ⟨areaIndex (4,6,9), true, (448987/1000000)⟩, ⟨areaIndex (3,4,9), true, (530259/1000000)⟩, ⟨areaIndex (3,4,1), true, (69779/100000)⟩, ⟨areaIndex (3,4,5), true, (378643/1000000)⟩, ⟨areaIndex (2,7,8), true, (398057/1000000)⟩, ⟨areaIndex (2,4,8), true, (389183/1000000)⟩, ⟨areaIndex (2,4,1), true, (677613/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 4, [454, 428, 451, 4, 56], ⟨areaIndex (3,5,8), true, (195317/1000000)⟩⟩, ⟨.polynomial 104, [12, 429, 452, 4, 57], ⟨areaIndex (3,1,8), true, (288803/1000000)⟩⟩, ⟨.polynomial 5, [453, 4, 12, 430, 58], ⟨areaIndex (3,8,9), true, (114401/500000)⟩⟩, ⟨.polynomial 71, [3, 419, 451, 10, 405], ⟨areaIndex (2,4,7), true, (116931/1000000)⟩⟩, ⟨.polynomial 7, [61, 420, 452, 7, 406], ⟨areaIndex (3,4,7), true, (150897/1000000)⟩⟩, ⟨.polynomial 111, [9, 83, 8, 422, 393], ⟨areaIndex (4,5,1), true, (17133/125000)⟩⟩, ⟨.polynomial 105, [61, 417, 46, 423, 45], ⟨areaIndex (0,5,9), true, (179143/1000000)⟩⟩, ⟨.polynomial 11, [15, 418, 442, 424, 46], ⟨areaIndex (2,5,9), true, (28147/125000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,5,9), true, (28147/125000)⟩, ⟨areaIndex (0,5,9), true, (179143/1000000)⟩, ⟨areaIndex (4,5,1), true, (17133/125000)⟩, ⟨areaIndex (3,4,7), true, (150897/1000000)⟩, ⟨areaIndex (2,4,7), true, (116931/1000000)⟩, ⟨areaIndex (3,8,9), true, (114401/500000)⟩, ⟨areaIndex (3,1,8), true, (288803/1000000)⟩, ⟨areaIndex (3,5,8), true, (195317/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 12, [434, 427, 24, 2, 398], ⟨areaIndex (5,1,7), true, (36943/250000)⟩⟩, ⟨.polynomial 13, [13, 420, 435, 426, 48], ⟨areaIndex (3,5,9), true, (130673/500000)⟩⟩, ⟨.polynomial 14, [14, 420, 9, 429, 395], ⟨areaIndex (3,5,7), true, (27987/200000)⟩⟩, ⟨.polynomial 15, [10, 428, 1, 54, 401], ⟨areaIndex (5,8,9), true, (26511/125000)⟩⟩, ⟨.polynomial 106, [23, 33, 458, 27, 395], ⟨areaIndex (3,1,9), true, (154841/1000000)⟩⟩, ⟨.polynomial 76, [16, 424, 0, 7, 51], ⟨areaIndex (4,1,9), true, (1101/8000)⟩⟩, ⟨.polynomial 77, [34, 433, 462, 3, 311], ⟨areaIndex (0,5,7), true, (121911/500000)⟩⟩, ⟨.polynomial 16, [11, 425, 20, 434, 395], ⟨areaIndex (2,5,7), true, (49009/200000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,5,7), true, (49009/200000)⟩, ⟨areaIndex (0,5,7), true, (121911/500000)⟩, ⟨areaIndex (4,1,9), true, (1101/8000)⟩, ⟨areaIndex (3,1,9), true, (154841/1000000)⟩, ⟨areaIndex (5,8,9), true, (26511/125000)⟩, ⟨areaIndex (3,5,7), true, (27987/200000)⟩, ⟨areaIndex (3,5,9), true, (130673/500000)⟩, ⟨areaIndex (5,1,7), true, (36943/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 79, [11, 426, 43, 435, 328], ⟨areaIndex (4,7,8), true, (12497/100000)⟩⟩, ⟨.polynomial 107, [71, 450, 59, 475, 82, 456, 70], ⟨areaIndex (2,1,6), true, (103631/500000)⟩⟩, ⟨.polynomial 108, [59, 476, 82, 457, 27, 451, 71], ⟨areaIndex (2,6,9), true, (10949/62500)⟩⟩, ⟨.polynomial 114, [430, 15, 5, 3, 436, 37, 48], ⟨areaIndex (4,5,1), true, (138797/1000000)⟩⟩, ⟨.polynomial 24, [74, 9, 436, 474, 468, 446, 410], ⟨areaIndex (0,1,7), true, (386807/1000000)⟩⟩, ⟨.polynomial 25, [469, 11, 433, 475, 30, 10, 411], ⟨areaIndex (0,7,9), true, (308797/1000000)⟩⟩, ⟨.polynomial 109, [76, 445, 64, 474, 85, 446, 420], ⟨areaIndex (3,4,6), true, (188987/1000000)⟩⟩, ⟨.polynomial 115, [9, 475, 469, 0, 32, 447, 425], ⟨areaIndex (3,6,9), true, (50233/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,6,9), true, (50233/500000)⟩, ⟨areaIndex (3,4,6), true, (188987/1000000)⟩, ⟨areaIndex (0,7,9), true, (308797/1000000)⟩, ⟨areaIndex (0,1,7), true, (386807/1000000)⟩, ⟨areaIndex (4,5,1), true, (138797/1000000)⟩, ⟨areaIndex (2,6,9), true, (10949/62500)⟩, ⟨areaIndex (2,1,6), true, (103631/500000)⟩, ⟨areaIndex (4,7,8), true, (12497/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 84, [483, 59, 89, 463, 481, 61, 415], ⟨areaIndex (0,4,6), true, (259383/1000000)⟩⟩, ⟨.polynomial 116, [484, 8, 74, 473, 482, 441, 423], ⟨areaIndex (2,4,7), true, (7379/62500)⟩⟩, ⟨.polynomial 86, [37, 9, 24, 474, 477, 442, 323], ⟨areaIndex (0,1,8), true, (95331/200000)⟩⟩, ⟨.polynomial 87, [478, 439, 24, 475, 37, 10, 324], ⟨areaIndex (0,8,9), true, (55241/125000)⟩⟩, ⟨.polynomial 33, [85, 438, 456, 13, 479, 447, 340], ⟨areaIndex (0,4,8), true, (45109/100000)⟩⟩, ⟨.polynomial 34, [32, 439, 27, 448, 457, 20, 413], ⟨areaIndex (3,5,7), true, (141851/1000000)⟩⟩, ⟨.polynomial 89, [458, 55, 1, 454, 481, 67, 86], ⟨areaIndex (1,6,8), true, (135479/500000)⟩⟩, ⟨.polynomial 38, [459, 55, 2, 7, 482, 32, 87], ⟨areaIndex (6,8,9), true, (29399/125000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (6,8,9), true, (29399/125000)⟩, ⟨areaIndex (1,6,8), true, (135479/500000)⟩, ⟨areaIndex (3,5,7), true, (141851/1000000)⟩, ⟨areaIndex (0,4,8), true, (45109/100000)⟩, ⟨areaIndex (0,8,9), true, (55241/125000)⟩, ⟨areaIndex (0,1,8), true, (95331/200000)⟩, ⟨areaIndex (2,4,7), true, (7379/62500)⟩, ⟨areaIndex (0,4,6), true, (259383/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 117, [89, 442, 87, 59, 486, 15, 422], ⟨areaIndex (0,7,8), true, (379193/1000000)⟩⟩, ⟨.polynomial 39, [13, 60, 459, 16, 36, 443, 423], ⟨areaIndex (1,7,8), true, (162597/500000)⟩⟩, ⟨.polynomial 90, [451, 61, 24, 17, 36, 444, 424], ⟨areaIndex (7,8,9), true, (204251/1000000)⟩⟩, ⟨.polynomial 40, [487, 10, 12], ⟨areaIndex (0,3,4), true, (54137/100000)⟩⟩, ⟨.polynomial 91, [59, 484, 333], ⟨areaIndex (0,3,4), false, (200217/250000)⟩⟩, ⟨.polynomial 118, [60, 4, 51], ⟨areaIndex (0,3,8), false, (69757/125000)⟩⟩, ⟨.polynomial 92, [486, 23, 457], ⟨areaIndex (0,4,5), true, (214911/500000)⟩⟩, ⟨.polynomial 43, [487, 18, 455], ⟨areaIndex (0,4,1), true, (572807/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,4,1), true, (572807/1000000)⟩, ⟨areaIndex (0,4,5), true, (214911/500000)⟩, ⟨areaIndex (0,3,8), false, (69757/125000)⟩, ⟨areaIndex (0,3,4), false, (200217/250000)⟩, ⟨areaIndex (0,3,4), true, (54137/100000)⟩, ⟨areaIndex (7,8,9), true, (204251/1000000)⟩, ⟨areaIndex (1,7,8), true, (162597/500000)⟩, ⟨areaIndex (0,7,8), true, (379193/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 93, [488, 62, 420], ⟨areaIndex (0,4,8), false, (692629/1000000)⟩⟩, ⟨.polynomial 44, [489, 19, 453], ⟨areaIndex (0,4,9), true, (494797/1000000)⟩⟩, ⟨.polynomial 46, [16, 26, 461], ⟨areaIndex (2,4,5), true, (456109/1000000)⟩⟩, ⟨.polynomial 95, [17, 61, 459], ⟨areaIndex (2,4,1), true, (681401/1000000)⟩⟩, ⟨.polynomial 48, [18, 61, 456], ⟨areaIndex (2,4,9), true, (556967/1000000)⟩⟩, ⟨.polynomial 50, [27, 478, 14], ⟨areaIndex (2,1,8), true, (28561/50000)⟩⟩, ⟨.polynomial 51, [479, 27, 14], ⟨areaIndex (2,8,9), true, (31461/62500)⟩⟩, ⟨.polynomial 52, [42, 17, 466], ⟨areaIndex (3,4,5), true, (96437/250000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (3,4,5), true, (96437/250000)⟩, ⟨areaIndex (2,8,9), true, (31461/62500)⟩, ⟨areaIndex (2,1,8), true, (28561/50000)⟩, ⟨areaIndex (2,4,9), true, (556967/1000000)⟩, ⟨areaIndex (2,4,1), true, (681401/1000000)⟩, ⟨areaIndex (2,4,5), true, (456109/1000000)⟩, ⟨areaIndex (0,4,9), true, (494797/1000000)⟩, ⟨areaIndex (0,4,8), false, (692629/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 96, [43, 63, 464], ⟨areaIndex (3,4,1), true, (700639/1000000)⟩⟩, ⟨.polynomial 53, [44, 62, 461], ⟨areaIndex (3,4,9), true, (133277/250000)⟩⟩, ⟨.polynomial 97, [362, 64, 460], ⟨areaIndex (3,5,8), false, (5959/15625)⟩⟩, ⟨.polynomial 98, [470, 34, 461], ⟨areaIndex (4,5,8), true, (31097/100000)⟩⟩, ⟨.polynomial 54, [468, 35, 18], ⟨areaIndex (4,1,8), true, (135791/250000)⟩⟩, ⟨.polynomial 99, [36, 465, 18], ⟨areaIndex (4,8,9), true, (422221/1000000)⟩⟩, ⟨.polynomial 110, [33, 86], ⟨areaIndex (0,5,1), true, (104223/500000)⟩⟩, ⟨.polynomial 101, [35], ⟨areaIndex (3,4,1), false, (861203/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (3,4,1), false, (861203/1000000)⟩, ⟨areaIndex (0,5,1), true, (104223/500000)⟩, ⟨areaIndex (4,8,9), true, (422221/1000000)⟩, ⟨areaIndex (4,1,8), true, (135791/250000)⟩, ⟨areaIndex (4,5,8), true, (31097/100000)⟩, ⟨areaIndex (3,5,8), false, (5959/15625)⟩, ⟨areaIndex (3,4,9), true, (133277/250000)⟩, ⟨areaIndex (3,4,1), true, (700639/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 101, [7], ⟨areaIndex (4,5,1), false, (299361/1000000)⟩⟩, ⟨.polynomial 58, [9], ⟨areaIndex (3,5,1), false, (153563/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [467, 491, 503, 516, 19, 15, 6], ⟨areaIndex (4,5,6), true, (44781/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [468, 492, 504, 517, 17, 14, 5], ⟨areaIndex (4,6,9), true, (9187/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [23, 37, 35, 512, 506, 47, 46], ⟨areaIndex (1,6,9), true, (11821/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [467, 485, 86, 513, 32, 489, 8], ⟨areaIndex (4,6,8), true, (10359/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [24, 485, 507, 514, 22, 13, 9], ⟨areaIndex (4,1,6), true, (574347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [25, 486, 508, 515, 511, 58, 46], ⟨areaIndex (4,6,7), true, (13497/125000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,6,7), true, (13497/125000)⟩, ⟨areaIndex (4,1,6), true, (574347/1000000)⟩, ⟨areaIndex (4,6,8), true, (10359/50000)⟩, ⟨areaIndex (1,6,9), true, (11821/100000)⟩, ⟨areaIndex (4,6,9), true, (9187/20000)⟩, ⟨areaIndex (4,5,6), true, (44781/125000)⟩, ⟨areaIndex (3,5,1), false, (153563/250000)⟩, ⟨areaIndex (4,5,1), false, (299361/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [26, 487, 509, 516, 57, 54, 52], ⟨areaIndex (5,6,9), true, (49583/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [467, 481, 44, 513, 468, 10], ⟨areaIndex (0,5,7), false, (29439/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [468, 482, 45, 514, 524, 505, 48], ⟨areaIndex (2,6,7), true, (53561/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [469, 483, 46, 515, 31, 18], ⟨areaIndex (3,4,7), true, (153509/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [470, 484, 47, 516, 79, 12], ⟨areaIndex (3,1,7), false, (74877/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [471, 485, 48, 517, 520, 497, 67], ⟨areaIndex (3,7,8), true, (14019/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [466, 494, 52, 513, 75, 0, 36], ⟨areaIndex (6,7,8), true, (202753/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [465, 9, 504, 510, 530, 31, 44], ⟨areaIndex (0,1,6), true, (108129/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,1,6), true, (108129/500000)⟩, ⟨areaIndex (6,7,8), true, (202753/1000000)⟩, ⟨areaIndex (3,7,8), true, (14019/100000)⟩, ⟨areaIndex (3,1,7), false, (74877/125000)⟩, ⟨areaIndex (3,4,7), true, (153509/1000000)⟩, ⟨areaIndex (2,6,7), true, (53561/500000)⟩, ⟨areaIndex (0,5,7), false, (29439/62500)⟩, ⟨areaIndex (5,6,9), true, (49583/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [466, 10, 505, 511, 528, 30, 44], ⟨areaIndex (0,6,9), true, (40033/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,8, false⟩, [372, 2, 506, 6, 464, 39], ⟨areaIndex (1,6,8), false, (497669/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [464, 493, 44, 6, 37, 481], ⟨areaIndex (0,3,7), false, (677161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,8, true⟩, [465, 494, 45, 7, 526, 34, 474], ⟨areaIndex (0,7,8), false, (36679/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [466, 495, 46, 8, 63, 62, 487], ⟨areaIndex (1,7,9), true, (23801/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,2, false⟩, [462, 487, 60, 496, 77, 537, 534], ⟨areaIndex (0,2,7), true, (2783/12500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [463, 488, 61, 497, 42, 532, 529], ⟨areaIndex (0,3,7), true, (431613/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [464, 489, 62, 498, 37, 72, 51], ⟨areaIndex (0,7,9), true, (32017/100000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,7,9), true, (32017/100000)⟩, ⟨areaIndex (0,3,7), true, (431613/1000000)⟩, ⟨areaIndex (0,2,7), true, (2783/12500)⟩, ⟨areaIndex (1,7,9), true, (23801/200000)⟩, ⟨areaIndex (0,7,8), false, (36679/62500)⟩, ⟨areaIndex (0,3,7), false, (677161/1000000)⟩, ⟨areaIndex (1,6,8), false, (497669/1000000)⟩, ⟨areaIndex (0,6,9), true, (40033/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [465, 490, 63, 499, 36, 515, 34], ⟨areaIndex (2,1,7), true, (119901/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [466, 491, 64, 500, 36, 73, 34], ⟨areaIndex (2,7,9), true, (46737/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [467, 492, 65, 501, 33, 508, 80], ⟨areaIndex (3,1,7), true, (469997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [468, 493, 66, 502, 405, 32], ⟨areaIndex (3,7,8), false, (6403/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [469, 494, 67, 503, 34, 74, 81], ⟨areaIndex (3,7,9), true, (39207/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [470, 495, 68, 504, 25, 20, 53], ⟨areaIndex (6,7,9), true, (67739/250000)⟩⟩, ⟨.polynomial 61, [538, 14, 510], ⟨areaIndex (0,3,1), true, (201129/500000)⟩⟩, ⟨.polynomial 62, [539, 14, 63], ⟨areaIndex (0,3,9), true, (393631/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,3,9), true, (393631/1000000)⟩, ⟨areaIndex (0,3,1), true, (201129/500000)⟩, ⟨areaIndex (6,7,9), true, (67739/250000)⟩, ⟨areaIndex (3,7,9), true, (39207/125000)⟩, ⟨areaIndex (3,7,8), false, (6403/25000)⟩, ⟨areaIndex (3,1,7), true, (469997/1000000)⟩, ⟨areaIndex (2,7,9), true, (46737/125000)⟩, ⟨areaIndex (2,1,7), true, (119901/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 103, [536, 8, 500], ⟨areaIndex (0,4,9), true, (50617/100000)⟩⟩, ⟨.polynomial 64, [63, 8, 505], ⟨areaIndex (2,4,1), true, (172667/250000)⟩⟩, ⟨.polynomial 65, [529, 523, 28], ⟨areaIndex (2,4,8), true, (19659/50000)⟩⟩, ⟨.polynomial 67, [24, 524, 20], ⟨areaIndex (2,7,8), true, (3223/8000)⟩⟩, ⟨.polynomial 1, [24, 62, 511], ⟨areaIndex (3,4,5), true, (9709/25000)⟩⟩, ⟨.polynomial 68, [25, 10, 509], ⟨areaIndex (3,4,1), true, (358253/500000)⟩⟩, ⟨.polynomial 69, [26, 9, 506], ⟨areaIndex (3,4,9), true, (112033/200000)⟩⟩, ⟨.polynomial 70, [31, 507, 9], ⟨areaIndex (4,6,9), true, (117983/250000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (4,6,9), true, (117983/250000)⟩, ⟨areaIndex (3,4,9), true, (112033/200000)⟩, ⟨areaIndex (3,4,1), true, (358253/500000)⟩, ⟨areaIndex (3,4,5), true, (9709/25000)⟩, ⟨areaIndex (2,7,8), true, (3223/8000)⟩, ⟨areaIndex (2,4,8), true, (19659/50000)⟩, ⟨areaIndex (2,4,1), true, (172667/250000)⟩, ⟨areaIndex (0,4,9), true, (50617/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 3, [555, 5, 553, 6, 487], ⟨areaIndex (0,2,4), true, (54647/200000)⟩⟩, ⟨.polynomial 4, [551, 525, 548, 4, 60], ⟨areaIndex (3,5,8), true, (24889/125000)⟩⟩, ⟨.polynomial 104, [11, 526, 549, 4, 61], ⟨areaIndex (3,1,8), true, (148161/500000)⟩⟩, ⟨.polynomial 5, [550, 4, 11, 527, 62], ⟨areaIndex (3,8,9), true, (48171/200000)⟩⟩, ⟨.polynomial 119, [7, 524, 77, 526, 44], ⟨areaIndex (3,5,6), true, (79713/500000)⟩⟩, ⟨.polynomial 71, [4, 517, 549, 11, 503], ⟨areaIndex (2,4,7), true, (3723/31250)⟩⟩, ⟨.polynomial 7, [66, 518, 550, 8, 504], ⟨areaIndex (3,4,7), true, (15547/100000)⟩⟩, ⟨.polynomial 111, [10, 89, 9, 520, 491], ⟨areaIndex (4,5,1), true, (36563/250000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (4,5,1), true, (36563/250000)⟩, ⟨areaIndex (3,4,7), true, (15547/100000)⟩, ⟨areaIndex (2,4,7), true, (3723/31250)⟩, ⟨areaIndex (3,5,6), true, (79713/500000)⟩, ⟨areaIndex (3,8,9), true, (48171/200000)⟩, ⟨areaIndex (3,1,8), true, (148161/500000)⟩, ⟨areaIndex (3,5,8), true, (24889/125000)⟩, ⟨areaIndex (0,2,4), true, (54647/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 9, [558, 52, 65, 6, 494], ⟨areaIndex (0,5,8), true, (552091/1000000)⟩⟩, ⟨.polynomial 105, [66, 516, 50, 522, 48], ⟨areaIndex (0,5,9), true, (39657/200000)⟩⟩, ⟨.polynomial 11, [63, 517, 541, 523, 49], ⟨areaIndex (2,5,9), true, (247317/1000000)⟩⟩, ⟨.polynomial 12, [533, 526, 77, 3, 497], ⟨areaIndex (5,1,7), true, (151833/1000000)⟩⟩, ⟨.polynomial 13, [15, 519, 534, 525, 51], ⟨areaIndex (3,5,9), true, (71743/250000)⟩⟩, ⟨.polynomial 14, [16, 519, 11, 528, 494], ⟨areaIndex (3,5,7), true, (14323/100000)⟩⟩, ⟨.polynomial 15, [12, 527, 1, 58, 500], ⟨areaIndex (5,8,9), true, (4639/20000)⟩⟩, ⟨.polynomial 120, [24, 97, 557, 17, 513], ⟨areaIndex (3,1,9), true, (162133/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (3,1,9), true, (162133/1000000)⟩, ⟨areaIndex (5,8,9), true, (4639/20000)⟩, ⟨areaIndex (3,5,7), true, (14323/100000)⟩, ⟨areaIndex (3,5,9), true, (71743/250000)⟩, ⟨areaIndex (5,1,7), true, (151833/1000000)⟩, ⟨areaIndex (2,5,9), true, (247317/1000000)⟩, ⟨areaIndex (0,5,9), true, (39657/200000)⟩, ⟨areaIndex (0,5,8), true, (552091/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 76, [18, 523, 0, 8, 54], ⟨areaIndex (4,1,9), true, (29417/200000)⟩⟩, ⟨.polynomial 77, [34, 532, 561, 3, 410], ⟨areaIndex (0,5,7), true, (31029/125000)⟩⟩, ⟨.polynomial 78, [35, 530, 562, 31, 411], ⟨areaIndex (0,1,7), true, (389339/1000000)⟩⟩, ⟨.polynomial 16, [13, 525, 23, 534, 495], ⟨areaIndex (2,5,7), true, (248387/1000000)⟩⟩, ⟨.polynomial 79, [13, 526, 46, 535, 428], ⟨areaIndex (4,7,8), true, (25503/200000)⟩⟩, ⟨.polynomial 121, [54, 39, 99, 565, 556, 2, 512], ⟨areaIndex (0,6,7), true, (209297/1000000)⟩⟩, ⟨.polynomial 122, [5, 569, 6, 89, 23, 91, 62], ⟨areaIndex (0,8,9), true, (442611/1000000)⟩⟩, ⟨.polynomial 123, [80, 552, 67, 577, 14, 558, 78], ⟨areaIndex (2,5,6), true, (43399/250000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (2,5,6), true, (43399/250000)⟩, ⟨areaIndex (0,8,9), true, (442611/1000000)⟩, ⟨areaIndex (0,6,7), true, (209297/1000000)⟩, ⟨areaIndex (4,7,8), true, (25503/200000)⟩, ⟨areaIndex (2,5,7), true, (248387/1000000)⟩, ⟨areaIndex (0,1,7), true, (389339/1000000)⟩, ⟨areaIndex (0,5,7), true, (31029/125000)⟩, ⟨areaIndex (4,1,9), true, (29417/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 107, [80, 553, 67, 578, 93, 559, 79], ⟨areaIndex (2,1,6), true, (213843/1000000)⟩⟩, ⟨.polynomial 108, [67, 579, 2, 560, 32, 554, 80], ⟨areaIndex (2,6,9), true, (36817/200000)⟩⟩, ⟨.polynomial 24, [82, 12, 538, 576, 570, 548, 512], ⟨areaIndex (0,1,7), true, (196897/500000)⟩⟩, ⟨.polynomial 124, [84, 24, 71, 36, 94, 549, 67], ⟨areaIndex (0,5,8), true, (573573/1000000)⟩⟩, ⟨.polynomial 28, [65, 25, 62, 550, 72, 548, 68], ⟨areaIndex (5,6,8), true, (71411/250000)⟩⟩, ⟨.polynomial 109, [85, 548, 72, 577, 96, 549, 523], ⟨areaIndex (3,4,6), true, (38737/200000)⟩⟩, ⟨.polynomial 115, [13, 578, 572, 0, 37, 550, 528], ⟨areaIndex (3,6,9), true, (2617/25000)⟩⟩, ⟨.polynomial 84, [586, 65, 100, 566, 584, 64, 518], ⟨areaIndex (0,4,6), true, (66693/250000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,4,6), true, (66693/250000)⟩, ⟨areaIndex (3,6,9), true, (2617/25000)⟩, ⟨areaIndex (3,4,6), true, (38737/200000)⟩, ⟨areaIndex (5,6,8), true, (71411/250000)⟩, ⟨areaIndex (0,5,8), true, (573573/1000000)⟩, ⟨areaIndex (0,1,7), true, (196897/500000)⟩, ⟨areaIndex (2,6,9), true, (36817/200000)⟩, ⟨areaIndex (2,1,6), true, (213843/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 116, [587, 11, 82, 576, 585, 544, 526], ⟨areaIndex (2,4,7), true, (24169/200000)⟩⟩, ⟨.polynomial 86, [42, 12, 30, 577, 580, 545, 426], ⟨areaIndex (0,1,8), true, (121653/250000)⟩⟩, ⟨.polynomial 33, [94, 540, 558, 16, 581, 549, 442], ⟨areaIndex (0,4,8), true, (460879/1000000)⟩⟩, ⟨.polynomial 34, [37, 541, 32, 550, 559, 23, 515], ⟨areaIndex (3,5,7), true, (145639/1000000)⟩⟩, ⟨.polynomial 89, [560, 60, 1, 556, 583, 69, 95], ⟨areaIndex (1,6,8), true, (139359/500000)⟩⟩, ⟨.polynomial 125, [43, 578, 93, 566, 592, 71, 59], ⟨areaIndex (0,2,4), true, (274823/1000000)⟩⟩, ⟨.polynomial 126, [0, 73, 94, 12, 593, 38, 529], ⟨areaIndex (0,6,9), true, (41509/200000)⟩⟩, ⟨.polynomial 38, [563, 0, 4, 8, 586, 39, 98], ⟨areaIndex (6,8,9), true, (248749/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (6,8,9), true, (248749/1000000)⟩, ⟨areaIndex (0,6,9), true, (41509/200000)⟩, ⟨areaIndex (0,2,4), true, (274823/1000000)⟩, ⟨areaIndex (1,6,8), true, (139359/500000)⟩, ⟨areaIndex (3,5,7), true, (145639/1000000)⟩, ⟨areaIndex (0,4,8), true, (460879/1000000)⟩, ⟨areaIndex (0,1,8), true, (121653/250000)⟩, ⟨areaIndex (2,4,7), true, (24169/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 117, [100, 546, 97, 66, 590, 19, 526], ⟨areaIndex (0,7,8), true, (388927/1000000)⟩⟩, ⟨.polynomial 39, [33, 67, 563, 20, 43, 547, 527], ⟨areaIndex (1,7,8), true, (8363/25000)⟩⟩, ⟨.polynomial 90, [555, 68, 29, 21, 43, 548, 528], ⟨areaIndex (7,8,9), true, (218969/1000000)⟩⟩, ⟨.polynomial 127, [103, 62, 99, 54, 52, 551, 83], ⟨areaIndex (0,7,9), true, (81717/250000)⟩⟩, ⟨.polynomial 40, [592, 12, 14], ⟨areaIndex (0,3,4), true, (553457/1000000)⟩⟩, ⟨.polynomial 91, [66, 589, 438], ⟨areaIndex (0,3,4), false, (31981/40000)⟩⟩, ⟨.polynomial 42, [594, 7, 15], ⟨areaIndex (0,3,9), true, (16209/40000)⟩⟩, ⟨.polynomial 118, [68, 6, 59], ⟨areaIndex (0,3,8), false, (272177/500000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,3,8), false, (272177/500000)⟩, ⟨areaIndex (0,3,9), true, (16209/40000)⟩, ⟨areaIndex (0,3,4), false, (31981/40000)⟩, ⟨areaIndex (0,3,4), true, (553457/1000000)⟩, ⟨areaIndex (0,7,9), true, (81717/250000)⟩, ⟨areaIndex (7,8,9), true, (218969/1000000)⟩, ⟨areaIndex (1,7,8), true, (8363/25000)⟩, ⟨areaIndex (0,7,8), true, (388927/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 92, [592, 30, 563], ⟨areaIndex (0,4,5), true, (54279/125000)⟩⟩, ⟨.polynomial 43, [593, 22, 561], ⟨areaIndex (0,4,1), true, (289897/500000)⟩⟩, ⟨.polynomial 93, [594, 70, 526], ⟨areaIndex (0,4,8), false, (689313/1000000)⟩⟩, ⟨.polynomial 44, [595, 7, 559], ⟨areaIndex (0,4,9), true, (128217/250000)⟩⟩, ⟨.polynomial 46, [19, 32, 567], ⟨areaIndex (2,4,5), true, (57779/125000)⟩⟩, ⟨.polynomial 95, [20, 68, 565], ⟨areaIndex (2,4,1), true, (693449/1000000)⟩⟩, ⟨.polynomial 48, [21, 68, 562], ⟨areaIndex (2,4,9), true, (587741/1000000)⟩⟩, ⟨.polynomial 49, [31, 584, 26], ⟨areaIndex (2,5,8), true, (6903/12500)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (2,5,8), true, (6903/12500)⟩, ⟨areaIndex (2,4,9), true, (587741/1000000)⟩, ⟨areaIndex (2,4,1), true, (693449/1000000)⟩, ⟨areaIndex (2,4,5), true, (57779/125000)⟩, ⟨areaIndex (0,4,9), true, (128217/250000)⟩, ⟨areaIndex (0,4,8), false, (689313/1000000)⟩, ⟨areaIndex (0,4,1), true, (289897/500000)⟩, ⟨areaIndex (0,4,5), true, (54279/125000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 50, [31, 585, 19], ⟨areaIndex (2,1,8), true, (585561/1000000)⟩⟩, ⟨.polynomial 51, [586, 31, 17], ⟨areaIndex (2,8,9), true, (262917/500000)⟩⟩, ⟨.polynomial 52, [51, 22, 573], ⟨areaIndex (3,4,5), true, (394109/1000000)⟩⟩, ⟨.polynomial 96, [52, 72, 571], ⟨areaIndex (3,4,1), true, (718467/1000000)⟩⟩, ⟨.polynomial 53, [53, 71, 568], ⟨areaIndex (3,4,9), true, (281063/500000)⟩⟩, ⟨.polynomial 97, [469, 73, 567], ⟨areaIndex (3,5,8), false, (378751/1000000)⟩⟩, ⟨.polynomial 128, [89, 74, 20], ⟨areaIndex (3,1,8), false, (65077/125000)⟩⟩, ⟨.polynomial 98, [578, 42, 569], ⟨areaIndex (4,5,8), true, (62703/200000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (4,5,8), true, (62703/200000)⟩, ⟨areaIndex (3,1,8), false, (65077/125000)⟩, ⟨areaIndex (3,5,8), false, (378751/1000000)⟩, ⟨areaIndex (3,4,9), true, (281063/500000)⟩, ⟨areaIndex (3,4,1), true, (718467/1000000)⟩, ⟨areaIndex (3,4,5), true, (394109/1000000)⟩, ⟨areaIndex (2,8,9), true, (262917/500000)⟩, ⟨areaIndex (2,1,8), true, (585561/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 54, [576, 43, 22], ⟨areaIndex (4,1,8), true, (111007/200000)⟩⟩, ⟨.polynomial 99, [44, 573, 22], ⟨areaIndex (4,8,9), true, (109871/250000)⟩⟩, ⟨.polynomial 110, [39, 96], ⟨areaIndex (0,5,1), true, (212477/1000000)⟩⟩, ⟨.polynomial 101, [59], ⟨areaIndex (3,4,1), false, (213437/250000)⟩⟩, ⟨.polynomial 101, [8], ⟨areaIndex (4,5,1), false, (281533/1000000)⟩⟩, ⟨.polynomial 58, [10], ⟨areaIndex (3,5,1), false, (605891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [575, 599, 611, 624, 18, 15, 4], ⟨areaIndex (4,6,9), true, (239589/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [573, 591, 95, 619, 36, 595, 6], ⟨areaIndex (4,6,8), true, (657/3125)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (4,6,8), true, (657/3125)⟩, ⟨areaIndex (4,6,9), true, (239589/500000)⟩, ⟨areaIndex (3,5,1), false, (605891/1000000)⟩, ⟨areaIndex (4,5,1), false, (281533/1000000)⟩, ⟨areaIndex (3,4,1), false, (213437/250000)⟩, ⟨areaIndex (0,5,1), true, (212477/1000000)⟩, ⟨areaIndex (4,8,9), true, (109871/250000)⟩, ⟨areaIndex (4,1,8), true, (111007/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [24, 591, 613, 620, 22, 12, 7], ⟨areaIndex (4,1,6), true, (293593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [25, 592, 614, 621, 617, 66, 52], ⟨areaIndex (4,6,7), true, (109569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [26, 593, 615, 622, 64, 61, 59], ⟨areaIndex (5,6,9), true, (54797/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [573, 587, 48, 619, 574, 8], ⟨areaIndex (0,5,7), false, (235263/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [574, 588, 49, 620, 630, 611, 51], ⟨areaIndex (2,6,7), true, (21587/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [575, 589, 50, 621, 32, 17], ⟨areaIndex (3,4,7), true, (157207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [576, 590, 51, 622, 87, 10], ⟨areaIndex (3,1,7), false, (592987/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [577, 591, 52, 623, 626, 603, 76], ⟨areaIndex (3,7,8), true, (141119/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,7,8), true, (141119/1000000)⟩, ⟨areaIndex (3,1,7), false, (592987/1000000)⟩, ⟨areaIndex (3,4,7), true, (157207/1000000)⟩, ⟨areaIndex (2,6,7), true, (21587/200000)⟩, ⟨areaIndex (0,5,7), false, (235263/500000)⟩, ⟨areaIndex (5,6,9), true, (54797/250000)⟩, ⟨areaIndex (4,6,7), true, (109569/1000000)⟩, ⟨areaIndex (4,1,6), true, (293593/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [572, 600, 55, 619, 60, 44, 68], ⟨areaIndex (5,6,7), true, (40257/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [573, 601, 56, 620, 85, 1, 39], ⟨areaIndex (6,7,8), true, (205417/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [572, 10, 611, 617, 637, 32, 48], ⟨areaIndex (0,1,6), true, (54669/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,8, false⟩, [478, 1, 612, 6, 570, 41], ⟨areaIndex (1,6,8), false, (494999/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [570, 599, 48, 6, 38, 587], ⟨areaIndex (0,3,7), false, (84517/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,8, true⟩, [571, 600, 49, 7, 632, 34, 580], ⟨areaIndex (0,7,8), false, (584361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [572, 601, 50, 8, 39, 34, 76], ⟨areaIndex (0,7,9), true, (338331/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,5, false⟩, [573, 602, 51, 9, 573], ⟨areaIndex (3,5,7), false, (107181/500000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,5,7), false, (107181/500000)⟩, ⟨areaIndex (0,7,9), true, (338331/1000000)⟩, ⟨areaIndex (0,7,8), false, (584361/1000000)⟩, ⟨areaIndex (0,3,7), false, (84517/125000)⟩, ⟨areaIndex (1,6,8), false, (494999/1000000)⟩, ⟨areaIndex (0,1,6), true, (54669/250000)⟩, ⟨areaIndex (6,7,8), true, (205417/1000000)⟩, ⟨areaIndex (5,6,7), true, (40257/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [574, 603, 52, 10, 72, 71, 595], ⟨areaIndex (1,7,9), true, (61897/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,2, false⟩, [570, 595, 68, 604, 51, 645, 642], ⟨areaIndex (0,2,7), true, (224193/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [571, 596, 69, 605, 36, 621, 33], ⟨areaIndex (2,1,7), true, (486037/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [572, 597, 70, 606, 36, 80, 33], ⟨areaIndex (2,7,9), true, (398219/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [573, 598, 71, 607, 32, 614, 89], ⟨areaIndex (3,1,7), true, (479161/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [574, 599, 72, 608, 63, 88, 612], ⟨areaIndex (3,6,7), true, (139753/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [575, 600, 73, 609, 512, 32], ⟨areaIndex (3,7,8), false, (10191/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [576, 601, 74, 610, 34, 82, 91], ⟨areaIndex (3,7,9), true, (334599/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (3,7,9), true, (334599/1000000)⟩, ⟨areaIndex (3,7,8), false, (10191/40000)⟩, ⟨areaIndex (3,6,7), true, (139753/1000000)⟩, ⟨areaIndex (3,1,7), true, (479161/1000000)⟩, ⟨areaIndex (2,7,9), true, (398219/1000000)⟩, ⟨areaIndex (2,1,7), true, (486037/1000000)⟩, ⟨areaIndex (0,2,7), true, (224193/1000000)⟩, ⟨areaIndex (1,7,9), true, (61897/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [577, 602, 75, 611, 25, 21, 56], ⟨areaIndex (6,7,9), true, (144891/500000)⟩⟩, ⟨.polynomial 61, [645, 14, 617], ⟨areaIndex (0,3,1), true, (101169/250000)⟩⟩, ⟨.polynomial 129, [646, 76, 4], ⟨areaIndex (0,3,7), true, (8841/20000)⟩⟩, ⟨.polynomial 103, [643, 12, 607], ⟨areaIndex (0,4,9), true, (524331/1000000)⟩⟩, ⟨.polynomial 64, [67, 9, 612], ⟨areaIndex (2,4,1), true, (349941/500000)⟩⟩, ⟨.polynomial 67, [24, 630, 19], ⟨areaIndex (2,7,8), true, (25397/62500)⟩⟩, ⟨.polynomial 1, [24, 66, 617], ⟨areaIndex (3,4,5), true, (197923/500000)⟩⟩, ⟨.polynomial 68, [25, 10, 615], ⟨areaIndex (3,4,1), true, (91171/125000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (3,4,1), true, (91171/125000)⟩, ⟨areaIndex (3,4,5), true, (197923/500000)⟩, ⟨areaIndex (2,7,8), true, (25397/62500)⟩, ⟨areaIndex (2,4,1), true, (349941/500000)⟩, ⟨areaIndex (0,4,9), true, (524331/1000000)⟩, ⟨areaIndex (0,3,7), true, (8841/20000)⟩, ⟨areaIndex (0,3,1), true, (101169/250000)⟩, ⟨areaIndex (6,7,9), true, (144891/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 69, [26, 8, 612], ⟨areaIndex (3,4,9), true, (292403/500000)⟩⟩, ⟨.polynomial 130, [620, 31, 24], ⟨areaIndex (4,5,6), true, (363597/1000000)⟩⟩, ⟨.polynomial 70, [32, 614, 9], ⟨areaIndex (4,6,9), true, (492351/1000000)⟩⟩, ⟨.polynomial 131, [662, 51, 660, 638, 594], ⟨areaIndex (0,2,5), true, (8713/50000)⟩⟩, ⟨.polynomial 4, [658, 632, 655, 5, 62], ⟨areaIndex (3,5,8), true, (202059/1000000)⟩⟩, ⟨.polynomial 104, [11, 633, 656, 5, 63], ⟨areaIndex (3,1,8), true, (301589/1000000)⟩⟩, ⟨.polynomial 104, [64, 47, 12, 634, 6], ⟨areaIndex (0,3,8), false, (103819/200000)⟩⟩, ⟨.polynomial 5, [658, 6, 64, 635, 65], ⟨areaIndex (3,8,9), true, (251207/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (3,8,9), true, (251207/1000000)⟩, ⟨areaIndex (0,3,8), false, (103819/200000)⟩, ⟨areaIndex (3,1,8), true, (301589/1000000)⟩, ⟨areaIndex (3,5,8), true, (202059/1000000)⟩, ⟨areaIndex (0,2,5), true, (8713/50000)⟩, ⟨areaIndex (4,6,9), true, (492351/1000000)⟩, ⟨areaIndex (4,5,6), true, (363597/1000000)⟩, ⟨areaIndex (3,4,9), true, (292403/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 119, [9, 632, 82, 634, 44], ⟨areaIndex (3,5,6), true, (8229/50000)⟩⟩, ⟨.polynomial 7, [68, 625, 657, 9, 611], ⟨areaIndex (3,4,7), true, (79277/500000)⟩⟩, ⟨.polynomial 111, [11, 97, 10, 627, 598], ⟨areaIndex (4,5,1), true, (6141/40000)⟩⟩, ⟨.polynomial 105, [66, 622, 48, 628, 46], ⟨areaIndex (0,5,9), true, (21363/100000)⟩⟩, ⟨.polynomial 11, [63, 623, 647, 629, 47], ⟨areaIndex (2,5,9), true, (265001/1000000)⟩⟩, ⟨.polynomial 12, [639, 632, 81, 2, 603], ⟨areaIndex (5,1,7), true, (31061/200000)⟩⟩, ⟨.polynomial 13, [15, 625, 640, 631, 49], ⟨areaIndex (3,5,9), true, (307617/1000000)⟩⟩, ⟨.polynomial 14, [16, 625, 10, 634, 600], ⟨areaIndex (3,5,7), true, (145773/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (3,5,7), true, (145773/1000000)⟩, ⟨areaIndex (3,5,9), true, (307617/1000000)⟩, ⟨areaIndex (5,1,7), true, (31061/200000)⟩, ⟨areaIndex (2,5,9), true, (265001/1000000)⟩, ⟨areaIndex (0,5,9), true, (21363/100000)⟩, ⟨areaIndex (4,5,1), true, (6141/40000)⟩, ⟨areaIndex (3,4,7), true, (79277/500000)⟩, ⟨areaIndex (3,5,6), true, (8229/50000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 15, [11, 633, 1, 56, 606], ⟨areaIndex (5,8,9), true, (49609/200000)⟩⟩, ⟨.polynomial 112, [676, 104, 663, 20, 619], ⟨areaIndex (2,1,9), true, (104683/1000000)⟩⟩, ⟨.polynomial 120, [24, 105, 664, 18, 620], ⟨areaIndex (3,1,9), true, (169253/1000000)⟩⟩, ⟨.polynomial 132, [66, 34, 1, 81, 534], ⟨areaIndex (1,8,9), true, (10369/62500)⟩⟩, ⟨.polynomial 76, [20, 631, 1, 9, 54], ⟨areaIndex (4,1,9), true, (154839/1000000)⟩⟩, ⟨.polynomial 77, [26, 640, 669, 5, 518], ⟨areaIndex (0,5,7), true, (253837/1000000)⟩⟩, ⟨.polynomial 78, [27, 638, 670, 33, 519], ⟨areaIndex (0,1,7), true, (397803/1000000)⟩⟩, ⟨.polynomial 16, [94, 633, 25, 642, 603], ⟨areaIndex (2,5,7), true, (125427/500000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (2,5,7), true, (125427/500000)⟩, ⟨areaIndex (0,1,7), true, (397803/1000000)⟩, ⟨areaIndex (0,5,7), true, (253837/1000000)⟩, ⟨areaIndex (4,1,9), true, (154839/1000000)⟩, ⟨areaIndex (1,8,9), true, (10369/62500)⟩, ⟨areaIndex (3,1,9), true, (169253/1000000)⟩, ⟨areaIndex (2,1,9), true, (104683/1000000)⟩, ⟨areaIndex (5,8,9), true, (49609/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 79, [14, 634, 48, 643, 40], ⟨areaIndex (4,7,8), true, (130011/1000000)⟩⟩, ⟨.polynomial 133, [25, 670, 64, 677, 653, 46, 66], ⟨areaIndex (0,4,6), true, (268501/1000000)⟩⟩, ⟨.polynomial 134, [5, 678, 7, 0, 25, 47, 62], ⟨areaIndex (0,6,9), true, (109943/500000)⟩⟩, ⟨.polynomial 121, [58, 41, 106, 675, 666, 4, 622], ⟨areaIndex (0,6,7), true, (215197/1000000)⟩⟩, ⟨.polynomial 122, [7, 679, 9, 97, 27, 98, 64], ⟨areaIndex (0,8,9), true, (475291/1000000)⟩⟩, ⟨.polynomial 123, [84, 662, 69, 687, 105, 668, 82], ⟨areaIndex (2,5,6), true, (44567/250000)⟩⟩, ⟨.polynomial 107, [84, 663, 69, 688, 100, 669, 83], ⟨areaIndex (2,1,6), true, (218759/1000000)⟩⟩, ⟨.polynomial 108, [69, 689, 2, 670, 35, 664, 84], ⟨areaIndex (2,6,9), true, (194159/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (2,6,9), true, (194159/1000000)⟩, ⟨areaIndex (2,1,6), true, (218759/1000000)⟩, ⟨areaIndex (2,5,6), true, (44567/250000)⟩, ⟨areaIndex (0,8,9), true, (475291/1000000)⟩, ⟨areaIndex (0,6,7), true, (215197/1000000)⟩, ⟨areaIndex (0,6,9), true, (109943/500000)⟩, ⟨areaIndex (0,4,6), true, (268501/1000000)⟩, ⟨areaIndex (4,7,8), true, (130011/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 24, [86, 16, 648, 686, 680, 658, 622], ⟨areaIndex (0,1,7), true, (199561/500000)⟩⟩, ⟨.polynomial 124, [88, 27, 73, 39, 102, 659, 69], ⟨areaIndex (0,5,8), true, (591017/1000000)⟩⟩, ⟨.polynomial 28, [32, 28, 66, 660, 74, 658, 70], ⟨areaIndex (5,6,8), true, (147217/500000)⟩⟩, ⟨.polynomial 135, [67, 16, 73, 659, 32, 29, 71], ⟨areaIndex (6,8,9), true, (263477/1000000)⟩⟩, ⟨.polynomial 109, [90, 659, 75, 688, 105, 660, 634], ⟨areaIndex (3,4,6), true, (98613/500000)⟩⟩, ⟨.polynomial 115, [16, 689, 683, 0, 41, 661, 639], ⟨areaIndex (3,6,9), true, (677/6250)⟩⟩, ⟨.polynomial 84, [697, 70, 108, 677, 695, 69, 629], ⟨areaIndex (0,4,6), true, (68121/250000)⟩⟩, ⟨.polynomial 116, [698, 14, 86, 687, 696, 655, 637], ⟨areaIndex (2,4,7), true, (122927/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (2,4,7), true, (122927/1000000)⟩, ⟨areaIndex (0,4,6), true, (68121/250000)⟩, ⟨areaIndex (3,6,9), true, (677/6250)⟩, ⟨areaIndex (3,4,6), true, (98613/500000)⟩, ⟨areaIndex (6,8,9), true, (263477/1000000)⟩, ⟨areaIndex (5,6,8), true, (147217/500000)⟩, ⟨areaIndex (0,5,8), true, (591017/1000000)⟩, ⟨areaIndex (0,1,7), true, (199561/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 86, [46, 15, 34, 688, 691, 656, 537], ⟨areaIndex (0,1,8), true, (15469/31250)⟩⟩, ⟨.polynomial 136, [652, 31, 22, 660, 26, 657, 75], ⟨areaIndex (4,7,9), true, (97533/1000000)⟩⟩, ⟨.polynomial 33, [101, 652, 670, 20, 693, 661, 58], ⟨areaIndex (0,4,8), true, (471283/1000000)⟩⟩, ⟨.polynomial 34, [43, 653, 37, 662, 671, 29, 627], ⟨areaIndex (3,5,7), true, (7417/50000)⟩⟩, ⟨.polynomial 89, [672, 65, 1, 668, 695, 75, 102], ⟨areaIndex (1,6,8), true, (142579/500000)⟩⟩, ⟨.polynomial 125, [48, 690, 99, 678, 704, 77, 65], ⟨areaIndex (0,2,4), true, (69981/250000)⟩⟩, ⟨.polynomial 39, [35, 70, 672, 21, 46, 656, 636], ⟨areaIndex (1,7,8), true, (342473/1000000)⟩⟩, ⟨.polynomial 90, [664, 71, 32, 22, 46, 657, 637], ⟨areaIndex (7,8,9), true, (231407/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (7,8,9), true, (231407/1000000)⟩, ⟨areaIndex (1,7,8), true, (342473/1000000)⟩, ⟨areaIndex (0,2,4), true, (69981/250000)⟩, ⟨areaIndex (1,6,8), true, (142579/500000)⟩, ⟨areaIndex (3,5,7), true, (7417/50000)⟩, ⟨areaIndex (0,4,8), true, (471283/1000000)⟩, ⟨areaIndex (4,7,9), true, (97533/1000000)⟩, ⟨areaIndex (0,1,8), true, (15469/31250)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 127, [107, 63, 102, 56, 54, 6, 84], ⟨areaIndex (0,7,9), true, (353713/1000000)⟩⟩, ⟨.polynomial 137, [108, 29, 103, 41, 55, 87, 85], ⟨areaIndex (0,8,9), true, (7601/15625)⟩⟩, ⟨.polynomial 40, [702, 11, 13], ⟨areaIndex (0,3,4), true, (56271/100000)⟩⟩, ⟨.polynomial 91, [70, 699, 548], ⟨areaIndex (0,3,4), false, (1597/2000)⟩⟩, ⟨.polynomial 42, [704, 25, 14], ⟨areaIndex (0,3,9), true, (210603/500000)⟩⟩, ⟨.polynomial 92, [701, 31, 672], ⟨areaIndex (0,4,5), true, (439837/1000000)⟩⟩, ⟨.polynomial 43, [702, 21, 670], ⟨areaIndex (0,4,1), true, (292561/500000)⟩⟩, ⟨.polynomial 93, [703, 73, 635], ⟨areaIndex (0,4,8), false, (68681/100000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,4,8), false, (68681/100000)⟩, ⟨areaIndex (0,4,1), true, (292561/500000)⟩, ⟨areaIndex (0,4,5), true, (439837/1000000)⟩, ⟨areaIndex (0,3,9), true, (210603/500000)⟩, ⟨areaIndex (0,3,4), false, (1597/2000)⟩, ⟨areaIndex (0,3,4), true, (56271/100000)⟩, ⟨areaIndex (0,8,9), true, (7601/15625)⟩, ⟨areaIndex (0,7,9), true, (353713/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 44, [704, 7, 14], ⟨areaIndex (0,4,9), true, (272123/500000)⟩⟩, ⟨.polynomial 46, [17, 33, 676], ⟨areaIndex (2,4,5), true, (466781/1000000)⟩⟩, ⟨.polynomial 48, [18, 70, 16], ⟨areaIndex (2,4,9), true, (618679/1000000)⟩⟩, ⟨.polynomial 49, [29, 692, 24], ⟨areaIndex (2,5,8), true, (282851/500000)⟩⟩, ⟨.polynomial 50, [29, 693, 15], ⟨areaIndex (2,1,8), true, (596917/1000000)⟩⟩, ⟨.polynomial 51, [694, 29, 25], ⟨areaIndex (2,8,9), true, (137659/250000)⟩⟩, ⟨.polynomial 52, [52, 18, 681], ⟨areaIndex (3,4,5), true, (199947/500000)⟩⟩, ⟨.polynomial 52, [653, 53, 682], ⟨areaIndex (3,5,7), false, (42603/200000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (3,5,7), false, (42603/200000)⟩, ⟨areaIndex (3,4,5), true, (199947/500000)⟩, ⟨areaIndex (2,8,9), true, (137659/250000)⟩, ⟨areaIndex (2,1,8), true, (596917/1000000)⟩, ⟨areaIndex (2,5,8), true, (282851/500000)⟩, ⟨areaIndex (2,4,9), true, (618679/1000000)⟩, ⟨areaIndex (2,4,5), true, (466781/1000000)⟩, ⟨areaIndex (0,4,9), true, (272123/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 96, [54, 75, 680], ⟨areaIndex (3,4,1), true, (146143/200000)⟩⟩, ⟨.polynomial 53, [55, 73, 23], ⟨areaIndex (3,4,9), true, (295343/500000)⟩⟩, ⟨.polynomial 97, [2, 75, 676], ⟨areaIndex (3,5,8), false, (37479/100000)⟩⟩, ⟨.polynomial 128, [92, 76, 20], ⟨areaIndex (3,1,8), false, (505289/1000000)⟩⟩, ⟨.polynomial 98, [687, 43, 678], ⟨areaIndex (4,5,8), true, (316011/1000000)⟩⟩, ⟨.polynomial 54, [685, 44, 22], ⟨areaIndex (4,1,8), true, (141371/250000)⟩⟩, ⟨.polynomial 99, [45, 28, 22], ⟨areaIndex (4,8,9), true, (458951/1000000)⟩⟩, ⟨.polynomial 110, [38, 99], ⟨areaIndex (0,5,1), true, (107773/500000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,5,1), true, (107773/500000)⟩, ⟨areaIndex (4,8,9), true, (458951/1000000)⟩, ⟨areaIndex (4,1,8), true, (141371/250000)⟩, ⟨areaIndex (4,5,8), true, (316011/1000000)⟩, ⟨areaIndex (3,1,8), false, (505289/1000000)⟩, ⟨areaIndex (3,5,8), false, (37479/100000)⟩, ⟨areaIndex (3,4,9), true, (295343/500000)⟩, ⟨areaIndex (3,4,1), true, (146143/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 101, [61], ⟨areaIndex (3,4,1), false, (33859/40000)⟩⟩, ⟨.polynomial 101, [8], ⟨areaIndex (4,5,1), false, (53857/200000)⟩⟩, ⟨.polynomial 58, [11], ⟨areaIndex (3,5,1), false, (300053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [684, 708, 720, 733, 18, 16, 4], ⟨areaIndex (4,6,9), true, (31427/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [682, 700, 97, 728, 33, 704, 6], ⟨areaIndex (4,6,8), true, (106593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [683, 701, 98, 729, 55, 33, 63], ⟨areaIndex (5,6,7), true, (164227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [71, 701, 723, 730, 23, 13, 8], ⟨areaIndex (4,1,6), true, (149651/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [72, 702, 724, 731, 727, 69, 54], ⟨areaIndex (4,6,7), true, (891/8000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (4,6,7), true, (891/8000)⟩, ⟨areaIndex (4,1,6), true, (149651/250000)⟩, ⟨areaIndex (5,6,7), true, (164227/1000000)⟩, ⟨areaIndex (4,6,8), true, (106593/500000)⟩, ⟨areaIndex (4,6,9), true, (31427/62500)⟩, ⟨areaIndex (3,5,1), false, (300053/500000)⟩, ⟨areaIndex (4,5,1), false, (53857/200000)⟩, ⟨areaIndex (3,4,1), false, (33859/40000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [73, 703, 725, 732, 68, 65, 63], ⟨areaIndex (5,6,9), true, (118317/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [683, 697, 48, 729, 684, 9], ⟨areaIndex (0,5,7), false, (470147/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [684, 698, 49, 730, 740, 721, 51], ⟨areaIndex (2,6,7), true, (108543/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [685, 699, 50, 731, 32, 18], ⟨areaIndex (3,4,7), true, (19983/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [686, 700, 51, 732, 90, 11], ⟨areaIndex (3,1,7), false, (587213/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [687, 701, 52, 733, 736, 713, 79], ⟨areaIndex (3,7,8), true, (14177/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [682, 710, 55, 729, 88, 0, 39], ⟨areaIndex (6,7,8), true, (207499/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [681, 10, 720, 726, 746, 32, 46], ⟨areaIndex (0,1,6), true, (44127/200000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (0,1,6), true, (44127/200000)⟩, ⟨areaIndex (6,7,8), true, (207499/1000000)⟩, ⟨areaIndex (3,7,8), true, (14177/100000)⟩, ⟨areaIndex (3,1,7), false, (587213/1000000)⟩, ⟨areaIndex (3,4,7), true, (19983/125000)⟩, ⟨areaIndex (2,6,7), true, (108543/1000000)⟩, ⟨areaIndex (0,5,7), false, (470147/1000000)⟩, ⟨areaIndex (5,6,9), true, (118317/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [678, 707, 44, 4, 36, 695], ⟨areaIndex (0,3,7), false, (675371/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,8, true⟩, [679, 708, 45, 5, 740, 33, 688], ⟨areaIndex (0,7,8), false, (582499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,5, false⟩, [680, 709, 46, 6, 680], ⟨areaIndex (3,5,7), false, (42341/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [681, 710, 47, 7, 72, 70, 702], ⟨areaIndex (1,7,9), true, (12801/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,2, false⟩, [677, 702, 67, 711, 46, 88, 749], ⟨areaIndex (0,2,7), true, (112779/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [678, 703, 68, 712, 36, 81, 43], ⟨areaIndex (0,7,9), true, (72151/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [679, 704, 69, 713, 36, 34], ⟨areaIndex (2,5,7), true, (251727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [680, 705, 70, 714, 36, 82, 33], ⟨areaIndex (2,7,9), true, (42087/100000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (2,7,9), true, (42087/100000)⟩, ⟨areaIndex (2,5,7), true, (251727/1000000)⟩, ⟨areaIndex (0,7,9), true, (72151/200000)⟩, ⟨areaIndex (0,2,7), true, (112779/500000)⟩, ⟨areaIndex (1,7,9), true, (12801/100000)⟩, ⟨areaIndex (3,5,7), false, (42341/200000)⟩, ⟨areaIndex (0,7,8), false, (582499/1000000)⟩, ⟨areaIndex (0,3,7), false, (675371/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [681, 706, 71, 715, 31, 722, 90], ⟨areaIndex (3,1,7), true, (485899/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [682, 707, 72, 716, 60, 88, 720], ⟨areaIndex (3,6,7), true, (17851/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [683, 708, 73, 717, 620, 31], ⟨areaIndex (3,7,8), false, (50549/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [684, 709, 74, 718, 33, 84, 91], ⟨areaIndex (3,7,9), true, (353201/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [685, 710, 75, 719, 24, 19, 64], ⟨areaIndex (6,7,9), true, (308079/1000000)⟩⟩, ⟨.polynomial 61, [753, 13, 725], ⟨areaIndex (0,3,1), true, (81327/200000)⟩⟩, ⟨.polynomial 129, [754, 74, 4], ⟨areaIndex (0,3,7), true, (90201/200000)⟩⟩, ⟨.polynomial 103, [751, 9, 61], ⟨areaIndex (0,4,9), true, (68911/125000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (0,4,9), true, (68911/125000)⟩, ⟨areaIndex (0,3,7), true, (90201/200000)⟩, ⟨areaIndex (0,3,1), true, (81327/200000)⟩, ⟨areaIndex (6,7,9), true, (308079/1000000)⟩, ⟨areaIndex (3,7,9), true, (353201/1000000)⟩, ⟨areaIndex (3,7,8), false, (50549/200000)⟩, ⟨areaIndex (3,6,7), true, (17851/125000)⟩, ⟨areaIndex (3,1,7), true, (485899/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 63, [64, 9, 723], ⟨areaIndex (2,4,5), true, (233827/500000)⟩⟩, ⟨.polynomial 67, [22, 738, 18], ⟨areaIndex (2,7,8), true, (204521/500000)⟩⟩, ⟨.polynomial 1, [22, 62, 725], ⟨areaIndex (3,4,5), true, (100301/250000)⟩⟩, ⟨.polynomial 68, [23, 10, 723], ⟨areaIndex (3,4,1), true, (738763/1000000)⟩⟩, ⟨.polynomial 69, [24, 8, 66], ⟨areaIndex (3,4,9), true, (305299/500000)⟩⟩, ⟨.polynomial 130, [728, 29, 31], ⟨areaIndex (4,5,6), true, (184301/500000)⟩⟩, ⟨.polynomial 70, [30, 68, 9], ⟨areaIndex (4,6,9), true, (516987/1000000)⟩⟩, ⟨.polynomial 104, [9, 739, 762, 3, 59], ⟨areaIndex (3,1,8), true, (305487/1000000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (3,1,8), true, (305487/1000000)⟩, ⟨areaIndex (4,6,9), true, (516987/1000000)⟩, ⟨areaIndex (4,5,6), true, (184301/500000)⟩, ⟨areaIndex (3,4,9), true, (305299/500000)⟩, ⟨areaIndex (3,4,1), true, (738763/1000000)⟩, ⟨areaIndex (3,4,5), true, (100301/250000)⟩, ⟨areaIndex (2,7,8), true, (204521/500000)⟩, ⟨areaIndex (2,4,5), true, (233827/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 104, [60, 44, 10, 740, 4], ⟨areaIndex (0,3,8), false, (247479/500000)⟩⟩, ⟨.polynomial 5, [764, 4, 60, 741, 61], ⟨areaIndex (3,8,9), true, (262403/1000000)⟩⟩, ⟨.polynomial 119, [7, 738, 77, 740, 41], ⟨areaIndex (3,5,6), true, (84411/500000)⟩⟩, ⟨.polynomial 138, [741, 29, 71, 3, 30], ⟨areaIndex (3,5,8), true, (51607/250000)⟩⟩, ⟨.polynomial 7, [65, 732, 764, 8, 718], ⟨areaIndex (3,4,7), true, (160859/1000000)⟩⟩, ⟨.polynomial 111, [10, 96, 9, 734, 705], ⟨areaIndex (4,5,1), true, (159337/1000000)⟩⟩, ⟨.polynomial 105, [64, 729, 46, 735, 44], ⟨areaIndex (0,5,9), true, (113171/500000)⟩⟩, ⟨.polynomial 11, [14, 730, 754, 736, 45], ⟨areaIndex (2,5,9), true, (278927/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (2,5,9), true, (278927/1000000)⟩, ⟨areaIndex (0,5,9), true, (113171/500000)⟩, ⟨areaIndex (4,5,1), true, (159337/1000000)⟩, ⟨areaIndex (3,4,7), true, (160859/1000000)⟩, ⟨areaIndex (3,5,8), true, (51607/250000)⟩, ⟨areaIndex (3,5,6), true, (84411/500000)⟩, ⟨areaIndex (3,8,9), true, (262403/1000000)⟩, ⟨areaIndex (0,3,8), false, (247479/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 12, [746, 739, 76, 2, 710], ⟨areaIndex (5,1,7), true, (79027/500000)⟩⟩, ⟨.polynomial 13, [14, 732, 747, 738, 47], ⟨areaIndex (3,5,9), true, (323459/1000000)⟩⟩, ⟨.polynomial 15, [6, 739, 0, 53, 712], ⟨areaIndex (5,8,9), true, (65337/250000)⟩⟩, ⟨.polynomial 120, [21, 102, 769, 15, 725], ⟨areaIndex (3,1,9), true, (174987/1000000)⟩⟩, ⟨.polynomial 76, [16, 735, 0, 6, 49], ⟨areaIndex (4,1,9), true, (160949/1000000)⟩⟩, ⟨.polynomial 139, [13, 0, 1, 55, 52], ⟨areaIndex (1,8,9), true, (21873/125000)⟩⟩, ⟨.polynomial 77, [23, 745, 774, 82, 623], ⟨areaIndex (0,5,7), true, (258813/1000000)⟩⟩, ⟨.polynomial 78, [24, 743, 775, 30, 624], ⟨areaIndex (0,1,7), true, (20229/50000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (0,1,7), true, (20229/50000)⟩, ⟨areaIndex (0,5,7), true, (258813/1000000)⟩, ⟨areaIndex (1,8,9), true, (21873/125000)⟩, ⟨areaIndex (4,1,9), true, (160949/1000000)⟩, ⟨areaIndex (3,1,9), true, (174987/1000000)⟩, ⟨areaIndex (5,8,9), true, (65337/250000)⟩, ⟨areaIndex (3,5,9), true, (323459/1000000)⟩, ⟨areaIndex (5,1,7), true, (79027/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 16, [88, 738, 22, 747, 708], ⟨areaIndex (2,5,7), true, (81/320)⟩⟩, ⟨.polynomial 79, [12, 739, 43, 748, 38], ⟨areaIndex (4,7,8), true, (66471/500000)⟩⟩, ⟨.polynomial 133, [22, 775, 60, 782, 758, 42, 62], ⟨areaIndex (0,4,6), true, (280659/1000000)⟩⟩, ⟨.polynomial 134, [6, 783, 7, 0, 22, 43, 58], ⟨areaIndex (0,6,9), true, (46971/200000)⟩⟩, ⟨.polynomial 121, [53, 39, 101, 780, 771, 4, 727], ⟨areaIndex (0,6,7), true, (220293/1000000)⟩⟩, ⟨.polynomial 122, [8, 784, 9, 90, 24, 92, 60], ⟨areaIndex (0,8,9), true, (63443/125000)⟩⟩, ⟨.polynomial 123, [80, 767, 65, 792, 100, 773, 78], ⟨areaIndex (2,5,6), true, (182377/1000000)⟩⟩, ⟨.polynomial 107, [80, 768, 65, 793, 94, 774, 79], ⟨areaIndex (2,1,6), true, (22283/100000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (2,1,6), true, (22283/100000)⟩, ⟨areaIndex (2,5,6), true, (182377/1000000)⟩, ⟨areaIndex (0,8,9), true, (63443/125000)⟩, ⟨areaIndex (0,6,7), true, (220293/1000000)⟩, ⟨areaIndex (0,6,9), true, (46971/200000)⟩, ⟨areaIndex (0,4,6), true, (280659/1000000)⟩, ⟨areaIndex (4,7,8), true, (66471/500000)⟩, ⟨areaIndex (2,5,7), true, (81/320)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 108, [65, 794, 2, 775, 32, 769, 80], ⟨areaIndex (2,6,9), true, (2569/12500)⟩⟩, ⟨.polynomial 28, [27, 25, 60, 763, 68, 761, 64], ⟨areaIndex (5,6,8), true, (151291/500000)⟩⟩, ⟨.polynomial 135, [61, 14, 67, 762, 27, 26, 65], ⟨areaIndex (6,8,9), true, (281071/1000000)⟩⟩, ⟨.polynomial 109, [84, 762, 69, 791, 96, 763, 737], ⟨areaIndex (3,4,6), true, (100231/500000)⟩⟩, ⟨.polynomial 115, [15, 792, 786, 0, 36, 764, 742], ⟨areaIndex (3,6,9), true, (112807/1000000)⟩⟩, ⟨.polynomial 116, [800, 11, 80, 789, 798, 757, 739], ⟨areaIndex (2,4,7), true, (31173/250000)⟩⟩, ⟨.polynomial 86, [40, 12, 30, 790, 793, 758, 639], ⟨areaIndex (0,1,8), true, (31463/62500)⟩⟩, ⟨.polynomial 136, [754, 26, 19, 762, 21, 759, 68], ⟨areaIndex (4,7,9), true, (51087/500000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (4,7,9), true, (51087/500000)⟩, ⟨areaIndex (0,1,8), true, (31463/62500)⟩, ⟨areaIndex (2,4,7), true, (31173/250000)⟩, ⟨areaIndex (3,6,9), true, (112807/1000000)⟩, ⟨areaIndex (3,4,6), true, (100231/500000)⟩, ⟨areaIndex (6,8,9), true, (281071/1000000)⟩, ⟨areaIndex (5,6,8), true, (151291/500000)⟩, ⟨areaIndex (2,6,9), true, (2569/12500)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 33, [93, 754, 772, 17, 795, 763, 53], ⟨areaIndex (0,4,8), true, (483449/1000000)⟩⟩, ⟨.polynomial 34, [37, 755, 33, 764, 773, 24, 729], ⟨areaIndex (3,5,7), true, (75173/500000)⟩⟩, ⟨.polynomial 89, [774, 58, 1, 770, 797, 67, 94], ⟨areaIndex (1,6,8), true, (145579/500000)⟩⟩, ⟨.polynomial 39, [29, 61, 773, 17, 39, 757, 737], ⟨areaIndex (1,7,8), true, (349721/1000000)⟩⟩, ⟨.polynomial 90, [765, 62, 26, 18, 39, 758, 738], ⟨areaIndex (7,8,9), true, (9727/40000)⟩⟩, ⟨.polynomial 127, [98, 57, 94, 49, 47, 5, 76], ⟨areaIndex (0,7,9), true, (47291/125000)⟩⟩, ⟨.polynomial 137, [99, 24, 95, 36, 48, 79, 77], ⟨areaIndex (0,8,9), true, (259091/500000)⟩⟩, ⟨.polynomial 40, [803, 20, 11], ⟨areaIndex (0,3,4), true, (574121/1000000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (0,3,4), true, (574121/1000000)⟩, ⟨areaIndex (0,8,9), true, (259091/500000)⟩, ⟨areaIndex (0,7,9), true, (47291/125000)⟩, ⟨areaIndex (7,8,9), true, (9727/40000)⟩, ⟨areaIndex (1,7,8), true, (349721/1000000)⟩, ⟨areaIndex (1,6,8), true, (145579/500000)⟩, ⟨areaIndex (3,5,7), true, (75173/500000)⟩, ⟨areaIndex (0,4,8), true, (483449/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 91, [63, 800, 649], ⟨areaIndex (0,3,4), false, (159547/200000)⟩⟩, ⟨.polynomial 42, [805, 21, 12], ⟨areaIndex (0,3,9), true, (220331/500000)⟩⟩, ⟨.polynomial 92, [802, 27, 773], ⟨areaIndex (0,4,5), true, (444813/1000000)⟩⟩, ⟨.polynomial 43, [803, 27, 771], ⟨areaIndex (0,4,1), true, (29529/50000)⟩⟩, ⟨.polynomial 93, [804, 66, 736], ⟨areaIndex (0,4,8), false, (171237/250000)⟩⟩, ⟨.polynomial 44, [805, 7, 13], ⟨areaIndex (0,4,9), true, (286751/500000)⟩⟩, ⟨.polynomial 46, [16, 29, 777], ⟨areaIndex (2,4,5), true, (470817/1000000)⟩⟩, ⟨.polynomial 140, [17, 658, 739], ⟨areaIndex (2,4,8), false, (81399/125000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (2,4,8), false, (81399/125000)⟩, ⟨areaIndex (2,4,5), true, (470817/1000000)⟩, ⟨areaIndex (0,4,9), true, (286751/500000)⟩, ⟨areaIndex (0,4,8), false, (171237/250000)⟩, ⟨areaIndex (0,4,1), true, (29529/50000)⟩, ⟨areaIndex (0,4,5), true, (444813/1000000)⟩, ⟨areaIndex (0,3,9), true, (220331/500000)⟩, ⟨areaIndex (0,3,4), false, (159547/200000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 48, [18, 64, 16], ⟨areaIndex (2,4,9), true, (80967/125000)⟩⟩, ⟨.polynomial 49, [26, 794, 23], ⟨areaIndex (2,5,8), true, (577959/1000000)⟩⟩, ⟨.polynomial 50, [26, 795, 15], ⟨areaIndex (2,1,8), true, (151747/250000)⟩⟩, ⟨.polynomial 51, [796, 26, 24], ⟨areaIndex (2,8,9), true, (579591/1000000)⟩⟩, ⟨.polynomial 52, [47, 18, 783], ⟨areaIndex (3,4,5), true, (80841/200000)⟩⟩, ⟨.polynomial 52, [755, 48, 784], ⟨areaIndex (3,5,7), false, (21071/100000)⟩⟩, ⟨.polynomial 96, [49, 69, 782], ⟨areaIndex (3,4,1), true, (369879/500000)⟩⟩, ⟨.polynomial 53, [50, 67, 23], ⟨areaIndex (3,4,9), true, (308117/500000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (3,4,9), true, (308117/500000)⟩, ⟨areaIndex (3,4,1), true, (369879/500000)⟩, ⟨areaIndex (3,5,7), false, (21071/100000)⟩, ⟨areaIndex (3,4,5), true, (80841/200000)⟩, ⟨areaIndex (2,8,9), true, (579591/1000000)⟩, ⟨areaIndex (2,1,8), true, (151747/250000)⟩, ⟨areaIndex (2,5,8), true, (577959/1000000)⟩, ⟨areaIndex (2,4,9), true, (80967/125000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 97, [2, 69, 778], ⟨areaIndex (3,5,8), false, (74091/200000)⟩⟩, ⟨.polynomial 128, [84, 70, 21], ⟨areaIndex (3,1,8), false, (490237/1000000)⟩⟩, ⟨.polynomial 98, [789, 40, 780], ⟨areaIndex (4,5,8), true, (159471/500000)⟩⟩, ⟨.polynomial 54, [787, 41, 23], ⟨areaIndex (4,1,8), true, (575663/1000000)⟩⟩, ⟨.polynomial 99, [42, 28, 23], ⟨areaIndex (4,8,9), true, (478291/1000000)⟩⟩, ⟨.polynomial 110, [45, 91], ⟨areaIndex (0,5,1), true, (54661/250000)⟩⟩, ⟨.polynomial 101, [56], ⟨areaIndex (3,4,1), false, (840663/1000000)⟩⟩, ⟨.polynomial 101, [8], ⟨areaIndex (4,5,1), false, (130121/500000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (4,5,1), false, (130121/500000)⟩, ⟨areaIndex (3,4,1), false, (840663/1000000)⟩, ⟨areaIndex (0,5,1), true, (54661/250000)⟩, ⟨areaIndex (4,8,9), true, (478291/1000000)⟩, ⟨areaIndex (4,1,8), true, (575663/1000000)⟩, ⟨areaIndex (4,5,8), true, (159471/500000)⟩, ⟨areaIndex (3,1,8), false, (490237/1000000)⟩, ⟨areaIndex (3,5,8), false, (74091/200000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 58, [11], ⟨areaIndex (3,5,1), false, (119159/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [786, 810, 822, 835, 19, 16, 4], ⟨areaIndex (4,6,9), true, (525689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [784, 802, 90, 830, 33, 806, 6], ⟨areaIndex (4,6,8), true, (216343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [785, 803, 91, 831, 52, 33, 58], ⟨areaIndex (5,6,7), true, (166757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [67, 803, 825, 832, 24, 13, 8], ⟨areaIndex (4,1,6), true, (304649/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [68, 804, 826, 833, 829, 64, 51], ⟨areaIndex (4,6,7), true, (22651/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [69, 805, 827, 834, 63, 60, 59], ⟨areaIndex (5,6,9), true, (251167/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [785, 799, 55, 831, 31, 16], ⟨areaIndex (3,4,7), true, (20299/125000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (3,4,7), true, (20299/125000)⟩, ⟨areaIndex (5,6,9), true, (251167/1000000)⟩, ⟨areaIndex (4,6,7), true, (22651/200000)⟩, ⟨areaIndex (4,1,6), true, (304649/500000)⟩, ⟨areaIndex (5,6,7), true, (166757/1000000)⟩, ⟨areaIndex (4,6,8), true, (216343/1000000)⟩, ⟨areaIndex (4,6,9), true, (525689/1000000)⟩, ⟨areaIndex (3,5,1), false, (119159/200000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [786, 800, 56, 832, 82, 9], ⟨areaIndex (3,1,7), false, (145649/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [787, 801, 57, 833, 836, 813, 73], ⟨areaIndex (3,7,8), true, (35563/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [26, 7, 819, 825, 845, 30, 43], ⟨areaIndex (0,1,6), true, (111337/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, true⟩, [777, 806, 41, 3, 34, 794], ⟨areaIndex (0,3,7), false, (674793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,8, true⟩, [778, 807, 42, 4, 839, 31, 787], ⟨areaIndex (0,7,8), false, (581097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,5, false⟩, [779, 808, 43, 5, 779], ⟨areaIndex (3,5,7), false, (209177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [780, 809, 44, 6, 66, 65, 801], ⟨areaIndex (1,7,9), true, (65701/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [776, 801, 61, 810, 33, 72, 40], ⟨areaIndex (0,7,9), true, (191067/500000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (0,7,9), true, (191067/500000)⟩, ⟨areaIndex (1,7,9), true, (65701/500000)⟩, ⟨areaIndex (3,5,7), false, (209177/1000000)⟩, ⟨areaIndex (0,7,8), false, (581097/1000000)⟩, ⟨areaIndex (0,3,7), false, (674793/1000000)⟩, ⟨areaIndex (0,1,6), true, (111337/500000)⟩, ⟨areaIndex (3,7,8), true, (35563/250000)⟩, ⟨areaIndex (3,1,7), false, (145649/250000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [777, 802, 62, 811, 33, 30], ⟨areaIndex (2,5,7), true, (255699/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,8, true⟩, [778, 803, 63, 812, 33, 785], ⟨areaIndex (2,7,8), false, (580361/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [779, 804, 64, 813, 33, 74, 30], ⟨areaIndex (2,7,9), true, (442149/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [780, 805, 65, 814, 28, 821, 83], ⟨areaIndex (3,1,7), true, (491489/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [781, 806, 66, 815, 56, 81, 819], ⟨areaIndex (3,6,7), true, (233/1600)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [782, 807, 67, 816, 719, 28], ⟨areaIndex (3,7,8), false, (62631/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [783, 808, 68, 817, 30, 76, 84], ⟨areaIndex (3,7,9), true, (92487/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [784, 809, 69, 818, 21, 16, 60], ⟨areaIndex (6,7,9), true, (81347/250000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (6,7,9), true, (81347/250000)⟩, ⟨areaIndex (3,7,9), true, (92487/250000)⟩, ⟨areaIndex (3,7,8), false, (62631/250000)⟩, ⟨areaIndex (3,6,7), true, (233/1600)⟩, ⟨areaIndex (3,1,7), true, (491489/1000000)⟩, ⟨areaIndex (2,7,9), true, (442149/1000000)⟩, ⟨areaIndex (2,7,8), false, (580361/1000000)⟩, ⟨areaIndex (2,5,7), true, (255699/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 61, [852, 13, 824], ⟨areaIndex (0,3,1), true, (204337/500000)⟩⟩, ⟨.polynomial 129, [853, 68, 4], ⟨areaIndex (0,3,7), true, (229459/500000)⟩⟩, ⟨.polynomial 103, [850, 10, 58], ⟨areaIndex (0,4,9), true, (144327/250000)⟩⟩, ⟨.polynomial 63, [61, 10, 822], ⟨areaIndex (2,4,5), true, (473391/1000000)⟩⟩, ⟨.polynomial 1, [20, 58, 823], ⟨areaIndex (3,4,5), true, (202869/500000)⟩⟩, ⟨.polynomial 68, [21, 9, 821], ⟨areaIndex (3,4,1), true, (746881/1000000)⟩⟩, ⟨.polynomial 69, [22, 7, 62], ⟨areaIndex (3,4,9), true, (317257/500000)⟩⟩, ⟨.polynomial 130, [826, 25, 27], ⟨areaIndex (4,5,6), true, (93253/250000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (4,5,6), true, (93253/250000)⟩, ⟨areaIndex (3,4,9), true, (317257/500000)⟩, ⟨areaIndex (3,4,1), true, (746881/1000000)⟩, ⟨areaIndex (3,4,5), true, (202869/500000)⟩, ⟨areaIndex (2,4,5), true, (473391/1000000)⟩, ⟨areaIndex (0,4,9), true, (144327/250000)⟩, ⟨areaIndex (0,3,7), true, (229459/500000)⟩, ⟨areaIndex (0,3,1), true, (204337/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 70, [26, 64, 8], ⟨areaIndex (4,6,9), true, (540817/1000000)⟩⟩, ⟨.polynomial 141, [57, 835, 8, 4, 34], ⟨areaIndex (0,3,5), true, (281439/500000)⟩⟩, ⟨.polynomial 104, [9, 838, 861, 4, 57], ⟨areaIndex (3,1,8), true, (308857/1000000)⟩⟩, ⟨.polynomial 104, [58, 41, 10, 839, 5], ⟨areaIndex (0,3,8), false, (47273/100000)⟩⟩, ⟨.polynomial 5, [863, 5, 58, 840, 59], ⟨areaIndex (3,8,9), true, (273287/1000000)⟩⟩, ⟨.polynomial 119, [8, 837, 73, 839, 38], ⟨areaIndex (3,5,6), true, (21569/125000)⟩⟩, ⟨.polynomial 7, [62, 830, 862, 8, 816], ⟨areaIndex (3,4,7), true, (163273/1000000)⟩⟩, ⟨.polynomial 111, [10, 90, 9, 832, 803], ⟨areaIndex (4,5,1), true, (164131/1000000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (4,5,1), true, (164131/1000000)⟩, ⟨areaIndex (3,4,7), true, (163273/1000000)⟩, ⟨areaIndex (3,5,6), true, (21569/125000)⟩, ⟨areaIndex (3,8,9), true, (273287/1000000)⟩, ⟨areaIndex (0,3,8), false, (47273/100000)⟩, ⟨areaIndex (3,1,8), true, (308857/1000000)⟩, ⟨areaIndex (0,3,5), true, (281439/500000)⟩, ⟨areaIndex (4,6,9), true, (540817/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 105, [61, 827, 42, 833, 40], ⟨areaIndex (0,5,9), true, (59273/250000)⟩⟩, ⟨.polynomial 11, [13, 828, 852, 834, 41], ⟨areaIndex (2,5,9), true, (290669/1000000)⟩⟩, ⟨.polynomial 142, [14, 828, 56, 837, 803], ⟨areaIndex (2,5,7), true, (128163/500000)⟩⟩, ⟨.polynomial 12, [845, 838, 73, 3, 809], ⟨areaIndex (5,1,7), true, (160293/1000000)⟩⟩, ⟨.polynomial 13, [15, 831, 846, 837, 44], ⟨areaIndex (3,5,9), true, (336319/1000000)⟩⟩, ⟨.polynomial 120, [20, 96, 867, 15, 823], ⟨areaIndex (3,1,9), true, (179729/1000000)⟩⟩, ⟨.polynomial 76, [16, 833, 0, 6, 45], ⟨areaIndex (4,1,9), true, (33219/200000)⟩⟩, ⟨.polynomial 139, [12, 0, 1, 51, 48], ⟨areaIndex (1,8,9), true, (5753/31250)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (1,8,9), true, (5753/31250)⟩, ⟨areaIndex (4,1,9), true, (33219/200000)⟩, ⟨areaIndex (3,1,9), true, (179729/1000000)⟩, ⟨areaIndex (3,5,9), true, (336319/1000000)⟩, ⟨areaIndex (5,1,7), true, (160293/1000000)⟩, ⟨areaIndex (2,5,7), true, (128163/500000)⟩, ⟨areaIndex (2,5,9), true, (290669/1000000)⟩, ⟨areaIndex (0,5,9), true, (59273/250000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 77, [22, 843, 872, 78, 721], ⟨areaIndex (0,5,7), true, (32887/125000)⟩⟩, ⟨.polynomial 79, [10, 835, 39, 844, 35], ⟨areaIndex (4,7,8), true, (33959/250000)⟩⟩, ⟨.polynomial 133, [20, 871, 54, 878, 854, 39, 56], ⟨areaIndex (0,4,6), true, (146567/500000)⟩⟩, ⟨.polynomial 134, [4, 879, 5, 0, 20, 40, 52], ⟨areaIndex (0,6,9), true, (124557/500000)⟩⟩, ⟨.polynomial 122, [5, 879, 6, 83, 21, 85, 53], ⟨areaIndex (0,8,9), true, (538443/1000000)⟩⟩, ⟨.polynomial 107, [73, 862, 57, 887, 86, 868, 72], ⟨areaIndex (2,1,6), true, (226699/1000000)⟩⟩, ⟨.polynomial 108, [57, 888, 1, 869, 27, 863, 73], ⟨areaIndex (2,6,9), true, (216433/1000000)⟩⟩, ⟨.polynomial 143, [26, 1, 15, 874, 857, 870, 56], ⟨areaIndex (2,5,6), true, (186799/1000000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (2,5,6), true, (186799/1000000)⟩, ⟨areaIndex (2,6,9), true, (216433/1000000)⟩, ⟨areaIndex (2,1,6), true, (226699/1000000)⟩, ⟨areaIndex (0,8,9), true, (538443/1000000)⟩, ⟨areaIndex (0,6,9), true, (124557/500000)⟩, ⟨areaIndex (0,4,6), true, (146567/500000)⟩, ⟨areaIndex (4,7,8), true, (33959/250000)⟩, ⟨areaIndex (0,5,7), true, (32887/125000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 24, [76, 86, 848, 22, 880, 858, 822], ⟨areaIndex (0,1,7), true, (410983/1000000)⟩⟩, ⟨.polynomial 124, [78, 22, 62, 32, 88, 859, 58], ⟨areaIndex (0,5,8), true, (626361/1000000)⟩⟩, ⟨.polynomial 28, [26, 23, 55, 860, 63, 858, 59], ⟨areaIndex (5,6,8), true, (310107/1000000)⟩⟩, ⟨.polynomial 135, [56, 13, 62, 859, 26, 24, 60], ⟨areaIndex (6,8,9), true, (297859/1000000)⟩⟩, ⟨.polynomial 109, [80, 859, 64, 888, 91, 860, 834], ⟨areaIndex (3,4,6), true, (101949/500000)⟩⟩, ⟨.polynomial 115, [14, 889, 883, 0, 34, 861, 839], ⟨areaIndex (3,6,9), true, (29271/250000)⟩⟩, ⟨.polynomial 116, [897, 12, 75, 886, 895, 854, 836], ⟨areaIndex (2,4,7), true, (25259/200000)⟩⟩, ⟨.polynomial 86, [38, 13, 28, 887, 890, 855, 736], ⟨areaIndex (0,1,8), true, (255807/500000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (0,1,8), true, (255807/500000)⟩, ⟨areaIndex (2,4,7), true, (25259/200000)⟩, ⟨areaIndex (3,6,9), true, (29271/250000)⟩, ⟨areaIndex (3,4,6), true, (101949/500000)⟩, ⟨areaIndex (6,8,9), true, (297859/1000000)⟩, ⟨areaIndex (5,6,8), true, (310107/1000000)⟩, ⟨areaIndex (0,5,8), true, (626361/1000000)⟩, ⟨areaIndex (0,1,7), true, (410983/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 136, [851, 25, 18, 859, 19, 856, 63], ⟨areaIndex (4,7,9), true, (106037/1000000)⟩⟩, ⟨.polynomial 33, [89, 851, 869, 16, 892, 860, 51], ⟨areaIndex (0,4,8), true, (496269/1000000)⟩⟩, ⟨.polynomial 34, [36, 852, 31, 861, 870, 22, 826], ⟨areaIndex (3,5,7), true, (152063/1000000)⟩⟩, ⟨.polynomial 89, [871, 56, 1, 867, 894, 62, 90], ⟨areaIndex (1,6,8), true, (29691/100000)⟩⟩, ⟨.polynomial 39, [28, 58, 870, 18, 38, 854, 834], ⟨areaIndex (1,7,8), true, (178157/500000)⟩⟩, ⟨.polynomial 90, [862, 59, 24, 19, 38, 855, 835], ⟨areaIndex (7,8,9), true, (126917/500000)⟩⟩, ⟨.polynomial 127, [94, 55, 90, 47, 45, 5, 71], ⟨areaIndex (0,7,9), true, (200591/500000)⟩⟩, ⟨.polynomial 137, [95, 23, 91, 34, 46, 74, 72], ⟨areaIndex (0,8,9), true, (550227/1000000)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (0,8,9), true, (550227/1000000)⟩, ⟨areaIndex (0,7,9), true, (200591/500000)⟩, ⟨areaIndex (7,8,9), true, (126917/500000)⟩, ⟨areaIndex (1,7,8), true, (178157/500000)⟩, ⟨areaIndex (1,6,8), true, (29691/100000)⟩, ⟨areaIndex (3,5,7), true, (152063/1000000)⟩, ⟨areaIndex (0,4,8), true, (496269/1000000)⟩, ⟨areaIndex (4,7,9), true, (106037/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 40, [900, 21, 11], ⟨areaIndex (0,3,4), true, (36877/62500)⟩⟩, ⟨.polynomial 91, [61, 897, 746], ⟨areaIndex (0,3,4), false, (797157/1000000)⟩⟩, ⟨.polynomial 42, [902, 22, 12], ⟨areaIndex (0,3,9), true, (229599/500000)⟩⟩, ⟨.polynomial 92, [899, 26, 870], ⟨areaIndex (0,4,5), true, (56137/125000)⟩⟩, ⟨.polynomial 43, [900, 19, 868], ⟨areaIndex (0,4,1), true, (596983/1000000)⟩⟩, ⟨.polynomial 93, [901, 64, 833], ⟨areaIndex (0,4,8), false, (341773/500000)⟩⟩, ⟨.polynomial 44, [902, 7, 13], ⟨areaIndex (0,4,9), true, (600219/1000000)⟩⟩, ⟨.polynomial 46, [16, 36, 874], ⟨areaIndex (2,4,5), true, (475621/1000000)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (2,4,5), true, (475621/1000000)⟩, ⟨areaIndex (0,4,9), true, (600219/1000000)⟩, ⟨areaIndex (0,4,8), false, (341773/500000)⟩, ⟨areaIndex (0,4,1), true, (596983/1000000)⟩, ⟨areaIndex (0,4,5), true, (56137/125000)⟩, ⟨areaIndex (0,3,9), true, (229599/500000)⟩, ⟨areaIndex (0,3,4), false, (797157/1000000)⟩, ⟨areaIndex (0,3,4), true, (36877/62500)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 140, [17, 62, 836], ⟨areaIndex (2,4,8), false, (129903/200000)⟩⟩, ⟨.polynomial 48, [18, 62, 16], ⟨areaIndex (2,4,9), true, (674481/1000000)⟩⟩, ⟨.polynomial 49, [26, 891, 23], ⟨areaIndex (2,5,8), true, (294953/500000)⟩⟩, ⟨.polynomial 50, [29, 892, 15], ⟨areaIndex (2,1,8), true, (616609/1000000)⟩⟩, ⟨.polynomial 51, [893, 29, 24], ⟨areaIndex (2,8,9), true, (151823/250000)⟩⟩, ⟨.polynomial 52, [46, 18, 880], ⟨areaIndex (3,4,5), true, (25521/62500)⟩⟩, ⟨.polynomial 96, [47, 66, 878], ⟨areaIndex (3,4,1), true, (373881/500000)⟩⟩, ⟨.polynomial 53, [48, 64, 22], ⟨areaIndex (3,4,9), true, (319629/500000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (3,4,9), true, (319629/500000)⟩, ⟨areaIndex (3,4,1), true, (373881/500000)⟩, ⟨areaIndex (3,4,5), true, (25521/62500)⟩, ⟨areaIndex (2,8,9), true, (151823/250000)⟩, ⟨areaIndex (2,1,8), true, (616609/1000000)⟩, ⟨areaIndex (2,5,8), true, (294953/500000)⟩, ⟨areaIndex (2,4,9), true, (674481/1000000)⟩, ⟨areaIndex (2,4,8), false, (129903/200000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 128, [79, 66, 19], ⟨areaIndex (3,1,8), false, (238403/500000)⟩⟩, ⟨.polynomial 98, [884, 39, 875], ⟨areaIndex (4,5,8), true, (80459/250000)⟩⟩, ⟨.polynomial 54, [882, 40, 21], ⟨areaIndex (4,1,8), true, (11703/20000)⟩⟩, ⟨.polynomial 99, [41, 26, 21], ⟨areaIndex (4,8,9), true, (495707/1000000)⟩⟩, ⟨.polynomial 101, [52], ⟨areaIndex (3,4,1), false, (835869/1000000)⟩⟩, ⟨.polynomial 101, [6], ⟨areaIndex (4,5,1), false, (126119/500000)⟩⟩, ⟨.polynomial 58, [8], ⟨areaIndex (3,5,1), false, (36979/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, true⟩, [877, 895, 84, 923, 873, 2], ⟨areaIndex (4,1,6), false, (353001/500000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (4,1,6), false, (353001/500000)⟩, ⟨areaIndex (3,5,1), false, (36979/62500)⟩, ⟨areaIndex (4,5,1), false, (126119/500000)⟩, ⟨areaIndex (3,4,1), false, (835869/1000000)⟩, ⟨areaIndex (4,8,9), true, (495707/1000000)⟩, ⟨areaIndex (4,1,8), true, (11703/20000)⟩, ⟨areaIndex (4,5,8), true, (80459/250000)⟩, ⟨areaIndex (3,1,8), false, (238403/500000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [878, 896, 85, 924, 30, 900, 5], ⟨areaIndex (4,6,8), true, (109747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [879, 897, 86, 925, 48, 30, 53], ⟨areaIndex (5,6,7), true, (168911/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [62, 897, 919, 926, 21, 11, 7], ⟨areaIndex (4,1,6), true, (154867/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [63, 898, 920, 927, 923, 60, 49], ⟨areaIndex (4,6,7), true, (115251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 899, 921, 928, 43, 80, 31], ⟨areaIndex (1,6,7), true, (393661/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [879, 893, 44, 925, 935, 916, 47], ⟨areaIndex (2,6,7), true, (27381/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [880, 894, 45, 926, 29, 15], ⟨areaIndex (3,4,7), true, (41337/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [881, 895, 46, 927, 930, 907, 68], ⟨areaIndex (3,7,8), true, (35667/250000)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (3,7,8), true, (35667/250000)⟩, ⟨areaIndex (3,4,7), true, (41337/250000)⟩, ⟨areaIndex (2,6,7), true, (27381/250000)⟩, ⟨areaIndex (1,6,7), true, (393661/1000000)⟩, ⟨areaIndex (4,6,7), true, (115251/1000000)⟩, ⟨areaIndex (4,1,6), true, (154867/250000)⟩, ⟨areaIndex (5,6,7), true, (168911/1000000)⟩, ⟨areaIndex (4,6,8), true, (109747/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [23, 7, 913, 919, 939, 27, 40], ⟨areaIndex (0,1,6), true, (2251/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,5, false⟩, [871, 900, 38, 2, 871], ⟨areaIndex (3,5,7), false, (206221/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [872, 901, 39, 3, 60, 59, 893], ⟨areaIndex (1,7,9), true, (134287/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [868, 893, 57, 902, 28, 66, 35], ⟨areaIndex (0,7,9), true, (401969/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,5, true⟩, [869, 894, 58, 903, 28, 25], ⟨areaIndex (2,5,7), true, (259783/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [870, 895, 59, 904, 27, 67, 24], ⟨areaIndex (2,7,9), true, (1442/3125)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [871, 896, 60, 905, 23, 912, 75], ⟨areaIndex (3,1,7), true, (496533/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [872, 897, 61, 906, 50, 73, 910], ⟨areaIndex (3,6,7), true, (74183/500000)⟩⟩]
def state108 : List Endpoint := [⟨areaIndex (3,6,7), true, (74183/500000)⟩, ⟨areaIndex (3,1,7), true, (496533/1000000)⟩, ⟨areaIndex (2,7,9), true, (1442/3125)⟩, ⟨areaIndex (2,5,7), true, (259783/1000000)⟩, ⟨areaIndex (0,7,9), true, (401969/1000000)⟩, ⟨areaIndex (1,7,9), true, (134287/1000000)⟩, ⟨areaIndex (3,5,7), false, (206221/1000000)⟩, ⟨areaIndex (0,1,6), true, (2251/10000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [873, 898, 62, 907, 24, 67, 75], ⟨areaIndex (3,7,9), true, (384959/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [17, 12, 13, 905, 20, 913], ⟨areaIndex (3,1,7), false, (577061/1000000)⟩⟩, ⟨.polynomial 61, [942, 9, 914], ⟨areaIndex (0,3,1), true, (4111/10000)⟩⟩, ⟨.polynomial 103, [939, 7, 50], ⟨areaIndex (0,4,9), true, (300503/500000)⟩⟩, ⟨.polynomial 144, [935, 14, 4], ⟨areaIndex (2,3,7), true, (35089/100000)⟩⟩, ⟨.polynomial 63, [54, 8, 912], ⟨areaIndex (2,4,5), true, (239539/500000)⟩⟩, ⟨.polynomial 1, [15, 51, 913], ⟨areaIndex (3,4,5), true, (410411/1000000)⟩⟩, ⟨.polynomial 68, [16, 8, 911], ⟨areaIndex (3,4,1), true, (754881/1000000)⟩⟩]
def state109 : List Endpoint := [⟨areaIndex (3,4,1), true, (754881/1000000)⟩, ⟨areaIndex (3,4,5), true, (410411/1000000)⟩, ⟨areaIndex (2,4,5), true, (239539/500000)⟩, ⟨areaIndex (2,3,7), true, (35089/100000)⟩, ⟨areaIndex (0,4,9), true, (300503/500000)⟩, ⟨areaIndex (0,3,1), true, (4111/10000)⟩, ⟨areaIndex (3,1,7), false, (577061/1000000)⟩, ⟨areaIndex (3,7,9), true, (384959/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 69, [17, 7, 55], ⟨areaIndex (3,4,9), true, (82043/125000)⟩⟩, ⟨.polynomial 130, [916, 21, 23], ⟨areaIndex (4,5,6), true, (188581/500000)⟩⟩, ⟨.polynomial 141, [49, 924, 7, 3, 29], ⟨areaIndex (0,3,5), true, (579773/1000000)⟩⟩, ⟨.polynomial 104, [8, 927, 950, 3, 49], ⟨areaIndex (3,1,8), true, (78041/250000)⟩⟩, ⟨.polynomial 104, [50, 35, 9, 928, 4], ⟨areaIndex (0,3,8), false, (452863/1000000)⟩⟩, ⟨.polynomial 5, [952, 4, 50, 929, 51], ⟨areaIndex (3,8,9), true, (35411/125000)⟩⟩, ⟨.polynomial 119, [7, 926, 65, 928, 33], ⟨areaIndex (3,5,6), true, (88131/500000)⟩⟩, ⟨.polynomial 138, [929, 23, 60, 3, 13], ⟨areaIndex (3,5,8), true, (214623/1000000)⟩⟩]
def state110 : List Endpoint := [⟨areaIndex (3,5,8), true, (214623/1000000)⟩, ⟨areaIndex (3,5,6), true, (88131/500000)⟩, ⟨areaIndex (3,8,9), true, (35411/125000)⟩, ⟨areaIndex (0,3,8), false, (452863/1000000)⟩, ⟨areaIndex (3,1,8), true, (78041/250000)⟩, ⟨areaIndex (0,3,5), true, (579773/1000000)⟩, ⟨areaIndex (4,5,6), true, (188581/500000)⟩, ⟨areaIndex (3,4,9), true, (82043/125000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 145, [55, 38, 52, 932, 894], ⟨areaIndex (0,4,8), true, (99731/200000)⟩⟩, ⟨.polynomial 7, [56, 921, 953, 9, 907], ⟨areaIndex (3,4,7), true, (41557/250000)⟩⟩, ⟨.polynomial 111, [11, 83, 10, 923, 894], ⟨areaIndex (4,5,1), true, (84263/500000)⟩⟩, ⟨.polynomial 142, [13, 917, 48, 926, 892], ⟨areaIndex (2,5,7), true, (130313/500000)⟩⟩, ⟨.polynomial 12, [934, 927, 65, 1, 898], ⟨areaIndex (5,1,7), true, (81169/500000)⟩⟩, ⟨.polynomial 13, [14, 920, 935, 926, 39], ⟨areaIndex (3,5,9), true, (174357/500000)⟩⟩, ⟨.polynomial 14, [15, 920, 6, 929, 895], ⟨areaIndex (3,5,7), true, (152387/1000000)⟩⟩, ⟨.polynomial 120, [20, 88, 957, 15, 913], ⟨areaIndex (3,1,9), true, (11503/62500)⟩⟩]
def state111 : List Endpoint := [⟨areaIndex (3,1,9), true, (11503/62500)⟩, ⟨areaIndex (3,5,7), true, (152387/1000000)⟩, ⟨areaIndex (3,5,9), true, (174357/500000)⟩, ⟨areaIndex (5,1,7), true, (81169/500000)⟩, ⟨areaIndex (2,5,7), true, (130313/500000)⟩, ⟨areaIndex (4,5,1), true, (84263/500000)⟩, ⟨areaIndex (3,4,7), true, (41557/250000)⟩, ⟨areaIndex (0,4,8), true, (99731/200000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 76, [16, 923, 0, 5, 41], ⟨areaIndex (4,1,9), true, (85539/500000)⟩⟩, ⟨.polynomial 139, [13, 0, 1, 46, 44], ⟨areaIndex (1,8,9), true, (192733/1000000)⟩⟩, ⟨.polynomial 79, [8, 924, 34, 933, 32], ⟨areaIndex (4,7,8), true, (139303/1000000)⟩⟩, ⟨.polynomial 17, [966, 49, 81, 943, 61], ⟨areaIndex (3,5,8), true, (108291/500000)⟩⟩, ⟨.polynomial 133, [20, 961, 49, 968, 944, 35, 51], ⟨areaIndex (0,4,6), true, (12211/40000)⟩⟩, ⟨.polynomial 122, [4, 968, 5, 12, 20, 77, 48], ⟨areaIndex (0,8,9), true, (71079/125000)⟩⟩, ⟨.polynomial 107, [65, 951, 51, 976, 78, 957, 64], ⟨areaIndex (2,1,6), true, (230443/1000000)⟩⟩, ⟨.polynomial 108, [51, 977, 1, 958, 27, 952, 65], ⟨areaIndex (2,6,9), true, (113289/500000)⟩⟩]
def state112 : List Endpoint := [⟨areaIndex (2,6,9), true, (113289/500000)⟩, ⟨areaIndex (2,1,6), true, (230443/1000000)⟩, ⟨areaIndex (0,8,9), true, (71079/125000)⟩, ⟨areaIndex (0,4,6), true, (12211/40000)⟩, ⟨areaIndex (3,5,8), true, (108291/500000)⟩, ⟨areaIndex (4,7,8), true, (139303/1000000)⟩, ⟨areaIndex (1,8,9), true, (192733/1000000)⟩, ⟨areaIndex (4,1,9), true, (85539/500000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 143, [25, 1, 13, 963, 946, 959, 51], ⟨areaIndex (2,5,6), true, (38293/200000)⟩⟩, ⟨.polynomial 24, [68, 10, 937, 22, 969, 947, 911], ⟨areaIndex (0,1,7), true, (20953/50000)⟩⟩, ⟨.polynomial 28, [24, 22, 49, 948, 56, 946, 53], ⟨areaIndex (5,6,8), true, (79313/250000)⟩⟩, ⟨.polynomial 109, [70, 946, 56, 975, 18, 947, 921], ⟨areaIndex (3,4,6), true, (207741/1000000)⟩⟩, ⟨.polynomial 146, [934, 28, 44, 17, 8, 940, 908], ⟨areaIndex (3,5,7), true, (153809/1000000)⟩⟩, ⟨.polynomial 116, [984, 10, 65, 973, 982, 941, 923], ⟨areaIndex (2,4,7), true, (15989/125000)⟩⟩, ⟨.polynomial 86, [35, 11, 26, 974, 977, 942, 823], ⟨areaIndex (0,1,8), true, (52119/100000)⟩⟩, ⟨.polynomial 136, [938, 21, 15, 946, 17, 943, 56], ⟨areaIndex (4,7,9), true, (109869/1000000)⟩⟩]
def state113 : List Endpoint := [⟨areaIndex (4,7,9), true, (109869/1000000)⟩, ⟨areaIndex (0,1,8), true, (52119/100000)⟩, ⟨areaIndex (2,4,7), true, (15989/125000)⟩, ⟨areaIndex (3,5,7), true, (153809/1000000)⟩, ⟨areaIndex (3,4,6), true, (207741/1000000)⟩, ⟨areaIndex (5,6,8), true, (79313/250000)⟩, ⟨areaIndex (0,1,7), true, (20953/50000)⟩, ⟨areaIndex (2,5,6), true, (38293/200000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 147, [79, 19, 75, 3, 37, 947, 59], ⟨areaIndex (0,5,7), true, (270183/1000000)⟩⟩, ⟨.polynomial 33, [80, 939, 957, 0, 980, 948, 47], ⟨areaIndex (0,4,8), true, (256877/500000)⟩⟩, ⟨.polynomial 33, [81, 940, 958, 1, 981, 949, 76], ⟨areaIndex (3,5,7), true, (38749/250000)⟩⟩, ⟨.polynomial 89, [959, 50, 1, 955, 982, 56, 81], ⟨areaIndex (1,6,8), true, (9469/31250)⟩⟩, ⟨.polynomial 39, [25, 52, 958, 17, 36, 942, 922], ⟨areaIndex (1,7,8), true, (22713/62500)⟩⟩, ⟨.polynomial 148, [58, 53, 957, 18, 9, 0, 64], ⟨areaIndex (6,7,8), true, (4231/20000)⟩⟩, ⟨.polynomial 127, [85, 51, 81, 45, 43, 6, 65], ⟨areaIndex (0,7,9), true, (52971/125000)⟩⟩, ⟨.polynomial 137, [86, 21, 82, 33, 44, 67, 66], ⟨areaIndex (0,8,9), true, (291087/500000)⟩⟩]
def state114 : List Endpoint := [⟨areaIndex (0,8,9), true, (291087/500000)⟩, ⟨areaIndex (0,7,9), true, (52971/125000)⟩, ⟨areaIndex (6,7,8), true, (4231/20000)⟩, ⟨areaIndex (1,7,8), true, (22713/62500)⟩, ⟨areaIndex (1,6,8), true, (9469/31250)⟩, ⟨areaIndex (3,5,7), true, (38749/250000)⟩, ⟨areaIndex (0,4,8), true, (256877/500000)⟩, ⟨areaIndex (0,5,7), true, (270183/1000000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 40, [988, 19, 12], ⟨areaIndex (0,3,4), true, (9469/15625)⟩⟩, ⟨.polynomial 92, [985, 8, 956], ⟨areaIndex (0,4,5), true, (456183/1000000)⟩⟩, ⟨.polynomial 43, [986, 16, 954], ⟨areaIndex (0,4,1), true, (30253/50000)⟩⟩, ⟨.polynomial 44, [987, 4, 11], ⟨areaIndex (0,4,9), true, (626637/1000000)⟩⟩, ⟨.polynomial 45, [983, 979, 16], ⟨areaIndex (2,3,4), true, (393741/1000000)⟩⟩, ⟨.polynomial 149, [984, 20, 38], ⟨areaIndex (2,3,5), true, (460727/1000000)⟩⟩, ⟨.polynomial 94, [985, 23, 966], ⟨areaIndex (2,3,1), true, (416443/1000000)⟩⟩, ⟨.polynomial 46, [17, 35, 962], ⟨areaIndex (2,4,5), true, (240769/500000)⟩⟩]
def state115 : List Endpoint := [⟨areaIndex (2,4,5), true, (240769/500000)⟩, ⟨areaIndex (2,3,1), true, (416443/1000000)⟩, ⟨areaIndex (2,3,5), true, (460727/1000000)⟩, ⟨areaIndex (2,3,4), true, (393741/1000000)⟩, ⟨areaIndex (0,4,9), true, (626637/1000000)⟩, ⟨areaIndex (0,4,1), true, (30253/50000)⟩, ⟨areaIndex (0,4,5), true, (456183/1000000)⟩, ⟨areaIndex (0,3,4), true, (9469/15625)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 48, [18, 58, 16], ⟨areaIndex (2,4,9), true, (699221/1000000)⟩⟩, ⟨.polynomial 49, [24, 978, 22], ⟨areaIndex (2,5,8), true, (601717/1000000)⟩⟩, ⟨.polynomial 50, [27, 979, 14], ⟨areaIndex (2,1,8), true, (626451/1000000)⟩⟩, ⟨.polynomial 150, [69, 980, 13], ⟨areaIndex (2,7,8), true, (207037/500000)⟩⟩, ⟨.polynomial 52, [42, 17, 967], ⟨areaIndex (3,4,5), true, (25889/62500)⟩⟩, ⟨.polynomial 96, [43, 62, 965], ⟨areaIndex (3,4,1), true, (755761/1000000)⟩⟩, ⟨.polynomial 53, [44, 61, 22], ⟨areaIndex (3,4,9), true, (10329/15625)⟩⟩, ⟨.polynomial 98, [970, 36, 961], ⟨areaIndex (4,5,8), true, (325303/1000000)⟩⟩]
def state116 : List Endpoint := [⟨areaIndex (4,5,8), true, (325303/1000000)⟩, ⟨areaIndex (3,4,9), true, (10329/15625)⟩, ⟨areaIndex (3,4,1), true, (755761/1000000)⟩, ⟨areaIndex (3,4,5), true, (25889/62500)⟩, ⟨areaIndex (2,7,8), true, (207037/500000)⟩, ⟨areaIndex (2,1,8), true, (626451/1000000)⟩, ⟨areaIndex (2,5,8), true, (601717/1000000)⟩, ⟨areaIndex (2,4,9), true, (699221/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 54, [968, 37, 19], ⟨areaIndex (4,1,8), true, (595711/1000000)⟩⟩, ⟨.polynomial 101, [46], ⟨areaIndex (3,4,1), false, (415737/500000)⟩⟩, ⟨.polynomial 101, [4], ⟨areaIndex (4,5,1), false, (244239/1000000)⟩⟩, ⟨.polynomial 58, [6], ⟨areaIndex (3,5,1), false, (36611/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [55, 979, 1001, 1008, 17, 6, 3], ⟨areaIndex (4,1,6), true, (315249/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [56, 980, 1002, 1009, 35, 70, 24], ⟨areaIndex (1,6,7), true, (16087/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [960, 974, 36, 1006, 21, 8], ⟨areaIndex (3,4,7), true, (21039/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,5, true⟩, [949, 978, 28, 0, 949], ⟨areaIndex (4,5,7), false, (141261/1000000)⟩⟩]
def state117 : List Endpoint := [⟨areaIndex (4,5,7), false, (141261/1000000)⟩, ⟨areaIndex (3,4,7), true, (21039/125000)⟩, ⟨areaIndex (1,6,7), true, (16087/40000)⟩, ⟨areaIndex (4,1,6), true, (315249/500000)⟩, ⟨areaIndex (3,5,1), false, (36611/62500)⟩, ⟨areaIndex (4,5,1), false, (244239/1000000)⟩, ⟨areaIndex (3,4,1), false, (415737/500000)⟩, ⟨areaIndex (4,1,8), true, (595711/1000000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, true⟩, [950, 979, 29, 1, 4, 5], ⟨areaIndex (5,1,7), false, (259603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [7, 977, 74, 2, 51, 978, 972], ⟨areaIndex (5,7,9), true, (121601/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [947, 972, 47, 981, 12, 988, 62], ⟨areaIndex (3,1,7), true, (100367/200000)⟩⟩]
def state118 : List Endpoint := [⟨areaIndex (3,1,7), true, (100367/200000)⟩, ⟨areaIndex (5,7,9), true, (121601/1000000)⟩, ⟨areaIndex (5,1,7), false, (259603/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-9469/15625),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-4111/10000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-256877/500000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-291087/500000),[])]
def factor5 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-52119/100000),[])]
def factor6 : Polynomial := [((543817/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor7 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-626637/1000000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[0]), ((-30253/50000),[])]
def factor9 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-393741/1000000),[])]
def factor10 : Polynomial := [(1,[2]), (-1,[1]), ((-460727/1000000),[])]
def factor11 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-416443/1000000),[])]
def factor12 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-601717/1000000),[])]
def factor13 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-626451/1000000),[])]
def factor14 : Polynomial := [((259231/500000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor15 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-699221/1000000),[])]
def factor16 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-108291/500000),[])]
def factor18 : Polynomial := [((36611/62500),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor19 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-10329/15625),[])]
def factor20 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-755761/1000000),[])]
def factor21 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-174357/500000),[])]
def factor22 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((674697/1000000),[]), (1,[3, 10])]
def factor23 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-595711/1000000),[])]
def factor24 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-85539/500000),[])]
def factor25 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((311419/500000),[]), (1,[3, 6])]
def factor28 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-38293/200000),[])]
def factor30 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-35089/100000),[])]
def factor31 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-139303/1000000),[])]
def factor32 : Polynomial := [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), ((-858739/1000000),[]), (-1,[3, 8])]
def factor33 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-121601/1000000),[])]
def factor34 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-20953/50000),[])]
def factor35 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-100367/200000),[])]
def factor36 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-21039/125000),[])]
def factor37 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((259603/1000000),[])]
def factor38 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-16087/40000),[])]
def factor39 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor43 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-38749/250000),[])]
def factor44 : Polynomial := [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10]), ((-93/1000),[])]
def factor45 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-315249/500000),[])]
def factor46 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-207037/500000),[])]
def factor47 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-113289/500000),[])]
def factor48 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor49 : Polynomial := [(1,[5]),(-1,[3])]
def factor50 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor51 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor52 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor53 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor54 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state118, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,8), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,4), true, (9469/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((9469/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (4111/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((4111/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (256877/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((256877/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,8,9), true, (291087/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((291087/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,8), true, (52119/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((52119/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,5), true, (456183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((456183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,9), true, (626637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((626637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (30253/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((30253/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (393741/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((393741/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (460727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((460727/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (416443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((416443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,8), true, (601717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((601717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,8), true, (626451/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((626451/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,5), true, (240769/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((240769/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,9), true, (699221/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((699221/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,8), true, (108291/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((108291/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), true, (25889/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((25889/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,9), true, (10329/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((10329/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), true, (755761/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((755761/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,9), true, (174357/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((174357/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,8), true, (325303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((325303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,8), true, (595711/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((595711/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (85539/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((85539/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (188581/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((188581/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (38293/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((38293/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (35089/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((35089/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (139303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((139303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,7), false, (141261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,7)) ≤ (((141261/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (121601/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((121601/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (20953/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((20953/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,7), true, (100367/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((100367/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), true, (21039/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((21039/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), false, (259603/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((259603/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (1,6,7), true, (16087/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((16087/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (38749/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((38749/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (315249/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((315249/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,7,8), true, (207037/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((207037/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (113289/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((113289/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor53
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor54
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((9269/40000),(6779/25000)), ((164241/1000000),(4931/25000)), ((598861/1000000),(53211/62500)), ((735779/1000000),(398983/500000)), ((265527/500000),(291953/500000)), ((735779/1000000),(398983/500000)), ((374871/1000000),(218169/500000)), ((144739/1000000),(16567/100000)), ((377611/500000),(49931/62500)), ((335143/500000),(381447/500000)), ((92143/100000),1), ((43057/250000),(236987/1000000)), ((164241/1000000),(28991/125000)), ((189101/200000),1)]

def box0 : Box := [((6189/50000),(35503/100000)), ((123589/1000000),(23147/50000)), ((566051/1000000),(218729/250000)), ((2583/4000),(218729/250000)), ((265527/500000),(218729/250000)), ((593653/1000000),(43811/50000)), ((176921/500000),(64519/100000)), ((6189/50000),(207337/500000)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((23043/31250),1), ((32999/250000),(180581/500000)), ((123589/1000000),(31657/55000)), ((706969/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(32999/250000)⟩, ⟨1,3,true,(625353/1000000)⟩, ⟨2,0,false,(406347/1000000)⟩, ⟨2,5,true,(593653/1000000)⟩, ⟨3,3,true,(2583/4000)⟩, ⟨3,11,false,(180581/500000)⟩, ⟨4,13,true,(706969/1000000)⟩, ⟨5,0,false,(35503/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((6189/50000),(6779/25000)), ((123589/1000000),(106221/250000)), ((566051/1000000),(218729/250000)), ((2583/4000),(218729/250000)), ((265527/500000),(160943/200000)), ((18221/25000),(43811/50000)), ((176921/500000),(64519/100000)), ((6189/50000),(207337/500000)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((23043/31250),1), ((32999/250000),(180581/500000)), ((123589/1000000),(119539/250000)), ((407463/500000),1)]
def cutGroup1 : List Cut := [⟨5,5,true,(64497/100000)⟩, ⟨6,4,false,(160943/200000)⟩, ⟨7,0,false,(41869/125000)⟩, ⟨7,12,false,(119539/250000)⟩, ⟨7,13,true,(407463/500000)⟩, ⟨8,0,false,(6779/25000)⟩, ⟨8,5,true,(18221/25000)⟩, ⟨9,1,false,(106221/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((6189/50000),(6779/25000)), ((123589/1000000),(378093/1000000)), ((598861/1000000),(218729/250000)), ((2583/4000),(218729/250000)), ((265527/500000),(160943/200000)), ((18221/25000),(43811/50000)), ((176921/500000),(64519/100000)), ((6189/50000),(207337/500000)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((157519/200000),1), ((32999/250000),(180581/500000)), ((123589/1000000),(119539/250000)), ((407463/500000),1)]
def cutGroup2 : List Cut := [⟨9,2,true,(573621/1000000)⟩, ⟨10,1,false,(414189/1000000)⟩, ⟨10,2,true,(146079/250000)⟩, ⟨11,1,false,(99911/250000)⟩, ⟨11,2,true,(598861/1000000)⟩, ⟨12,1,false,(378093/1000000)⟩, ⟨12,10,true,(779089/1000000)⟩, ⟨13,10,true,(157519/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((6189/50000),(6779/25000)), ((123589/1000000),(378093/1000000)), ((598861/1000000),(874819/1000000)), ((675073/1000000),(218729/250000)), ((265527/500000),(291953/500000)), ((18221/25000),(43811/50000)), ((176921/500000),(64519/100000)), ((6189/50000),(207337/500000)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((790953/1000000),1), ((32999/250000),(180581/500000)), ((123589/1000000),(289033/1000000)), ((407463/500000),1)]
def cutGroup3 : List Cut := [⟨14,4,false,(147017/200000)⟩, ⟨15,12,false,(12437/31250)⟩, ⟨16,2,false,(874819/1000000)⟩, ⟨17,10,true,(790953/1000000)⟩, ⟨18,4,false,(291953/500000)⟩, ⟨19,12,false,(60357/200000)⟩, ⟨20,3,true,(675073/1000000)⟩, ⟨21,12,false,(289033/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((6189/50000),(6779/25000)), ((123589/1000000),(378093/1000000)), ((598861/1000000),(874819/1000000)), ((137691/200000),(218729/250000)), ((265527/500000),(291953/500000)), ((18221/25000),(398983/500000)), ((176921/500000),(64519/100000)), ((30949/250000),(207337/500000)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((790953/1000000),1), ((32999/250000),(236987/1000000)), ((123589/1000000),(30117/125000)), ((189101/200000),1)]
def cutGroup4 : List Cut := [⟨22,3,true,(685477/1000000)⟩, ⟨22,11,false,(236987/1000000)⟩, ⟨23,3,true,(137691/200000)⟩, ⟨24,13,true,(177649/200000)⟩, ⟨25,5,false,(398983/500000)⟩, ⟨25,12,false,(30117/125000)⟩, ⟨25,13,true,(189101/200000)⟩, ⟨26,7,true,(30949/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((6189/50000),(6779/25000)), ((123589/1000000),(378093/1000000)), ((598861/1000000),(874819/1000000)), ((137691/200000),(218729/250000)), ((265527/500000),(291953/500000)), ((18221/25000),(398983/500000)), ((45687/125000),(311277/500000)), ((30949/250000),(19591/62500)), ((621579/1000000),(812493/1000000)), ((97871/200000),(381447/500000)), ((790953/1000000),1), ((32999/250000),(236987/1000000)), ((123589/1000000),(30117/125000)), ((189101/200000),1)]
def cutGroup5 : List Cut := [⟨27,7,false,(19591/62500)⟩, ⟨28,6,false,(311277/500000)⟩, ⟨29,6,true,(45687/125000)⟩, ⟨30,9,true,(467087/1000000)⟩, ⟨31,8,false,(812493/1000000)⟩, ⟨32,9,true,(97871/200000)⟩, ⟨33,9,false,(381447/500000)⟩, ⟨34,8,true,(621579/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((9269/40000),(6779/25000)), ((123589/1000000),(378093/1000000)), ((598861/1000000),(874819/1000000)), ((137691/200000),(218729/250000)), ((265527/500000),(291953/500000)), ((18221/25000),(398983/500000)), ((45687/125000),(311277/500000)), ((142001/1000000),(69627/250000)), ((40479/62500),(49931/62500)), ((582499/1000000),(381447/500000)), ((790953/1000000),1), ((32999/250000),(236987/1000000)), ((123589/1000000),(30117/125000)), ((189101/200000),1)]
def cutGroup6 : List Cut := [⟨35,8,true,(40479/62500)⟩, ⟨35,9,true,(553323/1000000)⟩, ⟨36,8,false,(49931/62500)⟩, ⟨37,9,true,(277759/500000)⟩, ⟨38,7,false,(69627/250000)⟩, ⟨39,7,true,(142001/1000000)⟩, ⟨40,9,true,(582499/1000000)⟩, ⟨41,0,true,(9269/40000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((9269/40000),(6779/25000)), ((123589/1000000),(378093/1000000)), ((598861/1000000),(874819/1000000)), ((137691/200000),(218729/250000)), ((265527/500000),(291953/500000)), ((18221/25000),(398983/500000)), ((45687/125000),(218169/500000)), ((144739/1000000),(16567/100000)), ((377611/500000),(49931/62500)), ((582499/1000000),(381447/500000)), ((92143/100000),1), ((43057/250000),(236987/1000000)), ((123589/1000000),(30117/125000)), ((189101/200000),1)]
def cutGroup7 : List Cut := [⟨41,7,false,(16567/100000)⟩, ⟨41,10,true,(163349/200000)⟩, ⟨41,11,true,(43057/250000)⟩, ⟨42,6,false,(218169/500000)⟩, ⟨42,7,true,(144739/1000000)⟩, ⟨42,10,true,(92143/100000)⟩, ⟨43,8,true,(702127/1000000)⟩, ⟨44,8,true,(377611/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((9269/40000),(6779/25000)), ((123589/1000000),(4931/25000)), ((598861/1000000),(874819/1000000)), ((735779/1000000),(398983/500000)), ((265527/500000),(291953/500000)), ((735779/1000000),(398983/500000)), ((374871/1000000),(218169/500000)), ((144739/1000000),(16567/100000)), ((377611/500000),(49931/62500)), ((335143/500000),(381447/500000)), ((92143/100000),1), ((43057/250000),(236987/1000000)), ((123589/1000000),(30117/125000)), ((189101/200000),1)]
def cutGroup8 : List Cut := [⟨44,9,true,(335143/500000)⟩, ⟨45,3,true,(735779/1000000)⟩, ⟨46,1,false,(74069/200000)⟩, ⟨47,1,false,(226871/1000000)⟩, ⟨48,1,false,(4931/25000)⟩, ⟨48,6,true,(374871/1000000)⟩, ⟨49,3,false,(398983/500000)⟩, ⟨49,5,true,(735779/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨50,2,false,(53211/62500)⟩, ⟨51,12,false,(28991/125000)⟩, ⟨52,12,true,(164241/1000000)⟩, ⟨53,1,true,(164241/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state118, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state118, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor54.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor54 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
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
  exact coordinate_false p hbox hs hstate118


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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmpp.bounds_hold p hc hEHQ hACP hAEP hAEQ hAPR
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAEQ hAPR hBPR hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rppmppmmm
