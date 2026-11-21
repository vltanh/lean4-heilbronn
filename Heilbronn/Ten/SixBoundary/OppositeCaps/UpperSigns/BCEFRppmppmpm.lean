module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFBoundsRppmpp

/-! The scalar contradiction of the BC/EF route Rppmppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rppmppmpm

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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,6) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-79746334637/490234375000))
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
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-26823049/3150050000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2807791721651/345125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((8991701/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-193533110419/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-21069329903349/345125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,4)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (2,7,4) false
    exact h
  let tb7 := (Bracket.fact (2,7,4) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,7,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb8 := (Bracket.fact (7,0,5) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,0,3) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (1,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) ((hP 6).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (6,7,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb12 := (Bracket.fact (7,0,9) false) :: tb11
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
  have hf15 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,9,2) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,9,2) true) :: tb16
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
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 5 true
            [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41186462732701/62750000000000))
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
  have hf20 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (1,8,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,5,8), false, (48499397/125500000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,4,9), false, (26009136967/31500500000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (232507/500000)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,7), false, (29616111/50200000)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (41186462732701/62750000000000)⟩, ⟨areaIndex (0,3,8), false, (17712897/31375000)⟩, ⟨areaIndex (0,3,4), false, (6522983647/7875125000)⟩, ⟨areaIndex (0,2,4), false, (21015522380327/31375000000000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,8), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (267493/500000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (21563537267299/62750000000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (267493/500000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (267493/500000)⟩, ⟨areaIndex (0,3,4), true, (21563537267299/62750000000000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (48499397/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((48499397/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,9) true (26009136967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26009136967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (232507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((232507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (41186462732701/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41186462732701/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (17712897/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((17712897/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (6522983647/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((6522983647/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (21015522380327/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((21015522380327/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21563537267299/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21563537267299/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (21563537267299/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21563537267299/62750000000000))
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
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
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
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 4 7 0 2 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (5,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C19.terms (by simpa [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C20.terms (by simpa [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C21.terms (by
      have h := p.upper_area.1
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C22.terms (by
      have h := p.upper_area.2
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 32, 27], ⟨areaIndex (3,4,7), false, (139507/500000)⟩⟩, ⟨.polynomial 1, [4, 37, 25], ⟨areaIndex (3,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 2, [60, 45, 59, 49, 17], ⟨areaIndex (2,3,1), true, (14127/125000)⟩⟩, ⟨.polynomial 3, [40, 33, 39, 34, 1], ⟨areaIndex (3,4,6), true, (105997/1000000)⟩⟩, ⟨.polynomial 4, [58, 28, 54, 41, 3], ⟨areaIndex (0,4,1), true, (345863/1000000)⟩⟩, ⟨.polynomial 4, [59, 29, 55, 42, 16], ⟨areaIndex (3,4,7), true, (128157/1000000)⟩⟩, ⟨.polynomial 5, [59, 33, 57, 38, 10], ⟨areaIndex (0,5,7), true, (20349/125000)⟩⟩, ⟨.polynomial 6, [41, 34, 39, 35, 11], ⟨areaIndex (5,1,7), true, (65847/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,1,7), true, (65847/500000)⟩, ⟨areaIndex (0,5,7), true, (20349/125000)⟩, ⟨areaIndex (3,4,7), true, (128157/1000000)⟩, ⟨areaIndex (0,4,1), true, (345863/1000000)⟩, ⟨areaIndex (3,4,6), true, (105997/1000000)⟩, ⟨areaIndex (2,3,1), true, (14127/125000)⟩, ⟨areaIndex (3,1,7), false, (138099/200000)⟩, ⟨areaIndex (3,4,7), false, (139507/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [65, 45, 3, 5, 14], ⟨areaIndex (0,3,1), true, (14779/125000)⟩⟩, ⟨.polynomial 8, [46, 65, 4, 54, 0, 51, 23], ⟨areaIndex (2,1,6), true, (32507/250000)⟩⟩, ⟨.polynomial 9, [5, 42, 34, 63, 60, 44, 14], ⟨areaIndex (0,1,7), true, (141579/500000)⟩⟩, ⟨.polynomial 10, [36, 43, 32, 45, 35, 44, 15], ⟨areaIndex (1,6,7), true, (181391/1000000)⟩⟩, ⟨.polynomial 11, [58, 36, 44, 55, 56, 40, 15], ⟨areaIndex (2,5,7), true, (125681/1000000)⟩⟩, ⟨.polynomial 12, [56, 61, 8, 51, 70, 33, 28], ⟨areaIndex (1,6,8), true, (33803/250000)⟩⟩, ⟨.polynomial 13, [64, 7, 41], ⟨areaIndex (0,4,5), true, (43599/125000)⟩⟩, ⟨.polynomial 14, [65, 4, 39], ⟨areaIndex (0,4,1), true, (234579/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,1), true, (234579/500000)⟩, ⟨areaIndex (0,4,5), true, (43599/125000)⟩, ⟨areaIndex (1,6,8), true, (33803/250000)⟩, ⟨areaIndex (2,5,7), true, (125681/1000000)⟩, ⟨areaIndex (1,6,7), true, (181391/1000000)⟩, ⟨areaIndex (0,1,7), true, (141579/500000)⟩, ⟨areaIndex (2,1,6), true, (32507/250000)⟩, ⟨areaIndex (0,3,1), true, (14779/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [61, 58, 12], ⟨areaIndex (2,3,4), true, (291997/1000000)⟩⟩, ⟨.polynomial 16, [58, 4, 44], ⟨areaIndex (2,4,5), true, (311681/1000000)⟩⟩, ⟨.polynomial 17, [12, 50, 45], ⟨areaIndex (3,4,5), true, (314157/1000000)⟩⟩, ⟨.polynomial 18, [3, 31], ⟨areaIndex (0,5,1), true, (33629/200000)⟩⟩, ⟨.polynomial 19, [3], ⟨areaIndex (2,3,1), true, (291997/1000000)⟩⟩, ⟨.polynomial 20, [1], ⟨areaIndex (0,3,1), true, (33629/200000)⟩⟩, ⟨.polynomial 21, [59], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.polynomial 22, [4], ⟨areaIndex (3,5,1), false, (685843/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,5,1), false, (685843/1000000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (0,3,1), true, (33629/200000)⟩, ⟨areaIndex (2,3,1), true, (291997/1000000)⟩, ⟨areaIndex (0,5,1), true, (33629/200000)⟩, ⟨areaIndex (3,4,5), true, (314157/1000000)⟩, ⟨areaIndex (2,4,5), true, (311681/1000000)⟩, ⟨areaIndex (2,3,4), true, (291997/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [37, 53, 72, 76, 8, 61, 47], ⟨areaIndex (4,1,6), true, (5917/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [38, 54, 73, 77, 75, 19, 44], ⟨areaIndex (4,6,7), true, (98791/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [37, 50, 15, 76, 82, 68, 16], ⟨areaIndex (2,6,7), true, (97573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [34, 57, 0, 72, 67, 62, 46], ⟨areaIndex (4,6,8), true, (1529/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [32, 55, 60, 22, 81, 13], ⟨areaIndex (0,5,7), true, (707/4000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [33, 56, 61, 23, 38, 37], ⟨areaIndex (2,3,7), false, (145949/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [34, 57, 62, 24, 9, 73, 69], ⟨areaIndex (2,1,7), true, (177413/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [34, 6, 62, 27, 10, 74], ⟨areaIndex (2,1,6), true, (182921/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,1,6), true, (182921/1000000)⟩, ⟨areaIndex (2,1,7), true, (177413/500000)⟩, ⟨areaIndex (2,3,7), false, (145949/250000)⟩, ⟨areaIndex (0,5,7), true, (707/4000)⟩, ⟨areaIndex (4,6,8), true, (1529/12500)⟩, ⟨areaIndex (2,6,7), true, (97573/1000000)⟩, ⟨areaIndex (4,6,7), true, (98791/1000000)⟩, ⟨areaIndex (4,1,6), true, (5917/15625)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [35, 7, 63, 28, 66, 60], ⟨areaIndex (5,1,6), true, (61061/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [9, 0, 64, 66, 86, 11], ⟨areaIndex (0,3,6), true, (5959/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [10, 1, 65, 67, 15, 71], ⟨areaIndex (3,4,6), true, (27341/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [11, 2, 66, 68, 38, 63], ⟨areaIndex (4,1,6), false, (622043/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [12, 3, 67, 69, 12], ⟨areaIndex (5,1,6), false, (499843/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [38, 23, 66, 68, 95, 94, 92], ⟨areaIndex (0,2,6), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 26, 12, 62, 75, 3], ⟨areaIndex (3,4,7), true, (130657/1000000)⟩⟩, ⟨.polynomial 23, [1, 87, 77], ⟨areaIndex (0,2,8), true, (304069/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,8), true, (304069/1000000)⟩, ⟨areaIndex (3,4,7), true, (130657/1000000)⟩, ⟨areaIndex (0,2,6), true, (118069/1000000)⟩, ⟨areaIndex (5,1,6), false, (499843/1000000)⟩, ⟨areaIndex (4,1,6), false, (622043/1000000)⟩, ⟨areaIndex (3,4,6), true, (27341/200000)⟩, ⟨areaIndex (0,3,6), true, (5959/62500)⟩, ⟨areaIndex (5,1,6), true, (61061/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [90, 11, 67], ⟨areaIndex (0,4,5), true, (1451/4000)⟩⟩, ⟨.polynomial 25, [86, 83, 6], ⟨areaIndex (2,3,4), true, (64541/200000)⟩⟩, ⟨.polynomial 26, [83, 11, 66], ⟨areaIndex (2,4,1), true, (270413/500000)⟩⟩, ⟨.polynomial 27, [85, 81, 15], ⟨areaIndex (2,4,8), true, (1927/6250)⟩⟩, ⟨.polynomial 28, [12, 82, 30], ⟨areaIndex (2,1,8), true, (411133/1000000)⟩⟩, ⟨.polynomial 0, [6, 77, 72], ⟨areaIndex (3,4,5), true, (316657/1000000)⟩⟩, ⟨.polynomial 29, [73, 20, 62], ⟨areaIndex (4,5,6), true, (284791/1000000)⟩⟩, ⟨.polynomial 30, [1, 78, 84, 80, 23], ⟨areaIndex (3,4,6), true, (34261/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,6), true, (34261/250000)⟩, ⟨areaIndex (4,5,6), true, (284791/1000000)⟩, ⟨areaIndex (3,4,5), true, (316657/1000000)⟩, ⟨areaIndex (2,1,8), true, (411133/1000000)⟩, ⟨areaIndex (2,4,8), true, (1927/6250)⟩, ⟨areaIndex (2,4,1), true, (270413/500000)⟩, ⟨areaIndex (2,3,4), true, (64541/200000)⟩, ⟨areaIndex (0,4,5), true, (1451/4000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 5, [101, 75, 7, 80, 52], ⟨areaIndex (0,5,7), true, (179541/1000000)⟩⟩, ⟨.polynomial 7, [106, 86, 33, 28, 55], ⟨areaIndex (0,3,1), true, (57483/250000)⟩⟩, ⟨.polynomial 31, [0, 72, 99, 87, 61], ⟨areaIndex (3,1,9), true, (1783/15625)⟩⟩, ⟨.polynomial 32, [88, 68, 0, 79, 27], ⟨areaIndex (4,1,9), true, (22931/200000)⟩⟩, ⟨.polynomial 9, [36, 84, 76, 105, 102, 86, 56], ⟨areaIndex (0,1,7), true, (38477/125000)⟩⟩, ⟨.polynomial 10, [28, 85, 27, 87, 77, 86, 57], ⟨areaIndex (1,6,7), true, (207991/1000000)⟩⟩, ⟨.polynomial 33, [36, 85, 7, 33, 96, 88, 57], ⟨areaIndex (2,5,6), true, (184711/1000000)⟩⟩, ⟨.polynomial 34, [112, 74, 10, 105, 15, 79, 65], ⟨areaIndex (2,4,7), true, (99819/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,4,7), true, (99819/1000000)⟩, ⟨areaIndex (2,5,6), true, (184711/1000000)⟩, ⟨areaIndex (1,6,7), true, (207991/1000000)⟩, ⟨areaIndex (0,1,7), true, (38477/125000)⟩, ⟨areaIndex (4,1,9), true, (22931/200000)⟩, ⟨areaIndex (3,1,9), true, (1783/15625)⟩, ⟨areaIndex (0,3,1), true, (57483/250000)⟩, ⟨areaIndex (0,5,7), true, (179541/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [90, 30, 87, 83, 89, 80, 19], ⟨areaIndex (3,4,7), true, (140343/1000000)⟩⟩, ⟨.polynomial 36, [15, 49, 14, 89, 36, 84, 60], ⟨areaIndex (2,5,7), true, (136853/1000000)⟩⟩, ⟨.polynomial 37, [95, 106, 42, 87, 8, 30, 72], ⟨areaIndex (1,6,8), true, (20569/125000)⟩⟩, ⟨.polynomial 13, [109, 10, 86], ⟨areaIndex (0,4,5), true, (365541/1000000)⟩⟩, ⟨.polynomial 14, [110, 7, 84], ⟨areaIndex (0,4,1), true, (61727/125000)⟩⟩, ⟨.polynomial 15, [106, 103, 13], ⟨areaIndex (2,3,4), true, (80761/250000)⟩⟩, ⟨.polynomial 38, [107, 7, 95], ⟨areaIndex (2,3,5), true, (370711/1000000)⟩⟩, ⟨.polynomial 16, [7, 5, 90], ⟨areaIndex (2,4,5), true, (41209/125000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,4,5), true, (41209/125000)⟩, ⟨areaIndex (2,3,5), true, (370711/1000000)⟩, ⟨areaIndex (2,3,4), true, (80761/250000)⟩, ⟨areaIndex (0,4,1), true, (61727/125000)⟩, ⟨areaIndex (0,4,5), true, (365541/1000000)⟩, ⟨areaIndex (1,6,8), true, (20569/125000)⟩, ⟨areaIndex (2,5,7), true, (136853/1000000)⟩, ⟨areaIndex (3,4,7), true, (140343/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [8, 33, 88], ⟨areaIndex (2,4,1), true, (109529/200000)⟩⟩, ⟨.polynomial 17, [8, 97, 92], ⟨areaIndex (3,4,5), true, (326343/1000000)⟩⟩, ⟨.polynomial 40, [90, 40, 12], ⟨areaIndex (4,1,6), true, (199891/500000)⟩⟩, ⟨.polynomial 19, [5], ⟨areaIndex (2,3,1), true, (80761/250000)⟩⟩, ⟨.polynomial 22, [2], ⟨areaIndex (3,5,1), false, (673657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [82, 98, 117, 35, 119, 12, 88], ⟨areaIndex (4,6,7), true, (50399/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [82, 97, 21, 120, 32, 112, 15], ⟨areaIndex (2,6,7), true, (54773/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [41, 101, 0, 116, 27, 106, 90], ⟨areaIndex (4,6,8), true, (1273/10000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,6,8), true, (1273/10000)⟩, ⟨areaIndex (2,6,7), true, (54773/500000)⟩, ⟨areaIndex (4,6,7), true, (50399/500000)⟩, ⟨areaIndex (3,5,1), false, (673657/1000000)⟩, ⟨areaIndex (2,3,1), true, (80761/250000)⟩, ⟨areaIndex (4,1,6), true, (199891/500000)⟩, ⟨areaIndex (3,4,5), true, (326343/1000000)⟩, ⟨areaIndex (2,4,1), true, (109529/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [76, 99, 104, 15, 125, 12], ⟨areaIndex (0,5,7), true, (180099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [77, 100, 105, 16, 10, 9], ⟨areaIndex (2,5,7), true, (17509/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [78, 101, 106, 17, 6, 9, 113], ⟨areaIndex (2,1,7), true, (374179/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [78, 8, 106, 27, 7, 10], ⟨areaIndex (2,1,6), true, (51363/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [79, 9, 107, 28, 110, 104], ⟨areaIndex (5,1,6), true, (257119/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [8, 0, 108, 110, 130, 27], ⟨areaIndex (0,3,6), true, (52799/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [9, 1, 109, 111, 15, 10], ⟨areaIndex (2,3,6), true, (47887/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [10, 2, 110, 112, 13, 116], ⟨areaIndex (3,4,6), true, (7043/50000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,4,6), true, (7043/50000)⟩, ⟨areaIndex (2,3,6), true, (47887/500000)⟩, ⟨areaIndex (0,3,6), true, (52799/500000)⟩, ⟨areaIndex (5,1,6), true, (257119/1000000)⟩, ⟨areaIndex (2,1,6), true, (51363/250000)⟩, ⟨areaIndex (2,1,7), true, (374179/1000000)⟩, ⟨areaIndex (2,5,7), true, (17509/125000)⟩, ⟨areaIndex (0,5,7), true, (180099/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [11, 3, 111, 113, 11], ⟨areaIndex (5,1,6), false, (487657/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [82, 22, 110, 112, 139, 138, 41], ⟨areaIndex (0,2,6), true, (15181/125000)⟩⟩, ⟨.polynomial 23, [0, 130, 120], ⟨areaIndex (0,2,8), true, (38431/125000)⟩⟩, ⟨.polynomial 24, [133, 10, 110], ⟨areaIndex (0,4,5), true, (366099/1000000)⟩⟩, ⟨.polynomial 25, [5, 126, 4], ⟨areaIndex (2,3,4), true, (164817/500000)⟩⟩, ⟨.polynomial 41, [6, 30, 118], ⟨areaIndex (2,3,5), true, (74697/200000)⟩⟩, ⟨.polynomial 42, [30, 12, 113], ⟨areaIndex (2,4,5), true, (332891/1000000)⟩⟩, ⟨.polynomial 26, [31, 12, 111], ⟨areaIndex (2,4,1), true, (283499/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,4,1), true, (283499/500000)⟩, ⟨areaIndex (2,4,5), true, (332891/1000000)⟩, ⟨areaIndex (2,3,5), true, (74697/200000)⟩, ⟨areaIndex (2,3,4), true, (164817/500000)⟩, ⟨areaIndex (0,4,5), true, (366099/1000000)⟩, ⟨areaIndex (0,2,8), true, (38431/125000)⟩, ⟨areaIndex (0,2,6), true, (15181/125000)⟩, ⟨areaIndex (5,1,6), false, (487657/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [130, 126, 16], ⟨areaIndex (2,4,8), true, (3133/10000)⟩⟩, ⟨.polynomial 28, [13, 127, 30], ⟨areaIndex (2,1,8), true, (115751/250000)⟩⟩, ⟨.polynomial 29, [117, 20, 106], ⟨areaIndex (4,5,6), true, (143399/500000)⟩⟩, ⟨.polynomial 43, [115, 21, 37], ⟨areaIndex (4,1,6), true, (401789/1000000)⟩⟩, ⟨.polynomial 44, [6, 123, 24, 125, 23], ⟨areaIndex (2,3,6), true, (96157/1000000)⟩⟩, ⟨.polynomial 5, [146, 120, 9, 125, 97], ⟨areaIndex (0,5,7), true, (180211/1000000)⟩⟩, ⟨.polynomial 7, [151, 131, 33, 26, 100], ⟨areaIndex (0,3,1), true, (255639/1000000)⟩⟩, ⟨.polynomial 31, [0, 43, 144, 132, 106], ⟨areaIndex (3,1,9), true, (124639/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,1,9), true, (124639/1000000)⟩, ⟨areaIndex (0,3,1), true, (255639/1000000)⟩, ⟨areaIndex (0,5,7), true, (180211/1000000)⟩, ⟨areaIndex (2,3,6), true, (96157/1000000)⟩, ⟨areaIndex (4,1,6), true, (401789/1000000)⟩, ⟨areaIndex (4,5,6), true, (143399/500000)⟩, ⟨areaIndex (2,1,8), true, (115751/250000)⟩, ⟨areaIndex (2,4,8), true, (3133/10000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 32, [133, 113, 0, 124, 27], ⟨areaIndex (4,1,9), true, (118659/1000000)⟩⟩, ⟨.polynomial 9, [36, 129, 121, 150, 147, 131, 101], ⟨areaIndex (0,1,7), true, (78187/250000)⟩⟩, ⟨.polynomial 10, [6, 130, 28, 132, 122, 131, 102], ⟨areaIndex (1,6,7), true, (5373/25000)⟩⟩, ⟨.polynomial 33, [12, 130, 8, 31, 141, 133, 102], ⟨areaIndex (2,5,6), true, (197789/1000000)⟩⟩, ⟨.polynomial 34, [157, 119, 10, 150, 17, 124, 110], ⟨areaIndex (2,4,7), true, (106643/1000000)⟩⟩, ⟨.polynomial 35, [135, 31, 132, 128, 134, 125, 20], ⟨areaIndex (3,4,7), true, (36513/250000)⟩⟩, ⟨.polynomial 36, [17, 94, 14, 134, 34, 129, 105], ⟨areaIndex (2,5,7), true, (28793/200000)⟩⟩, ⟨.polynomial 37, [140, 151, 42, 132, 8, 31, 117], ⟨areaIndex (1,6,8), true, (86327/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,6,8), true, (86327/500000)⟩, ⟨areaIndex (2,5,7), true, (28793/200000)⟩, ⟨areaIndex (3,4,7), true, (36513/250000)⟩, ⟨areaIndex (2,4,7), true, (106643/1000000)⟩, ⟨areaIndex (2,5,6), true, (197789/1000000)⟩, ⟨areaIndex (1,6,7), true, (5373/25000)⟩, ⟨areaIndex (0,1,7), true, (78187/250000)⟩, ⟨areaIndex (4,1,9), true, (118659/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [154, 10, 131], ⟨areaIndex (0,4,5), true, (366211/1000000)⟩⟩, ⟨.polynomial 14, [155, 7, 129], ⟨areaIndex (0,4,1), true, (124687/250000)⟩⟩, ⟨.polynomial 15, [13, 148, 26], ⟨areaIndex (2,3,4), true, (330017/1000000)⟩⟩, ⟨.polynomial 38, [14, 7, 140], ⟨areaIndex (2,3,5), true, (193473/500000)⟩⟩, ⟨.polynomial 16, [7, 5, 135], ⟨areaIndex (2,4,5), true, (42951/125000)⟩⟩, ⟨.polynomial 39, [8, 34, 133], ⟨areaIndex (2,4,1), true, (286911/500000)⟩⟩, ⟨.polynomial 17, [8, 142, 137], ⟨areaIndex (3,4,5), true, (83013/250000)⟩⟩, ⟨.polynomial 40, [135, 41, 12], ⟨areaIndex (4,1,6), true, (204359/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,1,6), true, (204359/500000)⟩, ⟨areaIndex (3,4,5), true, (83013/250000)⟩, ⟨areaIndex (2,4,1), true, (286911/500000)⟩, ⟨areaIndex (2,4,5), true, (42951/125000)⟩, ⟨areaIndex (2,3,5), true, (193473/500000)⟩, ⟨areaIndex (2,3,4), true, (330017/1000000)⟩, ⟨areaIndex (0,4,1), true, (124687/250000)⟩, ⟨areaIndex (0,4,5), true, (366211/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 19, [5], ⟨areaIndex (2,3,1), true, (330017/1000000)⟩⟩, ⟨.polynomial 22, [2], ⟨areaIndex (3,5,1), false, (166987/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [127, 143, 162, 36, 164, 12, 133], ⟨areaIndex (4,6,7), true, (101739/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [127, 142, 21, 165, 33, 157, 15], ⟨areaIndex (2,6,7), true, (55939/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [86, 146, 0, 23, 27, 151, 135], ⟨areaIndex (4,6,8), true, (64047/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [121, 144, 149, 15, 170, 12], ⟨areaIndex (0,5,7), true, (180233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [122, 145, 150, 16, 10, 9], ⟨areaIndex (2,5,7), true, (73053/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [123, 146, 151, 17, 6, 9, 158], ⟨areaIndex (2,1,7), true, (76611/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,1,7), true, (76611/200000)⟩, ⟨areaIndex (2,5,7), true, (73053/500000)⟩, ⟨areaIndex (0,5,7), true, (180233/1000000)⟩, ⟨areaIndex (4,6,8), true, (64047/500000)⟩, ⟨areaIndex (2,6,7), true, (55939/500000)⟩, ⟨areaIndex (4,6,7), true, (101739/1000000)⟩, ⟨areaIndex (3,5,1), false, (166987/250000)⟩, ⟨areaIndex (2,3,1), true, (330017/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [123, 8, 151, 40, 7, 10], ⟨areaIndex (2,1,6), true, (8591/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [124, 9, 152, 41, 155, 149], ⟨areaIndex (5,1,6), true, (262573/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [8, 0, 153, 155, 175, 27], ⟨areaIndex (0,3,6), true, (344/3125)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [9, 1, 154, 156, 15, 10], ⟨areaIndex (2,3,6), true, (6239/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [10, 2, 155, 157, 13, 161], ⟨areaIndex (3,4,6), true, (142859/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [11, 3, 156, 158, 11], ⟨areaIndex (5,1,6), false, (120487/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [127, 22, 155, 157, 184, 183, 43], ⟨areaIndex (0,2,6), true, (121903/1000000)⟩⟩, ⟨.polynomial 23, [0, 175, 165], ⟨areaIndex (0,2,8), true, (307903/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,2,8), true, (307903/1000000)⟩, ⟨areaIndex (0,2,6), true, (121903/1000000)⟩, ⟨areaIndex (5,1,6), false, (120487/250000)⟩, ⟨areaIndex (3,4,6), true, (142859/1000000)⟩, ⟨areaIndex (2,3,6), true, (6239/62500)⟩, ⟨areaIndex (0,3,6), true, (344/3125)⟩, ⟨areaIndex (5,1,6), true, (262573/1000000)⟩, ⟨areaIndex (2,1,6), true, (8591/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [178, 10, 155], ⟨areaIndex (0,4,5), true, (366233/1000000)⟩⟩, ⟨.polynomial 25, [5, 171, 4], ⟨areaIndex (2,3,4), true, (335683/1000000)⟩⟩, ⟨.polynomial 41, [6, 30, 163], ⟨areaIndex (2,3,5), true, (390613/1000000)⟩⟩, ⟨.polynomial 42, [30, 12, 158], ⟨areaIndex (2,4,5), true, (345749/1000000)⟩⟩, ⟨.polynomial 26, [31, 12, 156], ⟨areaIndex (2,4,1), true, (291349/500000)⟩⟩, ⟨.polynomial 27, [175, 171, 16], ⟨areaIndex (2,4,8), true, (157047/500000)⟩⟩, ⟨.polynomial 28, [13, 172, 30], ⟨areaIndex (2,1,8), true, (480429/1000000)⟩⟩, ⟨.polynomial 29, [162, 20, 151], ⟨areaIndex (4,5,6), true, (287739/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,5,6), true, (287739/1000000)⟩, ⟨areaIndex (2,1,8), true, (480429/1000000)⟩, ⟨areaIndex (2,4,8), true, (157047/500000)⟩, ⟨areaIndex (2,4,1), true, (291349/500000)⟩, ⟨areaIndex (2,4,5), true, (345749/1000000)⟩, ⟨areaIndex (2,3,5), true, (390613/1000000)⟩, ⟨areaIndex (2,3,4), true, (335683/1000000)⟩, ⟨areaIndex (0,4,5), true, (366233/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [160, 21, 37], ⟨areaIndex (4,1,6), true, (409659/1000000)⟩⟩, ⟨.polynomial 44, [6, 168, 24, 170, 23], ⟨areaIndex (2,3,6), true, (20067/200000)⟩⟩, ⟨.polynomial 45, [27, 41, 175, 164, 140], ⟨areaIndex (4,5,1), true, (1967/15625)⟩⟩, ⟨.polynomial 5, [192, 166, 10, 171, 143], ⟨areaIndex (0,5,7), true, (90119/500000)⟩⟩, ⟨.polynomial 6, [174, 167, 172, 1, 144], ⟨areaIndex (5,1,7), true, (13217/100000)⟩⟩, ⟨.polynomial 7, [198, 178, 35, 28, 147], ⟨areaIndex (0,3,1), true, (16339/62500)⟩⟩, ⟨.polynomial 31, [0, 45, 191, 179, 153], ⟨areaIndex (3,1,9), true, (12691/100000)⟩⟩, ⟨.polynomial 32, [180, 160, 0, 4, 29], ⟨areaIndex (4,1,9), true, (24109/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,1,9), true, (24109/200000)⟩, ⟨areaIndex (3,1,9), true, (12691/100000)⟩, ⟨areaIndex (0,3,1), true, (16339/62500)⟩, ⟨areaIndex (5,1,7), true, (13217/100000)⟩, ⟨areaIndex (0,5,7), true, (90119/500000)⟩, ⟨areaIndex (4,5,1), true, (1967/15625)⟩, ⟨areaIndex (2,3,6), true, (20067/200000)⟩, ⟨areaIndex (4,1,6), true, (409659/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 9, [38, 176, 168, 197, 194, 178, 148], ⟨areaIndex (0,1,7), true, (156867/500000)⟩⟩, ⟨.polynomial 10, [8, 177, 30, 179, 169, 178, 149], ⟨areaIndex (1,6,7), true, (27197/125000)⟩⟩, ⟨.polynomial 33, [14, 177, 10, 33, 188, 180, 149], ⟨areaIndex (2,5,6), true, (201789/1000000)⟩⟩, ⟨.polynomial 34, [204, 166, 12, 197, 19, 171, 157], ⟨areaIndex (2,4,7), true, (108851/1000000)⟩⟩, ⟨.polynomial 35, [182, 33, 179, 175, 181, 172, 22], ⟨areaIndex (3,4,7), true, (148827/1000000)⟩⟩, ⟨.polynomial 36, [19, 8, 16, 181, 36, 176, 152], ⟨areaIndex (2,5,7), true, (73731/500000)⟩⟩, ⟨.polynomial 37, [187, 198, 44, 179, 8, 33, 164], ⟨areaIndex (1,6,8), true, (174347/1000000)⟩⟩, ⟨.polynomial 13, [201, 11, 178], ⟨areaIndex (0,4,5), true, (183119/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,5), true, (183119/500000)⟩, ⟨areaIndex (1,6,8), true, (174347/1000000)⟩, ⟨areaIndex (2,5,7), true, (73731/500000)⟩, ⟨areaIndex (3,4,7), true, (148827/1000000)⟩, ⟨areaIndex (2,4,7), true, (108851/1000000)⟩, ⟨areaIndex (2,5,6), true, (201789/1000000)⟩, ⟨areaIndex (1,6,7), true, (27197/125000)⟩, ⟨areaIndex (0,1,7), true, (156867/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 14, [202, 7, 176], ⟨areaIndex (0,4,1), true, (249867/500000)⟩⟩, ⟨.polynomial 15, [15, 195, 28], ⟨areaIndex (2,3,4), true, (168097/500000)⟩⟩, ⟨.polynomial 38, [16, 7, 187], ⟨areaIndex (2,3,5), true, (98781/250000)⟩⟩, ⟨.polynomial 16, [7, 5, 182], ⟨areaIndex (2,4,5), true, (349313/1000000)⟩⟩, ⟨.polynomial 39, [8, 36, 180], ⟨areaIndex (2,4,1), true, (292453/500000)⟩⟩, ⟨.polynomial 17, [8, 189, 184], ⟨areaIndex (3,4,5), true, (334827/1000000)⟩⟩, ⟨.polynomial 40, [182, 43, 12], ⟨areaIndex (4,1,6), true, (82463/200000)⟩⟩, ⟨.polynomial 19, [5], ⟨areaIndex (2,3,1), true, (168097/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,3,1), true, (168097/500000)⟩, ⟨areaIndex (4,1,6), true, (82463/200000)⟩, ⟨areaIndex (3,4,5), true, (334827/1000000)⟩, ⟨areaIndex (2,4,1), true, (292453/500000)⟩, ⟨areaIndex (2,4,5), true, (349313/1000000)⟩, ⟨areaIndex (2,3,5), true, (98781/250000)⟩, ⟨areaIndex (2,3,4), true, (168097/500000)⟩, ⟨areaIndex (0,4,1), true, (249867/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 21, [21], ⟨areaIndex (3,4,1), false, (13658/15625)⟩⟩, ⟨.polynomial 22, [3], ⟨areaIndex (3,5,1), false, (665173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [175, 191, 210, 39, 212, 13, 181], ⟨areaIndex (4,6,7), true, (25549/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [175, 190, 23, 213, 36, 205, 16], ⟨areaIndex (2,6,7), true, (112509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [134, 194, 0, 26, 30, 199, 183], ⟨areaIndex (4,6,8), true, (6411/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [169, 192, 197, 16, 218, 13], ⟨areaIndex (0,5,7), true, (180239/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [170, 193, 198, 17, 11, 10], ⟨areaIndex (2,5,7), true, (74441/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [171, 194, 199, 18, 7, 10, 206], ⟨areaIndex (2,1,7), true, (194159/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,1,7), true, (194159/500000)⟩, ⟨areaIndex (2,5,7), true, (74441/500000)⟩, ⟨areaIndex (0,5,7), true, (180239/1000000)⟩, ⟨areaIndex (4,6,8), true, (6411/50000)⟩, ⟨areaIndex (2,6,7), true, (112509/1000000)⟩, ⟨areaIndex (4,6,7), true, (25549/250000)⟩, ⟨areaIndex (3,5,1), false, (665173/1000000)⟩, ⟨areaIndex (3,4,1), false, (13658/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [7, 9, 199, 43, 8, 11], ⟨areaIndex (2,1,6), true, (220811/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [8, 10, 200, 44, 203, 30], ⟨areaIndex (5,1,6), true, (16609/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [8, 0, 201, 203, 223, 28], ⟨areaIndex (0,3,6), true, (27837/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [9, 1, 202, 204, 16, 11], ⟨areaIndex (2,3,6), true, (102247/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [10, 2, 203, 205, 14, 209], ⟨areaIndex (3,4,6), true, (143843/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [11, 3, 204, 206, 11], ⟨areaIndex (5,1,6), false, (479173/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [175, 23, 203, 205, 232, 231, 46], ⟨areaIndex (0,2,6), true, (24393/200000)⟩⟩, ⟨.polynomial 23, [0, 223, 213], ⟨areaIndex (0,2,8), true, (61593/200000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,2,8), true, (61593/200000)⟩, ⟨areaIndex (0,2,6), true, (24393/200000)⟩, ⟨areaIndex (5,1,6), false, (479173/1000000)⟩, ⟨areaIndex (3,4,6), true, (143843/1000000)⟩, ⟨areaIndex (2,3,6), true, (102247/1000000)⟩, ⟨areaIndex (0,3,6), true, (27837/250000)⟩, ⟨areaIndex (5,1,6), true, (16609/62500)⟩, ⟨areaIndex (2,1,6), true, (220811/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 25, [4, 218, 3], ⟨areaIndex (2,3,4), true, (33909/100000)⟩⟩, ⟨.polynomial 41, [5, 30, 210], ⟨areaIndex (2,3,5), true, (99259/250000)⟩⟩, ⟨.polynomial 42, [30, 11, 205], ⟨areaIndex (2,4,5), true, (350733/1000000)⟩⟩, ⟨.polynomial 26, [31, 11, 203], ⟨areaIndex (2,4,1), true, (590169/1000000)⟩⟩, ⟨.polynomial 27, [222, 218, 15], ⟨areaIndex (2,4,8), true, (15711/50000)⟩⟩, ⟨.polynomial 28, [12, 219, 30], ⟨areaIndex (2,1,8), true, (244079/500000)⟩⟩, ⟨.polynomial 29, [209, 19, 198], ⟨areaIndex (4,5,6), true, (72049/250000)⟩⟩, ⟨.polynomial 43, [207, 20, 37], ⟨areaIndex (4,1,6), true, (103193/250000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,1,6), true, (103193/250000)⟩, ⟨areaIndex (4,5,6), true, (72049/250000)⟩, ⟨areaIndex (2,1,8), true, (244079/500000)⟩, ⟨areaIndex (2,4,8), true, (15711/50000)⟩, ⟨areaIndex (2,4,1), true, (590169/1000000)⟩, ⟨areaIndex (2,4,5), true, (350733/1000000)⟩, ⟨areaIndex (2,3,5), true, (99259/250000)⟩, ⟨areaIndex (2,3,4), true, (33909/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 44, [6, 215, 24, 217, 22], ⟨areaIndex (2,3,6), true, (20503/200000)⟩⟩, ⟨.polynomial 45, [27, 41, 222, 211, 187], ⟨areaIndex (4,5,1), true, (31763/250000)⟩⟩, ⟨.polynomial 6, [220, 213, 218, 0, 190], ⟨areaIndex (5,1,7), true, (132403/1000000)⟩⟩, ⟨.polynomial 7, [244, 224, 34, 27, 193], ⟨areaIndex (0,3,1), true, (265317/1000000)⟩⟩, ⟨.polynomial 31, [0, 44, 237, 225, 199], ⟨areaIndex (3,1,9), true, (32047/250000)⟩⟩, ⟨.polynomial 32, [226, 206, 0, 3, 27], ⟨areaIndex (4,1,9), true, (24303/200000)⟩⟩, ⟨.polynomial 9, [37, 222, 214, 243, 240, 224, 194], ⟨areaIndex (0,1,7), true, (313931/1000000)⟩⟩, ⟨.polynomial 10, [7, 223, 28, 225, 215, 224, 195], ⟨areaIndex (1,6,7), true, (8749/40000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,6,7), true, (8749/40000)⟩, ⟨areaIndex (0,1,7), true, (313931/1000000)⟩, ⟨areaIndex (4,1,9), true, (24303/200000)⟩, ⟨areaIndex (3,1,9), true, (32047/250000)⟩, ⟨areaIndex (0,3,1), true, (265317/1000000)⟩, ⟨areaIndex (5,1,7), true, (132403/1000000)⟩, ⟨areaIndex (4,5,1), true, (31763/250000)⟩, ⟨areaIndex (2,3,6), true, (20503/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 46, [230, 4, 240, 32, 16, 223, 193], ⟨areaIndex (0,2,6), true, (122581/1000000)⟩⟩, ⟨.polynomial 33, [14, 224, 10, 33, 235, 227, 32], ⟨areaIndex (2,5,6), true, (102539/500000)⟩⟩, ⟨.polynomial 34, [251, 213, 12, 244, 18, 218, 204], ⟨areaIndex (2,4,7), true, (109813/1000000)⟩⟩, ⟨.polynomial 35, [229, 32, 226, 222, 228, 219, 21], ⟨areaIndex (3,4,7), true, (150199/1000000)⟩⟩, ⟨.polynomial 36, [19, 9, 16, 228, 36, 223, 35], ⟨areaIndex (2,5,7), true, (149921/1000000)⟩⟩, ⟨.polynomial 37, [234, 245, 44, 226, 9, 32, 211], ⟨areaIndex (1,6,8), true, (1751/10000)⟩⟩, ⟨.polynomial 47, [5, 246, 236], ⟨areaIndex (0,2,8), true, (308581/1000000)⟩⟩, ⟨.polynomial 14, [249, 8, 223], ⟨areaIndex (0,4,1), true, (499931/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,4,1), true, (499931/1000000)⟩, ⟨areaIndex (0,2,8), true, (308581/1000000)⟩, ⟨areaIndex (1,6,8), true, (1751/10000)⟩, ⟨areaIndex (2,5,7), true, (149921/1000000)⟩, ⟨areaIndex (3,4,7), true, (150199/1000000)⟩, ⟨areaIndex (2,4,7), true, (109813/1000000)⟩, ⟨areaIndex (2,5,6), true, (102539/500000)⟩, ⟨areaIndex (0,2,6), true, (122581/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [15, 242, 27], ⟨areaIndex (2,3,4), true, (169679/500000)⟩⟩, ⟨.polynomial 38, [16, 7, 234], ⟨areaIndex (2,3,5), true, (400593/1000000)⟩⟩, ⟨.polynomial 16, [7, 5, 229], ⟨areaIndex (2,4,5), true, (176367/500000)⟩⟩, ⟨.polynomial 39, [8, 35, 227], ⟨areaIndex (2,4,1), true, (591131/1000000)⟩⟩, ⟨.polynomial 17, [8, 236, 231], ⟨areaIndex (3,4,5), true, (336199/1000000)⟩⟩, ⟨.polynomial 40, [229, 42, 13], ⟨areaIndex (4,1,6), true, (413921/1000000)⟩⟩, ⟨.polynomial 19, [5], ⟨areaIndex (2,3,1), true, (169679/500000)⟩⟩, ⟨.polynomial 21, [21], ⟨areaIndex (3,4,1), false, (218237/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,4,1), false, (218237/250000)⟩, ⟨areaIndex (2,3,1), true, (169679/500000)⟩, ⟨areaIndex (4,1,6), true, (413921/1000000)⟩, ⟨areaIndex (3,4,5), true, (336199/1000000)⟩, ⟨areaIndex (2,4,1), true, (591131/1000000)⟩, ⟨areaIndex (2,4,5), true, (176367/500000)⟩, ⟨areaIndex (2,3,5), true, (400593/1000000)⟩, ⟨areaIndex (2,3,4), true, (169679/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 22, [3], ⟨areaIndex (3,5,1), false, (663801/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [222, 238, 257, 38, 259, 13, 228], ⟨areaIndex (4,6,7), true, (51211/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [222, 237, 44, 260, 17, 252, 16], ⟨areaIndex (2,6,7), true, (113071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [181, 241, 0, 26, 30, 246, 230], ⟨areaIndex (4,6,8), true, (1603/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [216, 239, 244, 16, 10, 9], ⟨areaIndex (2,5,7), true, (7533/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [217, 240, 245, 17, 6, 9, 252], ⟨areaIndex (2,1,7), true, (195547/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [6, 8, 245, 41, 7, 10], ⟨areaIndex (2,1,6), true, (13993/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [7, 9, 246, 42, 249, 29], ⟨areaIndex (5,1,6), true, (133603/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (5,1,6), true, (133603/500000)⟩, ⟨areaIndex (2,1,6), true, (13993/62500)⟩, ⟨areaIndex (2,1,7), true, (195547/500000)⟩, ⟨areaIndex (2,5,7), true, (7533/50000)⟩, ⟨areaIndex (4,6,8), true, (1603/12500)⟩, ⟨areaIndex (2,6,7), true, (113071/1000000)⟩, ⟨areaIndex (4,6,7), true, (51211/500000)⟩, ⟨areaIndex (3,5,1), false, (663801/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [7, 0, 247, 249, 269, 28], ⟨areaIndex (0,3,6), true, (28031/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [8, 1, 248, 250, 15, 10], ⟨areaIndex (2,3,6), true, (25917/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [9, 2, 249, 251, 13, 255], ⟨areaIndex (3,4,6), true, (144333/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [10, 3, 250, 252, 10], ⟨areaIndex (5,1,6), false, (477801/1000000)⟩⟩, ⟨.polynomial 41, [2, 26, 253], ⟨areaIndex (2,3,5), true, (200873/500000)⟩⟩, ⟨.polynomial 48, [3, 10, 251], ⟨areaIndex (2,3,7), true, (309739/1000000)⟩⟩, ⟨.polynomial 42, [27, 9, 249], ⟨areaIndex (2,4,5), true, (353473/1000000)⟩⟩, ⟨.polynomial 26, [28, 9, 247], ⟨areaIndex (2,4,1), true, (593907/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,4,1), true, (593907/1000000)⟩, ⟨areaIndex (2,4,5), true, (353473/1000000)⟩, ⟨areaIndex (2,3,7), true, (309739/1000000)⟩, ⟨areaIndex (2,3,5), true, (200873/500000)⟩, ⟨areaIndex (5,1,6), false, (477801/1000000)⟩, ⟨areaIndex (3,4,6), true, (144333/1000000)⟩, ⟨areaIndex (2,3,6), true, (25917/250000)⟩, ⟨areaIndex (0,3,6), true, (28031/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 27, [266, 262, 12], ⟨areaIndex (2,4,8), true, (982/3125)⟩⟩, ⟨.polynomial 28, [10, 263, 27], ⟨areaIndex (2,1,8), true, (122997/250000)⟩⟩, ⟨.polynomial 29, [253, 16, 242], ⟨areaIndex (4,5,6), true, (144211/500000)⟩⟩, ⟨.polynomial 43, [251, 17, 35], ⟨areaIndex (4,1,6), true, (414147/1000000)⟩⟩, ⟨.polynomial 44, [7, 259, 21, 261, 19], ⟨areaIndex (2,3,6), true, (10383/100000)⟩⟩, ⟨.polynomial 45, [24, 39, 266, 255, 231], ⟨areaIndex (4,5,1), true, (127647/1000000)⟩⟩, ⟨.polynomial 7, [287, 267, 30, 23, 236], ⟨areaIndex (0,3,1), true, (133599/500000)⟩⟩, ⟨.polynomial 31, [0, 41, 280, 268, 242], ⟨areaIndex (3,1,9), true, (64417/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,1,9), true, (64417/500000)⟩, ⟨areaIndex (0,3,1), true, (133599/500000)⟩, ⟨areaIndex (4,5,1), true, (127647/1000000)⟩, ⟨areaIndex (2,3,6), true, (10383/100000)⟩, ⟨areaIndex (4,1,6), true, (414147/1000000)⟩, ⟨areaIndex (4,5,6), true, (144211/500000)⟩, ⟨areaIndex (2,1,8), true, (122997/250000)⟩, ⟨areaIndex (2,4,8), true, (982/3125)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [269, 249, 0, 2, 23], ⟨areaIndex (4,1,9), true, (24401/200000)⟩⟩, ⟨.polynomial 9, [33, 265, 257, 286, 283, 267, 237], ⟨areaIndex (0,1,7), true, (313971/1000000)⟩⟩, ⟨.polynomial 10, [6, 266, 24, 268, 258, 267, 238], ⟨areaIndex (1,6,7), true, (10963/50000)⟩⟩, ⟨.polynomial 46, [273, 4, 283, 28, 36, 266, 236], ⟨areaIndex (0,2,6), true, (7709/62500)⟩⟩, ⟨.polynomial 33, [13, 267, 9, 29, 278, 270, 28], ⟨areaIndex (2,5,6), true, (25847/125000)⟩⟩, ⟨.polynomial 11, [16, 261, 269, 13, 15, 7, 29], ⟨areaIndex (2,5,7), true, (37841/250000)⟩⟩, ⟨.polynomial 34, [295, 257, 12, 288, 39, 262, 248], ⟨areaIndex (2,4,7), true, (55181/500000)⟩⟩, ⟨.polynomial 35, [273, 29, 270, 266, 272, 263, 19], ⟨areaIndex (3,4,7), true, (150883/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,4,7), true, (150883/1000000)⟩, ⟨areaIndex (2,4,7), true, (55181/500000)⟩, ⟨areaIndex (2,5,7), true, (37841/250000)⟩, ⟨areaIndex (2,5,6), true, (25847/125000)⟩, ⟨areaIndex (0,2,6), true, (7709/62500)⟩, ⟨areaIndex (1,6,7), true, (10963/50000)⟩, ⟨areaIndex (0,1,7), true, (313971/1000000)⟩, ⟨areaIndex (4,1,9), true, (24401/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 37, [277, 288, 40, 269, 9, 28, 254], ⟨areaIndex (1,6,8), true, (8771/50000)⟩⟩, ⟨.polynomial 47, [5, 289, 279], ⟨areaIndex (0,2,8), true, (9667/31250)⟩⟩, ⟨.polynomial 14, [292, 8, 266], ⟨areaIndex (0,4,1), true, (499971/1000000)⟩⟩, ⟨.polynomial 15, [14, 285, 24], ⟨areaIndex (2,3,4), true, (341163/1000000)⟩⟩, ⟨.polynomial 38, [15, 7, 277], ⟨areaIndex (2,3,5), true, (201803/500000)⟩⟩, ⟨.polynomial 16, [6, 7, 272], ⟨areaIndex (2,4,5), true, (177363/500000)⟩⟩, ⟨.polynomial 39, [7, 32, 270], ⟨areaIndex (2,4,1), true, (74307/125000)⟩⟩, ⟨.polynomial 17, [7, 279, 274], ⟨areaIndex (3,4,5), true, (336883/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,4,5), true, (336883/1000000)⟩, ⟨areaIndex (2,4,1), true, (74307/125000)⟩, ⟨areaIndex (2,4,5), true, (177363/500000)⟩, ⟨areaIndex (2,3,5), true, (201803/500000)⟩, ⟨areaIndex (2,3,4), true, (341163/1000000)⟩, ⟨areaIndex (0,4,1), true, (499971/1000000)⟩, ⟨areaIndex (0,2,8), true, (9667/31250)⟩, ⟨areaIndex (1,6,8), true, (8771/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [272, 38, 13], ⟨areaIndex (4,1,6), true, (207341/500000)⟩⟩, ⟨.polynomial 19, [5], ⟨areaIndex (2,3,1), true, (341163/1000000)⟩⟩, ⟨.polynomial 21, [20], ⟨areaIndex (3,4,1), false, (872353/1000000)⟩⟩, ⟨.polynomial 22, [3], ⟨areaIndex (3,5,1), false, (663117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [265, 281, 300, 35, 302, 12, 271], ⟨areaIndex (4,6,7), true, (20507/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [265, 280, 87, 303, 17, 295, 16], ⟨areaIndex (2,6,7), true, (5671/50000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [224, 284, 0, 25, 29, 289, 273], ⟨areaIndex (4,6,8), true, (32061/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [259, 282, 287, 15, 10, 9], ⟨areaIndex (2,5,7), true, (151661/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,5,7), true, (151661/1000000)⟩, ⟨areaIndex (4,6,8), true, (32061/250000)⟩, ⟨areaIndex (2,6,7), true, (5671/50000)⟩, ⟨areaIndex (4,6,7), true, (20507/200000)⟩, ⟨areaIndex (3,5,1), false, (663117/1000000)⟩, ⟨areaIndex (3,4,1), false, (872353/1000000)⟩, ⟨areaIndex (2,3,1), true, (341163/1000000)⟩, ⟨areaIndex (4,1,6), true, (207341/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [260, 283, 288, 16, 6, 9, 295], ⟨areaIndex (2,1,7), true, (24539/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [6, 8, 288, 38, 7, 10], ⟨areaIndex (2,1,6), true, (225549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [7, 9, 289, 39, 292, 28], ⟨areaIndex (5,1,6), true, (267919/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [7, 0, 290, 292, 312, 28], ⟨areaIndex (0,3,6), true, (112503/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [8, 1, 291, 293, 15, 10], ⟨areaIndex (2,3,6), true, (104451/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [9, 2, 292, 294, 13, 298], ⟨areaIndex (3,4,6), true, (144577/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [10, 3, 293, 295, 10], ⟨areaIndex (5,1,6), false, (477117/1000000)⟩⟩, ⟨.polynomial 41, [2, 26, 296], ⟨areaIndex (2,3,5), true, (404227/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,3,5), true, (404227/1000000)⟩, ⟨areaIndex (5,1,6), false, (477117/1000000)⟩, ⟨areaIndex (3,4,6), true, (144577/1000000)⟩, ⟨areaIndex (2,3,6), true, (104451/1000000)⟩, ⟨areaIndex (0,3,6), true, (112503/1000000)⟩, ⟨areaIndex (5,1,6), true, (267919/1000000)⟩, ⟨areaIndex (2,1,6), true, (225549/1000000)⟩, ⟨areaIndex (2,1,7), true, (24539/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 48, [3, 10, 294], ⟨areaIndex (2,3,7), true, (310871/1000000)⟩⟩, ⟨.polynomial 42, [26, 9, 292], ⟨areaIndex (2,4,5), true, (355023/1000000)⟩⟩, ⟨.polynomial 26, [27, 9, 290], ⟨areaIndex (2,4,1), true, (297993/500000)⟩⟩, ⟨.polynomial 27, [309, 305, 12], ⟨areaIndex (2,4,8), true, (78561/250000)⟩⟩, ⟨.polynomial 28, [10, 306, 27], ⟨areaIndex (2,1,8), true, (493969/1000000)⟩⟩, ⟨.polynomial 29, [296, 16, 285], ⟨areaIndex (4,5,6), true, (57707/200000)⟩⟩, ⟨.polynomial 43, [294, 17, 35], ⟨areaIndex (4,1,6), true, (82959/200000)⟩⟩, ⟨.polynomial 44, [7, 302, 21, 304, 19], ⟨areaIndex (2,3,6), true, (52269/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,3,6), true, (52269/500000)⟩, ⟨areaIndex (4,1,6), true, (82959/200000)⟩, ⟨areaIndex (4,5,6), true, (57707/200000)⟩, ⟨areaIndex (2,1,8), true, (493969/1000000)⟩, ⟨areaIndex (2,4,8), true, (78561/250000)⟩, ⟨areaIndex (2,4,1), true, (297993/500000)⟩, ⟨areaIndex (2,4,5), true, (355023/1000000)⟩, ⟨areaIndex (2,3,7), true, (310871/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [24, 39, 309, 298, 274], ⟨areaIndex (4,5,1), true, (31987/250000)⟩⟩, ⟨.polynomial 7, [330, 310, 30, 23, 279], ⟨areaIndex (0,3,1), true, (268243/1000000)⟩⟩, ⟨.polynomial 31, [0, 41, 323, 311, 285], ⟨areaIndex (3,1,9), true, (129177/1000000)⟩⟩, ⟨.polynomial 32, [312, 292, 0, 2, 23], ⟨areaIndex (4,1,9), true, (24451/200000)⟩⟩, ⟨.polynomial 9, [33, 308, 300, 329, 326, 310, 280], ⟨areaIndex (0,1,7), true, (313979/1000000)⟩⟩, ⟨.polynomial 10, [6, 309, 24, 311, 301, 310, 281], ⟨areaIndex (1,6,7), true, (219519/1000000)⟩⟩, ⟨.polynomial 46, [316, 4, 326, 28, 36, 309, 279], ⟨areaIndex (0,2,6), true, (123831/1000000)⟩⟩, ⟨.polynomial 33, [13, 310, 9, 29, 321, 313, 28], ⟨areaIndex (2,5,6), true, (207723/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,5,6), true, (207723/1000000)⟩, ⟨areaIndex (0,2,6), true, (123831/1000000)⟩, ⟨areaIndex (1,6,7), true, (219519/1000000)⟩, ⟨areaIndex (0,1,7), true, (313979/1000000)⟩, ⟨areaIndex (4,1,9), true, (24451/200000)⟩, ⟨areaIndex (3,1,9), true, (129177/1000000)⟩, ⟨areaIndex (0,3,1), true, (268243/1000000)⟩, ⟨areaIndex (4,5,1), true, (31987/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 11, [16, 304, 312, 13, 15, 7, 29], ⟨areaIndex (2,5,7), true, (76113/500000)⟩⟩, ⟨.polynomial 34, [338, 300, 12, 331, 39, 305, 291], ⟨areaIndex (2,4,7), true, (110701/1000000)⟩⟩, ⟨.polynomial 35, [316, 29, 313, 309, 315, 306, 19], ⟨areaIndex (3,4,7), true, (75613/500000)⟩⟩, ⟨.polynomial 37, [320, 331, 40, 312, 9, 28, 297], ⟨areaIndex (1,6,8), true, (175587/1000000)⟩⟩, ⟨.polynomial 47, [5, 332, 322], ⟨areaIndex (0,2,8), true, (309831/1000000)⟩⟩, ⟨.polynomial 14, [335, 8, 309], ⟨areaIndex (0,4,1), true, (499979/1000000)⟩⟩, ⟨.polynomial 15, [14, 328, 24], ⟨areaIndex (2,3,4), true, (68423/200000)⟩⟩, ⟨.polynomial 38, [15, 7, 320], ⟨areaIndex (2,3,5), true, (405261/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,3,5), true, (405261/1000000)⟩, ⟨areaIndex (2,3,4), true, (68423/200000)⟩, ⟨areaIndex (0,4,1), true, (499979/1000000)⟩, ⟨areaIndex (0,2,8), true, (309831/1000000)⟩, ⟨areaIndex (1,6,8), true, (175587/1000000)⟩, ⟨areaIndex (3,4,7), true, (75613/500000)⟩, ⟨areaIndex (2,4,7), true, (110701/1000000)⟩, ⟨areaIndex (2,5,7), true, (76113/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 16, [6, 7, 315], ⟨areaIndex (2,4,5), true, (355927/1000000)⟩⟩, ⟨.polynomial 39, [7, 32, 313], ⟨areaIndex (2,4,1), true, (23853/40000)⟩⟩, ⟨.polynomial 17, [7, 322, 317], ⟨areaIndex (3,4,5), true, (168613/500000)⟩⟩, ⟨.polynomial 40, [315, 38, 13], ⟨areaIndex (4,1,6), true, (207527/500000)⟩⟩, ⟨.polynomial 19, [5], ⟨areaIndex (2,3,1), true, (68423/200000)⟩⟩, ⟨.polynomial 21, [20], ⟨areaIndex (3,4,1), false, (218013/250000)⟩⟩, ⟨.polynomial 22, [3], ⟨areaIndex (3,5,1), false, (331387/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [308, 324, 343, 35, 345, 12, 314], ⟨areaIndex (4,6,7), true, (102591/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (4,6,7), true, (102591/1000000)⟩, ⟨areaIndex (3,5,1), false, (331387/500000)⟩, ⟨areaIndex (3,4,1), false, (218013/250000)⟩, ⟨areaIndex (2,3,1), true, (68423/200000)⟩, ⟨areaIndex (4,1,6), true, (207527/500000)⟩, ⟨areaIndex (3,4,5), true, (168613/500000)⟩, ⟨areaIndex (2,4,1), true, (23853/40000)⟩, ⟨areaIndex (2,4,5), true, (355927/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [308, 323, 130, 346, 17, 338, 16], ⟨areaIndex (2,6,7), true, (113623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [301, 324, 329, 14, 9, 8], ⟨areaIndex (2,5,7), true, (152233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [302, 325, 330, 15, 5, 8, 337], ⟨areaIndex (2,1,7), true, (98363/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [5, 7, 330, 37, 6, 9], ⟨areaIndex (2,1,6), true, (9057/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [6, 8, 331, 38, 334, 27], ⟨areaIndex (5,1,6), true, (16767/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [6, 0, 332, 334, 354, 27], ⟨areaIndex (0,3,6), true, (28177/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [7, 1, 333, 335, 14, 9], ⟨areaIndex (2,3,6), true, (104871/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [8, 2, 334, 336, 12, 340], ⟨areaIndex (3,4,6), true, (1447/10000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,4,6), true, (1447/10000)⟩, ⟨areaIndex (2,3,6), true, (104871/1000000)⟩, ⟨areaIndex (0,3,6), true, (28177/250000)⟩, ⟨areaIndex (5,1,6), true, (16767/62500)⟩, ⟨areaIndex (2,1,6), true, (9057/40000)⟩, ⟨areaIndex (2,1,7), true, (98363/250000)⟩, ⟨areaIndex (2,5,7), true, (152233/1000000)⟩, ⟨areaIndex (2,6,7), true, (113623/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [9, 3, 335, 337, 9], ⟨areaIndex (5,1,6), false, (238387/500000)⟩⟩, ⟨.polynomial 41, [2, 25, 338], ⟨areaIndex (2,3,5), true, (202797/500000)⟩⟩, ⟨.polynomial 48, [3, 9, 336], ⟨areaIndex (2,3,7), true, (155747/500000)⟩⟩, ⟨.polynomial 42, [25, 9, 334], ⟨areaIndex (2,4,5), true, (177967/500000)⟩⟩, ⟨.polynomial 26, [26, 9, 332], ⟨areaIndex (2,4,1), true, (597153/1000000)⟩⟩, ⟨.polynomial 28, [9, 347, 25], ⟨areaIndex (2,1,8), true, (123753/250000)⟩⟩, ⟨.polynomial 29, [337, 14, 326], ⟨areaIndex (4,5,6), true, (288591/1000000)⟩⟩, ⟨.polynomial 43, [335, 15, 33], ⟨areaIndex (4,1,6), true, (41511/100000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (4,1,6), true, (41511/100000)⟩, ⟨areaIndex (4,5,6), true, (288591/1000000)⟩, ⟨areaIndex (2,1,8), true, (123753/250000)⟩, ⟨areaIndex (2,4,1), true, (597153/1000000)⟩, ⟨areaIndex (2,4,5), true, (177967/500000)⟩, ⟨areaIndex (2,3,7), true, (155747/500000)⟩, ⟨areaIndex (2,3,5), true, (202797/500000)⟩, ⟨areaIndex (5,1,6), false, (238387/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 44, [6, 343, 19, 345, 17], ⟨areaIndex (2,3,6), true, (52459/500000)⟩⟩, ⟨.polynomial 45, [22, 37, 350, 339, 315], ⟨areaIndex (4,5,1), true, (1281/10000)⟩⟩, ⟨.polynomial 7, [371, 351, 28, 21, 320], ⟨areaIndex (0,3,1), true, (268789/1000000)⟩⟩, ⟨.polynomial 31, [0, 39, 364, 352, 326], ⟨areaIndex (3,1,9), true, (25871/200000)⟩⟩, ⟨.polynomial 32, [353, 333, 0, 2, 21], ⟨areaIndex (4,1,9), true, (122383/1000000)⟩⟩, ⟨.polynomial 9, [31, 349, 341, 370, 367, 351, 321], ⟨areaIndex (0,1,7), true, (15699/50000)⟩⟩, ⟨.polynomial 10, [6, 350, 22, 352, 342, 351, 322], ⟨areaIndex (1,6,7), true, (219647/1000000)⟩⟩, ⟨.polynomial 46, [357, 4, 367, 26, 34, 350, 320], ⟨areaIndex (0,2,6), true, (124099/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,2,6), true, (124099/1000000)⟩, ⟨areaIndex (1,6,7), true, (219647/1000000)⟩, ⟨areaIndex (0,1,7), true, (15699/50000)⟩, ⟨areaIndex (4,1,9), true, (122383/1000000)⟩, ⟨areaIndex (3,1,9), true, (25871/200000)⟩, ⟨areaIndex (0,3,1), true, (268789/1000000)⟩, ⟨areaIndex (4,5,1), true, (1281/10000)⟩, ⟨areaIndex (2,3,6), true, (52459/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 33, [12, 351, 9, 27, 362, 354, 26], ⟨areaIndex (2,5,6), true, (208229/1000000)⟩⟩, ⟨.polynomial 11, [15, 345, 353, 12, 14, 7, 27], ⟨areaIndex (2,5,7), true, (76347/500000)⟩⟩, ⟨.polynomial 34, [379, 341, 12, 372, 37, 346, 332], ⟨areaIndex (2,4,7), true, (11089/100000)⟩⟩, ⟨.polynomial 35, [357, 27, 354, 350, 356, 347, 18], ⟨areaIndex (3,4,7), true, (75699/500000)⟩⟩, ⟨.polynomial 37, [361, 372, 38, 353, 9, 69, 338], ⟨areaIndex (1,6,8), true, (175673/1000000)⟩⟩, ⟨.polynomial 47, [5, 373, 363], ⟨areaIndex (0,2,8), true, (310099/1000000)⟩⟩, ⟨.polynomial 14, [376, 8, 350], ⟨areaIndex (0,4,1), true, (24999/50000)⟩⟩, ⟨.polynomial 15, [14, 369, 23], ⟨areaIndex (2,3,4), true, (171309/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,3,4), true, (171309/500000)⟩, ⟨areaIndex (0,4,1), true, (24999/50000)⟩, ⟨areaIndex (0,2,8), true, (310099/1000000)⟩, ⟨areaIndex (1,6,8), true, (175673/1000000)⟩, ⟨areaIndex (3,4,7), true, (75699/500000)⟩, ⟨areaIndex (2,4,7), true, (11089/100000)⟩, ⟨areaIndex (2,5,7), true, (76347/500000)⟩, ⟨areaIndex (2,5,6), true, (208229/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [15, 7, 361], ⟨areaIndex (2,3,5), true, (406147/1000000)⟩⟩, ⟨.polynomial 16, [6, 7, 356], ⟨areaIndex (2,4,5), true, (44573/125000)⟩⟩, ⟨.polynomial 39, [7, 31, 354], ⟨areaIndex (2,4,1), true, (298671/500000)⟩⟩, ⟨.polynomial 17, [7, 363, 358], ⟨areaIndex (3,4,5), true, (168699/500000)⟩⟩, ⟨.polynomial 40, [356, 36, 13], ⟨areaIndex (4,1,6), true, (207619/500000)⟩⟩, ⟨.polynomial 19, [5], ⟨areaIndex (2,3,1), true, (171309/500000)⟩⟩, ⟨.polynomial 21, [20], ⟨areaIndex (3,4,1), false, (8719/10000)⟩⟩, ⟨.polynomial 22, [3], ⟨areaIndex (3,5,1), false, (331301/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,5,1), false, (331301/500000)⟩, ⟨areaIndex (3,4,1), false, (8719/10000)⟩, ⟨areaIndex (2,3,1), true, (171309/500000)⟩, ⟨areaIndex (4,1,6), true, (207619/500000)⟩, ⟨areaIndex (3,4,5), true, (168699/500000)⟩, ⟨areaIndex (2,4,1), true, (298671/500000)⟩, ⟨areaIndex (2,4,5), true, (44573/125000)⟩, ⟨areaIndex (2,3,5), true, (406147/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [349, 365, 384, 34, 386, 12, 355], ⟨areaIndex (4,6,7), true, (102619/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [349, 364, 171, 387, 17, 379, 16], ⟨areaIndex (2,6,7), true, (113733/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [342, 365, 370, 14, 4, 7, 377], ⟨areaIndex (2,1,7), true, (196947/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [4, 6, 370, 35, 5, 8], ⟨areaIndex (2,1,6), true, (56721/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [5, 7, 371, 36, 374, 26], ⟨areaIndex (5,1,6), true, (8389/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [5, 0, 372, 374, 394, 26], ⟨areaIndex (0,3,6), true, (56407/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [6, 1, 373, 375, 13, 8], ⟨areaIndex (2,3,6), true, (105093/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [7, 2, 374, 376, 11, 380], ⟨areaIndex (3,4,6), true, (72381/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,4,6), true, (72381/500000)⟩, ⟨areaIndex (2,3,6), true, (105093/1000000)⟩, ⟨areaIndex (0,3,6), true, (56407/500000)⟩, ⟨areaIndex (5,1,6), true, (8389/31250)⟩, ⟨areaIndex (2,1,6), true, (56721/250000)⟩, ⟨areaIndex (2,1,7), true, (196947/500000)⟩, ⟨areaIndex (2,6,7), true, (113733/1000000)⟩, ⟨areaIndex (4,6,7), true, (102619/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [8, 3, 375, 377, 8], ⟨areaIndex (5,1,6), false, (238301/500000)⟩⟩, ⟨.polynomial 41, [2, 24, 378], ⟨areaIndex (2,3,5), true, (203161/500000)⟩⟩, ⟨.polynomial 48, [3, 8, 376], ⟨areaIndex (2,3,7), true, (155913/500000)⟩⟩, ⟨.polynomial 26, [24, 8, 371], ⟨areaIndex (2,4,1), true, (74723/125000)⟩⟩, ⟨.polynomial 28, [8, 386, 23], ⟨areaIndex (2,1,8), true, (495557/1000000)⟩⟩, ⟨.polynomial 29, [376, 12, 365], ⟨areaIndex (4,5,6), true, (288619/1000000)⟩⟩, ⟨.polynomial 43, [374, 13, 31], ⟨areaIndex (4,1,6), true, (207633/500000)⟩⟩, ⟨.polynomial 44, [5, 382, 17, 384, 15], ⟨areaIndex (2,3,6), true, (52559/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,3,6), true, (52559/500000)⟩, ⟨areaIndex (4,1,6), true, (207633/500000)⟩, ⟨areaIndex (4,5,6), true, (288619/1000000)⟩, ⟨areaIndex (2,1,8), true, (495557/1000000)⟩, ⟨areaIndex (2,4,1), true, (74723/125000)⟩, ⟨areaIndex (2,3,7), true, (155913/500000)⟩, ⟨areaIndex (2,3,5), true, (203161/500000)⟩, ⟨areaIndex (5,1,6), false, (238301/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 45, [20, 35, 389, 378, 354], ⟨areaIndex (4,5,1), true, (64089/500000)⟩⟩, ⟨.polynomial 7, [410, 390, 26, 19, 359], ⟨areaIndex (0,3,1), true, (67269/250000)⟩⟩, ⟨.polynomial 31, [0, 37, 403, 391, 365], ⟨areaIndex (3,1,9), true, (129447/1000000)⟩⟩, ⟨.polynomial 32, [392, 372, 0, 2, 19], ⟨areaIndex (4,1,9), true, (122447/1000000)⟩⟩, ⟨.polynomial 10, [5, 388, 19, 390, 380, 389, 360], ⟨areaIndex (1,6,7), true, (21971/100000)⟩⟩, ⟨.polynomial 46, [395, 3, 405, 23, 31, 388, 358], ⟨areaIndex (0,2,6), true, (124241/1000000)⟩⟩, ⟨.polynomial 33, [28, 389, 8, 24, 400, 392, 23], ⟨areaIndex (2,5,6), true, (3258/15625)⟩⟩, ⟨.polynomial 11, [13, 383, 391, 11, 12, 6, 24], ⟨areaIndex (2,5,7), true, (152943/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,5,7), true, (152943/1000000)⟩, ⟨areaIndex (2,5,6), true, (3258/15625)⟩, ⟨areaIndex (0,2,6), true, (124241/1000000)⟩, ⟨areaIndex (1,6,7), true, (21971/100000)⟩, ⟨areaIndex (4,1,9), true, (122447/1000000)⟩, ⟨areaIndex (3,1,9), true, (129447/1000000)⟩, ⟨areaIndex (0,3,1), true, (67269/250000)⟩, ⟨areaIndex (4,5,1), true, (64089/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 34, [417, 379, 11, 410, 34, 384, 370], ⟨areaIndex (2,4,7), true, (110991/1000000)⟩⟩, ⟨.polynomial 35, [395, 24, 392, 388, 394, 385, 16], ⟨areaIndex (3,4,7), true, (37871/250000)⟩⟩, ⟨.polynomial 37, [399, 410, 35, 391, 8, 107, 376], ⟨areaIndex (1,6,8), true, (175717/1000000)⟩⟩, ⟨.polynomial 47, [5, 411, 401], ⟨areaIndex (0,2,8), true, (310241/1000000)⟩⟩, ⟨.polynomial 15, [12, 406, 20], ⟨areaIndex (2,3,4), true, (2143/6250)⟩⟩, ⟨.polynomial 38, [13, 6, 398], ⟨areaIndex (2,3,5), true, (40663/100000)⟩⟩, ⟨.polynomial 16, [5, 6, 393], ⟨areaIndex (2,4,5), true, (178467/500000)⟩⟩, ⟨.polynomial 39, [6, 28, 391], ⟨areaIndex (2,4,1), true, (119577/200000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,4,1), true, (119577/200000)⟩, ⟨areaIndex (2,4,5), true, (178467/500000)⟩, ⟨areaIndex (2,3,5), true, (40663/100000)⟩, ⟨areaIndex (2,3,4), true, (2143/6250)⟩, ⟨areaIndex (0,2,8), true, (310241/1000000)⟩, ⟨areaIndex (1,6,8), true, (175717/1000000)⟩, ⟨areaIndex (3,4,7), true, (37871/250000)⟩, ⟨areaIndex (2,4,7), true, (110991/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 17, [6, 400, 395], ⟨areaIndex (3,4,5), true, (84371/250000)⟩⟩, ⟨.polynomial 49, [400, 399, 12], ⟨areaIndex (3,1,7), true, (40571/100000)⟩⟩, ⟨.polynomial 50, [401, 399, 7], ⟨areaIndex (3,1,8), true, (361717/1000000)⟩⟩, ⟨.polynomial 40, [395, 34, 14], ⟨areaIndex (4,1,6), true, (415329/1000000)⟩⟩, ⟨.polynomial 51, [22, 372], ⟨areaIndex (5,6,8), true, (17959/100000)⟩⟩, ⟨.polynomial 19, [8], ⟨areaIndex (2,3,1), true, (2143/6250)⟩⟩, ⟨.polynomial 21, [21], ⟨areaIndex (3,4,1), false, (435911/500000)⟩⟩, ⟨.polynomial 22, [6], ⟨areaIndex (3,5,1), false, (165629/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,5,1), false, (165629/250000)⟩, ⟨areaIndex (3,4,1), false, (435911/500000)⟩, ⟨areaIndex (2,3,1), true, (2143/6250)⟩, ⟨areaIndex (5,6,8), true, (17959/100000)⟩, ⟨areaIndex (4,1,6), true, (415329/1000000)⟩, ⟨areaIndex (3,1,8), true, (361717/1000000)⟩, ⟨areaIndex (3,1,7), true, (40571/100000)⟩, ⟨areaIndex (3,4,5), true, (84371/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [389, 405, 424, 34, 426, 14, 395], ⟨areaIndex (4,6,7), true, (51317/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [389, 404, 211, 427, 19, 419, 18], ⟨areaIndex (2,6,7), true, (113793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [382, 405, 410, 16, 4, 10, 417], ⟨areaIndex (2,1,7), true, (394127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [4, 7, 410, 35, 413, 26], ⟨areaIndex (5,1,6), true, (33567/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [4, 0, 411, 413, 433, 26], ⟨areaIndex (0,3,6), true, (112869/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [5, 1, 412, 414, 15, 7], ⟨areaIndex (2,3,6), true, (105211/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [6, 2, 413, 415, 13, 419], ⟨areaIndex (3,4,6), true, (144793/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [7, 3, 414, 416, 7], ⟨areaIndex (5,1,6), false, (119129/250000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (5,1,6), false, (119129/250000)⟩, ⟨areaIndex (3,4,6), true, (144793/1000000)⟩, ⟨areaIndex (2,3,6), true, (105211/1000000)⟩, ⟨areaIndex (0,3,6), true, (112869/1000000)⟩, ⟨areaIndex (5,1,6), true, (33567/125000)⟩, ⟨areaIndex (2,1,7), true, (394127/1000000)⟩, ⟨areaIndex (2,6,7), true, (113793/1000000)⟩, ⟨areaIndex (4,6,7), true, (51317/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 52, [3, 432, 413], ⟨areaIndex (0,3,8), true, (298869/1000000)⟩⟩, ⟨.polynomial 41, [3, 26, 418], ⟨areaIndex (2,3,5), true, (406723/1000000)⟩⟩, ⟨.polynomial 26, [25, 7, 410], ⟨areaIndex (2,4,1), true, (299059/500000)⟩⟩, ⟨.polynomial 29, [414, 10, 403], ⟨areaIndex (4,5,6), true, (144317/500000)⟩⟩, ⟨.polynomial 43, [412, 11, 31], ⟨areaIndex (4,1,6), true, (25959/62500)⟩⟩, ⟨.polynomial 53, [446, 121, 25, 2, 394], ⟨areaIndex (0,2,4), true, (255901/1000000)⟩⟩, ⟨.polynomial 44, [4, 421, 16, 423, 14], ⟨areaIndex (2,3,6), true, (13153/125000)⟩⟩, ⟨.polynomial 54, [22, 20, 426, 425, 16], ⟨areaIndex (3,5,8), true, (19709/100000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,5,8), true, (19709/100000)⟩, ⟨areaIndex (2,3,6), true, (13153/125000)⟩, ⟨areaIndex (0,2,4), true, (255901/1000000)⟩, ⟨areaIndex (4,1,6), true, (25959/62500)⟩, ⟨areaIndex (4,5,6), true, (144317/500000)⟩, ⟨areaIndex (2,4,1), true, (299059/500000)⟩, ⟨areaIndex (2,3,5), true, (406723/1000000)⟩, ⟨areaIndex (0,3,8), true, (298869/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 55, [2, 415, 65, 124, 398], ⟨areaIndex (0,4,8), true, (260711/1000000)⟩⟩, ⟨.polynomial 45, [24, 37, 430, 419, 395], ⟨areaIndex (4,5,1), true, (128217/1000000)⟩⟩, ⟨.polynomial 56, [25, 411, 428, 420, 371], ⟨areaIndex (3,5,9), true, (132581/500000)⟩⟩, ⟨.polynomial 7, [452, 432, 68, 21, 401], ⟨areaIndex (0,3,1), true, (134613/500000)⟩⟩, ⟨.polynomial 31, [0, 40, 445, 433, 407], ⟨areaIndex (3,1,9), true, (64747/500000)⟩⟩, ⟨.polynomial 32, [434, 414, 0, 3, 21], ⟨areaIndex (4,1,9), true, (1531/12500)⟩⟩, ⟨.polynomial 10, [9, 430, 21, 432, 422, 431, 402], ⟨areaIndex (1,6,7), true, (219743/1000000)⟩⟩, ⟨.polynomial 46, [437, 3, 447, 25, 35, 430, 400], ⟨areaIndex (0,2,6), true, (31079/250000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,2,6), true, (31079/250000)⟩, ⟨areaIndex (1,6,7), true, (219743/1000000)⟩, ⟨areaIndex (4,1,9), true, (1531/12500)⟩, ⟨areaIndex (3,1,9), true, (64747/500000)⟩, ⟨areaIndex (0,3,1), true, (134613/500000)⟩, ⟨areaIndex (3,5,9), true, (132581/500000)⟩, ⟨areaIndex (4,5,1), true, (128217/1000000)⟩, ⟨areaIndex (0,4,8), true, (260711/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 33, [33, 431, 12, 26, 442, 434, 25], ⟨areaIndex (2,5,6), true, (208661/1000000)⟩⟩, ⟨.polynomial 57, [418, 39, 3, 433, 427, 31, 378], ⟨areaIndex (3,7,9), true, (206567/1000000)⟩⟩, ⟨.polynomial 35, [436, 25, 433, 429, 435, 426, 18], ⟨areaIndex (3,4,7), true, (18941/125000)⟩⟩, ⟨.polynomial 47, [3, 451, 441], ⟨areaIndex (0,2,8), true, (77579/250000)⟩⟩, ⟨.polynomial 15, [13, 446, 21], ⟨areaIndex (2,3,4), true, (343017/1000000)⟩⟩, ⟨.polynomial 38, [14, 4, 438], ⟨areaIndex (2,3,5), true, (81377/200000)⟩⟩, ⟨.polynomial 58, [15, 28, 436], ⟨areaIndex (2,3,7), true, (312017/1000000)⟩⟩, ⟨.polynomial 59, [6, 445, 34], ⟨areaIndex (2,5,8), true, (481251/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,5,8), true, (481251/1000000)⟩, ⟨areaIndex (2,3,7), true, (312017/1000000)⟩, ⟨areaIndex (2,3,5), true, (81377/200000)⟩, ⟨areaIndex (2,3,4), true, (343017/1000000)⟩, ⟨areaIndex (0,2,8), true, (77579/250000)⟩, ⟨areaIndex (3,4,7), true, (18941/125000)⟩, ⟨areaIndex (3,7,9), true, (206567/1000000)⟩, ⟨areaIndex (2,5,6), true, (208661/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 17, [5, 440, 435], ⟨areaIndex (3,4,5), true, (42191/125000)⟩⟩, ⟨.polynomial 60, [6, 7, 427], ⟨areaIndex (3,4,9), true, (90219/200000)⟩⟩, ⟨.polynomial 40, [434, 33, 11], ⟨areaIndex (4,1,6), true, (415377/1000000)⟩⟩, ⟨.polynomial 19, [6], ⟨areaIndex (2,3,1), true, (343017/1000000)⟩⟩, ⟨.polynomial 21, [18], ⟨areaIndex (3,4,1), false, (871783/1000000)⟩⟩, ⟨.polynomial 22, [4], ⟨areaIndex (3,5,1), false, (82809/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [426, 441, 248, 464, 10, 146, 6], ⟨areaIndex (2,7,8), true, (167807/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [2, 4, 446, 32, 449, 21], ⟨areaIndex (5,1,6), true, (268581/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (5,1,6), true, (268581/1000000)⟩, ⟨areaIndex (2,7,8), true, (167807/500000)⟩, ⟨areaIndex (3,5,1), false, (82809/125000)⟩, ⟨areaIndex (3,4,1), false, (871783/1000000)⟩, ⟨areaIndex (2,3,1), true, (343017/1000000)⟩, ⟨areaIndex (4,1,6), true, (415377/1000000)⟩, ⟨areaIndex (3,4,9), true, (90219/200000)⟩, ⟨areaIndex (3,4,5), true, (42191/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [2, 0, 447, 449, 10, 4], ⟨areaIndex (2,3,6), true, (105273/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [3, 1, 448, 450, 8, 454], ⟨areaIndex (3,4,6), true, (144809/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [4, 2, 449, 451, 4], ⟨areaIndex (5,1,6), false, (59559/125000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (5,1,6), false, (59559/125000)⟩, ⟨areaIndex (3,4,6), true, (144809/1000000)⟩, ⟨areaIndex (2,3,6), true, (105273/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-298869/1000000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-24999/50000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-81377/200000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-78561/250000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-19709/100000),[])]
def factor6 : Polynomial := [((82809/125000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-90219/200000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-132581/500000),[])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((82809/125000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-105273/1000000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-312017/1000000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-208661/1000000),[])]
def factor17 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-415377/1000000),[])]
def factor18 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-167807/500000),[])]
def factor23 : Polynomial := [(1,[5]),(-1,[3])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (3,4,5,6) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 7]), (-1,[2, 7]), (-1,[6])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-77579/250000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-260711/1000000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-343017/1000000),[])]
def factor35 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-32061/250000),[])]
def factor36 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-144809/1000000),[])]
def factor37 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor39 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation42
def factor42 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
def factor43 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((59559/125000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,8), true, (298869/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((298869/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (24999/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((24999/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (81377/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((81377/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (78561/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((78561/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨areaIndex (3,5,8), true, (19709/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((19709/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), true, (42191/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((42191/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,9), true, (90219/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((90219/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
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
  · have he := hb (⟨areaIndex (3,5,9), true, (132581/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((132581/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,1), false, (82809/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((82809/125000):ℚ):ℝ) at he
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
  · have he := hb (⟨areaIndex (2,3,6), true, (105273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((105273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (312017/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((312017/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (208661/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((208661/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (415377/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((415377/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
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
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,7,8), true, (167807/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((167807/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,6) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,8), true, (77579/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((77579/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (260711/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((260711/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (343017/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((343017/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (32061/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((32061/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), true, (144809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((144809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation42.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation42.rel.index facts true).getD [] = (CoordinateRelation42.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.rel.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,6), false, (59559/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((59559/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((56973/200000),(306949/1000000)), ((85263/500000),(64079/250000)), ((668647/1000000),(776661/1000000)), ((322459/500000),(327417/500000)), ((150693/250000),(4123/6250)), ((156969/200000),(202469/250000)), ((277107/500000),(20039/31250)), ((192199/1000000),(215761/1000000)), ((345069/500000),(709143/1000000)), ((626351/1000000),(316597/500000)), ((473679/500000),1), ((33463/125000),(154887/500000)), ((85263/500000),(113717/500000)), ((981439/1000000),1)]

def box0 : Box := [((31/251),(75303/200000)), ((31/251),(46961/100000)), ((267493/500000),(54651/62500)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((124697/200000),(220/251)), ((22699/62500),(189449/250000)), ((31/251),(19079/40000)), ((14727/31250),(220/251)), ((410421/1000000),(156699/200000)), ((183019/250000),1), ((27191/200000),(517971/1000000)), ((31/251),(31657/55000)), ((176523/250000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(27191/200000)⟩, ⟨1,0,false,(75303/200000)⟩, ⟨1,5,true,(124697/200000)⟩, ⟨2,1,false,(46961/100000)⟩, ⟨3,11,false,(517971/1000000)⟩, ⟨4,2,false,(54651/62500)⟩, ⟨4,10,true,(713219/1000000)⟩, ⟨5,10,true,(183019/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(75303/200000)), ((31/251),(46961/100000)), ((267493/500000),(54651/62500)), ((267687/500000),(220/251)), ((267493/500000),(36973/50000)), ((124697/200000),(169803/200000)), ((22699/62500),(189449/250000)), ((31/251),(19079/40000)), ((14727/31250),(220/251)), ((410421/1000000),(156699/200000)), ((183019/250000),1), ((27191/200000),(517971/1000000)), ((31/251),(246229/500000)), ((406069/500000),1)]
def cutGroup1 : List Cut := [⟨6,4,false,(193321/250000)⟩, ⟨7,12,false,(140251/250000)⟩, ⟨8,3,true,(267687/500000)⟩, ⟨9,12,false,(268923/500000)⟩, ⟨10,4,false,(36973/50000)⟩, ⟨11,5,false,(169803/200000)⟩, ⟨11,12,false,(246229/500000)⟩, ⟨11,13,true,(406069/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(75303/200000)), ((31/251),(46961/100000)), ((267493/500000),(54651/62500)), ((267687/500000),(220/251)), ((267493/500000),(36973/50000)), ((124697/200000),(169803/200000)), ((389853/1000000),(756983/1000000)), ((140193/1000000),(11361/25000)), ((248391/500000),(220/251)), ((210557/500000),(780101/1000000)), ((183019/250000),1), ((27191/200000),(517971/1000000)), ((31/251),(246229/500000)), ((406069/500000),1)]
def cutGroup2 : List Cut := [⟨12,7,true,(140193/1000000)⟩, ⟨13,9,true,(207759/500000)⟩, ⟨14,6,false,(756983/1000000)⟩, ⟨15,8,true,(248391/500000)⟩, ⟨16,6,true,(389853/1000000)⟩, ⟨17,7,false,(11361/25000)⟩, ⟨18,9,false,(780101/1000000)⟩, ⟨19,9,true,(210557/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(75303/200000)), ((31/251),(369691/1000000)), ((267493/500000),(54651/62500)), ((267687/500000),(36973/50000)), ((267687/500000),(36973/50000)), ((124697/200000),(169803/200000)), ((389853/1000000),(756983/1000000)), ((140193/1000000),(101089/250000)), ((313993/500000),(220/251)), ((115289/250000),(780101/1000000)), ((183019/250000),1), ((5443/40000),(517971/1000000)), ((31/251),(246229/500000)), ((406069/500000),1)]
def cutGroup3 : List Cut := [⟨20,7,false,(101089/250000)⟩, ⟨21,8,true,(313993/500000)⟩, ⟨22,9,true,(115289/250000)⟩, ⟨23,3,false,(169803/200000)⟩, ⟨24,3,false,(36973/50000)⟩, ⟨24,4,true,(267687/500000)⟩, ⟨25,11,true,(5443/40000)⟩, ⟨26,1,false,(369691/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((188521/1000000),(75303/200000)), ((140803/1000000),(369691/1000000)), ((267687/500000),(54651/62500)), ((267687/500000),(36973/50000)), ((267687/500000),(36973/50000)), ((124697/200000),(169803/200000)), ((389853/1000000),(754177/1000000)), ((140193/1000000),(101089/250000)), ((313993/500000),(220/251)), ((115289/250000),(780101/1000000)), ((150763/200000),1), ((231483/1000000),(478749/1000000)), ((31/251),(246229/500000)), ((406069/500000),1)]
def cutGroup4 : List Cut := [⟨26,10,true,(150763/200000)⟩, ⟨27,6,false,(754177/1000000)⟩, ⟨28,2,true,(267687/500000)⟩, ⟨29,0,true,(123849/1000000)⟩, ⟨30,0,true,(188521/1000000)⟩, ⟨31,1,true,(140803/1000000)⟩, ⟨0,11,true,(231483/1000000)⟩, ⟨32,11,false,(478749/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((188521/1000000),(69807/200000)), ((140803/1000000),(369691/1000000)), ((604677/1000000),(816921/1000000)), ((74653/125000),(36973/50000)), ((267687/500000),(36973/50000)), ((688501/1000000),(169803/200000)), ((389853/1000000),(754177/1000000)), ((140193/1000000),(101089/250000)), ((313993/500000),(220/251)), ((115289/250000),(780101/1000000)), ((834733/1000000),1), ((231483/1000000),(373719/1000000)), ((140803/1000000),(246229/500000)), ((406069/500000),1)]
def cutGroup5 : List Cut := [⟨1,0,false,(69807/200000)⟩, ⟨1,5,true,(688501/1000000)⟩, ⟨33,12,true,(140803/1000000)⟩, ⟨34,2,true,(604677/1000000)⟩, ⟨3,3,true,(74653/125000)⟩, ⟨3,10,true,(834733/1000000)⟩, ⟨3,11,false,(373719/1000000)⟩, ⟨4,2,false,(816921/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((188521/1000000),(69807/200000)), ((140803/1000000),(369691/1000000)), ((604677/1000000),(816921/1000000)), ((74653/125000),(36973/50000)), ((267687/500000),(688621/1000000)), ((688501/1000000),(207559/250000)), ((389853/1000000),(754177/1000000)), ((77851/500000),(101089/250000)), ((313993/500000),(220/251)), ((115289/250000),(780101/1000000)), ((854197/1000000),1), ((231483/1000000),(373719/1000000)), ((140803/1000000),(78013/200000)), ((443623/500000),1)]
def cutGroup6 : List Cut := [⟨4,10,true,(854197/1000000)⟩, ⟨6,4,false,(14029/20000)⟩, ⟨9,12,false,(457981/1000000)⟩, ⟨10,4,false,(688621/1000000)⟩, ⟨11,5,false,(207559/250000)⟩, ⟨11,12,false,(78013/200000)⟩, ⟨11,13,true,(443623/500000)⟩, ⟨12,7,true,(77851/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((188521/1000000),(69807/200000)), ((140803/1000000),(369691/1000000)), ((604677/1000000),(816921/1000000)), ((74653/125000),(36973/50000)), ((267687/500000),(688621/1000000)), ((688501/1000000),(207559/250000)), ((410899/1000000),(703703/1000000)), ((77851/500000),(9439/25000)), ((313993/500000),(414293/500000)), ((461483/1000000),(389881/500000)), ((854197/1000000),1), ((231483/1000000),(373719/1000000)), ((140803/1000000),(78013/200000)), ((443623/500000),1)]
def cutGroup7 : List Cut := [⟨35,6,false,(37377/50000)⟩, ⟨36,6,false,(721203/1000000)⟩, ⟨13,9,true,(461483/1000000)⟩, ⟨37,8,false,(414293/500000)⟩, ⟨38,9,false,(389881/500000)⟩, ⟨14,6,false,(703703/1000000)⟩, ⟨16,6,true,(410899/1000000)⟩, ⟨17,7,false,(9439/25000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((188521/1000000),(69807/200000)), ((140803/1000000),(369691/1000000)), ((604677/1000000),(816921/1000000)), ((74653/125000),(688621/1000000)), ((267687/500000),(688621/1000000)), ((688501/1000000),(207559/250000)), ((56949/125000),(14061/20000)), ((4067/25000),(136703/500000)), ((130107/200000),(414293/500000)), ((26909/50000),(68023/100000)), ((854197/1000000),1), ((231483/1000000),(373719/1000000)), ((140803/1000000),(78013/200000)), ((443623/500000),1)]
def cutGroup8 : List Cut := [⟨18,9,false,(68023/100000)⟩, ⟨19,9,true,(26909/50000)⟩, ⟨20,7,false,(136703/500000)⟩, ⟨39,7,true,(4067/25000)⟩, ⟨40,6,false,(14061/20000)⟩, ⟨21,8,true,(130107/200000)⟩, ⟨41,6,true,(56949/125000)⟩, ⟨24,3,false,(688621/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((56973/200000),(69807/200000)), ((85263/500000),(28643/100000)), ((604677/1000000),(776661/1000000)), ((74653/125000),(688621/1000000)), ((74653/125000),(688621/1000000)), ((688501/1000000),(207559/250000)), ((56949/125000),(166637/250000)), ((4067/25000),(136703/500000)), ((130107/200000),(414293/500000)), ((26909/50000),(68023/100000)), ((868811/1000000),1), ((231483/1000000),(373719/1000000)), ((140803/1000000),(78013/200000)), ((443623/500000),1)]
def cutGroup9 : List Cut := [⟨24,4,true,(74653/125000)⟩, ⟨26,1,false,(28643/100000)⟩, ⟨26,10,true,(854373/1000000)⟩, ⟨27,6,false,(166637/250000)⟩, ⟨42,2,false,(776661/1000000)⟩, ⟨30,0,true,(56973/200000)⟩, ⟨30,10,true,(868811/1000000)⟩, ⟨31,1,true,(85263/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((56973/200000),(20641/62500)), ((85263/500000),(64079/250000)), ((668647/1000000),(776661/1000000)), ((322459/500000),(688621/1000000)), ((74653/125000),(688621/1000000)), ((156969/200000),(207559/250000)), ((56949/125000),(166637/250000)), ((4067/25000),(136703/500000)), ((130107/200000),(414293/500000)), ((26909/50000),(68023/100000)), ((868811/1000000),1), ((266071/1000000),(373719/1000000)), ((85263/500000),(78013/200000)), ((443623/500000),1)]
def cutGroup10 : List Cut := [⟨0,11,true,(266071/1000000)⟩, ⟨1,0,false,(20641/62500)⟩, ⟨1,5,true,(156969/200000)⟩, ⟨33,12,true,(85263/500000)⟩, ⟨34,1,false,(13927/50000)⟩, ⟨34,2,true,(668647/1000000)⟩, ⟨3,1,false,(64079/250000)⟩, ⟨3,3,true,(322459/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((56973/200000),(20641/62500)), ((85263/500000),(64079/250000)), ((668647/1000000),(776661/1000000)), ((322459/500000),(688621/1000000)), ((150693/250000),(4123/6250)), ((156969/200000),(202469/250000)), ((56949/125000),(166637/250000)), ((173679/1000000),(136703/500000)), ((130107/200000),(414293/500000)), ((26909/50000),(68023/100000)), ((473679/500000),1), ((266071/1000000),(154887/500000)), ((85263/500000),(113717/500000)), ((981439/1000000),1)]
def cutGroup11 : List Cut := [⟨3,10,true,(473679/500000)⟩, ⟨3,11,false,(154887/500000)⟩, ⟨6,4,false,(4123/6250)⟩, ⟨11,4,true,(150693/250000)⟩, ⟨11,5,false,(202469/250000)⟩, ⟨11,12,false,(113717/500000)⟩, ⟨11,13,true,(981439/1000000)⟩, ⟨12,7,true,(173679/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((56973/200000),(306949/1000000)), ((85263/500000),(64079/250000)), ((668647/1000000),(776661/1000000)), ((322459/500000),(688621/1000000)), ((150693/250000),(4123/6250)), ((156969/200000),(202469/250000)), ((277107/500000),(20039/31250)), ((192199/1000000),(136703/500000)), ((345069/500000),(194977/250000)), ((26909/50000),(316597/500000)), ((473679/500000),1), ((266071/1000000),(154887/500000)), ((85263/500000),(113717/500000)), ((981439/1000000),1)]
def cutGroup12 : List Cut := [⟨43,6,true,(277107/500000)⟩, ⟨36,6,false,(327523/500000)⟩, ⟨44,7,true,(192199/1000000)⟩, ⟨37,8,false,(194977/250000)⟩, ⟨14,6,false,(20039/31250)⟩, ⟨15,8,true,(345069/500000)⟩, ⟨18,9,false,(316597/500000)⟩, ⟨19,0,false,(306949/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨19,3,false,(327417/500000)⟩, ⟨19,8,false,(709143/1000000)⟩, ⟨19,9,true,(626351/1000000)⟩, ⟨20,7,false,(215761/1000000)⟩, ⟨20,11,true,(33463/125000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hbox hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor39.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor39 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAEP hAEQ hAPR hBPR hCFP hCFQ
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
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRppmpp.bounds_hold p hc hEHP hEHQ hAEP hAEQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAEP hAEQ hAPR hBPR hCFP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rppmppmpm
