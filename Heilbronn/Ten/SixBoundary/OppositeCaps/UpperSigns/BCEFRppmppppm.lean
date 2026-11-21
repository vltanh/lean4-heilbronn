module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFBoundsRppmpp

/-! The scalar contradiction of the BC/EF route Rppmppppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rppmppppm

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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (4,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) true :: Bracket.fact (3,5,6) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (232507/500000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,4,9), false, (26009136967/31500500000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (232507/500000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,8), false, (5983173/13805000)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (41186462732701/62750000000000)⟩, ⟨areaIndex (0,3,8), false, (17712897/31375000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,4), false, (6522983647/7875125000)⟩, ⟨areaIndex (0,2,4), false, (21015522380327/31375000000000)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (1713134228849/6902500000000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,8), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (267493/500000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (21563537267299/62750000000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (267493/500000)⟩, ⟨areaIndex (2,3,8), true, (279/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (267493/500000)⟩, ⟨areaIndex (0,3,4), true, (21563537267299/62750000000000)⟩, ⟨areaIndex (0,2,8), true, (93/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (5491363033/31500500000)⟩, ⟨areaIndex (0,2,4), true, (5491363033/31500500000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (232507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((232507/500000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (1713134228849/6902500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-1713134228849/6902500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21563537267299/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21563537267299/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5491363033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5491363033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5491363033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5491363033/31500500000))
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
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 2 3 4 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 1 3 4 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 5 7 2 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (5,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 4 1 2 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 2 8 3 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 3 7 0 2 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 4 7 0 2 3 1
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (2,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.affine (2,3,1,8)
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨1,2,3,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C108

namespace C109
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.six 4 7 5 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C110

namespace C111
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C111

namespace C112
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C112

namespace C113
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C113

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.1
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.2
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel false (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel false (by decide) (by decide +kernel),
    equation_clause hs C106.rel true (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel false (by decide) (by decide +kernel),
    equation_clause hs C109.rel true (by decide) (by decide +kernel),
    equation_clause hs C110.rel false (by decide) (by decide +kernel),
    equation_clause hs C111.rel false (by decide) (by decide +kernel),
    equation_clause hs C112.rel false (by decide) (by decide +kernel),
    equation_clause hs C113.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 34, 27], ⟨areaIndex (3,4,7), false, (139507/500000)⟩⟩, ⟨.polynomial 1, [4, 39, 25], ⟨areaIndex (3,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 2, [63, 46, 60, 50, 16], ⟨areaIndex (2,3,1), true, (14127/125000)⟩⟩, ⟨.polynomial 3, [64, 36, 57, 48, 14], ⟨areaIndex (2,3,5), true, (279707/1000000)⟩⟩, ⟨.polynomial 4, [0, 41, 49, 44, 12], ⟨areaIndex (3,5,8), true, (39339/250000)⟩⟩, ⟨.polynomial 5, [2, 42, 50, 44, 6], ⟨areaIndex (2,3,4), true, (295849/1000000)⟩⟩, ⟨.polynomial 5, [3, 43, 51, 45, 14], ⟨areaIndex (3,1,8), true, (154651/500000)⟩⟩, ⟨.polynomial 6, [46, 38, 45, 39, 5], ⟨areaIndex (3,4,6), true, (105997/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,6), true, (105997/1000000)⟩, ⟨areaIndex (3,1,8), true, (154651/500000)⟩, ⟨areaIndex (2,3,4), true, (295849/1000000)⟩, ⟨areaIndex (3,5,8), true, (39339/250000)⟩, ⟨areaIndex (2,3,5), true, (279707/1000000)⟩, ⟨areaIndex (2,3,1), true, (14127/125000)⟩, ⟨areaIndex (3,1,7), false, (138099/200000)⟩, ⟨areaIndex (3,4,7), false, (139507/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [63, 32, 58, 47, 7], ⟨areaIndex (0,4,1), true, (345863/1000000)⟩⟩, ⟨.polynomial 7, [64, 33, 59, 48, 18], ⟨areaIndex (3,4,7), true, (128157/1000000)⟩⟩, ⟨.polynomial 8, [65, 33, 1, 47, 13], ⟨areaIndex (0,4,8), true, (146083/1000000)⟩⟩, ⟨.polynomial 9, [5, 34, 55, 48, 14], ⟨areaIndex (2,4,8), true, (150937/1000000)⟩⟩, ⟨.polynomial 10, [66, 39, 63, 46, 16], ⟨areaIndex (0,5,7), true, (20349/125000)⟩⟩, ⟨.polynomial 11, [49, 40, 47, 42, 17], ⟨areaIndex (5,1,7), true, (65847/500000)⟩⟩, ⟨.polynomial 12, [72, 53, 5, 11, 19], ⟨areaIndex (0,3,1), true, (14779/125000)⟩⟩, ⟨.polynomial 13, [6, 32, 64, 44, 15], ⟨areaIndex (0,5,1), true, (9387/100000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,1), true, (9387/100000)⟩, ⟨areaIndex (0,3,1), true, (14779/125000)⟩, ⟨areaIndex (5,1,7), true, (65847/500000)⟩, ⟨areaIndex (0,5,7), true, (20349/125000)⟩, ⟨areaIndex (2,4,8), true, (150937/1000000)⟩, ⟨areaIndex (0,4,8), true, (146083/1000000)⟩, ⟨areaIndex (3,4,7), true, (128157/1000000)⟩, ⟨areaIndex (0,4,1), true, (345863/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [43, 77, 50, 76, 6, 75, 20], ⟨areaIndex (0,2,7), true, (101507/1000000)⟩⟩, ⟨.polynomial 15, [37, 78, 58, 72, 5, 70, 28], ⟨areaIndex (2,4,6), true, (12099/125000)⟩⟩, ⟨.polynomial 16, [41, 72, 11, 69, 55, 2, 21], ⟨areaIndex (0,5,8), true, (69677/250000)⟩⟩, ⟨.polynomial 17, [46, 16, 53, 63, 9, 61, 23], ⟨areaIndex (2,1,7), true, (224303/1000000)⟩⟩, ⟨.polynomial 18, [59, 77, 11, 67, 5, 2, 33], ⟨areaIndex (2,1,6), true, (130569/1000000)⟩⟩, ⟨.polynomial 19, [75, 62, 16, 78, 2, 68, 32], ⟨areaIndex (2,5,6), true, (79981/500000)⟩⟩, ⟨.polynomial 20, [61, 63, 45, 69, 59, 1, 23], ⟨areaIndex (2,4,6), true, (148741/1000000)⟩⟩, ⟨.polynomial 21, [46, 69, 16, 66, 60, 3, 26], ⟨areaIndex (2,7,8), true, (145427/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,7,8), true, (145427/1000000)⟩, ⟨areaIndex (2,4,6), true, (148741/1000000)⟩, ⟨areaIndex (2,5,6), true, (79981/500000)⟩, ⟨areaIndex (2,1,6), true, (130569/1000000)⟩, ⟨areaIndex (2,1,7), true, (224303/1000000)⟩, ⟨areaIndex (0,5,8), true, (69677/250000)⟩, ⟨areaIndex (2,4,6), true, (12099/125000)⟩, ⟨areaIndex (0,2,7), true, (101507/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [77, 0, 55, 80, 76, 65, 30], ⟨areaIndex (0,6,7), true, (111029/1000000)⟩⟩, ⟨.polynomial 23, [16, 59, 49, 79, 75, 61, 29], ⟨areaIndex (0,1,7), true, (141579/500000)⟩⟩, ⟨.polynomial 24, [76, 21, 45, 80, 15, 60, 30], ⟨areaIndex (0,7,8), true, (167679/1000000)⟩⟩, ⟨.polynomial 25, [71, 61, 51, 23, 70, 63, 31], ⟨areaIndex (2,1,7), true, (269927/1000000)⟩⟩, ⟨.polynomial 26, [53, 62, 49, 64, 52, 63, 32], ⟨areaIndex (1,6,7), true, (181391/1000000)⟩⟩, ⟨.polynomial 27, [25, 53, 63, 73, 75, 58, 32], ⟨areaIndex (2,5,7), true, (31439/250000)⟩⟩, ⟨.polynomial 28, [91, 58, 84, 7, 89, 22, 37], ⟨areaIndex (0,4,6), true, (41169/250000)⟩⟩, ⟨.polynomial 29, [70, 72, 75, 61, 28, 51, 39], ⟨areaIndex (1,6,8), true, (189103/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,6,8), true, (189103/1000000)⟩, ⟨areaIndex (0,4,6), true, (41169/250000)⟩, ⟨areaIndex (2,5,7), true, (31439/250000)⟩, ⟨areaIndex (1,6,7), true, (181391/1000000)⟩, ⟨areaIndex (2,1,7), true, (269927/1000000)⟩, ⟨areaIndex (0,7,8), true, (167679/1000000)⟩, ⟨areaIndex (0,1,7), true, (141579/500000)⟩, ⟨areaIndex (0,6,7), true, (111029/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [85, 1, 24], ⟨areaIndex (0,3,4), true, (363673/1000000)⟩⟩, ⟨.polynomial 31, [86, 8, 64], ⟨areaIndex (0,3,7), true, (297029/1000000)⟩⟩, ⟨.polynomial 32, [84, 21, 61], ⟨areaIndex (0,4,5), true, (43599/125000)⟩⟩, ⟨.polynomial 33, [85, 9, 59], ⟨areaIndex (0,4,1), true, (234579/500000)⟩⟩, ⟨.polynomial 34, [83, 13, 28], ⟨areaIndex (2,3,4), true, (173869/500000)⟩⟩, ⟨.polynomial 35, [84, 15, 72], ⟨areaIndex (2,3,5), true, (172981/500000)⟩⟩, ⟨.polynomial 36, [81, 8, 65], ⟨areaIndex (2,4,5), true, (77939/250000)⟩⟩, ⟨.polynomial 37, [29, 73, 66], ⟨areaIndex (3,4,5), true, (314157/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,4,5), true, (314157/1000000)⟩, ⟨areaIndex (2,4,5), true, (77939/250000)⟩, ⟨areaIndex (2,3,5), true, (172981/500000)⟩, ⟨areaIndex (2,3,4), true, (173869/500000)⟩, ⟨areaIndex (0,4,1), true, (234579/500000)⟩, ⟨areaIndex (0,4,5), true, (43599/125000)⟩, ⟨areaIndex (0,3,7), true, (297029/1000000)⟩, ⟨areaIndex (0,3,4), true, (363673/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [72, 71, 11], ⟨areaIndex (3,1,7), true, (367391/1000000)⟩⟩, ⟨.polynomial 39, [73, 71, 9], ⟨areaIndex (3,1,8), true, (375103/1000000)⟩⟩, ⟨.polynomial 40, [6, 52], ⟨areaIndex (0,5,1), true, (33629/200000)⟩⟩, ⟨.polynomial 41, [6], ⟨areaIndex (2,3,1), true, (173869/500000)⟩⟩, ⟨.polynomial 42, [1], ⟨areaIndex (0,3,1), true, (33629/200000)⟩⟩, ⟨.polynomial 43, [84], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.polynomial 44, [6], ⟨areaIndex (3,5,1), false, (685843/1000000)⟩⟩, ⟨.polynomial 45, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (3,5,1), false, (685843/1000000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (0,3,1), true, (33629/200000)⟩, ⟨areaIndex (2,3,1), true, (173869/500000)⟩, ⟨areaIndex (0,5,1), true, (33629/200000)⟩, ⟨areaIndex (3,1,8), true, (375103/1000000)⟩, ⟨areaIndex (3,1,7), true, (367391/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [57, 72, 22, 98, 106, 53], ⟨areaIndex (2,1,7), false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [58, 73, 23, 99, 16, 88], ⟨areaIndex (3,4,7), true, (130631/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [59, 74, 24, 100, 5, 53], ⟨areaIndex (3,1,7), false, (639219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [57, 81, 92, 98, 111, 18, 40], ⟨areaIndex (0,4,6), true, (198833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [58, 82, 93, 99, 35, 18, 25], ⟨areaIndex (0,6,7), true, (157661/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [59, 83, 94, 100, 97, 92, 76], ⟨areaIndex (4,1,6), true, (422979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [60, 84, 95, 101, 97, 4, 73], ⟨areaIndex (4,6,7), true, (50537/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [61, 85, 96, 102, 97, 91, 73], ⟨areaIndex (5,1,6), true, (82553/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,1,6), true, (82553/250000)⟩, ⟨areaIndex (4,6,7), true, (50537/500000)⟩, ⟨areaIndex (4,1,6), true, (422979/1000000)⟩, ⟨areaIndex (0,6,7), true, (157661/1000000)⟩, ⟨areaIndex (0,4,6), true, (198833/1000000)⟩, ⟨areaIndex (3,1,7), false, (639219/1000000)⟩, ⟨areaIndex (3,4,7), true, (130631/1000000)⟩, ⟨areaIndex (2,1,7), false, (1297/2000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [62, 86, 97, 103, 28, 15, 71], ⟨areaIndex (1,6,7), true, (189843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [61, 84, 91, 7, 111, 22], ⟨areaIndex (0,5,7), true, (707/4000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [62, 85, 92, 8, 66, 65], ⟨areaIndex (2,3,7), false, (145949/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [63, 86, 93, 9, 21, 20], ⟨areaIndex (2,5,7), true, (131539/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [64, 87, 94, 10, 16, 104, 102], ⟨areaIndex (2,1,7), true, (47841/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [14, 5, 93, 96, 122, 120, 119], ⟨areaIndex (0,2,6), true, (104027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [15, 6, 94, 97, 116, 17], ⟨areaIndex (0,3,6), true, (5959/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [16, 7, 95, 98, 25, 19], ⟨areaIndex (2,3,6), true, (18813/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,6), true, (18813/200000)⟩, ⟨areaIndex (0,3,6), true, (5959/62500)⟩, ⟨areaIndex (0,2,6), true, (104027/1000000)⟩, ⟨areaIndex (2,1,7), true, (47841/125000)⟩, ⟨areaIndex (2,5,7), true, (131539/1000000)⟩, ⟨areaIndex (2,3,7), false, (145949/250000)⟩, ⟨areaIndex (0,5,7), true, (707/4000)⟩, ⟨areaIndex (1,6,7), true, (189843/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [17, 8, 96, 99, 24, 103], ⟨areaIndex (3,4,6), true, (27341/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 9, 97, 100, 69, 19], ⟨areaIndex (4,5,6), false, (380397/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [19, 10, 98, 101, 69, 95], ⟨areaIndex (4,1,6), false, (622043/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [20, 11, 99, 102, 20], ⟨areaIndex (5,1,6), false, (499843/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [17, 11, 99, 100, 105, 91, 87], ⟨areaIndex (4,6,8), true, (120061/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [3, 85, 14, 96, 129, 128, 7], ⟨areaIndex (0,2,7), true, (34973/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [4, 86, 15, 97, 16, 14], ⟨areaIndex (1,6,7), true, (3823/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [4, 0, 16, 95, 110, 6], ⟨areaIndex (3,4,7), true, (33301/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,7), true, (33301/250000)⟩, ⟨areaIndex (1,6,7), true, (3823/20000)⟩, ⟨areaIndex (0,2,7), true, (34973/250000)⟩, ⟨areaIndex (4,6,8), true, (120061/1000000)⟩, ⟨areaIndex (5,1,6), false, (499843/1000000)⟩, ⟨areaIndex (4,1,6), false, (622043/1000000)⟩, ⟨areaIndex (4,5,6), false, (380397/1000000)⟩, ⟨areaIndex (3,4,6), true, (27341/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [9, 20, 7], ⟨areaIndex (0,3,4), true, (215441/500000)⟩⟩, ⟨.polynomial 47, [10, 20, 104], ⟨areaIndex (0,3,7), true, (69201/200000)⟩⟩, ⟨.polynomial 48, [124, 16, 101], ⟨areaIndex (0,4,5), true, (1451/4000)⟩⟩, ⟨.polynomial 49, [11, 52, 10], ⟨areaIndex (2,3,4), true, (379511/1000000)⟩⟩, ⟨.polynomial 50, [119, 16, 103], ⟨areaIndex (2,4,5), true, (317539/1000000)⟩⟩, ⟨.polynomial 51, [120, 16, 101], ⟨areaIndex (2,4,1), true, (71091/125000)⟩⟩, ⟨.polynomial 0, [6, 112, 105], ⟨areaIndex (3,4,5), true, (79801/250000)⟩⟩, ⟨.polynomial 52, [106, 24, 95], ⟨areaIndex (4,5,6), true, (143537/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,5,6), true, (143537/500000)⟩, ⟨areaIndex (3,4,5), true, (79801/250000)⟩, ⟨areaIndex (2,4,1), true, (71091/125000)⟩, ⟨areaIndex (2,4,5), true, (317539/1000000)⟩, ⟨areaIndex (2,3,4), true, (379511/1000000)⟩, ⟨areaIndex (0,4,5), true, (1451/4000)⟩, ⟨areaIndex (0,3,7), true, (69201/200000)⟩, ⟨areaIndex (0,3,4), true, (215441/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [4, 116, 36, 1, 83], ⟨areaIndex (2,3,5), true, (179141/500000)⟩⟩, ⟨.polynomial 54, [0, 113, 37, 116, 34], ⟨areaIndex (2,3,6), true, (19147/200000)⟩⟩, ⟨.polynomial 55, [3, 114, 121, 117, 35], ⟨areaIndex (3,4,6), true, (13739/100000)⟩⟩, ⟨.polynomial 56, [4, 41, 120, 119, 86], ⟨areaIndex (3,5,8), true, (19337/100000)⟩⟩, ⟨.polynomial 8, [11, 107, 48, 121, 87], ⟨areaIndex (0,4,8), true, (37387/200000)⟩⟩, ⟨.polynomial 9, [9, 108, 7, 122, 88], ⟨areaIndex (2,4,8), true, (45287/250000)⟩⟩, ⟨.polynomial 10, [140, 113, 11, 120, 90], ⟨areaIndex (0,5,7), true, (179541/1000000)⟩⟩, ⟨.polynomial 12, [145, 126, 51, 43, 92], ⟨areaIndex (0,3,1), true, (259769/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,1), true, (259769/1000000)⟩, ⟨areaIndex (0,5,7), true, (179541/1000000)⟩, ⟨areaIndex (2,4,8), true, (45287/250000)⟩, ⟨areaIndex (0,4,8), true, (37387/200000)⟩, ⟨areaIndex (3,5,8), true, (19337/100000)⟩, ⟨areaIndex (3,4,6), true, (13739/100000)⟩, ⟨areaIndex (2,3,6), true, (19147/200000)⟩, ⟨areaIndex (2,3,5), true, (179141/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [0, 110, 137, 127, 97], ⟨areaIndex (3,1,9), true, (58899/500000)⟩⟩, ⟨.polynomial 58, [45, 35, 11, 121, 92], ⟨areaIndex (2,1,6), true, (57039/250000)⟩⟩, ⟨.polynomial 59, [129, 107, 1, 119, 43], ⟨areaIndex (4,1,9), true, (115319/1000000)⟩⟩, ⟨.polynomial 20, [130, 132, 114, 9, 128, 1, 92], ⟨areaIndex (2,4,6), true, (163/1000)⟩⟩, ⟨.polynomial 23, [56, 126, 116, 146, 142, 128, 96], ⟨areaIndex (0,1,7), true, (38477/125000)⟩⟩, ⟨.polynomial 24, [143, 9, 112, 147, 8, 127, 97], ⟨areaIndex (0,7,8), true, (45763/250000)⟩⟩, ⟨.polynomial 26, [40, 128, 39, 130, 118, 129, 98], ⟨areaIndex (1,6,7), true, (8779/40000)⟩⟩, ⟨.polynomial 60, [18, 127, 15, 51, 3, 131, 98], ⟨areaIndex (2,5,6), true, (9883/40000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,5,6), true, (9883/40000)⟩, ⟨areaIndex (1,6,7), true, (8779/40000)⟩, ⟨areaIndex (0,7,8), true, (45763/250000)⟩, ⟨areaIndex (0,1,7), true, (38477/125000)⟩, ⟨areaIndex (2,4,6), true, (163/1000)⟩, ⟨areaIndex (4,1,9), true, (115319/1000000)⟩, ⟨areaIndex (2,1,6), true, (57039/250000)⟩, ⟨areaIndex (3,1,9), true, (58899/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [27, 52, 137, 135, 10, 128, 97], ⟨areaIndex (2,4,6), true, (178461/1000000)⟩⟩, ⟨.polynomial 62, [133, 42, 129, 124, 132, 121, 29], ⟨areaIndex (3,4,7), true, (142787/1000000)⟩⟩, ⟨.polynomial 63, [20, 114, 8, 125, 1, 84, 31], ⟨areaIndex (2,5,7), true, (78461/500000)⟩⟩, ⟨.polynomial 29, [138, 140, 21, 129, 55, 30, 107], ⟨areaIndex (1,6,8), true, (24119/100000)⟩⟩, ⟨.polynomial 30, [37, 48, 17], ⟨areaIndex (0,3,4), true, (431567/1000000)⟩⟩, ⟨.polynomial 32, [151, 14, 128], ⟨areaIndex (0,4,5), true, (365541/1000000)⟩⟩, ⟨.polynomial 33, [152, 9, 126], ⟨areaIndex (0,4,1), true, (61727/125000)⟩⟩, ⟨.polynomial 34, [21, 6, 20], ⟨areaIndex (2,3,4), true, (205793/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,3,4), true, (205793/500000)⟩, ⟨areaIndex (0,4,1), true, (61727/125000)⟩, ⟨areaIndex (0,4,5), true, (365541/1000000)⟩, ⟨areaIndex (0,3,4), true, (431567/1000000)⟩, ⟨areaIndex (1,6,8), true, (24119/100000)⟩, ⟨areaIndex (2,5,7), true, (78461/500000)⟩, ⟨areaIndex (3,4,7), true, (142787/1000000)⟩, ⟨areaIndex (2,4,6), true, (178461/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [22, 8, 139], ⟨areaIndex (2,3,5), true, (43581/100000)⟩⟩, ⟨.polynomial 36, [148, 6, 132], ⟨areaIndex (2,4,5), true, (171461/500000)⟩⟩, ⟨.polynomial 37, [8, 140, 133], ⟨areaIndex (3,4,5), true, (328787/1000000)⟩⟩, ⟨.polynomial 38, [139, 138, 12], ⟨areaIndex (3,1,7), true, (16219/40000)⟩⟩, ⟨.polynomial 39, [140, 138, 8], ⟨areaIndex (3,1,8), true, (42719/100000)⟩⟩, ⟨.polynomial 64, [29, 61], ⟨areaIndex (5,6,8), true, (217199/1000000)⟩⟩, ⟨.polynomial 41, [6], ⟨areaIndex (2,3,1), true, (205793/500000)⟩⟩, ⟨.polynomial 44, [4], ⟨areaIndex (3,5,1), false, (671213/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,5,1), false, (671213/1000000)⟩, ⟨areaIndex (2,3,1), true, (205793/500000)⟩, ⟨areaIndex (5,6,8), true, (217199/1000000)⟩, ⟨areaIndex (3,1,8), true, (42719/100000)⟩, ⟨areaIndex (3,1,7), true, (16219/40000)⟩, ⟨areaIndex (3,4,5), true, (328787/1000000)⟩, ⟨areaIndex (2,4,5), true, (171461/500000)⟩, ⟨areaIndex (2,3,5), true, (43581/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [121, 136, 19, 162, 24, 115], ⟨areaIndex (3,1,7), false, (627903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [119, 143, 154, 31, 173, 12, 28], ⟨areaIndex (0,4,6), true, (232309/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [120, 144, 155, 32, 44, 40, 20], ⟨areaIndex (0,6,7), true, (193653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [121, 145, 156, 33, 37, 154, 138], ⟨areaIndex (4,1,6), true, (21511/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [122, 146, 157, 34, 159, 18, 135], ⟨areaIndex (4,6,7), true, (103683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [123, 147, 158, 35, 56, 9, 132], ⟨areaIndex (1,6,7), true, (11111/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [122, 145, 152, 20, 172, 16], ⟨areaIndex (0,5,7), true, (180099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [123, 146, 153, 21, 8, 41, 161], ⟨areaIndex (2,1,7), true, (201123/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,1,7), true, (201123/500000)⟩, ⟨areaIndex (0,5,7), true, (180099/1000000)⟩, ⟨areaIndex (1,6,7), true, (11111/50000)⟩, ⟨areaIndex (4,6,7), true, (103683/1000000)⟩, ⟨areaIndex (4,1,6), true, (21511/50000)⟩, ⟨areaIndex (0,6,7), true, (193653/1000000)⟩, ⟨areaIndex (0,4,6), true, (232309/1000000)⟩, ⟨areaIndex (3,1,7), false, (627903/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [8, 64, 152, 155, 181, 179, 178], ⟨areaIndex (0,2,6), true, (26067/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [9, 65, 153, 156, 175, 33], ⟨areaIndex (0,3,6), true, (110117/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [10, 66, 154, 157, 17, 11], ⟨areaIndex (2,3,6), true, (117411/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [11, 67, 155, 158, 16, 162], ⟨areaIndex (3,4,6), true, (8857/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 68, 156, 159, 128, 78], ⟨areaIndex (4,5,6), false, (47319/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [13, 69, 157, 160, 128, 154], ⟨areaIndex (4,1,6), false, (616497/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 70, 158, 161, 14], ⟨areaIndex (5,1,6), false, (485213/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [14, 9, 158, 159, 164, 150, 146], ⟨areaIndex (4,6,8), true, (30137/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (4,6,8), true, (30137/250000)⟩, ⟨areaIndex (5,1,6), false, (485213/1000000)⟩, ⟨areaIndex (4,1,6), false, (616497/1000000)⟩, ⟨areaIndex (4,5,6), false, (47319/125000)⟩, ⟨areaIndex (3,4,6), true, (8857/62500)⟩, ⟨areaIndex (2,3,6), true, (117411/1000000)⟩, ⟨areaIndex (0,3,6), true, (110117/1000000)⟩, ⟨areaIndex (0,2,6), true, (26067/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [3, 144, 11, 155, 188, 187, 7], ⟨areaIndex (0,2,7), true, (140667/1000000)⟩⟩, ⟨.polynomial 46, [7, 15, 5], ⟨areaIndex (0,3,4), true, (242069/500000)⟩⟩, ⟨.polynomial 47, [8, 15, 161], ⟨areaIndex (0,3,7), true, (39677/100000)⟩⟩, ⟨.polynomial 48, [181, 12, 158], ⟨areaIndex (0,4,5), true, (366099/1000000)⟩⟩, ⟨.polynomial 49, [9, 35, 8], ⟨areaIndex (2,3,4), true, (27349/62500)⟩⟩, ⟨.polynomial 65, [10, 37, 168], ⟨areaIndex (2,3,5), true, (228743/500000)⟩⟩, ⟨.polynomial 51, [177, 14, 158], ⟨areaIndex (2,4,1), true, (294123/500000)⟩⟩, ⟨.polynomial 52, [162, 18, 151], ⟨areaIndex (4,5,6), true, (289683/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,5,6), true, (289683/1000000)⟩, ⟨areaIndex (2,4,1), true, (294123/500000)⟩, ⟨areaIndex (2,3,5), true, (228743/500000)⟩, ⟨areaIndex (2,3,4), true, (27349/62500)⟩, ⟨areaIndex (0,4,5), true, (366099/1000000)⟩, ⟨areaIndex (0,3,7), true, (39677/100000)⟩, ⟨areaIndex (0,3,4), true, (242069/500000)⟩, ⟨areaIndex (0,2,7), true, (140667/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [2, 168, 25, 171, 24], ⟨areaIndex (2,3,6), true, (60207/500000)⟩⟩, ⟨.polynomial 66, [197, 161, 187, 2, 146], ⟨areaIndex (2,4,7), true, (94183/1000000)⟩⟩, ⟨.polynomial 8, [8, 161, 35, 175, 141], ⟨areaIndex (0,4,8), true, (206503/1000000)⟩⟩, ⟨.polynomial 9, [6, 162, 4, 176, 142], ⟨areaIndex (2,4,8), true, (25213/125000)⟩⟩, ⟨.polynomial 67, [33, 49, 179, 166, 142], ⟨areaIndex (4,5,1), true, (124089/1000000)⟩⟩, ⟨.polynomial 10, [195, 168, 9, 175, 145], ⟨areaIndex (0,5,7), true, (180211/1000000)⟩⟩, ⟨.polynomial 11, [178, 169, 176, 1, 146], ⟨areaIndex (5,1,7), true, (131811/1000000)⟩⟩, ⟨.polynomial 12, [201, 182, 40, 32, 148], ⟨areaIndex (0,3,1), true, (305523/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,1), true, (305523/1000000)⟩, ⟨areaIndex (5,1,7), true, (131811/1000000)⟩, ⟨areaIndex (0,5,7), true, (180211/1000000)⟩, ⟨areaIndex (4,5,1), true, (124089/1000000)⟩, ⟨areaIndex (2,4,8), true, (25213/125000)⟩, ⟨areaIndex (0,4,8), true, (206503/1000000)⟩, ⟨areaIndex (2,4,7), true, (94183/1000000)⟩, ⟨areaIndex (2,3,6), true, (60207/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [0, 53, 193, 183, 153], ⟨areaIndex (3,1,9), true, (16563/125000)⟩⟩, ⟨.polynomial 58, [34, 29, 10, 177, 148], ⟨areaIndex (2,1,6), true, (264439/1000000)⟩⟩, ⟨.polynomial 59, [185, 163, 1, 5, 34], ⟨areaIndex (4,1,9), true, (120653/1000000)⟩⟩, ⟨.polynomial 68, [170, 16, 38, 197, 184, 54, 150], ⟨areaIndex (0,7,8), true, (51071/250000)⟩⟩, ⟨.polynomial 23, [45, 182, 172, 202, 198, 184, 152], ⟨areaIndex (0,1,7), true, (78187/250000)⟩⟩, ⟨.polynomial 26, [33, 183, 32, 185, 173, 184, 153], ⟨areaIndex (1,6,7), true, (8957/40000)⟩⟩, ⟨.polynomial 60, [44, 182, 14, 39, 53, 186, 153], ⟨areaIndex (2,5,6), true, (140671/500000)⟩⟩, ⟨.polynomial 61, [23, 40, 192, 190, 11, 183, 152], ⟨areaIndex (2,4,6), true, (24079/125000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,4,6), true, (24079/125000)⟩, ⟨areaIndex (2,5,6), true, (140671/500000)⟩, ⟨areaIndex (1,6,7), true, (8957/40000)⟩, ⟨areaIndex (0,1,7), true, (78187/250000)⟩, ⟨areaIndex (0,7,8), true, (51071/250000)⟩, ⟨areaIndex (4,1,9), true, (120653/1000000)⟩, ⟨areaIndex (2,1,6), true, (264439/1000000)⟩, ⟨areaIndex (3,1,9), true, (16563/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 69, [1, 175, 42, 17, 193, 11, 26], ⟨areaIndex (2,5,8), true, (44161/125000)⟩⟩, ⟨.polynomial 62, [189, 36, 185, 180, 188, 177, 26], ⟨areaIndex (3,4,7), true, (149969/1000000)⟩⟩, ⟨.polynomial 70, [21, 11, 19, 188, 43, 181, 157], ⟨areaIndex (2,5,7), true, (42973/250000)⟩⟩, ⟨.polynomial 71, [216, 45, 209, 196, 214, 185, 162], ⟨areaIndex (0,6,8), true, (114431/1000000)⟩⟩, ⟨.polynomial 29, [195, 197, 21, 186, 45, 28, 164], ⟨areaIndex (1,6,8), true, (255859/1000000)⟩⟩, ⟨.polynomial 72, [35, 1, 187], ⟨areaIndex (0,3,8), true, (79387/250000)⟩⟩, ⟨.polynomial 32, [208, 16, 185], ⟨areaIndex (0,4,5), true, (366211/1000000)⟩⟩, ⟨.polynomial 33, [209, 10, 183], ⟨areaIndex (0,4,1), true, (124687/250000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,4,1), true, (124687/250000)⟩, ⟨areaIndex (0,4,5), true, (366211/1000000)⟩, ⟨areaIndex (0,3,8), true, (79387/250000)⟩, ⟨areaIndex (1,6,8), true, (255859/1000000)⟩, ⟨areaIndex (0,6,8), true, (114431/1000000)⟩, ⟨areaIndex (2,5,7), true, (42973/250000)⟩, ⟨areaIndex (3,4,7), true, (149969/1000000)⟩, ⟨areaIndex (2,5,8), true, (44161/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [23, 8, 36], ⟨areaIndex (2,3,4), true, (227379/500000)⟩⟩, ⟨.polynomial 35, [24, 10, 196], ⟨areaIndex (2,3,5), true, (123689/250000)⟩⟩, ⟨.polynomial 73, [24, 42, 186], ⟨areaIndex (2,4,1), true, (589429/1000000)⟩⟩, ⟨.polynomial 37, [9, 197, 190], ⟨areaIndex (3,4,5), true, (335969/1000000)⟩⟩, ⟨.polynomial 38, [196, 195, 14], ⟨areaIndex (3,1,7), true, (16397/40000)⟩⟩, ⟨.polynomial 39, [197, 195, 8], ⟨areaIndex (3,1,8), true, (441859/1000000)⟩⟩, ⟨.polynomial 41, [5], ⟨areaIndex (2,3,1), true, (227379/500000)⟩⟩, ⟨.polynomial 43, [26], ⟨areaIndex (3,4,1), false, (875911/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,4,1), false, (875911/1000000)⟩, ⟨areaIndex (2,3,1), true, (227379/500000)⟩, ⟨areaIndex (3,1,8), true, (441859/1000000)⟩, ⟨areaIndex (3,1,7), true, (16397/40000)⟩, ⟨areaIndex (3,4,5), true, (335969/1000000)⟩, ⟨areaIndex (2,4,1), true, (589429/1000000)⟩, ⟨areaIndex (2,3,5), true, (123689/250000)⟩, ⟨areaIndex (2,3,4), true, (227379/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [4], ⟨areaIndex (3,5,1), false, (664031/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [178, 193, 20, 219, 229, 6], ⟨areaIndex (2,4,7), true, (94329/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [179, 194, 21, 220, 49, 18, 24], ⟨areaIndex (2,6,7), true, (160751/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [180, 195, 22, 221, 27, 3], ⟨areaIndex (3,1,7), false, (621813/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [181, 196, 23, 222, 14, 209, 6], ⟨areaIndex (3,7,8), true, (8191/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [182, 197, 24, 223, 17, 45, 16], ⟨areaIndex (6,7,8), true, (134439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [180, 204, 215, 37, 234, 44, 35], ⟨areaIndex (0,4,6), true, (49949/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [181, 205, 216, 38, 46, 44, 27], ⟨areaIndex (0,6,7), true, (13331/62500)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,6,7), true, (13331/62500)⟩, ⟨areaIndex (0,4,6), true, (49949/200000)⟩, ⟨areaIndex (6,7,8), true, (134439/1000000)⟩, ⟨areaIndex (3,7,8), true, (8191/50000)⟩, ⟨areaIndex (3,1,7), false, (621813/1000000)⟩, ⟨areaIndex (2,6,7), true, (160751/1000000)⟩, ⟨areaIndex (2,4,7), true, (94329/1000000)⟩, ⟨areaIndex (3,5,1), false, (664031/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [182, 206, 217, 39, 6, 22, 195], ⟨areaIndex (4,6,7), true, (105509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [183, 207, 218, 40, 57, 12, 192], ⟨areaIndex (1,6,7), true, (227363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [182, 205, 212, 24, 232, 19], ⟨areaIndex (0,5,7), true, (180233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [183, 206, 213, 25, 12, 16, 221], ⟨areaIndex (2,1,7), true, (20751/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 124, 212, 215, 241, 239, 238], ⟨areaIndex (0,2,6), true, (10439/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 125, 213, 216, 235, 37], ⟨areaIndex (0,3,6), true, (29429/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [13, 126, 214, 217, 20, 15], ⟨areaIndex (2,3,6), true, (66491/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [14, 127, 215, 218, 19, 222], ⟨areaIndex (3,4,6), true, (577/4000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,6), true, (577/4000)⟩, ⟨areaIndex (2,3,6), true, (66491/500000)⟩, ⟨areaIndex (0,3,6), true, (29429/250000)⟩, ⟨areaIndex (0,2,6), true, (10439/100000)⟩, ⟨areaIndex (2,1,7), true, (20751/50000)⟩, ⟨areaIndex (0,5,7), true, (180233/1000000)⟩, ⟨areaIndex (1,6,7), true, (227363/1000000)⟩, ⟨areaIndex (4,6,7), true, (105509/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 128, 216, 219, 188, 138], ⟨areaIndex (4,5,6), false, (377617/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [16, 129, 217, 220, 16], ⟨areaIndex (5,1,6), false, (478031/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [14, 8, 217, 218, 223, 209, 205], ⟨areaIndex (4,6,8), true, (60409/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [2, 203, 10, 214, 247, 246, 6], ⟨areaIndex (0,2,7), true, (70577/500000)⟩⟩, ⟨.polynomial 46, [6, 13, 4], ⟨areaIndex (0,3,4), true, (511711/1000000)⟩⟩, ⟨.polynomial 47, [7, 13, 220], ⟨areaIndex (0,3,7), true, (106003/250000)⟩⟩, ⟨.polynomial 48, [240, 11, 217], ⟨areaIndex (0,4,5), true, (366233/1000000)⟩⟩, ⟨.polynomial 49, [8, 39, 7], ⟨areaIndex (2,3,4), true, (58733/125000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,3,4), true, (58733/125000)⟩, ⟨areaIndex (0,4,5), true, (366233/1000000)⟩, ⟨areaIndex (0,3,7), true, (106003/250000)⟩, ⟨areaIndex (0,3,4), true, (511711/1000000)⟩, ⟨areaIndex (0,2,7), true, (70577/500000)⟩, ⟨areaIndex (4,6,8), true, (60409/500000)⟩, ⟨areaIndex (5,1,6), false, (478031/1000000)⟩, ⟨areaIndex (4,5,6), false, (377617/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [9, 41, 227], ⟨areaIndex (2,3,5), true, (126831/250000)⟩⟩, ⟨.polynomial 74, [10, 22, 224], ⟨areaIndex (2,3,7), true, (386733/1000000)⟩⟩, ⟨.polynomial 75, [11, 235, 224], ⟨areaIndex (2,3,8), true, (159491/500000)⟩⟩, ⟨.polynomial 50, [25, 40, 222], ⟨areaIndex (2,4,5), true, (359221/1000000)⟩⟩, ⟨.polynomial 51, [26, 16, 220], ⟨areaIndex (2,4,1), true, (602349/1000000)⟩⟩, ⟨.polynomial 76, [229, 228, 19], ⟨areaIndex (3,1,7), true, (413363/1000000)⟩⟩, ⟨.polynomial 52, [225, 21, 214], ⟨areaIndex (4,5,6), true, (291509/1000000)⟩⟩, ⟨.polynomial 77, [260, 46, 258, 4, 206], ⟨areaIndex (0,2,8), true, (58741/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,2,8), true, (58741/500000)⟩, ⟨areaIndex (4,5,6), true, (291509/1000000)⟩, ⟨areaIndex (3,1,7), true, (413363/1000000)⟩, ⟨areaIndex (2,4,1), true, (602349/1000000)⟩, ⟨areaIndex (2,4,5), true, (359221/1000000)⟩, ⟨areaIndex (2,3,8), true, (159491/500000)⟩, ⟨areaIndex (2,3,7), true, (386733/1000000)⟩, ⟨areaIndex (2,3,5), true, (126831/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 4, [7, 237, 5, 36, 208], ⟨areaIndex (3,5,8), true, (116933/500000)⟩⟩, ⟨.polynomial 54, [8, 233, 34, 236, 32], ⟨areaIndex (2,3,6), true, (134743/1000000)⟩⟩, ⟨.polynomial 78, [237, 36, 1, 234, 33], ⟨areaIndex (3,6,8), true, (94637/1000000)⟩⟩, ⟨.polynomial 66, [263, 227, 253, 6, 212], ⟨areaIndex (2,4,7), true, (3837/40000)⟩⟩, ⟨.polynomial 8, [15, 227, 44, 241, 36], ⟨areaIndex (0,4,8), true, (215947/1000000)⟩⟩, ⟨.polynomial 9, [13, 228, 8, 242, 37], ⟨areaIndex (2,4,8), true, (106809/500000)⟩⟩, ⟨.polynomial 67, [42, 59, 245, 232, 208], ⟨areaIndex (4,5,1), true, (63631/500000)⟩⟩, ⟨.polynomial 10, [261, 234, 16, 241, 211], ⟨areaIndex (0,5,7), true, (90119/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,5,7), true, (90119/500000)⟩, ⟨areaIndex (4,5,1), true, (63631/500000)⟩, ⟨areaIndex (2,4,8), true, (106809/500000)⟩, ⟨areaIndex (0,4,8), true, (215947/1000000)⟩, ⟨areaIndex (2,4,7), true, (3837/40000)⟩, ⟨areaIndex (3,6,8), true, (94637/1000000)⟩, ⟨areaIndex (2,3,6), true, (134743/1000000)⟩, ⟨areaIndex (3,5,8), true, (116933/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 11, [244, 235, 242, 1, 212], ⟨areaIndex (5,1,7), true, (26489/200000)⟩⟩, ⟨.polynomial 12, [267, 248, 49, 42, 214], ⟨areaIndex (0,3,1), true, (66481/200000)⟩⟩, ⟨.polynomial 57, [0, 63, 259, 249, 219], ⟨areaIndex (3,1,9), true, (4343/31250)⟩⟩, ⟨.polynomial 79, [44, 234, 14, 45, 43], ⟨areaIndex (2,1,8), true, (44871/100000)⟩⟩, ⟨.polynomial 59, [251, 229, 1, 5, 43], ⟨areaIndex (4,1,9), true, (15479/125000)⟩⟩, ⟨.polynomial 68, [236, 23, 47, 263, 250, 64, 45], ⟨areaIndex (0,7,8), true, (215179/1000000)⟩⟩, ⟨.polynomial 80, [237, 21, 48, 18, 251, 256, 46], ⟨areaIndex (2,5,8), true, (379293/1000000)⟩⟩, ⟨.polynomial 21, [238, 21, 49, 11, 252, 35, 47], ⟨areaIndex (2,7,8), true, (215639/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,7,8), true, (215639/1000000)⟩, ⟨areaIndex (2,5,8), true, (379293/1000000)⟩, ⟨areaIndex (0,7,8), true, (215179/1000000)⟩, ⟨areaIndex (4,1,9), true, (15479/125000)⟩, ⟨areaIndex (2,1,8), true, (44871/100000)⟩, ⟨areaIndex (3,1,9), true, (4343/31250)⟩, ⟨areaIndex (0,3,1), true, (66481/200000)⟩, ⟨areaIndex (5,1,7), true, (26489/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 81, [248, 0, 247, 4, 18, 257, 222], ⟨areaIndex (1,6,7), true, (115627/500000)⟩⟩, ⟨.polynomial 23, [57, 251, 241, 271, 267, 253, 221], ⟨areaIndex (0,1,7), true, (156867/500000)⟩⟩, ⟨.polynomial 60, [22, 250, 19, 51, 66, 254, 50], ⟨areaIndex (2,5,6), true, (307141/1000000)⟩⟩, ⟨.polynomial 61, [32, 52, 260, 258, 13, 251, 220], ⟨areaIndex (2,4,6), true, (100979/500000)⟩⟩, ⟨.polynomial 82, [46, 53, 4, 252, 261, 22, 221], ⟨areaIndex (2,6,7), true, (173383/1000000)⟩⟩, ⟨.polynomial 83, [40, 48, 262, 31, 21, 252, 162], ⟨areaIndex (0,6,8), true, (57777/500000)⟩⟩, ⟨.polynomial 84, [283, 246, 55, 272, 280, 68, 234], ⟨areaIndex (2,4,7), true, (98317/1000000)⟩⟩, ⟨.polynomial 62, [259, 46, 255, 250, 258, 247, 37], ⟨areaIndex (3,4,7), true, (30853/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,7), true, (30853/200000)⟩, ⟨areaIndex (2,4,7), true, (98317/1000000)⟩, ⟨areaIndex (0,6,8), true, (57777/500000)⟩, ⟨areaIndex (2,6,7), true, (173383/1000000)⟩, ⟨areaIndex (2,4,6), true, (100979/500000)⟩, ⟨areaIndex (2,5,6), true, (307141/1000000)⟩, ⟨areaIndex (0,1,7), true, (156867/500000)⟩, ⟨areaIndex (1,6,7), true, (115627/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 70, [32, 15, 27, 258, 57, 251, 56], ⟨areaIndex (2,5,7), true, (36657/200000)⟩⟩, ⟨.polynomial 29, [264, 266, 28, 22, 58, 38, 233], ⟨areaIndex (1,6,8), true, (66853/250000)⟩⟩, ⟨.polynomial 72, [44, 4, 23], ⟨areaIndex (0,3,8), true, (327907/1000000)⟩⟩, ⟨.polynomial 32, [277, 19, 254], ⟨areaIndex (0,4,5), true, (183119/500000)⟩⟩, ⟨.polynomial 33, [278, 10, 252], ⟨areaIndex (0,4,1), true, (249867/500000)⟩⟩, ⟨.polynomial 34, [27, 9, 45], ⟨areaIndex (2,3,4), true, (480951/1000000)⟩⟩, ⟨.polynomial 35, [28, 11, 265], ⟨areaIndex (2,3,5), true, (133721/250000)⟩⟩, ⟨.polynomial 85, [29, 10, 262], ⟨areaIndex (2,3,7), true, (200563/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,3,7), true, (200563/500000)⟩, ⟨areaIndex (2,3,5), true, (133721/250000)⟩, ⟨areaIndex (2,3,4), true, (480951/1000000)⟩, ⟨areaIndex (0,4,1), true, (249867/500000)⟩, ⟨areaIndex (0,4,5), true, (183119/500000)⟩, ⟨areaIndex (0,3,8), true, (327907/1000000)⟩, ⟨areaIndex (1,6,8), true, (66853/250000)⟩, ⟨areaIndex (2,5,7), true, (36657/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [9, 7, 259], ⟨areaIndex (2,4,5), true, (187301/500000)⟩⟩, ⟨.polynomial 73, [10, 53, 257], ⟨areaIndex (2,4,1), true, (606337/1000000)⟩⟩, ⟨.polynomial 37, [10, 268, 261], ⟨areaIndex (3,4,5), true, (68053/200000)⟩⟩, ⟨.polynomial 38, [267, 266, 18], ⟨areaIndex (3,1,7), true, (208627/500000)⟩⟩, ⟨.polynomial 39, [268, 33, 10], ⟨areaIndex (3,1,8), true, (455049/1000000)⟩⟩, ⟨.polynomial 86, [5, 243], ⟨areaIndex (2,7,8), true, (14449/62500)⟩⟩, ⟨.polynomial 41, [8], ⟨areaIndex (2,3,1), true, (480951/1000000)⟩⟩, ⟨.polynomial 43, [32], ⟨areaIndex (3,4,1), false, (436369/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,4,1), false, (436369/500000)⟩, ⟨areaIndex (2,3,1), true, (480951/1000000)⟩, ⟨areaIndex (2,7,8), true, (14449/62500)⟩, ⟨areaIndex (3,1,8), true, (455049/1000000)⟩, ⟨areaIndex (3,1,7), true, (208627/500000)⟩, ⟨areaIndex (3,4,5), true, (68053/200000)⟩, ⟨areaIndex (2,4,1), true, (606337/1000000)⟩, ⟨areaIndex (2,4,5), true, (187301/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [5], ⟨areaIndex (3,5,1), false, (131947/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [250, 265, 23, 291, 31, 1], ⟨areaIndex (3,1,7), false, (77013/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [251, 266, 24, 292, 15, 279, 5], ⟨areaIndex (3,7,8), true, (20841/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [252, 267, 25, 293, 21, 56, 17], ⟨areaIndex (6,7,8), true, (68251/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [252, 60, 24, 42, 303, 298, 16], ⟨areaIndex (0,5,6), true, (323869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [251, 42, 286, 43, 305, 56, 40], ⟨areaIndex (0,4,6), true, (259661/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [252, 43, 287, 44, 58, 56, 32], ⟨areaIndex (0,6,7), true, (224863/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [253, 44, 288, 45, 24, 23, 266], ⟨areaIndex (4,6,7), true, (107307/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,6,7), true, (107307/1000000)⟩, ⟨areaIndex (0,6,7), true, (224863/1000000)⟩, ⟨areaIndex (0,4,6), true, (259661/1000000)⟩, ⟨areaIndex (0,5,6), true, (323869/1000000)⟩, ⟨areaIndex (6,7,8), true, (68251/500000)⟩, ⟨areaIndex (3,7,8), true, (20841/125000)⟩, ⟨areaIndex (3,1,7), false, (77013/125000)⟩, ⟨areaIndex (3,5,1), false, (131947/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [254, 45, 289, 46, 290, 284, 266], ⟨areaIndex (5,1,6), true, (330573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [255, 46, 290, 47, 69, 13, 264], ⟨areaIndex (1,6,7), true, (232893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [254, 277, 284, 26, 304, 22], ⟨areaIndex (0,5,7), true, (180239/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [255, 278, 285, 27, 12, 17, 293], ⟨areaIndex (2,1,7), true, (10591/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 3, 284, 287, 313, 311, 310], ⟨areaIndex (0,2,6), true, (6529/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 4, 285, 288, 307, 43], ⟨areaIndex (0,3,6), true, (3821/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [13, 5, 286, 289, 23, 15], ⟨areaIndex (2,3,6), true, (143197/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [14, 6, 287, 290, 20, 294], ⟨areaIndex (3,4,6), true, (29159/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,4,6), true, (29159/200000)⟩, ⟨areaIndex (2,3,6), true, (143197/1000000)⟩, ⟨areaIndex (0,3,6), true, (3821/31250)⟩, ⟨areaIndex (0,2,6), true, (6529/62500)⟩, ⟨areaIndex (2,1,7), true, (10591/25000)⟩, ⟨areaIndex (0,5,7), true, (180239/1000000)⟩, ⟨areaIndex (1,6,7), true, (232893/1000000)⟩, ⟨areaIndex (5,1,6), true, (330573/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,8, false⟩, [15, 7, 288, 291, 55, 19], ⟨areaIndex (3,6,8), true, (97113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 8, 289, 292, 261, 211], ⟨areaIndex (4,5,6), false, (47131/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 9, 290, 293, 17], ⟨areaIndex (5,1,6), false, (94747/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [17, 9, 290, 291, 296, 282, 278], ⟨areaIndex (4,6,8), true, (30269/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [2, 276, 12, 287, 320, 319, 7], ⟨areaIndex (0,2,7), true, (70789/500000)⟩⟩, ⟨.polynomial 46, [7, 15, 5], ⟨areaIndex (0,3,4), true, (32983/62500)⟩⟩, ⟨.polynomial 87, [8, 17, 297], ⟨areaIndex (0,3,5), true, (539141/1000000)⟩⟩, ⟨.polynomial 47, [9, 16, 294], ⟨areaIndex (0,3,7), true, (88027/200000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,3,7), true, (88027/200000)⟩, ⟨areaIndex (0,3,5), true, (539141/1000000)⟩, ⟨areaIndex (0,3,4), true, (32983/62500)⟩, ⟨areaIndex (0,2,7), true, (70789/500000)⟩, ⟨areaIndex (4,6,8), true, (30269/250000)⟩, ⟨areaIndex (5,1,6), false, (94747/200000)⟩, ⟨areaIndex (4,5,6), false, (47131/125000)⟩, ⟨areaIndex (3,6,8), true, (97113/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 48, [314, 13, 291], ⟨areaIndex (0,4,5), true, (366239/1000000)⟩⟩, ⟨.polynomial 49, [10, 45, 9], ⟨areaIndex (2,3,4), true, (9819/20000)⟩⟩, ⟨.polynomial 65, [11, 47, 301], ⟨areaIndex (2,3,5), true, (271669/500000)⟩⟩, ⟨.polynomial 75, [12, 308, 10], ⟨areaIndex (2,3,8), true, (33331/100000)⟩⟩, ⟨.polynomial 51, [45, 16, 292], ⟨areaIndex (2,4,1), true, (614957/1000000)⟩⟩, ⟨.polynomial 76, [301, 300, 19], ⟨areaIndex (3,1,7), true, (418893/1000000)⟩⟩, ⟨.polynomial 88, [302, 13, 44], ⟨areaIndex (3,1,8), true, (18301/40000)⟩⟩, ⟨.polynomial 52, [298, 23, 287], ⟨areaIndex (4,5,6), true, (293307/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (4,5,6), true, (293307/1000000)⟩, ⟨areaIndex (3,1,8), true, (18301/40000)⟩, ⟨areaIndex (3,1,7), true, (418893/1000000)⟩, ⟨areaIndex (2,4,1), true, (614957/1000000)⟩, ⟨areaIndex (2,3,8), true, (33331/100000)⟩, ⟨areaIndex (2,3,5), true, (271669/500000)⟩, ⟨areaIndex (2,3,4), true, (9819/20000)⟩, ⟨areaIndex (0,4,5), true, (366239/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 77, [333, 57, 331, 4, 279], ⟨areaIndex (0,2,8), true, (124011/1000000)⟩⟩, ⟨.polynomial 89, [10, 305, 63, 308, 32], ⟨areaIndex (0,3,6), true, (61429/500000)⟩⟩, ⟨.polynomial 4, [7, 311, 6, 39, 282], ⟨areaIndex (3,5,8), true, (62101/250000)⟩⟩, ⟨.polynomial 54, [8, 307, 36, 310, 34], ⟨areaIndex (2,3,6), true, (144389/1000000)⟩⟩, ⟨.polynomial 78, [311, 5, 1, 308, 35], ⟨areaIndex (3,6,8), true, (99511/1000000)⟩⟩, ⟨.polynomial 8, [15, 300, 48, 314, 37], ⟨areaIndex (0,4,8), true, (110979/500000)⟩⟩, ⟨.polynomial 9, [12, 301, 9, 315, 38], ⟨areaIndex (2,4,8), true, (222479/1000000)⟩⟩, ⟨.polynomial 67, [44, 66, 318, 305, 281], ⟨areaIndex (4,5,1), true, (323/2500)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (4,5,1), true, (323/2500)⟩, ⟨areaIndex (2,4,8), true, (222479/1000000)⟩, ⟨areaIndex (0,4,8), true, (110979/500000)⟩, ⟨areaIndex (3,6,8), true, (99511/1000000)⟩, ⟨areaIndex (2,3,6), true, (144389/1000000)⟩, ⟨areaIndex (3,5,8), true, (62101/250000)⟩, ⟨areaIndex (0,3,6), true, (61429/500000)⟩, ⟨areaIndex (0,2,8), true, (124011/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 10, [17, 307, 15, 314, 284], ⟨areaIndex (0,5,7), true, (18107/100000)⟩⟩, ⟨.polynomial 11, [317, 308, 315, 1, 285], ⟨areaIndex (5,1,7), true, (132833/1000000)⟩⟩, ⟨.polynomial 12, [340, 321, 53, 43, 287], ⟨areaIndex (0,3,1), true, (347851/1000000)⟩⟩, ⟨.polynomial 57, [0, 70, 332, 322, 292], ⟨areaIndex (3,1,9), true, (3573/25000)⟩⟩, ⟨.polynomial 79, [45, 307, 15, 13, 44], ⟨areaIndex (2,1,8), true, (476137/1000000)⟩⟩, ⟨.polynomial 59, [324, 302, 1, 5, 44], ⟨areaIndex (4,1,9), true, (125819/1000000)⟩⟩, ⟨.polynomial 68, [309, 22, 15, 336, 323, 68, 46], ⟨areaIndex (0,7,8), true, (22289/100000)⟩⟩, ⟨.polynomial 80, [310, 20, 16, 54, 324, 329, 47], ⟨areaIndex (2,5,8), true, (50837/125000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,5,8), true, (50837/125000)⟩, ⟨areaIndex (0,7,8), true, (22289/100000)⟩, ⟨areaIndex (4,1,9), true, (125819/1000000)⟩, ⟨areaIndex (2,1,8), true, (476137/1000000)⟩, ⟨areaIndex (3,1,9), true, (3573/25000)⟩, ⟨areaIndex (0,3,1), true, (347851/1000000)⟩, ⟨areaIndex (5,1,7), true, (132833/1000000)⟩, ⟨areaIndex (0,5,7), true, (18107/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 81, [320, 50, 319, 3, 18, 329, 294], ⟨areaIndex (1,6,7), true, (120831/500000)⟩⟩, ⟨.polynomial 23, [60, 323, 313, 26, 339, 325, 293], ⟨areaIndex (0,1,7), true, (157381/500000)⟩⟩, ⟨.polynomial 60, [57, 322, 18, 51, 70, 326, 50], ⟨areaIndex (2,5,6), true, (162677/500000)⟩⟩, ⟨.polynomial 61, [31, 52, 332, 330, 12, 323, 292], ⟨areaIndex (2,4,6), true, (207919/1000000)⟩⟩, ⟨.polynomial 82, [48, 53, 54, 324, 333, 22, 293], ⟨areaIndex (2,6,7), true, (36553/200000)⟩⟩, ⟨.polynomial 83, [40, 50, 334, 29, 20, 324, 234], ⟨areaIndex (0,6,8), true, (119703/1000000)⟩⟩, ⟨.polynomial 84, [355, 318, 55, 344, 352, 70, 306], ⟨areaIndex (2,4,7), true, (102613/1000000)⟩⟩, ⟨.polynomial 62, [331, 47, 327, 322, 330, 319, 36], ⟨areaIndex (3,4,7), true, (31539/200000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,4,7), true, (31539/200000)⟩, ⟨areaIndex (2,4,7), true, (102613/1000000)⟩, ⟨areaIndex (0,6,8), true, (119703/1000000)⟩, ⟨areaIndex (2,6,7), true, (36553/200000)⟩, ⟨areaIndex (2,4,6), true, (207919/1000000)⟩, ⟨areaIndex (2,5,6), true, (162677/500000)⟩, ⟨areaIndex (0,1,7), true, (157381/500000)⟩, ⟨areaIndex (1,6,7), true, (120831/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 70, [30, 14, 27, 330, 57, 323, 56], ⟨areaIndex (2,5,7), true, (38301/200000)⟩⟩, ⟨.polynomial 29, [336, 338, 28, 20, 58, 37, 305], ⟨areaIndex (1,6,8), true, (34843/125000)⟩⟩, ⟨.polynomial 30, [24, 52, 42], ⟨areaIndex (0,3,4), true, (264157/500000)⟩⟩, ⟨.polynomial 90, [25, 54, 334], ⟨areaIndex (0,3,5), true, (539727/1000000)⟩⟩, ⟨.polynomial 31, [26, 53, 331], ⟨areaIndex (0,3,7), true, (440721/1000000)⟩⟩, ⟨.polynomial 72, [27, 7, 24], ⟨areaIndex (0,3,8), true, (42759/125000)⟩⟩, ⟨.polynomial 32, [352, 21, 329], ⟨areaIndex (0,4,5), true, (36707/100000)⟩⟩, ⟨.polynomial 33, [353, 13, 327], ⟨areaIndex (0,4,1), true, (250381/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,4,1), true, (250381/500000)⟩, ⟨areaIndex (0,4,5), true, (36707/100000)⟩, ⟨areaIndex (0,3,8), true, (42759/125000)⟩, ⟨areaIndex (0,3,7), true, (440721/1000000)⟩, ⟨areaIndex (0,3,5), true, (539727/1000000)⟩, ⟨areaIndex (0,3,4), true, (264157/500000)⟩, ⟨areaIndex (1,6,8), true, (34843/125000)⟩, ⟨areaIndex (2,5,7), true, (38301/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 34, [28, 12, 48], ⟨areaIndex (2,3,4), true, (498103/1000000)⟩⟩, ⟨.polynomial 35, [29, 14, 340], ⟨areaIndex (2,3,5), true, (562743/1000000)⟩⟩, ⟨.polynomial 91, [67, 312, 35], ⟨areaIndex (2,1,8), true, (505069/1000000)⟩⟩, ⟨.polynomial 85, [31, 14, 338], ⟨areaIndex (2,3,7), true, (210077/500000)⟩⟩, ⟨.polynomial 36, [13, 11, 335], ⟨areaIndex (2,4,5), true, (193559/500000)⟩⟩, ⟨.polynomial 73, [14, 57, 333], ⟨areaIndex (2,4,1), true, (619253/1000000)⟩⟩, ⟨.polynomial 37, [14, 344, 337], ⟨areaIndex (3,4,5), true, (68739/200000)⟩⟩, ⟨.polynomial 38, [343, 342, 22], ⟨areaIndex (3,1,7), true, (213831/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,1,7), true, (213831/500000)⟩, ⟨areaIndex (3,4,5), true, (68739/200000)⟩, ⟨areaIndex (2,4,1), true, (619253/1000000)⟩, ⟨areaIndex (2,4,5), true, (193559/500000)⟩, ⟨areaIndex (2,3,7), true, (210077/500000)⟩, ⟨areaIndex (2,1,8), true, (505069/1000000)⟩, ⟨areaIndex (2,3,5), true, (562743/1000000)⟩, ⟨areaIndex (2,3,4), true, (498103/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 39, [344, 35, 14], ⟨areaIndex (3,1,8), true, (94251/200000)⟩⟩, ⟨.polynomial 86, [5, 319], ⟨areaIndex (2,7,8), true, (4843/20000)⟩⟩, ⟨.polynomial 41, [9], ⟨areaIndex (2,3,1), true, (498103/1000000)⟩⟩, ⟨.polynomial 43, [35], ⟨areaIndex (3,4,1), false, (2177/2500)⟩⟩, ⟨.polynomial 44, [5], ⟨areaIndex (3,5,1), false, (131261/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [326, 341, 27, 367, 34, 1], ⟨areaIndex (3,1,7), false, (612737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [327, 342, 28, 368, 16, 355, 5], ⟨areaIndex (3,7,8), true, (170479/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [328, 343, 29, 369, 25, 59, 21], ⟨areaIndex (6,7,8), true, (139919/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (6,7,8), true, (139919/1000000)⟩, ⟨areaIndex (3,7,8), true, (170479/1000000)⟩, ⟨areaIndex (3,1,7), false, (612737/1000000)⟩, ⟨areaIndex (3,5,1), false, (131261/200000)⟩, ⟨areaIndex (3,4,1), false, (2177/2500)⟩, ⟨areaIndex (2,3,1), true, (498103/1000000)⟩, ⟨areaIndex (2,7,8), true, (4843/20000)⟩, ⟨areaIndex (3,1,8), true, (94251/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [328, 64, 28, 44, 379, 20, 17], ⟨areaIndex (0,5,6), true, (331607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [327, 44, 362, 45, 381, 22, 43], ⟨areaIndex (0,4,6), true, (266153/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [328, 45, 363, 46, 61, 21, 35], ⟨areaIndex (0,6,7), true, (29107/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [329, 46, 364, 47, 28, 27, 342], ⟨areaIndex (4,6,7), true, (109089/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [330, 47, 365, 48, 366, 360, 342], ⟨areaIndex (5,1,6), true, (165823/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [329, 352, 359, 29, 25, 22], ⟨areaIndex (0,5,7), true, (181353/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [330, 353, 360, 30, 11, 16, 368], ⟨areaIndex (2,1,7), true, (429653/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 359, 362, 388, 386, 385], ⟨areaIndex (0,2,6), true, (26131/250000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,2,6), true, (26131/250000)⟩, ⟨areaIndex (2,1,7), true, (429653/1000000)⟩, ⟨areaIndex (0,5,7), true, (181353/1000000)⟩, ⟨areaIndex (5,1,6), true, (165823/500000)⟩, ⟨areaIndex (4,6,7), true, (109089/1000000)⟩, ⟨areaIndex (0,6,7), true, (29107/125000)⟩, ⟨areaIndex (0,4,6), true, (266153/1000000)⟩, ⟨areaIndex (0,5,6), true, (331607/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 3, 360, 363, 28, 45], ⟨areaIndex (0,3,6), true, (125771/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [12, 4, 361, 364, 23, 14], ⟨areaIndex (2,3,6), true, (37581/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [13, 5, 362, 365, 19, 369], ⟨areaIndex (3,4,6), true, (147043/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,8, false⟩, [14, 6, 363, 366, 56, 18], ⟨areaIndex (3,6,8), true, (101977/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 7, 364, 367, 336, 286], ⟨areaIndex (4,5,6), false, (94147/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [16, 8, 365, 368, 16], ⟨areaIndex (5,1,6), false, (94061/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [16, 45, 365, 366, 371, 357, 353], ⟨areaIndex (4,6,8), true, (12123/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [2, 351, 11, 362, 395, 394, 7], ⟨areaIndex (0,2,7), true, (70991/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,2,7), true, (70991/500000)⟩, ⟨areaIndex (4,6,8), true, (12123/100000)⟩, ⟨areaIndex (5,1,6), false, (94061/200000)⟩, ⟨areaIndex (4,5,6), false, (94147/250000)⟩, ⟨areaIndex (3,6,8), true, (101977/1000000)⟩, ⟨areaIndex (3,4,6), true, (147043/1000000)⟩, ⟨areaIndex (2,3,6), true, (37581/250000)⟩, ⟨areaIndex (0,3,6), true, (125771/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 46, [7, 14, 5], ⟨areaIndex (0,3,4), true, (538967/1000000)⟩⟩, ⟨.polynomial 87, [8, 16, 372], ⟨areaIndex (0,3,5), true, (275189/500000)⟩⟩, ⟨.polynomial 47, [9, 15, 369], ⟨areaIndex (0,3,7), true, (451627/1000000)⟩⟩, ⟨.polynomial 48, [389, 13, 366], ⟨areaIndex (0,4,5), true, (367353/1000000)⟩⟩, ⟨.polynomial 49, [10, 48, 9], ⟨areaIndex (2,3,4), true, (252643/500000)⟩⟩, ⟨.polynomial 65, [11, 50, 376], ⟨areaIndex (2,3,5), true, (284339/500000)⟩⟩, ⟨.polynomial 75, [12, 383, 10], ⟨areaIndex (2,3,8), true, (345301/1000000)⟩⟩, ⟨.polynomial 75, [349, 384, 11], ⟨areaIndex (2,3,6), false, (23843/100000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,3,6), false, (23843/100000)⟩, ⟨areaIndex (2,3,8), true, (345301/1000000)⟩, ⟨areaIndex (2,3,5), true, (284339/500000)⟩, ⟨areaIndex (2,3,4), true, (252643/500000)⟩, ⟨areaIndex (0,4,5), true, (367353/1000000)⟩, ⟨areaIndex (0,3,7), true, (451627/1000000)⟩, ⟨areaIndex (0,3,5), true, (275189/500000)⟩, ⟨areaIndex (0,3,4), true, (538967/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 51, [49, 17, 368], ⟨areaIndex (2,4,1), true, (312633/500000)⟩⟩, ⟨.polynomial 88, [377, 13, 47], ⟨areaIndex (3,1,8), true, (473721/1000000)⟩⟩, ⟨.polynomial 52, [373, 22, 362], ⟨areaIndex (4,5,6), true, (295089/1000000)⟩⟩, ⟨.polynomial 77, [408, 59, 406, 4, 354], ⟨areaIndex (0,2,8), true, (130171/1000000)⟩⟩, ⟨.polynomial 89, [10, 380, 65, 383, 31], ⟨areaIndex (0,3,6), true, (127281/1000000)⟩⟩, ⟨.polynomial 4, [7, 386, 6, 38, 357], ⟨areaIndex (3,5,8), true, (259951/1000000)⟩⟩, ⟨.polynomial 54, [8, 382, 35, 385, 33], ⟨areaIndex (2,3,6), true, (30233/200000)⟩⟩, ⟨.polynomial 54, [7, 34, 36, 386, 9], ⟨areaIndex (3,1,6), false, (12107/62500)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,1,6), false, (12107/62500)⟩, ⟨areaIndex (2,3,6), true, (30233/200000)⟩, ⟨areaIndex (3,5,8), true, (259951/1000000)⟩, ⟨areaIndex (0,3,6), true, (127281/1000000)⟩, ⟨areaIndex (0,2,8), true, (130171/1000000)⟩, ⟨areaIndex (4,5,6), true, (295089/1000000)⟩, ⟨areaIndex (3,1,8), true, (473721/1000000)⟩, ⟨areaIndex (2,4,1), true, (312633/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 78, [387, 6, 2, 384, 35], ⟨areaIndex (3,6,8), true, (103963/1000000)⟩⟩, ⟨.polynomial 8, [16, 376, 49, 390, 37], ⟨areaIndex (0,4,8), true, (113081/500000)⟩⟩, ⟨.polynomial 9, [13, 377, 9, 391, 38], ⟨areaIndex (2,4,8), true, (57167/250000)⟩⟩, ⟨.polynomial 67, [44, 69, 394, 381, 357], ⟨areaIndex (4,5,1), true, (65271/500000)⟩⟩, ⟨.polynomial 10, [18, 383, 16, 390, 360], ⟨areaIndex (0,5,7), true, (9177/50000)⟩⟩, ⟨.polynomial 11, [393, 384, 391, 1, 361], ⟨areaIndex (5,1,7), true, (133101/1000000)⟩⟩, ⟨.polynomial 12, [416, 397, 54, 43, 363], ⟨areaIndex (0,3,1), true, (179107/500000)⟩⟩, ⟨.polynomial 57, [0, 73, 408, 398, 368], ⟨areaIndex (3,1,9), true, (145569/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,1,9), true, (145569/1000000)⟩, ⟨areaIndex (0,3,1), true, (179107/500000)⟩, ⟨areaIndex (5,1,7), true, (133101/1000000)⟩, ⟨areaIndex (0,5,7), true, (9177/50000)⟩, ⟨areaIndex (4,5,1), true, (65271/500000)⟩, ⟨areaIndex (2,4,8), true, (57167/250000)⟩, ⟨areaIndex (0,4,8), true, (113081/500000)⟩, ⟨areaIndex (3,6,8), true, (103963/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 59, [399, 377, 0, 4, 43], ⟨areaIndex (4,1,9), true, (25459/200000)⟩⟩, ⟨.polynomial 68, [384, 22, 15, 411, 398, 71, 45], ⟨areaIndex (0,7,8), true, (228907/1000000)⟩⟩, ⟨.polynomial 80, [385, 20, 16, 53, 399, 404, 46], ⟨areaIndex (2,5,8), true, (53687/125000)⟩⟩, ⟨.polynomial 81, [395, 49, 394, 56, 51, 404, 369], ⟨areaIndex (1,6,7), true, (50421/200000)⟩⟩, ⟨.polynomial 23, [60, 398, 388, 26, 414, 400, 368], ⟨areaIndex (0,1,7), true, (63443/200000)⟩⟩, ⟨.polynomial 60, [56, 397, 18, 50, 73, 401, 49], ⟨areaIndex (2,5,6), true, (337873/1000000)⟩⟩, ⟨.polynomial 61, [31, 51, 407, 405, 11, 398, 367], ⟨areaIndex (2,4,6), true, (105937/500000)⟩⟩, ⟨.polynomial 82, [47, 52, 53, 399, 408, 55, 368], ⟨areaIndex (2,6,7), true, (47821/250000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,6,7), true, (47821/250000)⟩, ⟨areaIndex (2,4,6), true, (105937/500000)⟩, ⟨areaIndex (2,5,6), true, (337873/1000000)⟩, ⟨areaIndex (0,1,7), true, (63443/200000)⟩, ⟨areaIndex (1,6,7), true, (50421/200000)⟩, ⟨areaIndex (2,5,8), true, (53687/125000)⟩, ⟨areaIndex (0,7,8), true, (228907/1000000)⟩, ⟨areaIndex (4,1,9), true, (25459/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 83, [40, 49, 409, 29, 20, 399, 309], ⟨areaIndex (0,6,8), true, (30801/250000)⟩⟩, ⟨.polynomial 84, [430, 393, 54, 419, 427, 73, 381], ⟨areaIndex (2,4,7), true, (52757/500000)⟩⟩, ⟨.polynomial 62, [406, 46, 402, 397, 405, 394, 36], ⟨areaIndex (3,4,7), true, (20109/125000)⟩⟩, ⟨.polynomial 70, [30, 13, 26, 405, 56, 398, 55], ⟨areaIndex (2,5,7), true, (98603/500000)⟩⟩, ⟨.polynomial 29, [411, 413, 27, 19, 57, 37, 380], ⟨areaIndex (1,6,8), true, (287779/1000000)⟩⟩, ⟨.polynomial 30, [24, 51, 42], ⟨areaIndex (0,3,4), true, (540477/1000000)⟩⟩, ⟨.polynomial 90, [25, 53, 409], ⟨areaIndex (0,3,5), true, (34493/62500)⟩⟩, ⟨.polynomial 31, [26, 52, 406], ⟨areaIndex (0,3,7), true, (453137/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,3,7), true, (453137/1000000)⟩, ⟨areaIndex (0,3,5), true, (34493/62500)⟩, ⟨areaIndex (0,3,4), true, (540477/1000000)⟩, ⟨areaIndex (1,6,8), true, (287779/1000000)⟩, ⟨areaIndex (2,5,7), true, (98603/500000)⟩, ⟨areaIndex (3,4,7), true, (20109/125000)⟩, ⟨areaIndex (2,4,7), true, (52757/500000)⟩, ⟨areaIndex (0,6,8), true, (30801/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 72, [27, 7, 23], ⟨areaIndex (0,3,8), true, (22153/62500)⟩⟩, ⟨.polynomial 32, [427, 20, 404], ⟨areaIndex (0,4,5), true, (18477/50000)⟩⟩, ⟨.polynomial 33, [428, 13, 402], ⟨areaIndex (0,4,1), true, (100643/200000)⟩⟩, ⟨.polynomial 34, [28, 12, 48], ⟨areaIndex (2,3,4), true, (255041/500000)⟩⟩, ⟨.polynomial 35, [29, 14, 415], ⟨areaIndex (2,3,5), true, (291019/500000)⟩⟩, ⟨.polynomial 91, [66, 387, 35], ⟨areaIndex (2,1,8), true, (538417/1000000)⟩⟩, ⟨.polynomial 85, [31, 14, 413], ⟨areaIndex (2,3,7), true, (435449/1000000)⟩⟩, ⟨.polynomial 36, [13, 11, 410], ⟨areaIndex (2,4,5), true, (9893/25000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,4,5), true, (9893/25000)⟩, ⟨areaIndex (2,3,7), true, (435449/1000000)⟩, ⟨areaIndex (2,1,8), true, (538417/1000000)⟩, ⟨areaIndex (2,3,5), true, (291019/500000)⟩, ⟨areaIndex (2,3,4), true, (255041/500000)⟩, ⟨areaIndex (0,4,1), true, (100643/200000)⟩, ⟨areaIndex (0,4,5), true, (18477/50000)⟩, ⟨areaIndex (0,3,8), true, (22153/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [14, 57, 408], ⟨areaIndex (2,4,1), true, (628167/1000000)⟩⟩, ⟨.polynomial 37, [14, 419, 412], ⟨areaIndex (3,4,5), true, (43359/125000)⟩⟩, ⟨.polynomial 38, [418, 417, 22], ⟨areaIndex (3,1,7), true, (87621/200000)⟩⟩, ⟨.polynomial 39, [419, 34, 14], ⟨areaIndex (3,1,8), true, (242371/500000)⟩⟩, ⟨.polynomial 92, [412, 64, 24], ⟨areaIndex (4,1,6), true, (227097/500000)⟩⟩, ⟨.polynomial 86, [6, 395], ⟨areaIndex (2,7,8), true, (50193/200000)⟩⟩, ⟨.polynomial 41, [10], ⟨areaIndex (2,3,1), true, (255041/500000)⟩⟩, ⟨.polynomial 43, [35], ⟨areaIndex (3,4,1), false, (434729/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,4,1), false, (434729/500000)⟩, ⟨areaIndex (2,3,1), true, (255041/500000)⟩, ⟨areaIndex (2,7,8), true, (50193/200000)⟩, ⟨areaIndex (4,1,6), true, (227097/500000)⟩, ⟨areaIndex (3,1,8), true, (242371/500000)⟩, ⟨areaIndex (3,1,7), true, (87621/200000)⟩, ⟨areaIndex (3,4,5), true, (43359/125000)⟩, ⟨areaIndex (2,4,1), true, (628167/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 44, [6], ⟨areaIndex (3,5,1), false, (81641/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [402, 417, 28, 443, 34, 1], ⟨areaIndex (3,1,7), false, (305223/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [403, 418, 29, 444, 17, 431, 6], ⟨areaIndex (3,7,8), true, (86837/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [404, 419, 30, 445, 26, 60, 22], ⟨areaIndex (6,7,8), true, (142043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [404, 65, 29, 45, 455, 21, 18], ⟨areaIndex (0,5,6), true, (68049/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [403, 44, 438, 46, 457, 23, 43], ⟨areaIndex (0,4,6), true, (135487/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [404, 45, 439, 47, 62, 22, 36], ⟨areaIndex (0,6,7), true, (239067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [405, 46, 440, 48, 29, 28, 418], ⟨areaIndex (4,6,7), true, (22113/200000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (4,6,7), true, (22113/200000)⟩, ⟨areaIndex (0,6,7), true, (239067/1000000)⟩, ⟨areaIndex (0,4,6), true, (135487/500000)⟩, ⟨areaIndex (0,5,6), true, (68049/200000)⟩, ⟨areaIndex (6,7,8), true, (142043/1000000)⟩, ⟨areaIndex (3,7,8), true, (86837/500000)⟩, ⟨areaIndex (3,1,7), false, (305223/500000)⟩, ⟨areaIndex (3,5,1), false, (81641/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [406, 47, 441, 49, 442, 436, 418], ⟨areaIndex (5,1,6), true, (332627/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [405, 428, 435, 30, 26, 23], ⟨areaIndex (0,5,7), true, (4607/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [406, 429, 436, 31, 11, 17, 444], ⟨areaIndex (2,1,7), true, (54229/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [407, 430, 437, 32, 43, 42, 420], ⟨areaIndex (1,7,9), true, (27593/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 3, 436, 439, 465, 463, 462], ⟨areaIndex (0,2,6), true, (5229/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 4, 437, 440, 30, 46], ⟨areaIndex (0,3,6), true, (12959/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [13, 5, 438, 441, 25, 15], ⟨areaIndex (2,3,6), true, (38877/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [14, 6, 439, 442, 21, 446], ⟨areaIndex (3,4,6), true, (148211/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,4,6), true, (148211/1000000)⟩, ⟨areaIndex (2,3,6), true, (38877/250000)⟩, ⟨areaIndex (0,3,6), true, (12959/100000)⟩, ⟨areaIndex (0,2,6), true, (5229/50000)⟩, ⟨areaIndex (1,7,9), true, (27593/250000)⟩, ⟨areaIndex (2,1,7), true, (54229/125000)⟩, ⟨areaIndex (0,5,7), true, (4607/25000)⟩, ⟨areaIndex (5,1,6), true, (332627/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,8, false⟩, [15, 7, 440, 443, 58, 20], ⟨areaIndex (3,6,8), true, (53019/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 8, 441, 444, 413, 363], ⟨areaIndex (4,5,6), false, (188079/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [17, 9, 442, 445, 18, 54], ⟨areaIndex (4,1,6), false, (603263/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 10, 443, 446, 18], ⟨areaIndex (5,1,6), false, (58391/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [18, 48, 443, 444, 449, 435, 431], ⟨areaIndex (4,6,8), true, (15167/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [3, 429, 13, 440, 473, 472, 8], ⟨areaIndex (0,2,7), true, (35581/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [3, 50, 14, 438, 22, 62], ⟨areaIndex (3,1,7), false, (151483/250000)⟩⟩, ⟨.polynomial 46, [9, 17, 7], ⟨areaIndex (0,3,4), true, (21951/40000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,3,4), true, (21951/40000)⟩, ⟨areaIndex (3,1,7), false, (151483/250000)⟩, ⟨areaIndex (0,2,7), true, (35581/250000)⟩, ⟨areaIndex (4,6,8), true, (15167/125000)⟩, ⟨areaIndex (5,1,6), false, (58391/125000)⟩, ⟨areaIndex (4,1,6), false, (603263/1000000)⟩, ⟨areaIndex (4,5,6), false, (188079/500000)⟩, ⟨areaIndex (3,6,8), true, (53019/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 87, [10, 19, 451], ⟨areaIndex (0,3,5), true, (112567/200000)⟩⟩, ⟨.polynomial 47, [11, 18, 448], ⟨areaIndex (0,3,7), true, (461657/1000000)⟩⟩, ⟨.polynomial 48, [468, 16, 445], ⟨areaIndex (0,4,5), true, (9257/25000)⟩⟩, ⟨.polynomial 49, [12, 52, 11], ⟨areaIndex (2,3,4), true, (515593/1000000)⟩⟩, ⟨.polynomial 65, [13, 54, 455], ⟨areaIndex (2,3,5), true, (586381/1000000)⟩⟩, ⟨.polynomial 75, [14, 462, 12], ⟨areaIndex (2,3,8), true, (177273/500000)⟩⟩, ⟨.polynomial 75, [428, 463, 13], ⟨areaIndex (2,3,6), false, (234369/1000000)⟩⟩, ⟨.polynomial 51, [53, 20, 447], ⟨areaIndex (2,4,1), true, (316173/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,4,1), true, (316173/500000)⟩, ⟨areaIndex (2,3,6), false, (234369/1000000)⟩, ⟨areaIndex (2,3,8), true, (177273/500000)⟩, ⟨areaIndex (2,3,5), true, (586381/1000000)⟩, ⟨areaIndex (2,3,4), true, (515593/1000000)⟩, ⟨areaIndex (0,4,5), true, (9257/25000)⟩, ⟨areaIndex (0,3,7), true, (461657/1000000)⟩, ⟨areaIndex (0,3,5), true, (112567/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 93, [16, 456, 35], ⟨areaIndex (3,4,1), true, (139081/200000)⟩⟩, ⟨.polynomial 88, [457, 16, 52], ⟨areaIndex (3,1,8), true, (486817/1000000)⟩⟩, ⟨.polynomial 52, [453, 26, 442], ⟨areaIndex (4,5,6), true, (59313/200000)⟩⟩, ⟨.polynomial 94, [451, 27, 63], ⟨areaIndex (4,1,6), true, (45567/100000)⟩⟩, ⟨.polynomial 77, [489, 65, 487, 6, 435], ⟨areaIndex (0,2,8), true, (16891/125000)⟩⟩, ⟨.polynomial 89, [12, 461, 70, 464, 36], ⟨areaIndex (0,3,6), true, (131149/1000000)⟩⟩, ⟨.polynomial 4, [9, 467, 8, 44, 438], ⟨areaIndex (3,5,8), true, (268967/1000000)⟩⟩, ⟨.polynomial 54, [10, 463, 40, 466, 38], ⟨areaIndex (2,3,6), true, (156127/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,3,6), true, (156127/1000000)⟩, ⟨areaIndex (3,5,8), true, (268967/1000000)⟩, ⟨areaIndex (0,3,6), true, (131149/1000000)⟩, ⟨areaIndex (0,2,8), true, (16891/125000)⟩, ⟨areaIndex (4,1,6), true, (45567/100000)⟩, ⟨areaIndex (4,5,6), true, (59313/200000)⟩, ⟨areaIndex (3,1,8), true, (486817/1000000)⟩, ⟨areaIndex (3,4,1), true, (139081/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 54, [9, 39, 41, 467, 11], ⟨areaIndex (3,1,6), false, (45037/250000)⟩⟩, ⟨.polynomial 78, [468, 7, 2, 465, 40], ⟨areaIndex (3,6,8), true, (107617/1000000)⟩⟩, ⟨.polynomial 8, [18, 457, 55, 471, 42], ⟨areaIndex (0,4,8), true, (229921/1000000)⟩⟩, ⟨.polynomial 9, [15, 458, 11, 472, 43], ⟨areaIndex (2,4,8), true, (116543/500000)⟩⟩, ⟨.polynomial 67, [50, 75, 11, 462, 438], ⟨areaIndex (4,5,1), true, (32951/250000)⟩⟩, ⟨.polynomial 10, [20, 464, 18, 471, 441], ⟨areaIndex (0,5,7), true, (186617/1000000)⟩⟩, ⟨.polynomial 11, [474, 465, 472, 1, 442], ⟨areaIndex (5,1,7), true, (133353/1000000)⟩⟩, ⟨.polynomial 12, [497, 14, 60, 48, 444], ⟨areaIndex (0,3,1), true, (73327/200000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,3,1), true, (73327/200000)⟩, ⟨areaIndex (5,1,7), true, (133353/1000000)⟩, ⟨areaIndex (0,5,7), true, (186617/1000000)⟩, ⟨areaIndex (4,5,1), true, (32951/250000)⟩, ⟨areaIndex (2,4,8), true, (116543/500000)⟩, ⟨areaIndex (0,4,8), true, (229921/1000000)⟩, ⟨areaIndex (3,6,8), true, (107617/1000000)⟩, ⟨areaIndex (3,1,6), false, (45037/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 95, [498, 79, 489, 16, 449], ⟨areaIndex (2,1,9), true, (93821/1000000)⟩⟩, ⟨.polynomial 96, [50, 37, 0, 54, 392], ⟨areaIndex (3,1,9), true, (37549/250000)⟩⟩, ⟨.polynomial 59, [17, 459, 0, 5, 49], ⟨areaIndex (4,1,9), true, (12933/100000)⟩⟩, ⟨.polynomial 97, [478, 15, 475, 16, 31], ⟨areaIndex (3,4,6), true, (149761/1000000)⟩⟩, ⟨.polynomial 68, [467, 26, 18, 494, 481, 79, 52], ⟨areaIndex (0,7,8), true, (117071/500000)⟩⟩, ⟨.polynomial 80, [468, 24, 19, 61, 482, 487, 53], ⟨areaIndex (2,5,8), true, (446487/1000000)⟩⟩, ⟨.polynomial 81, [478, 56, 477, 64, 59, 487, 452], ⟨areaIndex (1,6,7), true, (263393/1000000)⟩⟩, ⟨.polynomial 23, [68, 481, 471, 30, 497, 483, 451], ⟨areaIndex (0,1,7), true, (320197/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,1,7), true, (320197/1000000)⟩, ⟨areaIndex (1,6,7), true, (263393/1000000)⟩, ⟨areaIndex (2,5,8), true, (446487/1000000)⟩, ⟨areaIndex (0,7,8), true, (117071/500000)⟩, ⟨areaIndex (3,4,6), true, (149761/1000000)⟩, ⟨areaIndex (4,1,9), true, (12933/100000)⟩, ⟨areaIndex (3,1,9), true, (37549/250000)⟩, ⟨areaIndex (2,1,9), true, (93821/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 60, [64, 480, 21, 57, 81, 484, 56], ⟨areaIndex (2,5,6), true, (8667/25000)⟩⟩, ⟨.polynomial 61, [36, 58, 490, 24, 13, 481, 450], ⟨areaIndex (2,4,6), true, (214841/1000000)⟩⟩, ⟨.polynomial 82, [54, 59, 60, 482, 491, 63, 451], ⟨areaIndex (2,6,7), true, (197879/1000000)⟩⟩, ⟨.polynomial 83, [46, 56, 492, 33, 22, 482, 392], ⟨areaIndex (0,6,8), true, (6309/50000)⟩⟩, ⟨.polynomial 84, [513, 476, 61, 502, 510, 81, 464], ⟨areaIndex (2,4,7), true, (107649/1000000)⟩⟩, ⟨.polynomial 62, [489, 53, 485, 480, 488, 477, 41], ⟨areaIndex (3,4,7), true, (20457/125000)⟩⟩, ⟨.polynomial 70, [34, 15, 30, 488, 63, 481, 62], ⟨areaIndex (2,5,7), true, (50319/250000)⟩⟩, ⟨.polynomial 29, [30, 496, 31, 21, 64, 42, 463], ⟨areaIndex (1,6,8), true, (73719/250000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (1,6,8), true, (73719/250000)⟩, ⟨areaIndex (2,5,7), true, (50319/250000)⟩, ⟨areaIndex (3,4,7), true, (20457/125000)⟩, ⟨areaIndex (2,4,7), true, (107649/1000000)⟩, ⟨areaIndex (0,6,8), true, (6309/50000)⟩, ⟨areaIndex (2,6,7), true, (197879/1000000)⟩, ⟨areaIndex (2,4,6), true, (214841/1000000)⟩, ⟨areaIndex (2,5,6), true, (8667/25000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 30, [26, 58, 12], ⟨areaIndex (0,3,4), true, (137971/250000)⟩⟩, ⟨.polynomial 90, [27, 60, 492], ⟨areaIndex (0,3,5), true, (282197/500000)⟩⟩, ⟨.polynomial 31, [28, 59, 489], ⟨areaIndex (0,3,7), true, (28951/62500)⟩⟩, ⟨.polynomial 72, [29, 7, 25], ⟨areaIndex (0,3,8), true, (182473/500000)⟩⟩, ⟨.polynomial 32, [510, 22, 487], ⟨areaIndex (0,4,5), true, (372617/1000000)⟩⟩, ⟨.polynomial 33, [511, 13, 485], ⟨areaIndex (0,4,1), true, (506197/1000000)⟩⟩, ⟨.polynomial 34, [30, 12, 18], ⟨areaIndex (2,3,4), true, (520729/1000000)⟩⟩, ⟨.polynomial 35, [31, 14, 498], ⟨areaIndex (2,3,5), true, (595807/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,3,5), true, (595807/1000000)⟩, ⟨areaIndex (2,3,4), true, (520729/1000000)⟩, ⟨areaIndex (0,4,1), true, (506197/1000000)⟩, ⟨areaIndex (0,4,5), true, (372617/1000000)⟩, ⟨areaIndex (0,3,8), true, (182473/500000)⟩, ⟨areaIndex (0,3,7), true, (28951/62500)⟩, ⟨areaIndex (0,3,5), true, (282197/500000)⟩, ⟨areaIndex (0,3,4), true, (137971/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 91, [73, 470, 38], ⟨areaIndex (2,1,8), true, (140873/250000)⟩⟩, ⟨.polynomial 85, [33, 14, 496], ⟨areaIndex (2,3,7), true, (223503/500000)⟩⟩, ⟨.polynomial 36, [13, 11, 493], ⟨areaIndex (2,4,5), true, (16077/40000)⟩⟩, ⟨.polynomial 73, [14, 64, 491], ⟨areaIndex (2,4,1), true, (634481/1000000)⟩⟩, ⟨.polynomial 37, [14, 502, 495], ⟨areaIndex (3,4,5), true, (43707/125000)⟩⟩, ⟨.polynomial 98, [25, 501, 41], ⟨areaIndex (3,4,1), true, (698431/1000000)⟩⟩, ⟨.polynomial 38, [502, 501, 23], ⟨areaIndex (3,1,7), true, (449393/1000000)⟩⟩, ⟨.polynomial 39, [503, 37, 15], ⟨areaIndex (3,1,8), true, (495493/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (3,1,8), true, (495493/1000000)⟩, ⟨areaIndex (3,1,7), true, (449393/1000000)⟩, ⟨areaIndex (3,4,1), true, (698431/1000000)⟩, ⟨areaIndex (3,4,5), true, (43707/125000)⟩, ⟨areaIndex (2,4,1), true, (634481/1000000)⟩, ⟨areaIndex (2,4,5), true, (16077/40000)⟩, ⟨areaIndex (2,3,7), true, (223503/500000)⟩, ⟨areaIndex (2,1,8), true, (140873/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 92, [496, 72, 25], ⟨areaIndex (4,1,6), true, (233479/500000)⟩⟩, ⟨.polynomial 86, [7, 479], ⟨areaIndex (2,7,8), true, (128813/500000)⟩⟩, ⟨.polynomial 41, [11], ⟨areaIndex (2,3,1), true, (520729/1000000)⟩⟩, ⟨.polynomial 43, [38], ⟨areaIndex (3,4,1), false, (217049/250000)⟩⟩, ⟨.polynomial 43, [6], ⟨areaIndex (4,5,1), false, (301569/1000000)⟩⟩, ⟨.polynomial 44, [8], ⟨areaIndex (3,5,1), false, (81293/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [487, 502, 30, 528, 18, 515, 6], ⟨areaIndex (3,7,8), true, (88149/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [488, 503, 31, 529, 27, 66, 23], ⟨areaIndex (6,7,8), true, (143367/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (6,7,8), true, (143367/1000000)⟩, ⟨areaIndex (3,7,8), true, (88149/500000)⟩, ⟨areaIndex (3,5,1), false, (81293/125000)⟩, ⟨areaIndex (4,5,1), false, (301569/1000000)⟩, ⟨areaIndex (3,4,1), false, (217049/250000)⟩, ⟨areaIndex (2,3,1), true, (520729/1000000)⟩, ⟨areaIndex (2,7,8), true, (128813/500000)⟩, ⟨areaIndex (4,1,6), true, (233479/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [488, 36, 30, 48, 539, 22, 19], ⟨areaIndex (0,5,6), true, (348209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [487, 47, 522, 49, 541, 24, 46], ⟨areaIndex (0,4,6), true, (275369/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [488, 48, 523, 50, 68, 23, 37], ⟨areaIndex (0,6,7), true, (7633/31250)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [489, 49, 524, 51, 30, 29, 502], ⟨areaIndex (4,6,7), true, (55899/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [490, 50, 525, 52, 526, 520, 502], ⟨areaIndex (5,1,6), true, (333431/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [489, 512, 519, 31, 27, 24], ⟨areaIndex (0,5,7), true, (46849/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [490, 513, 520, 32, 11, 18, 528], ⟨areaIndex (2,1,7), true, (54653/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [491, 514, 521, 33, 45, 44, 504], ⟨areaIndex (1,7,9), true, (13963/125000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (1,7,9), true, (13963/125000)⟩, ⟨areaIndex (2,1,7), true, (54653/125000)⟩, ⟨areaIndex (0,5,7), true, (46849/250000)⟩, ⟨areaIndex (5,1,6), true, (333431/1000000)⟩, ⟨areaIndex (4,6,7), true, (55899/500000)⟩, ⟨areaIndex (0,6,7), true, (7633/31250)⟩, ⟨areaIndex (0,4,6), true, (275369/1000000)⟩, ⟨areaIndex (0,5,6), true, (348209/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 3, 520, 523, 549, 547, 546], ⟨areaIndex (0,2,6), true, (104629/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 4, 521, 524, 31, 49], ⟨areaIndex (0,3,6), true, (66569/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [12, 5, 522, 525, 26, 15], ⟨areaIndex (2,3,6), true, (79833/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [13, 6, 523, 526, 22, 21], ⟨areaIndex (3,4,6), true, (149877/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,8, false⟩, [14, 7, 524, 527, 61, 20], ⟨areaIndex (3,6,8), true, (54659/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 8, 525, 528, 497, 16], ⟨areaIndex (4,5,6), false, (46893/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [16, 9, 526, 529, 18, 57], ⟨areaIndex (4,1,6), false, (300521/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 10, 527, 530, 17], ⟨areaIndex (5,1,6), false, (58043/125000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (5,1,6), false, (58043/125000)⟩, ⟨areaIndex (4,1,6), false, (300521/500000)⟩, ⟨areaIndex (4,5,6), false, (46893/125000)⟩, ⟨areaIndex (3,6,8), true, (54659/500000)⟩, ⟨areaIndex (3,4,6), true, (149877/1000000)⟩, ⟨areaIndex (2,3,6), true, (79833/500000)⟩, ⟨areaIndex (0,3,6), true, (66569/500000)⟩, ⟨areaIndex (0,2,6), true, (104629/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [81, 49, 527, 528, 533, 519, 515], ⟨areaIndex (4,6,8), true, (121547/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [3, 513, 13, 524, 557, 556, 8], ⟨areaIndex (0,2,7), true, (142677/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [3, 51, 14, 522, 22, 65], ⟨areaIndex (3,1,7), false, (600243/1000000)⟩⟩, ⟨.polynomial 46, [9, 17, 7], ⟨areaIndex (0,3,4), true, (34899/62500)⟩⟩, ⟨.polynomial 87, [10, 19, 535], ⟨areaIndex (0,3,5), true, (574347/1000000)⟩⟩, ⟨.polynomial 47, [11, 18, 532], ⟨areaIndex (0,3,7), true, (235197/500000)⟩⟩, ⟨.polynomial 48, [552, 16, 529], ⟨areaIndex (0,4,5), true, (93349/250000)⟩⟩, ⟨.polynomial 49, [12, 53, 11], ⟨areaIndex (2,3,4), true, (16387/31250)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (2,3,4), true, (16387/31250)⟩, ⟨areaIndex (0,4,5), true, (93349/250000)⟩, ⟨areaIndex (0,3,7), true, (235197/500000)⟩, ⟨areaIndex (0,3,5), true, (574347/1000000)⟩, ⟨areaIndex (0,3,4), true, (34899/62500)⟩, ⟨areaIndex (3,1,7), false, (600243/1000000)⟩, ⟨areaIndex (0,2,7), true, (142677/1000000)⟩, ⟨areaIndex (4,6,8), true, (121547/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 65, [13, 55, 539], ⟨areaIndex (2,3,5), true, (299673/500000)⟩⟩, ⟨.polynomial 75, [14, 546, 12], ⟨areaIndex (2,3,8), true, (5656/15625)⟩⟩, ⟨.polynomial 75, [512, 547, 13], ⟨areaIndex (2,3,6), false, (231089/1000000)⟩⟩, ⟨.polynomial 51, [54, 20, 531], ⟨areaIndex (2,4,1), true, (637873/1000000)⟩⟩, ⟨.polynomial 93, [16, 540, 35], ⟨areaIndex (3,4,1), true, (141967/200000)⟩⟩, ⟨.polynomial 88, [541, 16, 53], ⟨areaIndex (3,1,8), true, (248597/500000)⟩⟩, ⟨.polynomial 52, [537, 26, 526], ⟨areaIndex (4,5,6), true, (148899/500000)⟩⟩, ⟨.polynomial 94, [535, 27, 64], ⟨areaIndex (4,1,6), true, (468191/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (4,1,6), true, (468191/1000000)⟩, ⟨areaIndex (4,5,6), true, (148899/500000)⟩, ⟨areaIndex (3,1,8), true, (248597/500000)⟩, ⟨areaIndex (3,4,1), true, (141967/200000)⟩, ⟨areaIndex (2,4,1), true, (637873/1000000)⟩, ⟨areaIndex (2,3,6), false, (231089/1000000)⟩, ⟨areaIndex (2,3,8), true, (5656/15625)⟩, ⟨areaIndex (2,3,5), true, (299673/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 77, [573, 66, 571, 6, 519], ⟨areaIndex (0,2,8), true, (34737/250000)⟩⟩, ⟨.polynomial 89, [12, 545, 73, 548, 35], ⟨areaIndex (0,3,6), true, (134561/1000000)⟩⟩, ⟨.polynomial 4, [9, 551, 8, 45, 522], ⟨areaIndex (3,5,8), true, (27623/100000)⟩⟩, ⟨.polynomial 54, [10, 547, 40, 550, 37], ⟨areaIndex (2,3,6), true, (40043/250000)⟩⟩, ⟨.polynomial 54, [9, 38, 41, 551, 11], ⟨areaIndex (3,1,6), false, (5311/31250)⟩⟩, ⟨.polynomial 78, [552, 7, 2, 549, 39], ⟨areaIndex (3,6,8), true, (553/5000)⟩⟩, ⟨.polynomial 8, [18, 541, 56, 555, 42], ⟨areaIndex (0,4,8), true, (233663/1000000)⟩⟩, ⟨.polynomial 9, [15, 542, 11, 556, 43], ⟨areaIndex (2,4,8), true, (118421/500000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,4,8), true, (118421/500000)⟩, ⟨areaIndex (0,4,8), true, (233663/1000000)⟩, ⟨areaIndex (3,6,8), true, (553/5000)⟩, ⟨areaIndex (3,1,6), false, (5311/31250)⟩, ⟨areaIndex (2,3,6), true, (40043/250000)⟩, ⟨areaIndex (3,5,8), true, (27623/100000)⟩, ⟨areaIndex (0,3,6), true, (134561/1000000)⟩, ⟨areaIndex (0,2,8), true, (34737/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 67, [51, 77, 11, 546, 522], ⟨areaIndex (4,5,1), true, (134721/1000000)⟩⟩, ⟨.polynomial 10, [20, 548, 18, 555, 525], ⟨areaIndex (0,5,7), true, (94771/500000)⟩⟩, ⟨.polynomial 11, [558, 549, 556, 1, 526], ⟨areaIndex (5,1,7), true, (133937/1000000)⟩⟩, ⟨.polynomial 12, [581, 14, 61, 48, 528], ⟨areaIndex (0,3,1), true, (7521/20000)⟩⟩, ⟨.polynomial 95, [582, 81, 573, 16, 533], ⟨areaIndex (2,1,9), true, (18951/200000)⟩⟩, ⟨.polynomial 96, [50, 37, 0, 54, 476], ⟨areaIndex (3,1,9), true, (77679/500000)⟩⟩, ⟨.polynomial 99, [562, 549, 16, 5, 50], ⟨areaIndex (5,1,8), true, (15567/62500)⟩⟩, ⟨.polynomial 59, [18, 544, 1, 6, 49], ⟨areaIndex (4,1,9), true, (13369/100000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (4,1,9), true, (13369/100000)⟩, ⟨areaIndex (5,1,8), true, (15567/62500)⟩, ⟨areaIndex (3,1,9), true, (77679/500000)⟩, ⟨areaIndex (2,1,9), true, (18951/200000)⟩, ⟨areaIndex (0,3,1), true, (7521/20000)⟩, ⟨areaIndex (5,1,7), true, (133937/1000000)⟩, ⟨areaIndex (0,5,7), true, (94771/500000)⟩, ⟨areaIndex (4,5,1), true, (134721/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 97, [563, 16, 560, 17, 32], ⟨areaIndex (3,4,6), true, (76707/500000)⟩⟩, ⟨.polynomial 68, [552, 27, 19, 579, 566, 81, 53], ⟨areaIndex (0,7,8), true, (238721/1000000)⟩⟩, ⟨.polynomial 80, [553, 25, 20, 63, 567, 572, 54], ⟨areaIndex (2,5,8), true, (229793/500000)⟩⟩, ⟨.polynomial 81, [563, 57, 562, 66, 60, 572, 537], ⟨areaIndex (1,6,7), true, (2181/8000)⟩⟩, ⟨.polynomial 23, [70, 566, 556, 31, 582, 568, 536], ⟨areaIndex (0,1,7), true, (40387/125000)⟩⟩, ⟨.polynomial 60, [66, 565, 22, 58, 83, 569, 57], ⟨areaIndex (2,5,6), true, (354053/1000000)⟩⟩, ⟨.polynomial 61, [37, 59, 575, 25, 14, 566, 535], ⟨areaIndex (2,4,6), true, (54831/250000)⟩⟩, ⟨.polynomial 82, [55, 60, 61, 567, 576, 64, 536], ⟨areaIndex (2,6,7), true, (20349/100000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (2,6,7), true, (20349/100000)⟩, ⟨areaIndex (2,4,6), true, (54831/250000)⟩, ⟨areaIndex (2,5,6), true, (354053/1000000)⟩, ⟨areaIndex (0,1,7), true, (40387/125000)⟩, ⟨areaIndex (1,6,7), true, (2181/8000)⟩, ⟨areaIndex (2,5,8), true, (229793/500000)⟩, ⟨areaIndex (0,7,8), true, (238721/1000000)⟩, ⟨areaIndex (3,4,6), true, (76707/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 83, [47, 57, 577, 34, 23, 567, 477], ⟨areaIndex (0,6,8), true, (25733/200000)⟩⟩, ⟨.polynomial 84, [598, 561, 62, 587, 595, 83, 549], ⟨areaIndex (2,4,7), true, (54771/500000)⟩⟩, ⟨.polynomial 62, [574, 54, 570, 565, 573, 562, 42], ⟨areaIndex (3,4,7), true, (83029/500000)⟩⟩, ⟨.polynomial 70, [35, 16, 31, 573, 64, 566, 63], ⟨areaIndex (2,5,7), true, (51251/250000)⟩⟩, ⟨.polynomial 29, [31, 581, 32, 22, 65, 43, 548], ⟨areaIndex (1,6,8), true, (302817/1000000)⟩⟩, ⟨.polynomial 30, [27, 59, 12], ⟨areaIndex (0,3,4), true, (35209/62500)⟩⟩, ⟨.polynomial 90, [28, 61, 577], ⟨areaIndex (0,3,5), true, (57577/100000)⟩⟩, ⟨.polynomial 31, [29, 60, 574], ⟨areaIndex (0,3,7), true, (471817/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,3,7), true, (471817/1000000)⟩, ⟨areaIndex (0,3,5), true, (57577/100000)⟩, ⟨areaIndex (0,3,4), true, (35209/62500)⟩, ⟨areaIndex (1,6,8), true, (302817/1000000)⟩, ⟨areaIndex (2,5,7), true, (51251/250000)⟩, ⟨areaIndex (3,4,7), true, (83029/500000)⟩, ⟨areaIndex (2,4,7), true, (54771/500000)⟩, ⟨areaIndex (0,6,8), true, (25733/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 72, [30, 7, 26], ⟨areaIndex (0,3,8), true, (186913/500000)⟩⟩, ⟨.polynomial 32, [595, 23, 572], ⟨areaIndex (0,4,5), true, (187771/500000)⟩⟩, ⟨.polynomial 33, [596, 13, 570], ⟨areaIndex (0,4,1), true, (63637/125000)⟩⟩, ⟨.polynomial 34, [31, 12, 18], ⟨areaIndex (2,3,4), true, (53291/100000)⟩⟩, ⟨.polynomial 35, [32, 14, 583], ⟨areaIndex (2,3,5), true, (24289/40000)⟩⟩, ⟨.polynomial 100, [74, 42, 581], ⟨areaIndex (2,1,6), true, (4783/12500)⟩⟩, ⟨.polynomial 91, [75, 556, 40], ⟨areaIndex (2,1,8), true, (146129/250000)⟩⟩, ⟨.polynomial 85, [35, 15, 582], ⟨areaIndex (2,3,7), true, (228331/500000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,3,7), true, (228331/500000)⟩, ⟨areaIndex (2,1,8), true, (146129/250000)⟩, ⟨areaIndex (2,1,6), true, (4783/12500)⟩, ⟨areaIndex (2,3,5), true, (24289/40000)⟩, ⟨areaIndex (2,3,4), true, (53291/100000)⟩, ⟨areaIndex (0,4,1), true, (63637/125000)⟩, ⟨areaIndex (0,4,5), true, (187771/500000)⟩, ⟨areaIndex (0,3,8), true, (186913/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 36, [14, 12, 579], ⟨areaIndex (2,4,5), true, (203773/500000)⟩⟩, ⟨.polynomial 73, [15, 66, 577], ⟨areaIndex (2,4,1), true, (319883/500000)⟩⟩, ⟨.polynomial 37, [15, 588, 581], ⟨areaIndex (3,4,5), true, (176029/500000)⟩⟩, ⟨.polynomial 98, [26, 587, 43], ⟨areaIndex (3,4,1), true, (142921/200000)⟩⟩, ⟨.polynomial 38, [588, 587, 24], ⟨areaIndex (3,1,7), true, (3669/8000)⟩⟩, ⟨.polynomial 39, [589, 39, 16], ⟨areaIndex (3,1,8), true, (506417/1000000)⟩⟩, ⟨.polynomial 92, [582, 74, 26], ⟨areaIndex (4,1,6), true, (477423/1000000)⟩⟩, ⟨.polynomial 86, [7, 565], ⟨areaIndex (2,7,8), true, (263191/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (2,7,8), true, (263191/1000000)⟩, ⟨areaIndex (4,1,6), true, (477423/1000000)⟩, ⟨areaIndex (3,1,8), true, (506417/1000000)⟩, ⟨areaIndex (3,1,7), true, (3669/8000)⟩, ⟨areaIndex (3,4,1), true, (142921/200000)⟩, ⟨areaIndex (3,4,5), true, (176029/500000)⟩, ⟨areaIndex (2,4,1), true, (319883/500000)⟩, ⟨areaIndex (2,4,5), true, (203773/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 41, [12], ⟨areaIndex (2,3,1), true, (53291/100000)⟩⟩, ⟨.polynomial 43, [40], ⟨areaIndex (3,4,1), false, (865279/1000000)⟩⟩, ⟨.polynomial 43, [6], ⟨areaIndex (4,5,1), false, (57079/200000)⟩⟩, ⟨.polynomial 44, [8], ⟨areaIndex (3,5,1), false, (323971/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [573, 588, 31, 614, 19, 601, 6], ⟨areaIndex (3,7,8), true, (22343/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [573, 36, 30, 49, 624, 22, 19], ⟨areaIndex (0,5,6), true, (89141/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [572, 48, 607, 50, 626, 24, 47], ⟨areaIndex (0,4,6), true, (27973/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [573, 49, 608, 51, 69, 23, 37], ⟨areaIndex (0,6,7), true, (124399/500000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (0,6,7), true, (124399/500000)⟩, ⟨areaIndex (0,4,6), true, (27973/100000)⟩, ⟨areaIndex (0,5,6), true, (89141/250000)⟩, ⟨areaIndex (3,7,8), true, (22343/125000)⟩, ⟨areaIndex (3,5,1), false, (323971/500000)⟩, ⟨areaIndex (4,5,1), false, (57079/200000)⟩, ⟨areaIndex (3,4,1), false, (865279/1000000)⟩, ⟨areaIndex (2,3,1), true, (53291/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [574, 50, 609, 52, 30, 29, 587], ⟨areaIndex (4,6,7), true, (56449/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [575, 51, 610, 53, 611, 605, 42], ⟨areaIndex (5,1,6), true, (83639/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [574, 597, 604, 31, 9, 16, 612], ⟨areaIndex (2,1,7), true, (440717/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [575, 598, 605, 32, 45, 43, 588], ⟨areaIndex (1,7,9), true, (14201/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [8, 2, 604, 607, 633, 631, 630], ⟨areaIndex (0,2,6), true, (3271/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [9, 3, 605, 608, 30, 49], ⟨areaIndex (0,3,6), true, (17077/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [10, 4, 606, 609, 25, 13], ⟨areaIndex (2,3,6), true, (32729/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,8, false⟩, [11, 5, 607, 610, 60, 17], ⟨areaIndex (3,6,8), true, (56167/500000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (3,6,8), true, (56167/500000)⟩, ⟨areaIndex (2,3,6), true, (32729/200000)⟩, ⟨areaIndex (0,3,6), true, (17077/125000)⟩, ⟨areaIndex (0,2,6), true, (3271/31250)⟩, ⟨areaIndex (1,7,9), true, (14201/125000)⟩, ⟨areaIndex (2,1,7), true, (440717/1000000)⟩, ⟨areaIndex (5,1,6), true, (83639/250000)⟩, ⟨areaIndex (4,6,7), true, (56449/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 6, 608, 611, 580, 13], ⟨areaIndex (4,5,6), false, (372489/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [13, 7, 609, 612, 15, 56], ⟨areaIndex (4,1,6), false, (597553/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 8, 610, 613, 14], ⟨areaIndex (5,1,6), false, (230971/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [80, 47, 610, 611, 616, 602, 598], ⟨areaIndex (4,6,8), true, (60909/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [3, 596, 11, 607, 640, 639, 7], ⟨areaIndex (0,2,7), true, (71587/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [3, 49, 12, 605, 19, 64], ⟨areaIndex (3,1,7), false, (296791/500000)⟩⟩, ⟨.polynomial 46, [8, 15, 53], ⟨areaIndex (0,3,4), true, (3561/6250)⟩⟩, ⟨.polynomial 87, [9, 17, 618], ⟨areaIndex (0,3,5), true, (29309/50000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,3,5), true, (29309/50000)⟩, ⟨areaIndex (0,3,4), true, (3561/6250)⟩, ⟨areaIndex (3,1,7), false, (296791/500000)⟩, ⟨areaIndex (0,2,7), true, (71587/500000)⟩, ⟨areaIndex (4,6,8), true, (60909/500000)⟩, ⟨areaIndex (5,1,6), false, (230971/500000)⟩, ⟨areaIndex (4,1,6), false, (597553/1000000)⟩, ⟨areaIndex (4,5,6), false, (372489/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 47, [10, 16, 615], ⟨areaIndex (0,3,7), true, (239207/500000)⟩⟩, ⟨.polynomial 49, [10, 50, 56], ⟨areaIndex (2,3,4), true, (536383/1000000)⟩⟩, ⟨.polynomial 65, [11, 52, 621], ⟨areaIndex (2,3,5), true, (305349/500000)⟩⟩, ⟨.polynomial 75, [12, 628, 11], ⟨areaIndex (2,3,8), true, (368979/1000000)⟩⟩, ⟨.polynomial 75, [594, 629, 12], ⟨areaIndex (2,3,6), false, (228073/1000000)⟩⟩, ⟨.polynomial 51, [51, 18, 613], ⟨areaIndex (2,4,1), true, (643259/1000000)⟩⟩, ⟨.polynomial 93, [61, 622, 31], ⟨areaIndex (3,4,1), true, (723837/1000000)⟩⟩, ⟨.polynomial 88, [623, 15, 50], ⟨areaIndex (3,1,8), true, (508151/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (3,1,8), true, (508151/1000000)⟩, ⟨areaIndex (3,4,1), true, (723837/1000000)⟩, ⟨areaIndex (2,4,1), true, (643259/1000000)⟩, ⟨areaIndex (2,3,6), false, (228073/1000000)⟩, ⟨areaIndex (2,3,8), true, (368979/1000000)⟩, ⟨areaIndex (2,3,5), true, (305349/500000)⟩, ⟨areaIndex (2,3,4), true, (536383/1000000)⟩, ⟨areaIndex (0,3,7), true, (239207/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 52, [619, 23, 608], ⟨areaIndex (4,5,6), true, (149449/500000)⟩⟩, ⟨.polynomial 94, [617, 24, 61], ⟨areaIndex (4,1,6), true, (478523/1000000)⟩⟩, ⟨.polynomial 101, [655, 41, 653, 8, 601], ⟨areaIndex (0,2,4), true, (87257/500000)⟩⟩, ⟨.polynomial 77, [656, 64, 654, 7, 602], ⟨areaIndex (0,2,8), true, (28437/200000)⟩⟩, ⟨.polynomial 89, [12, 628, 72, 631, 32], ⟨areaIndex (0,3,6), true, (13811/100000)⟩⟩, ⟨.polynomial 4, [10, 634, 9, 42, 605], ⟨areaIndex (3,5,8), true, (141439/500000)⟩⟩, ⟨.polynomial 54, [11, 630, 37, 633, 34], ⟨areaIndex (2,3,6), true, (164143/1000000)⟩⟩, ⟨.polynomial 78, [634, 7, 1, 631, 35], ⟨areaIndex (3,6,8), true, (113537/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (3,6,8), true, (113537/1000000)⟩, ⟨areaIndex (2,3,6), true, (164143/1000000)⟩, ⟨areaIndex (3,5,8), true, (141439/500000)⟩, ⟨areaIndex (0,3,6), true, (13811/100000)⟩, ⟨areaIndex (0,2,8), true, (28437/200000)⟩, ⟨areaIndex (0,2,4), true, (87257/500000)⟩, ⟨areaIndex (4,1,6), true, (478523/1000000)⟩, ⟨areaIndex (4,5,6), true, (149449/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 8, [17, 623, 53, 637, 38], ⟨areaIndex (0,4,8), true, (23843/100000)⟩⟩, ⟨.polynomial 9, [15, 624, 11, 638, 39], ⟨areaIndex (2,4,8), true, (30261/125000)⟩⟩, ⟨.polynomial 67, [47, 74, 11, 628, 604], ⟨areaIndex (4,5,1), true, (138533/1000000)⟩⟩, ⟨.polynomial 11, [639, 630, 637, 0, 607], ⟨areaIndex (5,1,7), true, (134699/1000000)⟩⟩, ⟨.polynomial 102, [49, 621, 640, 630, 41], ⟨areaIndex (3,5,9), true, (57811/200000)⟩⟩, ⟨.polynomial 12, [663, 14, 58, 44, 610], ⟨areaIndex (0,3,1), true, (386333/1000000)⟩⟩, ⟨.polynomial 103, [664, 80, 655, 45, 618], ⟨areaIndex (2,1,9), true, (12123/125000)⟩⟩, ⟨.polynomial 96, [46, 35, 0, 50, 558], ⟨areaIndex (3,1,9), true, (80973/500000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (3,1,9), true, (80973/500000)⟩, ⟨areaIndex (2,1,9), true, (12123/125000)⟩, ⟨areaIndex (0,3,1), true, (386333/1000000)⟩, ⟨areaIndex (3,5,9), true, (57811/200000)⟩, ⟨areaIndex (5,1,7), true, (134699/1000000)⟩, ⟨areaIndex (4,5,1), true, (138533/1000000)⟩, ⟨areaIndex (2,4,8), true, (30261/125000)⟩, ⟨areaIndex (0,4,8), true, (23843/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 59, [17, 625, 0, 5, 44], ⟨areaIndex (4,1,9), true, (69259/500000)⟩⟩, ⟨.polynomial 97, [644, 15, 641, 16, 30], ⟨areaIndex (3,4,6), true, (156513/1000000)⟩⟩, ⟨.polynomial 68, [633, 25, 18, 660, 647, 77, 48], ⟨areaIndex (0,7,8), true, (243601/1000000)⟩⟩, ⟨.polynomial 80, [634, 24, 19, 58, 648, 653, 49], ⟨areaIndex (2,5,8), true, (236593/500000)⟩⟩, ⟨.polynomial 104, [648, 653, 644, 0, 647, 61, 618], ⟨areaIndex (5,1,6), true, (341757/1000000)⟩⟩, ⟨.polynomial 81, [645, 53, 644, 62, 56, 654, 619], ⟨areaIndex (1,6,7), true, (280311/1000000)⟩⟩, ⟨.polynomial 23, [67, 648, 638, 30, 664, 650, 618], ⟨areaIndex (0,1,7), true, (163021/500000)⟩⟩, ⟨.polynomial 60, [62, 647, 22, 54, 80, 651, 53], ⟨areaIndex (2,5,6), true, (90873/250000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (2,5,6), true, (90873/250000)⟩, ⟨areaIndex (0,1,7), true, (163021/500000)⟩, ⟨areaIndex (1,6,7), true, (280311/1000000)⟩, ⟨areaIndex (5,1,6), true, (341757/1000000)⟩, ⟨areaIndex (2,5,8), true, (236593/500000)⟩, ⟨areaIndex (0,7,8), true, (243601/1000000)⟩, ⟨areaIndex (3,4,6), true, (156513/1000000)⟩, ⟨areaIndex (4,1,9), true, (69259/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 61, [36, 55, 657, 25, 14, 648, 617], ⟨areaIndex (2,4,6), true, (224273/1000000)⟩⟩, ⟨.polynomial 83, [44, 52, 658, 32, 21, 648, 558], ⟨areaIndex (0,6,8), true, (13091/100000)⟩⟩, ⟨.polynomial 105, [34, 642, 652, 71, 33, 15, 56], ⟨areaIndex (0,5,7), true, (38863/200000)⟩⟩, ⟨.polynomial 84, [680, 643, 58, 669, 677, 80, 631], ⟨areaIndex (2,4,7), true, (111597/1000000)⟩⟩, ⟨.polynomial 62, [656, 51, 652, 647, 655, 644, 41], ⟨areaIndex (3,4,7), true, (42049/250000)⟩⟩, ⟨.polynomial 63, [31, 637, 71, 648, 4, 17, 43], ⟨areaIndex (2,5,7), true, (10511/50000)⟩⟩, ⟨.polynomial 29, [31, 663, 32, 22, 61, 42, 630], ⟨areaIndex (1,6,8), true, (311017/1000000)⟩⟩, ⟨.polynomial 30, [26, 56, 13], ⟨areaIndex (0,3,4), true, (574353/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (0,3,4), true, (574353/1000000)⟩, ⟨areaIndex (1,6,8), true, (311017/1000000)⟩, ⟨areaIndex (2,5,7), true, (10511/50000)⟩, ⟨areaIndex (3,4,7), true, (42049/250000)⟩, ⟨areaIndex (2,4,7), true, (111597/1000000)⟩, ⟨areaIndex (0,5,7), true, (38863/200000)⟩, ⟨areaIndex (0,6,8), true, (13091/100000)⟩, ⟨areaIndex (2,4,6), true, (224273/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 90, [27, 58, 659], ⟨areaIndex (0,3,5), true, (293837/500000)⟩⟩, ⟨.polynomial 31, [28, 57, 656], ⟨areaIndex (0,3,7), true, (119977/250000)⟩⟩, ⟨.polynomial 72, [29, 8, 26], ⟨areaIndex (0,3,8), true, (382557/1000000)⟩⟩, ⟨.polynomial 32, [677, 8, 654], ⟨areaIndex (0,4,5), true, (76063/200000)⟩⟩, ⟨.polynomial 33, [678, 13, 652], ⟨areaIndex (0,4,1), true, (256021/500000)⟩⟩, ⟨.polynomial 34, [30, 12, 19], ⟨areaIndex (2,3,4), true, (544929/1000000)⟩⟩, ⟨.polynomial 35, [31, 14, 665], ⟨areaIndex (2,3,5), true, (124127/200000)⟩⟩, ⟨.polynomial 100, [70, 42, 663], ⟨areaIndex (2,1,6), true, (397837/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,1,6), true, (397837/1000000)⟩, ⟨areaIndex (2,3,5), true, (124127/200000)⟩, ⟨areaIndex (2,3,4), true, (544929/1000000)⟩, ⟨areaIndex (0,4,1), true, (256021/500000)⟩, ⟨areaIndex (0,4,5), true, (76063/200000)⟩, ⟨areaIndex (0,3,8), true, (382557/1000000)⟩, ⟨areaIndex (0,3,7), true, (119977/250000)⟩, ⟨areaIndex (0,3,5), true, (293837/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 36, [12, 10, 659], ⟨areaIndex (2,4,5), true, (414817/1000000)⟩⟩, ⟨.polynomial 73, [13, 62, 657], ⟨areaIndex (2,4,1), true, (322657/500000)⟩⟩, ⟨.polynomial 37, [13, 668, 661], ⟨areaIndex (3,4,5), true, (88549/250000)⟩⟩, ⟨.polynomial 98, [25, 667, 41], ⟨areaIndex (3,4,1), true, (182009/250000)⟩⟩, ⟨.polynomial 38, [668, 667, 22], ⟨areaIndex (3,1,7), true, (466311/1000000)⟩⟩, ⟨.polynomial 39, [669, 37, 14], ⟨areaIndex (3,1,8), true, (258777/500000)⟩⟩, ⟨.polynomial 92, [662, 69, 24], ⟨areaIndex (4,1,6), true, (486209/1000000)⟩⟩, ⟨.polynomial 41, [9], ⟨areaIndex (2,3,1), true, (544929/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (2,3,1), true, (544929/1000000)⟩, ⟨areaIndex (4,1,6), true, (486209/1000000)⟩, ⟨areaIndex (3,1,8), true, (258777/500000)⟩, ⟨areaIndex (3,1,7), true, (466311/1000000)⟩, ⟨areaIndex (3,4,1), true, (182009/250000)⟩, ⟨areaIndex (3,4,5), true, (88549/250000)⟩, ⟨areaIndex (2,4,1), true, (322657/500000)⟩, ⟨areaIndex (2,4,5), true, (414817/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 43, [37], ⟨areaIndex (3,4,1), false, (861467/1000000)⟩⟩, ⟨.polynomial 43, [5], ⟨areaIndex (4,5,1), false, (67991/250000)⟩⟩, ⟨.polynomial 44, [7], ⟨areaIndex (3,5,1), false, (161451/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [652, 667, 28, 693, 16, 680, 5], ⟨areaIndex (3,7,8), true, (90599/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [652, 34, 27, 45, 703, 19, 16], ⟨areaIndex (0,5,6), true, (366017/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [653, 35, 28, 46, 38, 37, 36], ⟨areaIndex (1,6,9), true, (32347/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [652, 46, 687, 47, 51, 22, 45], ⟨areaIndex (0,4,6), true, (284517/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [653, 47, 688, 48, 66, 21, 36], ⟨areaIndex (0,6,7), true, (31683/125000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,6,7), true, (31683/125000)⟩, ⟨areaIndex (0,4,6), true, (284517/1000000)⟩, ⟨areaIndex (1,6,9), true, (32347/250000)⟩, ⟨areaIndex (0,5,6), true, (366017/1000000)⟩, ⟨areaIndex (3,7,8), true, (90599/500000)⟩, ⟨areaIndex (3,5,1), false, (161451/250000)⟩, ⟨areaIndex (4,5,1), false, (67991/250000)⟩, ⟨areaIndex (3,4,1), false, (861467/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [654, 48, 689, 49, 28, 27, 667], ⟨areaIndex (4,6,7), true, (114007/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [653, 676, 683, 28, 9, 15, 691], ⟨areaIndex (2,1,7), true, (44423/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [654, 677, 684, 29, 42, 41, 667], ⟨areaIndex (1,7,9), true, (28973/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [10, 675, 14, 30, 46, 677, 668], ⟨areaIndex (5,7,9), true, (22833/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [9, 39, 684, 687, 713, 711, 710], ⟨areaIndex (0,2,6), true, (104711/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 40, 685, 688, 28, 47], ⟨areaIndex (0,3,6), true, (140263/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [11, 41, 686, 689, 23, 14], ⟨areaIndex (2,3,6), true, (20981/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,8, false⟩, [12, 42, 687, 690, 57, 17], ⟨areaIndex (3,6,8), true, (115267/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (3,6,8), true, (115267/1000000)⟩, ⟨areaIndex (2,3,6), true, (20981/125000)⟩, ⟨areaIndex (0,3,6), true, (140263/1000000)⟩, ⟨areaIndex (0,2,6), true, (104711/1000000)⟩, ⟨areaIndex (5,7,9), true, (22833/200000)⟩, ⟨areaIndex (1,7,9), true, (28973/250000)⟩, ⟨areaIndex (2,1,7), true, (44423/100000)⟩, ⟨areaIndex (4,6,7), true, (114007/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [13, 43, 688, 691, 15, 53], ⟨areaIndex (4,1,6), false, (148351/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 44, 689, 692, 14], ⟨areaIndex (5,1,6), false, (114951/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [76, 44, 689, 690, 695, 681, 677], ⟨areaIndex (4,6,8), true, (122141/1000000)⟩⟩, ⟨.polynomial 87, [5, 14, 694], ⟨areaIndex (0,3,5), true, (7491/12500)⟩⟩, ⟨.polynomial 47, [6, 12, 691], ⟨areaIndex (0,3,7), true, (486727/1000000)⟩⟩, ⟨.polynomial 49, [6, 44, 51], ⟨areaIndex (2,3,4), true, (274317/500000)⟩⟩, ⟨.polynomial 65, [7, 46, 697], ⟨areaIndex (2,3,5), true, (31217/50000)⟩⟩, ⟨.polynomial 75, [8, 704, 7], ⟨areaIndex (2,3,8), true, (75223/200000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (2,3,8), true, (75223/200000)⟩, ⟨areaIndex (2,3,5), true, (31217/50000)⟩, ⟨areaIndex (2,3,4), true, (274317/500000)⟩, ⟨areaIndex (0,3,7), true, (486727/1000000)⟩, ⟨areaIndex (0,3,5), true, (7491/12500)⟩, ⟨areaIndex (4,6,8), true, (122141/1000000)⟩, ⟨areaIndex (5,1,6), false, (114951/250000)⟩, ⟨areaIndex (4,1,6), false, (148351/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 51, [44, 14, 688], ⟨areaIndex (2,4,1), true, (648827/1000000)⟩⟩, ⟨.polynomial 93, [55, 697, 26], ⟨areaIndex (3,4,1), true, (367861/500000)⟩⟩, ⟨.polynomial 88, [698, 10, 43], ⟨areaIndex (3,1,8), true, (129821/250000)⟩⟩, ⟨.polynomial 52, [694, 18, 683], ⟨areaIndex (4,5,6), true, (300007/1000000)⟩⟩, ⟨.polynomial 94, [692, 19, 54], ⟨areaIndex (4,1,6), true, (243659/500000)⟩⟩, ⟨.polynomial 77, [730, 57, 728, 5, 676], ⟨areaIndex (0,2,8), true, (145517/1000000)⟩⟩, ⟨.polynomial 89, [10, 702, 64, 705, 27], ⟨areaIndex (0,3,6), true, (70967/500000)⟩⟩, ⟨.polynomial 4, [8, 708, 7, 36, 679], ⟨areaIndex (3,5,8), true, (11593/40000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (3,5,8), true, (11593/40000)⟩, ⟨areaIndex (0,3,6), true, (70967/500000)⟩, ⟨areaIndex (0,2,8), true, (145517/1000000)⟩, ⟨areaIndex (4,1,6), true, (243659/500000)⟩, ⟨areaIndex (4,5,6), true, (300007/1000000)⟩, ⟨areaIndex (3,1,8), true, (129821/250000)⟩, ⟨areaIndex (3,4,1), true, (367861/500000)⟩, ⟨areaIndex (2,4,1), true, (648827/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 54, [9, 704, 32, 707, 29], ⟨areaIndex (2,3,6), true, (84191/500000)⟩⟩, ⟨.polynomial 78, [708, 6, 1, 705, 30], ⟨areaIndex (3,6,8), true, (29129/250000)⟩⟩, ⟨.polynomial 9, [12, 697, 9, 711, 33], ⟨areaIndex (2,4,8), true, (15483/62500)⟩⟩, ⟨.polynomial 67, [40, 66, 9, 701, 677], ⟨areaIndex (4,5,1), true, (142289/1000000)⟩⟩, ⟨.polynomial 106, [43, 693, 718, 702, 34], ⟨areaIndex (2,5,9), true, (1621/6250)⟩⟩, ⟨.polynomial 11, [713, 704, 711, 1, 681], ⟨areaIndex (5,1,7), true, (2709/20000)⟩⟩, ⟨.polynomial 107, [10, 695, 704, 65, 36], ⟨areaIndex (5,6,9), true, (43891/200000)⟩⟩, ⟨.polynomial 12, [737, 13, 50, 39, 684], ⟨areaIndex (0,3,1), true, (396407/1000000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (0,3,1), true, (396407/1000000)⟩, ⟨areaIndex (5,6,9), true, (43891/200000)⟩, ⟨areaIndex (5,1,7), true, (2709/20000)⟩, ⟨areaIndex (2,5,9), true, (1621/6250)⟩, ⟨areaIndex (4,5,1), true, (142289/1000000)⟩, ⟨areaIndex (2,4,8), true, (15483/62500)⟩, ⟨areaIndex (3,6,8), true, (29129/250000)⟩, ⟨areaIndex (2,3,6), true, (84191/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 103, [738, 72, 729, 40, 692], ⟨areaIndex (2,1,9), true, (49803/500000)⟩⟩, ⟨.polynomial 108, [41, 72, 0, 15, 686], ⟨areaIndex (3,1,9), true, (169727/1000000)⟩⟩, ⟨.polynomial 59, [16, 699, 0, 6, 39], ⟨areaIndex (4,1,9), true, (8959/62500)⟩⟩, ⟨.polynomial 97, [718, 14, 715, 15, 25], ⟨areaIndex (3,4,6), true, (39811/250000)⟩⟩, ⟨.polynomial 23, [55, 718, 708, 24, 734, 720, 688], ⟨areaIndex (0,1,7), true, (329251/1000000)⟩⟩, ⟨.polynomial 61, [26, 45, 726, 19, 10, 717, 686], ⟨areaIndex (2,4,6), true, (229013/1000000)⟩⟩, ⟨.polynomial 83, [33, 42, 727, 25, 16, 717, 627], ⟨areaIndex (0,6,8), true, (133217/1000000)⟩⟩, ⟨.polynomial 109, [704, 66, 4, 721, 713, 50, 45], ⟨areaIndex (3,7,9), true, (265991/1000000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (3,7,9), true, (265991/1000000)⟩, ⟨areaIndex (0,6,8), true, (133217/1000000)⟩, ⟨areaIndex (2,4,6), true, (229013/1000000)⟩, ⟨areaIndex (0,1,7), true, (329251/1000000)⟩, ⟨areaIndex (3,4,6), true, (39811/250000)⟩, ⟨areaIndex (4,1,9), true, (8959/62500)⟩, ⟨areaIndex (3,1,9), true, (169727/1000000)⟩, ⟨areaIndex (2,1,9), true, (49803/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 84, [749, 712, 48, 738, 746, 67, 700], ⟨areaIndex (2,4,7), true, (14199/125000)⟩⟩, ⟨.polynomial 110, [43, 716, 10, 713, 706, 40, 31], ⟨areaIndex (4,7,9), true, (5851/62500)⟩⟩, ⟨.polynomial 63, [25, 706, 58, 717, 4, 12, 33], ⟨areaIndex (2,5,7), true, (21631/100000)⟩⟩, ⟨.polynomial 111, [28, 40, 733, 3, 51, 39, 48], ⟨areaIndex (2,7,9), true, (34991/100000)⟩⟩, ⟨.polynomial 30, [21, 45, 8], ⟨areaIndex (0,3,4), true, (117139/200000)⟩⟩, ⟨.polynomial 72, [22, 6, 19], ⟨areaIndex (0,3,8), true, (391667/1000000)⟩⟩, ⟨.polynomial 33, [744, 9, 718], ⟨areaIndex (0,4,1), true, (515251/1000000)⟩⟩, ⟨.polynomial 34, [22, 9, 11], ⟨areaIndex (2,3,4), true, (556639/1000000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (2,3,4), true, (556639/1000000)⟩, ⟨areaIndex (0,4,1), true, (515251/1000000)⟩, ⟨areaIndex (0,3,8), true, (391667/1000000)⟩, ⟨areaIndex (0,3,4), true, (117139/200000)⟩, ⟨areaIndex (2,7,9), true, (34991/100000)⟩, ⟨areaIndex (2,5,7), true, (21631/100000)⟩, ⟨areaIndex (4,7,9), true, (5851/62500)⟩, ⟨areaIndex (2,4,7), true, (14199/125000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 112, [23, 737, 22], ⟨areaIndex (2,3,8), true, (188949/500000)⟩⟩, ⟨.polynomial 36, [8, 6, 724], ⟨areaIndex (2,4,5), true, (211451/500000)⟩⟩, ⟨.polynomial 113, [9, 6, 8], ⟨areaIndex (2,4,9), true, (278559/500000)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (2,3,1), true, (556639/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (2,3,1), true, (556639/1000000)⟩, ⟨areaIndex (2,4,9), true, (278559/500000)⟩, ⟨areaIndex (2,4,5), true, (211451/500000)⟩, ⟨areaIndex (2,3,8), true, (188949/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-391667/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-117139/200000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-396407/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-515251/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-188949/500000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-556639/1000000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-556639/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-15483/62500),[])]
def factor8 : Polynomial := [((288549/500000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor9 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-278559/500000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-1621/6250),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,8), true, (391667/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((391667/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,4), true, (117139/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((117139/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (396407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((396407/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (515251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((515251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (188949/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((188949/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (556639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((556639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (556639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((556639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (15483/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((15483/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,5), true, (211451/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((211451/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,9), true, (278559/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((278559/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (1621/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((1621/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(90311/250000)), ((31/251),(43989/200000)), ((156011/200000),(220/251)), ((784499/1000000),(220/251)), ((267493/500000),(7017/10000)), ((18481/25000),(220/251)), ((22699/62500),(189449/250000)), ((31/251),(19079/40000)), ((14727/31250),(220/251)), ((410421/1000000),(156699/200000)), ((181601/200000),1), ((62733/125000),(31657/55000)), ((31/251),(22117/50000)), ((176523/250000),1)]

def box0 : Box := [((31/251),(90311/250000)), ((31/251),(43989/200000)), ((156011/200000),(220/251)), ((599701/1000000),(220/251)), ((267493/500000),(220/251)), ((159689/250000),(220/251)), ((22699/62500),(189449/250000)), ((31/251),(19079/40000)), ((14727/31250),(220/251)), ((410421/1000000),(156699/200000)), ((176523/250000),1), ((154707/500000),(31657/55000)), ((31/251),(31657/55000)), ((176523/250000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(154707/500000)⟩, ⟨1,3,true,(599701/1000000)⟩, ⟨2,0,false,(42423/100000)⟩, ⟨2,5,true,(57577/100000)⟩, ⟨3,0,false,(90311/250000)⟩, ⟨3,5,true,(159689/250000)⟩, ⟨4,1,false,(43989/200000)⟩, ⟨4,2,true,(156011/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨4,11,true,(62733/125000)⟩, ⟨5,3,true,(18481/25000)⟩, ⟨6,5,true,(18481/25000)⟩, ⟨7,3,true,(784499/1000000)⟩, ⟨7,10,true,(181601/200000)⟩, ⟨8,4,false,(7017/10000)⟩, ⟨9,12,false,(106123/200000)⟩, ⟨10,12,false,(22117/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hbox hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor11.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor11 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : BoundsRppmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8)))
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
  exact coordinate_false p hbox hs hstate87


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRppmpp.bounds_hold p hc hEHP hEHQ hAEP hAEQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAEP hAEQ hAPR hBPR hCFP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rppmppppm
