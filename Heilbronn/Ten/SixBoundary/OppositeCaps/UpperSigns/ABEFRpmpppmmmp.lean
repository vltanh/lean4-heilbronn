module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmpppmmm

/-! The scalar contradiction of the AB/EF route Rpmpppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmpppmmmp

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

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmpppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-29578445842577/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((12181505244009/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((815850530919/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3242222913179/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((160545871243/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-234485539059129/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((287207351738371/3465055000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,0,3) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (1,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,0,4) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb11 := (Bracket.fact (6,9,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb12 := (Bracket.fact (3,6,5) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb13 := (Bracket.fact (6,2,1) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb14 := (Bracket.fact (7,2,5) false) :: tb13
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
  have hf16 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb17 := (Bracket.fact (7,8,0) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb18 := (Bracket.fact (7,8,2) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb19 := (Bracket.fact (7,8,1) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (7,9,3) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (1,8,9), false, (69/100)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,8,9), false, (69/100)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,8), false, (566697/1000000)⟩, ⟨areaIndex (3,4,9), false, (52809469357/63001000000)⟩, ⟨areaIndex (3,4,5), false, (566697/1000000)⟩, ⟨areaIndex (2,8,9), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (338257834961/605000000000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (279/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (279/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,7), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (433303/1000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,8), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,8), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (279/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (433303/1000000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmpppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 4 5 1 true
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
    cap_seed hs (3,5,8) false (566697/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((566697/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52809469357/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52809469357/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (566697/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((566697/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (338257834961/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((338257834961/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (433303/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-433303/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (433303/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-433303/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 4 0 2 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 3 8 0 2 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,5,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨8,0,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 2 6 3 5 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,0,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 5 7 0 3 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.six 1 6 0 2 3 8
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.six 4 7 3 1 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.six 5 7 3 1 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C101

namespace C102
def rel : Relation := Relation.six 4 1 0 3 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.six 5 6 2 3 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C106

namespace C107
def rel : Relation := Relation.six 5 7 2 3 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨5,4,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C111

namespace C112
def rel : Relation := Relation.supportPent (4,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C113

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.1
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.2
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel false (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel false (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel true (by decide) (by decide +kernel),
    equation_clause hs C109.rel true (by decide) (by decide +kernel),
    equation_clause hs C110.rel true (by decide) (by decide +kernel),
    equation_clause hs C111.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C113.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 44, 35], ⟨areaIndex (3,4,7), false, (380697/1000000)⟩⟩, ⟨.polynomial 1, [7, 45, 25], ⟨areaIndex (3,7,8), false, (380697/1000000)⟩⟩, ⟨.polynomial 2, [91, 55, 90, 63, 16], ⟨areaIndex (0,2,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [69, 64, 68, 65, 12], ⟨areaIndex (2,3,4), true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [68, 54, 65, 64, 15], ⟨areaIndex (2,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [71, 47, 70, 48, 8], ⟨areaIndex (2,3,5), true, (125347/1000000)⟩⟩, ⟨.polynomial 6, [2, 39, 67, 54, 21], ⟨areaIndex (3,4,9), true, (73633/250000)⟩⟩, ⟨.polynomial 7, [69, 40, 68, 41, 22], ⟨areaIndex (4,8,9), true, (106073/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,8,9), true, (106073/1000000)⟩, ⟨areaIndex (3,4,9), true, (73633/250000)⟩, ⟨areaIndex (2,3,5), true, (125347/1000000)⟩, ⟨areaIndex (2,4,6), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (103239/1000000)⟩, ⟨areaIndex (0,2,9), true, (103239/1000000)⟩, ⟨areaIndex (3,7,8), false, (380697/1000000)⟩, ⟨areaIndex (3,4,7), false, (380697/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 36, 69, 40, 9], ⟨areaIndex (2,4,7), true, (180709/1000000)⟩⟩, ⟨.polynomial 9, [56, 38, 55, 41, 8], ⟨areaIndex (4,1,8), true, (126399/1000000)⟩⟩, ⟨.polynomial 10, [57, 38, 3, 42, 11], ⟨areaIndex (3,4,7), true, (29041/250000)⟩⟩, ⟨.polynomial 11, [95, 46, 91, 55, 19], ⟨areaIndex (0,5,7), true, (23379/200000)⟩⟩, ⟨.polynomial 12, [6, 45, 69, 60, 27], ⟨areaIndex (3,5,9), true, (129707/1000000)⟩⟩, ⟨.polynomial 13, [58, 48, 57, 50, 21], ⟨areaIndex (5,1,7), true, (23379/200000)⟩⟩, ⟨.polynomial 14, [102, 45, 84, 77, 24], ⟨areaIndex (0,4,1), true, (29251/250000)⟩⟩, ⟨.polynomial 15, [12, 46, 85, 76, 31], ⟨areaIndex (2,1,9), true, (55607/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,1,9), true, (55607/500000)⟩, ⟨areaIndex (0,4,1), true, (29251/250000)⟩, ⟨areaIndex (5,1,7), true, (23379/200000)⟩, ⟨areaIndex (3,5,9), true, (129707/1000000)⟩, ⟨areaIndex (0,5,7), true, (23379/200000)⟩, ⟨areaIndex (3,4,7), true, (29041/250000)⟩, ⟨areaIndex (4,1,8), true, (126399/1000000)⟩, ⟨areaIndex (2,4,7), true, (180709/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [47, 103, 0, 95, 77, 89, 30], ⟨areaIndex (0,6,9), true, (719/6250)⟩⟩, ⟨.polynomial 17, [79, 0, 9, 104, 78, 86, 26], ⟨areaIndex (0,4,6), true, (97097/1000000)⟩⟩, ⟨.polynomial 18, [63, 87, 45, 100, 61, 91, 23], ⟨areaIndex (0,5,6), true, (13361/100000)⟩⟩, ⟨.polynomial 19, [50, 105, 3, 96, 80, 90, 33], ⟨areaIndex (0,8,9), true, (87123/500000)⟩⟩, ⟨.polynomial 20, [80, 0, 70, 94, 77, 89, 39], ⟨areaIndex (5,6,9), true, (118313/1000000)⟩⟩, ⟨.polynomial 21, [81, 106, 2, 17, 108, 69, 41], ⟨areaIndex (3,4,6), true, (95199/1000000)⟩⟩, ⟨.polynomial 22, [100, 65, 51, 106, 99, 66, 30], ⟨areaIndex (0,7,8), true, (132157/1000000)⟩⟩, ⟨.polynomial 23, [101, 10, 51, 107, 99, 67, 31], ⟨areaIndex (0,7,9), true, (138181/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,7,9), true, (138181/1000000)⟩, ⟨areaIndex (0,7,8), true, (132157/1000000)⟩, ⟨areaIndex (3,4,6), true, (95199/1000000)⟩, ⟨areaIndex (5,6,9), true, (118313/1000000)⟩, ⟨areaIndex (0,8,9), true, (87123/500000)⟩, ⟨areaIndex (0,5,6), true, (13361/100000)⟩, ⟨areaIndex (0,4,6), true, (97097/1000000)⟩, ⟨areaIndex (0,6,9), true, (719/6250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [56, 67, 53, 69, 14, 68, 32], ⟨areaIndex (1,7,8), true, (68819/500000)⟩⟩, ⟨.polynomial 25, [57, 12, 53, 70, 56, 69, 33], ⟨areaIndex (1,7,9), true, (138181/1000000)⟩⟩, ⟨.polynomial 26, [59, 93, 83, 15, 87, 70, 41], ⟨areaIndex (3,7,9), true, (38261/250000)⟩⟩, ⟨.polynomial 27, [87, 108, 8, 93, 114, 70, 47], ⟨areaIndex (3,6,8), true, (93217/1000000)⟩⟩, ⟨.polynomial 28, [87, 18, 52, 91, 86, 60, 30], ⟨areaIndex (2,7,8), true, (67039/500000)⟩⟩, ⟨.polynomial 29, [73, 19, 53, 76, 72, 61, 31], ⟨areaIndex (3,7,8), true, (67039/500000)⟩⟩, ⟨.polynomial 30, [26, 9, 23, 90, 95, 66, 43], ⟨areaIndex (3,5,6), true, (33499/250000)⟩⟩, ⟨.polynomial 31, [27, 54, 92, 75, 96, 66, 38], ⟨areaIndex (2,5,7), true, (59703/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,5,7), true, (59703/500000)⟩, ⟨areaIndex (3,5,6), true, (33499/250000)⟩, ⟨areaIndex (3,7,8), true, (67039/500000)⟩, ⟨areaIndex (2,7,8), true, (67039/500000)⟩, ⟨areaIndex (3,6,8), true, (93217/1000000)⟩, ⟨areaIndex (3,7,9), true, (38261/250000)⟩, ⟨areaIndex (1,7,9), true, (138181/1000000)⟩, ⟨areaIndex (1,7,8), true, (68819/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [119, 13, 92], ⟨areaIndex (0,2,5), true, (31961/100000)⟩⟩, ⟨.polynomial 33, [115, 15, 11], ⟨areaIndex (0,3,4), true, (17831/62500)⟩⟩, ⟨.polynomial 34, [116, 103, 6], ⟨areaIndex (0,3,8), true, (279217/1000000)⟩⟩, ⟨.polynomial 35, [23, 12, 59], ⟨areaIndex (0,5,8), true, (85513/250000)⟩⟩, ⟨.polynomial 36, [27, 4, 71], ⟨areaIndex (2,4,5), true, (78623/200000)⟩⟩, ⟨.polynomial 37, [28, 50, 65], ⟨areaIndex (2,7,9), false, (301393/500000)⟩⟩, ⟨.polynomial 38, [98, 88, 17], ⟨areaIndex (2,5,9), true, (304313/1000000)⟩⟩, ⟨.polynomial 39, [7, 10, 63], ⟨areaIndex (2,5,8), true, (86621/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,8), true, (86621/250000)⟩, ⟨areaIndex (2,5,9), true, (304313/1000000)⟩, ⟨areaIndex (2,7,9), false, (301393/500000)⟩, ⟨areaIndex (2,4,5), true, (78623/200000)⟩, ⟨areaIndex (0,5,8), true, (85513/250000)⟩, ⟨areaIndex (0,3,8), true, (279217/1000000)⟩, ⟨areaIndex (0,3,4), true, (17831/62500)⟩, ⟨areaIndex (0,2,5), true, (31961/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [29, 84, 75], ⟨areaIndex (3,4,5), true, (75541/250000)⟩⟩, ⟨.polynomial 41, [30, 14, 69], ⟨areaIndex (3,4,9), true, (11319/31250)⟩⟩, ⟨.polynomial 42, [86, 12, 66], ⟨areaIndex (3,5,8), true, (160039/500000)⟩⟩, ⟨.polynomial 43, [84, 15, 65], ⟨areaIndex (3,1,8), true, (279217/1000000)⟩⟩, ⟨.polynomial 44, [79, 76, 30], ⟨areaIndex (4,5,1), true, (60579/200000)⟩⟩, ⟨.polynomial 45, [77, 73, 19], ⟨areaIndex (4,1,9), true, (324181/1000000)⟩⟩, ⟨.polynomial 46, [32, 70, 21], ⟨areaIndex (5,1,8), true, (347533/1000000)⟩⟩, ⟨.polynomial 47, [43], ⟨areaIndex (2,3,1), true, (103239/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,3,1), true, (103239/1000000)⟩, ⟨areaIndex (5,1,8), true, (347533/1000000)⟩, ⟨areaIndex (4,1,9), true, (324181/1000000)⟩, ⟨areaIndex (4,5,1), true, (60579/200000)⟩, ⟨areaIndex (3,1,8), true, (279217/1000000)⟩, ⟨areaIndex (3,5,8), true, (160039/500000)⟩, ⟨areaIndex (3,4,9), true, (11319/31250)⟩, ⟨areaIndex (3,4,5), true, (75541/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [3], ⟨areaIndex (3,4,1), false, (139421/200000)⟩⟩, ⟨.polynomial 49, [8], ⟨areaIndex (3,5,1), false, (174459/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [70, 110, 31, 137, 16, 46, 9], ⟨areaIndex (3,4,6), true, (38647/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [71, 111, 32, 138, 16, 117, 8], ⟨areaIndex (3,6,8), true, (4647/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 103, 121, 139, 37, 115, 42], ⟨areaIndex (4,1,6), true, (2628/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 104, 122, 140, 131, 44, 82], ⟨areaIndex (4,6,7), true, (107171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 105, 123, 141, 126, 109, 29], ⟨areaIndex (1,6,7), true, (26053/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [73, 4, 37, 137, 125, 94, 9], ⟨areaIndex (1,6,9), true, (35033/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,6,9), true, (35033/250000)⟩, ⟨areaIndex (1,6,7), true, (26053/200000)⟩, ⟨areaIndex (4,6,7), true, (107171/1000000)⟩, ⟨areaIndex (4,1,6), true, (2628/15625)⟩, ⟨areaIndex (3,6,8), true, (4647/31250)⟩, ⟨areaIndex (3,4,6), true, (38647/250000)⟩, ⟨areaIndex (3,5,1), false, (174459/250000)⟩, ⟨areaIndex (3,4,1), false, (139421/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [73, 4, 125, 138, 131, 101, 9], ⟨areaIndex (5,1,6), true, (189111/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [73, 85, 33, 135, 147, 53, 122], ⟨areaIndex (2,3,7), true, (57647/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [73, 93, 26, 49, 124, 104, 15], ⟨areaIndex (3,7,8), true, (152471/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [73, 6, 115, 54, 20, 92, 85], ⟨areaIndex (5,6,9), true, (133549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [73, 90, 110, 55, 148, 45, 130], ⟨areaIndex (0,1,6), true, (47773/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [74, 89, 110, 52, 149, 46, 131], ⟨areaIndex (0,1,7), true, (629/6250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [74, 5, 118, 122, 58, 21, 109], ⟨areaIndex (3,4,6), true, (160867/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [75, 6, 119, 123, 5, 107, 103], ⟨areaIndex (3,6,7), true, (14829/125000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,6,7), true, (14829/125000)⟩, ⟨areaIndex (3,4,6), true, (160867/1000000)⟩, ⟨areaIndex (0,1,7), true, (629/6250)⟩, ⟨areaIndex (0,1,6), true, (47773/500000)⟩, ⟨areaIndex (5,6,9), true, (133549/1000000)⟩, ⟨areaIndex (3,7,8), true, (152471/1000000)⟩, ⟨areaIndex (2,3,7), true, (57647/500000)⟩, ⟨areaIndex (5,1,6), true, (189111/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [26, 85, 114, 116, 55, 125], ⟨areaIndex (2,4,6), true, (134953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [73, 100, 109, 54, 133, 0, 125], ⟨areaIndex (2,6,7), true, (24971/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [74, 101, 110, 55, 131, 127, 27], ⟨areaIndex (2,7,9), true, (352293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [75, 102, 111, 56, 106, 21, 93], ⟨areaIndex (1,7,9), true, (161463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [76, 103, 112, 57, 106, 98, 8], ⟨areaIndex (6,7,9), true, (32959/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [19, 12, 110, 38, 159, 36, 157], ⟨areaIndex (0,2,6), true, (77/625)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [76, 94, 11, 114, 154, 34], ⟨areaIndex (0,5,7), true, (63621/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [77, 95, 12, 115, 79, 117], ⟨areaIndex (3,4,7), false, (73087/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,7), false, (73087/200000)⟩, ⟨areaIndex (0,5,7), true, (63621/500000)⟩, ⟨areaIndex (0,2,6), true, (77/625)⟩, ⟨areaIndex (6,7,9), true, (32959/250000)⟩, ⟨areaIndex (1,7,9), true, (161463/1000000)⟩, ⟨areaIndex (2,7,9), true, (352293/1000000)⟩, ⟨areaIndex (2,6,7), true, (24971/250000)⟩, ⟨areaIndex (2,4,6), true, (134953/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 3,1, false⟩, [78, 96, 13, 116, 22, 77], ⟨areaIndex (3,1,7), false, (582029/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [79, 97, 14, 117, 118, 26], ⟨areaIndex (5,1,7), true, (64071/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [1, 19, 10, 115, 120, 64, 103], ⟨areaIndex (4,6,8), true, (99807/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [79, 19, 113, 116, 119, 1, 98], ⟨areaIndex (5,6,7), true, (12217/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [78, 2, 108, 111, 58, 57, 15], ⟨areaIndex (0,6,7), true, (102041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [79, 3, 109, 112, 154, 41, 148], ⟨areaIndex (0,7,8), true, (3331/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [80, 4, 110, 113, 140, 38, 132], ⟨areaIndex (2,7,8), true, (164009/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [81, 5, 111, 114, 125, 36, 35], ⟨areaIndex (3,7,8), true, (79889/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,7,8), true, (79889/500000)⟩, ⟨areaIndex (2,7,8), true, (164009/1000000)⟩, ⟨areaIndex (0,7,8), true, (3331/25000)⟩, ⟨areaIndex (0,6,7), true, (102041/1000000)⟩, ⟨areaIndex (5,6,7), true, (12217/125000)⟩, ⟨areaIndex (4,6,8), true, (99807/1000000)⟩, ⟨areaIndex (5,1,7), true, (64071/500000)⟩, ⟨areaIndex (3,1,7), false, (582029/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [82, 6, 112, 115, 5, 105, 102], ⟨areaIndex (6,7,8), true, (15571/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [82, 13, 109, 113, 77, 33, 146], ⟨areaIndex (2,3,7), true, (131637/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, false⟩, [83, 14, 110, 114, 96, 92], ⟨areaIndex (2,1,7), false, (85449/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [84, 15, 111, 115, 96, 67], ⟨areaIndex (2,7,9), false, (115057/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [85, 16, 112, 116, 131, 42], ⟨areaIndex (3,4,7), true, (127099/1000000)⟩⟩, ⟨.polynomial 50, [15, 67, 20], ⟨areaIndex (0,2,4), true, (1421/4000)⟩⟩, ⟨.polynomial 51, [16, 9, 20], ⟨areaIndex (0,2,7), true, (2601/8000)⟩⟩, ⟨.polynomial 52, [17, 156, 138], ⟨areaIndex (0,2,8), true, (773/2500)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,2,8), true, (773/2500)⟩, ⟨areaIndex (0,2,7), true, (2601/8000)⟩, ⟨areaIndex (0,2,4), true, (1421/4000)⟩, ⟨areaIndex (3,4,7), true, (127099/1000000)⟩, ⟨areaIndex (2,7,9), false, (115057/200000)⟩, ⟨areaIndex (2,1,7), false, (85449/125000)⟩, ⟨areaIndex (2,3,7), true, (131637/1000000)⟩, ⟨areaIndex (6,7,8), true, (15571/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [107, 18, 157], ⟨areaIndex (2,6,8), false, (179691/500000)⟩⟩, ⟨.polynomial 53, [171, 12, 25], ⟨areaIndex (0,3,7), true, (313673/1000000)⟩⟩, ⟨.polynomial 54, [172, 159, 38], ⟨areaIndex (0,3,8), true, (20919/62500)⟩⟩, ⟨.polynomial 55, [20, 13, 115], ⟨areaIndex (0,5,8), true, (176741/500000)⟩⟩, ⟨.polynomial 56, [152, 148, 35], ⟨areaIndex (2,5,1), true, (375111/1000000)⟩⟩, ⟨.polynomial 57, [61, 14, 117], ⟨areaIndex (2,5,8), true, (75283/200000)⟩⟩, ⟨.polynomial 58, [154, 144, 34], ⟨areaIndex (2,5,9), true, (319549/1000000)⟩⟩, ⟨.polynomial 59, [10, 68, 123], ⟨areaIndex (3,4,9), true, (373143/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,9), true, (373143/1000000)⟩, ⟨areaIndex (2,5,9), true, (319549/1000000)⟩, ⟨areaIndex (2,5,8), true, (75283/200000)⟩, ⟨areaIndex (2,5,1), true, (375111/1000000)⟩, ⟨areaIndex (0,5,8), true, (176741/500000)⟩, ⟨areaIndex (0,3,8), true, (20919/62500)⟩, ⟨areaIndex (0,3,7), true, (313673/1000000)⟩, ⟨areaIndex (2,6,8), false, (179691/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [140, 16, 120], ⟨areaIndex (3,5,8), true, (172889/500000)⟩⟩, ⟨.polynomial 60, [138, 33, 42], ⟨areaIndex (3,1,7), true, (341897/1000000)⟩⟩, ⟨.polynomial 61, [139, 46, 120], ⟨areaIndex (3,1,8), true, (20919/62500)⟩⟩, ⟨.polynomial 62, [140, 137, 43], ⟨areaIndex (3,1,9), true, (81533/250000)⟩⟩, ⟨.polynomial 63, [135, 46, 24], ⟨areaIndex (4,5,6), true, (297907/1000000)⟩⟩, ⟨.polynomial 64, [133, 129, 33], ⟨areaIndex (4,1,9), true, (347463/1000000)⟩⟩, ⟨.polynomial 65, [48, 130, 33], ⟨areaIndex (4,6,9), true, (332007/1000000)⟩⟩, ⟨.polynomial 66, [29, 127, 78], ⟨areaIndex (5,1,8), true, (17939/50000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,1,8), true, (17939/50000)⟩, ⟨areaIndex (4,6,9), true, (332007/1000000)⟩, ⟨areaIndex (4,1,9), true, (347463/1000000)⟩, ⟨areaIndex (4,5,6), true, (297907/1000000)⟩, ⟨areaIndex (3,1,9), true, (81533/250000)⟩, ⟨areaIndex (3,1,8), true, (20919/62500)⟩, ⟨areaIndex (3,1,7), true, (341897/1000000)⟩, ⟨areaIndex (3,5,8), true, (172889/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [28, 128, 23], ⟨areaIndex (5,6,8), true, (39413/125000)⟩⟩, ⟨.polynomial 2, [19, 89, 193, 166, 119], ⟨areaIndex (0,2,9), true, (14839/125000)⟩⟩, ⟨.polynomial 68, [9, 6, 93, 7, 56], ⟨areaIndex (3,8,9), true, (22381/100000)⟩⟩, ⟨.polynomial 9, [154, 136, 153, 139, 35], ⟨areaIndex (4,1,8), true, (65839/500000)⟩⟩, ⟨.polynomial 10, [155, 136, 12, 140, 109], ⟨areaIndex (3,4,7), true, (64433/500000)⟩⟩, ⟨.polynomial 69, [193, 133, 17, 153, 115], ⟨areaIndex (0,5,7), true, (64559/500000)⟩⟩, ⟨.polynomial 70, [16, 143, 15, 144, 125], ⟨areaIndex (5,8,9), true, (93803/1000000)⟩⟩, ⟨.polynomial 71, [156, 135, 155, 7, 117], ⟨areaIndex (5,1,7), true, (129987/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (5,1,7), true, (129987/1000000)⟩, ⟨areaIndex (5,8,9), true, (93803/1000000)⟩, ⟨areaIndex (0,5,7), true, (64559/500000)⟩, ⟨areaIndex (3,4,7), true, (64433/500000)⟩, ⟨areaIndex (4,1,8), true, (65839/500000)⟩, ⟨areaIndex (3,8,9), true, (22381/100000)⟩, ⟨areaIndex (0,2,9), true, (14839/125000)⟩, ⟨areaIndex (5,6,8), true, (39413/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [200, 10, 182, 175, 122], ⟨areaIndex (0,4,1), true, (16049/125000)⟩⟩, ⟨.polynomial 72, [14, 11, 13, 5, 64], ⟨areaIndex (1,8,9), true, (14277/62500)⟩⟩, ⟨.polynomial 73, [23, 143, 36, 160, 112], ⟨areaIndex (0,4,8), true, (114313/1000000)⟩⟩, ⟨.polynomial 15, [9, 13, 185, 176, 131], ⟨areaIndex (2,1,9), true, (126041/1000000)⟩⟩, ⟨.polynomial 16, [14, 46, 0, 98, 177, 55, 130], ⟨areaIndex (0,6,9), true, (69227/500000)⟩⟩, ⟨.polynomial 17, [179, 0, 109, 47, 178, 186, 126], ⟨areaIndex (0,4,6), true, (25809/250000)⟩⟩, ⟨.polynomial 74, [16, 200, 18, 0, 22, 57, 69], ⟨areaIndex (0,6,9), true, (29159/200000)⟩⟩, ⟨.polynomial 18, [164, 188, 15, 201, 22, 58, 124], ⟨areaIndex (0,5,6), true, (154639/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,5,6), true, (154639/1000000)⟩, ⟨areaIndex (0,6,9), true, (29159/200000)⟩, ⟨areaIndex (0,4,6), true, (25809/250000)⟩, ⟨areaIndex (0,6,9), true, (69227/500000)⟩, ⟨areaIndex (2,1,9), true, (126041/1000000)⟩, ⟨areaIndex (0,4,8), true, (114313/1000000)⟩, ⟨areaIndex (1,8,9), true, (14277/62500)⟩, ⟨areaIndex (0,4,1), true, (16049/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [18, 32, 4, 5, 181, 191, 134], ⟨areaIndex (0,8,9), true, (212649/1000000)⟩⟩, ⟨.polynomial 20, [181, 0, 171, 29, 26, 190, 140], ⟨areaIndex (5,6,9), true, (2236/15625)⟩⟩, ⟨.polynomial 75, [20, 31, 22, 7, 26, 193, 73], ⟨areaIndex (0,8,9), true, (270089/1000000)⟩⟩, ⟨.polynomial 76, [62, 29, 192, 30, 194, 183, 143], ⟨areaIndex (1,6,8), true, (7201/62500)⟩⟩, ⟨.polynomial 77, [27, 174, 13, 192, 17, 184, 35], ⟨areaIndex (3,5,9), true, (17167/100000)⟩⟩, ⟨.polynomial 22, [203, 28, 154, 209, 10, 169, 133], ⟨areaIndex (0,7,8), true, (146613/1000000)⟩⟩, ⟨.polynomial 24, [158, 29, 155, 171, 18, 170, 134], ⟨areaIndex (1,7,8), true, (149463/1000000)⟩⟩, ⟨.polynomial 78, [90, 168, 26, 79, 187, 174, 77], ⟨areaIndex (2,4,6), true, (2391/15625)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,4,6), true, (2391/15625)⟩, ⟨areaIndex (1,7,8), true, (149463/1000000)⟩, ⟨areaIndex (0,7,8), true, (146613/1000000)⟩, ⟨areaIndex (3,5,9), true, (17167/100000)⟩, ⟨areaIndex (1,6,8), true, (7201/62500)⟩, ⟨areaIndex (0,8,9), true, (270089/1000000)⟩, ⟨areaIndex (5,6,9), true, (2236/15625)⟩, ⟨areaIndex (0,8,9), true, (212649/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 79, [188, 29, 23, 80, 34, 169, 78], ⟨areaIndex (2,6,8), true, (17677/125000)⟩⟩, ⟨.polynomial 26, [162, 47, 34, 20, 190, 173, 144], ⟨areaIndex (3,7,9), true, (170961/1000000)⟩⟩, ⟨.polynomial 30, [126, 8, 34, 190, 195, 29, 143], ⟨areaIndex (3,5,6), true, (6051/40000)⟩⟩, ⟨.polynomial 80, [23, 169, 32, 28, 177, 75, 82], ⟨areaIndex (6,8,9), true, (195669/1000000)⟩⟩, ⟨.polynomial 81, [62, 14, 4], ⟨areaIndex (0,2,4), true, (18973/50000)⟩⟩, ⟨.polynomial 33, [215, 15, 70], ⟨areaIndex (0,3,4), true, (357103/1000000)⟩⟩, ⟨.polynomial 82, [216, 15, 172], ⟨areaIndex (0,3,9), true, (66359/200000)⟩⟩, ⟨.polynomial 35, [25, 9, 159], ⟨areaIndex (0,5,8), true, (368731/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,5,8), true, (368731/1000000)⟩, ⟨areaIndex (0,3,9), true, (66359/200000)⟩, ⟨areaIndex (0,3,4), true, (357103/1000000)⟩, ⟨areaIndex (0,2,4), true, (18973/50000)⟩, ⟨areaIndex (6,8,9), true, (195669/1000000)⟩, ⟨areaIndex (3,5,6), true, (6051/40000)⟩, ⟨areaIndex (3,7,9), true, (170961/1000000)⟩, ⟨areaIndex (2,6,8), true, (17677/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [196, 186, 14], ⟨areaIndex (2,5,9), true, (20569/62500)⟩⟩, ⟨.polynomial 83, [193, 8, 13], ⟨areaIndex (2,1,8), true, (5463/15625)⟩⟩, ⟨.polynomial 84, [9, 188, 6], ⟨areaIndex (2,8,9), true, (86017/200000)⟩⟩, ⟨.polynomial 40, [30, 183, 174], ⟨areaIndex (3,4,5), true, (157433/500000)⟩⟩, ⟨.polynomial 41, [31, 10, 168], ⟨areaIndex (3,4,9), true, (392827/1000000)⟩⟩, ⟨.polynomial 85, [10, 182, 84], ⟨areaIndex (3,5,1), true, (216693/500000)⟩⟩, ⟨.polynomial 43, [183, 90, 18], ⟨areaIndex (3,1,8), true, (8923/25000)⟩⟩, ⟨.polynomial 44, [178, 175, 31], ⟨areaIndex (4,5,1), true, (315987/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,5,1), true, (315987/1000000)⟩, ⟨areaIndex (3,1,8), true, (8923/25000)⟩, ⟨areaIndex (3,5,1), true, (216693/500000)⟩, ⟨areaIndex (3,4,9), true, (392827/1000000)⟩, ⟨areaIndex (3,4,5), true, (157433/500000)⟩, ⟨areaIndex (2,8,9), true, (86017/200000)⟩, ⟨areaIndex (2,1,8), true, (5463/15625)⟩, ⟨areaIndex (2,5,9), true, (20569/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [32, 168, 17], ⟨areaIndex (5,1,8), true, (7449/20000)⟩⟩, ⟨.polynomial 86, [58, 61], ⟨areaIndex (0,2,9), true, (14229/100000)⟩⟩, ⟨.polynomial 48, [2], ⟨areaIndex (3,4,1), false, (684013/1000000)⟩⟩, ⟨.polynomial 49, [7], ⟨areaIndex (3,5,1), false, (342567/500000)⟩⟩, ⟨.polynomial 49, [6], ⟨areaIndex (3,4,5), false, (283307/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [169, 209, 29, 79, 15, 145, 9], ⟨areaIndex (3,4,6), true, (175241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [170, 210, 30, 80, 60, 68, 194], ⟨areaIndex (3,6,7), true, (131401/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [171, 211, 31, 81, 60, 217, 54], ⟨areaIndex (3,6,8), true, (170711/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,6,8), true, (170711/1000000)⟩, ⟨areaIndex (3,6,7), true, (131401/1000000)⟩, ⟨areaIndex (3,4,6), true, (175241/1000000)⟩, ⟨areaIndex (3,4,5), false, (283307/500000)⟩, ⟨areaIndex (3,5,1), false, (342567/500000)⟩, ⟨areaIndex (3,4,1), false, (684013/1000000)⟩, ⟨areaIndex (0,2,9), true, (14229/100000)⟩, ⟨areaIndex (5,1,8), true, (7449/20000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [171, 23, 221, 82, 39, 215, 44], ⟨areaIndex (4,1,6), true, (7077/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [172, 24, 222, 83, 228, 60, 8], ⟨areaIndex (5,1,6), true, (49599/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [171, 2, 223, 236, 92, 56, 27], ⟨areaIndex (1,6,7), true, (147509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [172, 3, 224, 237, 225, 55, 41], ⟨areaIndex (1,6,9), true, (3051/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [169, 53, 206, 28, 244, 43, 226], ⟨areaIndex (0,1,6), true, (19351/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [170, 185, 90, 148, 245, 44, 227], ⟨areaIndex (0,1,7), true, (4289/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [75, 3, 92, 214, 21, 184, 181], ⟨areaIndex (5,6,9), true, (143947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [10, 194, 203, 50, 224, 220, 22], ⟨areaIndex (2,7,9), true, (35851/100000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,7,9), true, (35851/100000)⟩, ⟨areaIndex (5,6,9), true, (143947/1000000)⟩, ⟨areaIndex (0,1,7), true, (4289/40000)⟩, ⟨areaIndex (0,1,6), true, (19351/200000)⟩, ⟨areaIndex (1,6,9), true, (3051/20000)⟩, ⟨areaIndex (1,6,7), true, (147509/1000000)⟩, ⟨areaIndex (5,1,6), true, (49599/250000)⟩, ⟨areaIndex (4,1,6), true, (7077/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 195, 204, 51, 13, 12], ⟨areaIndex (3,1,7), false, (572497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [12, 196, 205, 52, 61, 59, 187], ⟨areaIndex (1,7,9), true, (17303/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [13, 197, 206, 53, 200, 59, 3], ⟨areaIndex (6,7,9), true, (28763/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 10, 204, 13, 253, 30, 251], ⟨areaIndex (0,2,6), true, (131947/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [16, 10, 205, 33, 17, 20], ⟨areaIndex (4,1,6), false, (198623/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 11, 206, 34, 17], ⟨areaIndex (5,1,6), false, (440859/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [172, 190, 86, 210, 250, 30], ⟨areaIndex (0,5,7), true, (6581/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [173, 191, 87, 211, 18, 213], ⟨areaIndex (3,4,7), false, (18269/50000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,4,7), false, (18269/50000)⟩, ⟨areaIndex (0,5,7), true, (6581/50000)⟩, ⟨areaIndex (5,1,6), false, (440859/1000000)⟩, ⟨areaIndex (4,1,6), false, (198623/500000)⟩, ⟨areaIndex (0,2,6), true, (131947/1000000)⟩, ⟨areaIndex (6,7,9), true, (28763/200000)⟩, ⟨areaIndex (1,7,9), true, (17303/100000)⟩, ⟨areaIndex (3,1,7), false, (572497/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [174, 192, 88, 212, 26, 23], ⟨areaIndex (5,1,7), true, (33061/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 14, 18, 210, 215, 61, 198], ⟨areaIndex (4,6,8), true, (101877/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [174, 14, 208, 211, 214, 1, 193], ⟨areaIndex (5,6,7), true, (98289/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [173, 2, 203, 206, 53, 51, 14], ⟨areaIndex (0,6,7), true, (26899/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [174, 3, 204, 207, 218, 75, 29], ⟨areaIndex (3,7,8), true, (35297/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [175, 4, 205, 208, 3, 68, 49], ⟨areaIndex (6,7,8), true, (34629/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [175, 12, 202, 206, 236, 36, 35], ⟨areaIndex (2,7,8), true, (18893/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [176, 13, 203, 207, 222, 34], ⟨areaIndex (3,4,7), true, (66023/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,4,7), true, (66023/500000)⟩, ⟨areaIndex (2,7,8), true, (18893/100000)⟩, ⟨areaIndex (6,7,8), true, (34629/250000)⟩, ⟨areaIndex (3,7,8), true, (35297/200000)⟩, ⟨areaIndex (0,6,7), true, (26899/250000)⟩, ⟨areaIndex (5,6,7), true, (98289/1000000)⟩, ⟨areaIndex (4,6,8), true, (101877/1000000)⟩, ⟨areaIndex (5,1,7), true, (33061/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 52, [12, 245, 47], ⟨areaIndex (0,2,8), true, (366363/1000000)⟩⟩, ⟨.polynomial 52, [196, 13, 246], ⟨areaIndex (2,6,8), false, (70127/200000)⟩⟩, ⟨.polynomial 53, [260, 6, 27], ⟨areaIndex (0,3,7), true, (331997/1000000)⟩⟩, ⟨.polynomial 54, [261, 248, 27], ⟨areaIndex (0,3,8), true, (356711/1000000)⟩⟩, ⟨.polynomial 55, [13, 54, 204], ⟨areaIndex (0,5,8), true, (371233/1000000)⟩⟩, ⟨.polynomial 56, [241, 237, 27], ⟨areaIndex (2,5,1), true, (96099/250000)⟩⟩, ⟨.polynomial 57, [150, 7, 206], ⟨areaIndex (2,5,8), true, (50167/125000)⟩⟩, ⟨.polynomial 58, [243, 233, 24], ⟨areaIndex (2,5,9), true, (329947/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,5,9), true, (329947/1000000)⟩, ⟨areaIndex (2,5,8), true, (50167/125000)⟩, ⟨areaIndex (2,5,1), true, (96099/250000)⟩, ⟨areaIndex (0,5,8), true, (371233/1000000)⟩, ⟨areaIndex (0,3,8), true, (356711/1000000)⟩, ⟨areaIndex (0,3,7), true, (331997/1000000)⟩, ⟨areaIndex (2,6,8), false, (70127/200000)⟩, ⟨areaIndex (0,2,8), true, (366363/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 87, [34, 225, 31], ⟨areaIndex (3,4,1), true, (222583/500000)⟩⟩, ⟨.polynomial 59, [9, 55, 213], ⟨areaIndex (3,4,9), true, (396007/1000000)⟩⟩, ⟨.polynomial 88, [55, 227, 32], ⟨areaIndex (3,5,1), true, (442671/1000000)⟩⟩, ⟨.polynomial 1, [231, 14, 211], ⟨areaIndex (3,5,8), true, (72497/200000)⟩⟩, ⟨.polynomial 60, [229, 37, 33], ⟨areaIndex (3,1,7), true, (37191/100000)⟩⟩, ⟨.polynomial 61, [230, 37, 65], ⟨areaIndex (3,1,8), true, (378927/1000000)⟩⟩, ⟨.polynomial 62, [231, 228, 34], ⟨areaIndex (3,1,9), true, (6771/20000)⟩⟩, ⟨.polynomial 63, [226, 137, 20], ⟨areaIndex (4,5,6), true, (14923/50000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,5,6), true, (14923/50000)⟩, ⟨areaIndex (3,1,9), true, (6771/20000)⟩, ⟨areaIndex (3,1,8), true, (378927/1000000)⟩, ⟨areaIndex (3,1,7), true, (37191/100000)⟩, ⟨areaIndex (3,5,8), true, (72497/200000)⟩, ⟨areaIndex (3,5,1), true, (442671/1000000)⟩, ⟨areaIndex (3,4,9), true, (396007/1000000)⟩, ⟨areaIndex (3,4,1), true, (222583/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 64, [224, 220, 30], ⟨areaIndex (4,1,9), true, (35903/100000)⟩⟩, ⟨.polynomial 65, [139, 221, 30], ⟨areaIndex (4,6,9), true, (171993/500000)⟩⟩, ⟨.polynomial 66, [25, 218, 67], ⟨areaIndex (5,1,8), true, (374707/1000000)⟩⟩, ⟨.polynomial 67, [24, 219, 21], ⟨areaIndex (5,6,8), true, (65961/200000)⟩⟩, ⟨.polynomial 68, [8, 5, 71, 6, 48], ⟨areaIndex (3,8,9), true, (137031/500000)⟩⟩, ⟨.polynomial 9, [12, 226, 243, 229, 29], ⟨areaIndex (4,1,8), true, (136979/1000000)⟩⟩, ⟨.polynomial 10, [13, 226, 12, 230, 199], ⟨areaIndex (3,4,7), true, (135913/1000000)⟩⟩, ⟨.polynomial 70, [16, 232, 15, 233, 214], ⟨areaIndex (5,8,9), true, (24641/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,8,9), true, (24641/250000)⟩, ⟨areaIndex (3,4,7), true, (135913/1000000)⟩, ⟨areaIndex (4,1,8), true, (136979/1000000)⟩, ⟨areaIndex (3,8,9), true, (137031/500000)⟩, ⟨areaIndex (5,6,8), true, (65961/200000)⟩, ⟨areaIndex (5,1,8), true, (374707/1000000)⟩, ⟨areaIndex (4,6,9), true, (171993/500000)⟩, ⟨areaIndex (4,1,9), true, (35903/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 71, [13, 224, 244, 5, 206], ⟨areaIndex (5,1,7), true, (67069/500000)⟩⟩, ⟨.polynomial 14, [289, 8, 271, 264, 211], ⟨areaIndex (0,4,1), true, (32579/250000)⟩⟩, ⟨.polynomial 89, [277, 78, 45, 7, 36], ⟨areaIndex (0,1,8), true, (106541/1000000)⟩⟩, ⟨.polynomial 72, [13, 10, 12, 5, 56], ⟨areaIndex (1,8,9), true, (266691/1000000)⟩⟩, ⟨.polynomial 73, [24, 233, 78, 250, 202], ⟨areaIndex (0,4,8), true, (30739/250000)⟩⟩, ⟨.polynomial 15, [59, 12, 275, 266, 221], ⟨areaIndex (2,1,9), true, (68881/500000)⟩⟩, ⟨.polynomial 16, [13, 42, 0, 88, 267, 49, 220], ⟨areaIndex (0,6,9), true, (146883/1000000)⟩⟩, ⟨.polynomial 17, [269, 0, 199, 43, 268, 276, 216], ⟨areaIndex (0,4,6), true, (105189/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,6), true, (105189/1000000)⟩, ⟨areaIndex (0,6,9), true, (146883/1000000)⟩, ⟨areaIndex (2,1,9), true, (68881/500000)⟩, ⟨areaIndex (0,4,8), true, (30739/250000)⟩, ⟨areaIndex (1,8,9), true, (266691/1000000)⟩, ⟨areaIndex (0,1,8), true, (106541/1000000)⟩, ⟨areaIndex (0,4,1), true, (32579/250000)⟩, ⟨areaIndex (5,1,7), true, (67069/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 74, [15, 290, 17, 0, 22, 51, 61], ⟨areaIndex (0,6,9), true, (156893/1000000)⟩⟩, ⟨.polynomial 18, [22, 278, 14, 291, 21, 52, 214], ⟨areaIndex (0,5,6), true, (160997/1000000)⟩⟩, ⟨.polynomial 20, [270, 87, 260, 29, 26, 279, 229], ⟨areaIndex (5,6,9), true, (156933/1000000)⟩⟩, ⟨.polynomial 75, [18, 31, 20, 6, 25, 8, 64], ⟨areaIndex (0,8,9), true, (309771/1000000)⟩⟩, ⟨.polynomial 76, [55, 29, 281, 30, 9, 272, 232], ⟨areaIndex (1,6,8), true, (61223/500000)⟩⟩, ⟨.polynomial 77, [25, 263, 13, 281, 16, 273, 35], ⟨areaIndex (3,5,9), true, (7799/40000)⟩⟩, ⟨.polynomial 22, [292, 26, 243, 298, 9, 258, 65], ⟨areaIndex (0,7,8), true, (37699/250000)⟩⟩, ⟨.polynomial 24, [247, 27, 244, 28, 17, 259, 66], ⟨areaIndex (1,7,8), true, (30927/200000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,7,8), true, (30927/200000)⟩, ⟨areaIndex (0,7,8), true, (37699/250000)⟩, ⟨areaIndex (3,5,9), true, (7799/40000)⟩, ⟨areaIndex (1,6,8), true, (61223/500000)⟩, ⟨areaIndex (0,8,9), true, (309771/1000000)⟩, ⟨areaIndex (5,6,9), true, (156933/1000000)⟩, ⟨areaIndex (0,5,6), true, (160997/1000000)⟩, ⟨areaIndex (0,6,9), true, (156893/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 78, [179, 257, 24, 168, 276, 31, 68], ⟨areaIndex (2,4,6), true, (158761/1000000)⟩⟩, ⟨.polynomial 79, [277, 27, 21, 169, 34, 258, 69], ⟨areaIndex (2,6,8), true, (155609/1000000)⟩⟩, ⟨.polynomial 26, [251, 136, 34, 19, 279, 262, 233], ⟨areaIndex (3,7,9), true, (11017/62500)⟩⟩, ⟨.polynomial 90, [307, 25, 13, 11, 289, 2, 54], ⟨areaIndex (0,2,9), true, (154177/1000000)⟩⟩, ⟨.polynomial 30, [216, 9, 34, 280, 285, 28, 233], ⟨areaIndex (3,5,6), true, (77753/500000)⟩⟩, ⟨.polynomial 91, [41, 244, 9, 265, 86, 245, 224], ⟨areaIndex (0,5,7), true, (2691/20000)⟩⟩, ⟨.polynomial 92, [312, 9, 288, 65, 45, 263, 239], ⟨areaIndex (2,1,6), true, (23653/250000)⟩⟩, ⟨.polynomial 80, [25, 261, 33, 29, 269, 67, 76], ⟨areaIndex (6,8,9), true, (9197/40000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (6,8,9), true, (9197/40000)⟩, ⟨areaIndex (2,1,6), true, (23653/250000)⟩, ⟨areaIndex (0,5,7), true, (2691/20000)⟩, ⟨areaIndex (3,5,6), true, (77753/500000)⟩, ⟨areaIndex (0,2,9), true, (154177/1000000)⟩, ⟨areaIndex (3,7,9), true, (11017/62500)⟩, ⟨areaIndex (2,6,8), true, (155609/1000000)⟩, ⟨areaIndex (2,4,6), true, (158761/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 81, [60, 16, 7], ⟨areaIndex (0,2,4), true, (395897/1000000)⟩⟩, ⟨.polynomial 33, [307, 17, 75], ⟨areaIndex (0,3,4), true, (37343/100000)⟩⟩, ⟨.polynomial 82, [308, 17, 264], ⟨areaIndex (0,3,9), true, (342893/1000000)⟩⟩, ⟨.polynomial 35, [5, 12, 251], ⟨areaIndex (0,5,8), true, (189173/500000)⟩⟩, ⟨.polynomial 93, [11, 5, 75], ⟨areaIndex (2,4,1), true, (215149/500000)⟩⟩, ⟨.polynomial 94, [289, 6, 75], ⟨areaIndex (2,5,1), true, (48251/125000)⟩⟩, ⟨.polynomial 38, [290, 280, 19], ⟨areaIndex (2,5,9), true, (342933/1000000)⟩⟩, ⟨.polynomial 83, [8, 13, 18], ⟨areaIndex (2,1,8), true, (372667/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,1,8), true, (372667/1000000)⟩, ⟨areaIndex (2,5,9), true, (342933/1000000)⟩, ⟨areaIndex (2,5,1), true, (48251/125000)⟩, ⟨areaIndex (2,4,1), true, (215149/500000)⟩, ⟨areaIndex (0,5,8), true, (189173/500000)⟩, ⟨areaIndex (0,3,9), true, (342893/1000000)⟩, ⟨areaIndex (0,3,4), true, (37343/100000)⟩, ⟨areaIndex (0,2,4), true, (395897/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 84, [14, 282, 8], ⟨areaIndex (2,8,9), true, (239267/500000)⟩⟩, ⟨.polynomial 40, [34, 277, 268], ⟨areaIndex (3,4,5), true, (321913/1000000)⟩⟩, ⟨.polynomial 41, [35, 15, 262], ⟨areaIndex (3,4,9), true, (81037/200000)⟩⟩, ⟨.polynomial 85, [14, 276, 81], ⟨areaIndex (3,5,1), true, (223451/500000)⟩⟩, ⟨.polynomial 43, [277, 84, 23], ⟨areaIndex (3,1,8), true, (386157/1000000)⟩⟩, ⟨.polynomial 44, [272, 269, 36], ⟨areaIndex (4,5,1), true, (160069/500000)⟩⟩, ⟨.polynomial 46, [37, 262, 22], ⟨areaIndex (5,1,8), true, (381773/1000000)⟩⟩, ⟨.polynomial 48, [1], ⟨areaIndex (3,4,1), false, (339931/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,4,1), false, (339931/500000)⟩, ⟨areaIndex (5,1,8), true, (381773/1000000)⟩, ⟨areaIndex (4,5,1), true, (160069/500000)⟩, ⟨areaIndex (3,1,8), true, (386157/1000000)⟩, ⟨areaIndex (3,5,1), true, (223451/500000)⟩, ⟨areaIndex (3,4,9), true, (81037/200000)⟩, ⟨areaIndex (3,4,5), true, (321913/1000000)⟩, ⟨areaIndex (2,8,9), true, (239267/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 48, [55], ⟨areaIndex (4,5,1), false, (277417/500000)⟩⟩, ⟨.polynomial 49, [7], ⟨areaIndex (3,5,1), false, (678087/1000000)⟩⟩, ⟨.polynomial 49, [6], ⟨areaIndex (3,4,5), false, (276549/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [263, 303, 33, 79, 17, 239, 9], ⟨areaIndex (3,4,6), true, (5671/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [264, 304, 34, 80, 65, 162, 288], ⟨areaIndex (3,6,7), true, (134227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [265, 305, 35, 81, 65, 311, 57], ⟨areaIndex (3,6,8), true, (45019/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [265, 28, 315, 82, 321, 16, 7], ⟨areaIndex (5,1,6), true, (206541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [264, 1, 316, 329, 45, 62, 49], ⟨areaIndex (4,1,6), true, (22783/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,1,6), true, (22783/125000)⟩, ⟨areaIndex (5,1,6), true, (206541/1000000)⟩, ⟨areaIndex (3,6,8), true, (45019/250000)⟩, ⟨areaIndex (3,6,7), true, (134227/1000000)⟩, ⟨areaIndex (3,4,6), true, (5671/31250)⟩, ⟨areaIndex (3,4,5), false, (276549/500000)⟩, ⟨areaIndex (3,5,1), false, (678087/1000000)⟩, ⟨areaIndex (4,5,1), false, (277417/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [265, 2, 317, 330, 90, 59, 32], ⟨areaIndex (1,6,7), true, (157651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [266, 3, 318, 331, 319, 58, 45], ⟨areaIndex (1,6,9), true, (160739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [263, 56, 300, 33, 338, 48, 320], ⟨areaIndex (0,1,6), true, (96959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [264, 279, 91, 242, 339, 49, 321], ⟨areaIndex (0,1,7), true, (108263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [9, 287, 296, 53, 317, 313, 21], ⟨areaIndex (2,7,9), true, (364489/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [10, 288, 297, 54, 13, 11], ⟨areaIndex (3,1,7), false, (70639/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 289, 298, 55, 63, 61, 280], ⟨areaIndex (1,7,9), true, (179019/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 290, 299, 56, 293, 61, 44], ⟨areaIndex (6,7,9), true, (2358/15625)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (6,7,9), true, (2358/15625)⟩, ⟨areaIndex (1,7,9), true, (179019/1000000)⟩, ⟨areaIndex (3,1,7), false, (70639/125000)⟩, ⟨areaIndex (2,7,9), true, (364489/1000000)⟩, ⟨areaIndex (0,1,7), true, (108263/1000000)⟩, ⟨areaIndex (0,1,6), true, (96959/1000000)⟩, ⟨areaIndex (1,6,9), true, (160739/1000000)⟩, ⟨areaIndex (1,6,7), true, (157651/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 8, 297, 12, 346, 31, 344], ⟨areaIndex (0,2,6), true, (67217/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 10, 298, 36, 17, 19], ⟨areaIndex (4,1,6), false, (386799/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [16, 11, 299, 37, 16], ⟨areaIndex (5,1,6), false, (429581/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [265, 283, 86, 303, 16, 305], ⟨areaIndex (3,4,7), false, (3563/10000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [266, 284, 87, 304, 24, 21], ⟨areaIndex (5,1,7), true, (16999/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 12, 16, 302, 307, 63, 290], ⟨areaIndex (4,6,8), true, (51723/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [266, 12, 300, 303, 306, 1, 285], ⟨areaIndex (5,6,7), true, (49397/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 2, 295, 298, 55, 53, 12], ⟨areaIndex (0,6,7), true, (10971/100000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,6,7), true, (10971/100000)⟩, ⟨areaIndex (5,6,7), true, (49397/500000)⟩, ⟨areaIndex (4,6,8), true, (51723/500000)⟩, ⟨areaIndex (5,1,7), true, (16999/125000)⟩, ⟨areaIndex (3,4,7), false, (3563/10000)⟩, ⟨areaIndex (5,1,6), false, (429581/1000000)⟩, ⟨areaIndex (4,1,6), false, (386799/1000000)⟩, ⟨areaIndex (0,2,6), true, (67217/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [23, 3, 296, 299, 59, 36, 61], ⟨areaIndex (0,7,8), true, (156123/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [24, 4, 297, 300, 311, 77, 28], ⟨areaIndex (3,7,8), true, (46827/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [25, 5, 298, 301, 4, 70, 53], ⟨areaIndex (6,7,8), true, (36143/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [268, 12, 295, 299, 38, 328], ⟨areaIndex (2,4,7), true, (181659/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [269, 13, 296, 300, 330, 36, 35], ⟨areaIndex (2,7,8), true, (1253/6250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [270, 14, 297, 301, 84, 34], ⟨areaIndex (3,4,7), true, (34349/250000)⟩⟩, ⟨.polynomial 52, [13, 339, 52], ⟨areaIndex (0,2,8), true, (383043/1000000)⟩⟩, ⟨.polynomial 52, [290, 14, 340], ⟨areaIndex (2,6,8), false, (87037/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,6,8), false, (87037/250000)⟩, ⟨areaIndex (0,2,8), true, (383043/1000000)⟩, ⟨areaIndex (3,4,7), true, (34349/250000)⟩, ⟨areaIndex (2,7,8), true, (1253/6250)⟩, ⟨areaIndex (2,4,7), true, (181659/1000000)⟩, ⟨areaIndex (6,7,8), true, (36143/250000)⟩, ⟨areaIndex (3,7,8), true, (46827/250000)⟩, ⟨areaIndex (0,7,8), true, (156123/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 53, [354, 8, 27], ⟨areaIndex (0,3,7), true, (336937/1000000)⟩⟩, ⟨.polynomial 54, [355, 342, 27], ⟨areaIndex (0,3,8), true, (91519/250000)⟩⟩, ⟨.polynomial 55, [52, 9, 298], ⟨areaIndex (0,5,8), true, (383673/1000000)⟩⟩, ⟨.polynomial 95, [7, 243, 310], ⟨areaIndex (2,4,5), true, (78813/200000)⟩⟩, ⟨.polynomial 96, [59, 53, 28], ⟨areaIndex (2,4,1), true, (435637/1000000)⟩⟩, ⟨.polynomial 56, [337, 54, 30], ⟨areaIndex (2,5,1), true, (394153/1000000)⟩⟩, ⟨.polynomial 57, [246, 9, 302], ⟨areaIndex (2,5,8), true, (206443/500000)⟩⟩, ⟨.polynomial 87, [35, 320, 31], ⟨areaIndex (3,4,1), true, (14273/31250)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,4,1), true, (14273/31250)⟩, ⟨areaIndex (2,5,8), true, (206443/500000)⟩, ⟨areaIndex (2,5,1), true, (394153/1000000)⟩, ⟨areaIndex (2,4,1), true, (435637/1000000)⟩, ⟨areaIndex (2,4,5), true, (78813/200000)⟩, ⟨areaIndex (0,5,8), true, (383673/1000000)⟩, ⟨areaIndex (0,3,8), true, (91519/250000)⟩, ⟨areaIndex (0,3,7), true, (336937/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 59, [10, 61, 308], ⟨areaIndex (3,4,9), true, (101667/250000)⟩⟩, ⟨.polynomial 88, [60, 322, 34], ⟨areaIndex (3,5,1), true, (455047/1000000)⟩⟩, ⟨.polynomial 1, [326, 16, 306], ⟨areaIndex (3,5,8), true, (93327/250000)⟩⟩, ⟨.polynomial 60, [324, 38, 34], ⟨areaIndex (3,1,7), true, (192439/500000)⟩⟩, ⟨.polynomial 61, [325, 38, 71], ⟨areaIndex (3,1,8), true, (197761/500000)⟩⟩, ⟨.polynomial 62, [326, 323, 35], ⟨areaIndex (3,1,9), true, (346739/1000000)⟩⟩, ⟨.polynomial 63, [321, 232, 23], ⟨areaIndex (4,5,6), true, (59793/200000)⟩⟩, ⟨.polynomial 64, [319, 315, 32], ⟨areaIndex (4,1,9), true, (365019/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,1,9), true, (365019/1000000)⟩, ⟨areaIndex (4,5,6), true, (59793/200000)⟩, ⟨areaIndex (3,1,9), true, (346739/1000000)⟩, ⟨areaIndex (3,1,8), true, (197761/500000)⟩, ⟨areaIndex (3,1,7), true, (192439/500000)⟩, ⟨areaIndex (3,5,8), true, (93327/250000)⟩, ⟨areaIndex (3,5,1), true, (455047/1000000)⟩, ⟨areaIndex (3,4,9), true, (101667/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 65, [234, 316, 32], ⟨areaIndex (4,6,9), true, (351083/1000000)⟩⟩, ⟨.polynomial 66, [28, 313, 73], ⟨areaIndex (5,1,8), true, (383627/1000000)⟩⟩, ⟨.polynomial 67, [27, 314, 23], ⟨areaIndex (5,6,8), true, (168183/500000)⟩⟩, ⟨.polynomial 68, [8, 5, 77, 6, 49], ⟨areaIndex (3,8,9), true, (304617/1000000)⟩⟩, ⟨.polynomial 8, [15, 320, 353, 324, 293], ⟨areaIndex (2,4,7), true, (182521/1000000)⟩⟩, ⟨.polynomial 9, [13, 322, 339, 325, 33], ⟨areaIndex (4,1,8), true, (143489/1000000)⟩⟩, ⟨.polynomial 10, [14, 322, 13, 326, 295], ⟨areaIndex (3,4,7), true, (27901/200000)⟩⟩, ⟨.polynomial 70, [16, 328, 64, 329, 310], ⟨areaIndex (5,8,9), true, (101871/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,8,9), true, (101871/1000000)⟩, ⟨areaIndex (3,4,7), true, (27901/200000)⟩, ⟨areaIndex (4,1,8), true, (143489/1000000)⟩, ⟨areaIndex (2,4,7), true, (182521/1000000)⟩, ⟨areaIndex (3,8,9), true, (304617/1000000)⟩, ⟨areaIndex (5,6,8), true, (168183/500000)⟩, ⟨areaIndex (5,1,8), true, (383627/1000000)⟩, ⟨areaIndex (4,6,9), true, (351083/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 14, [384, 8, 366, 19, 306], ⟨areaIndex (0,4,1), true, (133179/1000000)⟩⟩, ⟨.polynomial 89, [372, 84, 46, 7, 38], ⟨areaIndex (0,1,8), true, (22619/200000)⟩⟩, ⟨.polynomial 72, [13, 10, 12, 4, 58], ⟨areaIndex (1,8,9), true, (285537/1000000)⟩⟩, ⟨.polynomial 73, [25, 328, 34, 345, 297], ⟨areaIndex (0,4,8), true, (127567/1000000)⟩⟩, ⟨.polynomial 15, [80, 12, 370, 361, 316], ⟨areaIndex (2,1,9), true, (143947/1000000)⟩⟩, ⟨.polynomial 17, [363, 92, 293, 44, 362, 370, 310], ⟨areaIndex (0,4,6), true, (13319/125000)⟩⟩, ⟨.polynomial 74, [14, 384, 16, 0, 21, 51, 62], ⟨areaIndex (0,6,9), true, (5071/31250)⟩⟩, ⟨.polynomial 18, [21, 372, 13, 385, 20, 52, 308], ⟨areaIndex (0,5,6), true, (20687/125000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,5,6), true, (20687/125000)⟩, ⟨areaIndex (0,6,9), true, (5071/31250)⟩, ⟨areaIndex (0,4,6), true, (13319/125000)⟩, ⟨areaIndex (2,1,9), true, (143947/1000000)⟩, ⟨areaIndex (0,4,8), true, (127567/1000000)⟩, ⟨areaIndex (1,8,9), true, (285537/1000000)⟩, ⟨areaIndex (0,1,8), true, (22619/200000)⟩, ⟨areaIndex (0,4,1), true, (133179/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 20, [364, 92, 354, 29, 73, 373, 323], ⟨areaIndex (5,6,9), true, (167453/1000000)⟩⟩, ⟨.polynomial 75, [17, 31, 19, 5, 24, 7, 65], ⟨areaIndex (0,8,9), true, (41157/125000)⟩⟩, ⟨.polynomial 76, [55, 27, 375, 28, 8, 366, 326], ⟨areaIndex (1,6,8), true, (126387/1000000)⟩⟩, ⟨.polynomial 77, [24, 357, 11, 375, 15, 367, 35], ⟨areaIndex (3,5,9), true, (41661/200000)⟩⟩, ⟨.polynomial 24, [340, 25, 337, 26, 14, 352, 65], ⟨areaIndex (1,7,8), true, (163409/1000000)⟩⟩, ⟨.polynomial 78, [33, 350, 22, 261, 369, 29, 67], ⟨areaIndex (2,4,6), true, (32441/200000)⟩⟩, ⟨.polynomial 79, [370, 25, 19, 262, 31, 351, 68], ⟨areaIndex (2,6,8), true, (32417/200000)⟩⟩, ⟨.polynomial 26, [344, 229, 80, 16, 372, 355, 326], ⟨areaIndex (3,7,9), true, (22577/125000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,7,9), true, (22577/125000)⟩, ⟨areaIndex (2,6,8), true, (32417/200000)⟩, ⟨areaIndex (2,4,6), true, (32441/200000)⟩, ⟨areaIndex (1,7,8), true, (163409/1000000)⟩, ⟨areaIndex (3,5,9), true, (41661/200000)⟩, ⟨areaIndex (1,6,8), true, (126387/1000000)⟩, ⟨areaIndex (0,8,9), true, (41157/125000)⟩, ⟨areaIndex (5,6,9), true, (167453/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 97, [39, 18, 46, 15, 38, 344, 72], ⟨areaIndex (0,7,8), true, (157881/1000000)⟩⟩, ⟨.polynomial 90, [401, 24, 12, 11, 383, 3, 55], ⟨areaIndex (0,2,9), true, (32613/200000)⟩⟩, ⟨.polynomial 98, [29, 342, 22, 346, 28, 343, 314], ⟨areaIndex (3,4,7), true, (1411/10000)⟩⟩, ⟨.polynomial 30, [311, 10, 34, 375, 380, 28, 328], ⟨areaIndex (3,5,6), true, (158037/1000000)⟩⟩, ⟨.polynomial 91, [42, 339, 10, 360, 89, 340, 319], ⟨areaIndex (0,5,7), true, (69967/500000)⟩⟩, ⟨.polynomial 99, [32, 340, 18, 361, 31, 341, 320], ⟨areaIndex (5,1,7), true, (138529/1000000)⟩⟩, ⟨.polynomial 92, [408, 11, 384, 67, 47, 359, 335], ⟨areaIndex (2,1,6), true, (97977/1000000)⟩⟩, ⟨.polynomial 80, [25, 357, 34, 30, 365, 69, 79], ⟨areaIndex (6,8,9), true, (30733/125000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (6,8,9), true, (30733/125000)⟩, ⟨areaIndex (2,1,6), true, (97977/1000000)⟩, ⟨areaIndex (5,1,7), true, (138529/1000000)⟩, ⟨areaIndex (0,5,7), true, (69967/500000)⟩, ⟨areaIndex (3,5,6), true, (158037/1000000)⟩, ⟨areaIndex (3,4,7), true, (1411/10000)⟩, ⟨areaIndex (0,2,9), true, (32613/200000)⟩, ⟨areaIndex (0,7,8), true, (157881/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 81, [63, 18, 10], ⟨areaIndex (0,2,4), true, (403191/1000000)⟩⟩, ⟨.polynomial 33, [403, 19, 77], ⟨areaIndex (0,3,4), true, (11907/31250)⟩⟩, ⟨.polynomial 82, [404, 19, 360], ⟨areaIndex (0,3,9), true, (21767/62500)⟩⟩, ⟨.polynomial 35, [6, 10, 347], ⟨areaIndex (0,5,8), true, (78163/200000)⟩⟩, ⟨.polynomial 93, [14, 5, 76], ⟨areaIndex (2,4,1), true, (221223/500000)⟩⟩, ⟨.polynomial 94, [385, 6, 78], ⟨areaIndex (2,5,1), true, (198759/500000)⟩⟩, ⟨.polynomial 38, [386, 376, 21], ⟨areaIndex (2,5,9), true, (353453/1000000)⟩⟩, ⟨.polynomial 83, [8, 16, 20], ⟨areaIndex (2,1,8), true, (386449/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,1,8), true, (386449/1000000)⟩, ⟨areaIndex (2,5,9), true, (353453/1000000)⟩, ⟨areaIndex (2,5,1), true, (198759/500000)⟩, ⟨areaIndex (2,4,1), true, (221223/500000)⟩, ⟨areaIndex (0,5,8), true, (78163/200000)⟩, ⟨areaIndex (0,3,9), true, (21767/62500)⟩, ⟨areaIndex (0,3,4), true, (11907/31250)⟩, ⟨areaIndex (0,2,4), true, (403191/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 84, [17, 378, 8], ⟨areaIndex (2,8,9), true, (500949/1000000)⟩⟩, ⟨.polynomial 40, [14, 373, 364], ⟨areaIndex (3,4,5), true, (3271/10000)⟩⟩, ⟨.polynomial 41, [15, 18, 358], ⟨areaIndex (3,4,9), true, (103679/250000)⟩⟩, ⟨.polynomial 85, [15, 372, 84], ⟨areaIndex (3,5,1), true, (228789/500000)⟩⟩, ⟨.polynomial 43, [373, 86, 25], ⟨areaIndex (3,1,8), true, (399463/1000000)⟩⟩, ⟨.polynomial 44, [368, 365, 15], ⟨areaIndex (4,5,1), true, (324529/1000000)⟩⟩, ⟨.polynomial 46, [16, 358, 25], ⟨areaIndex (5,1,8), true, (197469/500000)⟩⟩, ⟨.polynomial 48, [1], ⟨areaIndex (3,4,1), false, (675471/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,4,1), false, (675471/1000000)⟩, ⟨areaIndex (5,1,8), true, (197469/500000)⟩, ⟨areaIndex (4,5,1), true, (324529/1000000)⟩, ⟨areaIndex (3,1,8), true, (399463/1000000)⟩, ⟨areaIndex (3,5,1), true, (228789/500000)⟩, ⟨areaIndex (3,4,9), true, (103679/250000)⟩, ⟨areaIndex (3,4,5), true, (3271/10000)⟩, ⟨areaIndex (2,8,9), true, (500949/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 48, [56], ⟨areaIndex (4,5,1), false, (16977/31250)⟩⟩, ⟨.polynomial 49, [7], ⟨areaIndex (3,5,1), false, (6729/10000)⟩⟩, ⟨.polynomial 49, [6], ⟨areaIndex (3,4,5), false, (271211/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [359, 399, 35, 82, 17, 335, 9], ⟨areaIndex (3,4,6), true, (92147/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [360, 400, 36, 83, 67, 258, 384], ⟨areaIndex (3,6,7), true, (27029/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [361, 401, 37, 84, 67, 407, 58], ⟨areaIndex (3,6,8), true, (92209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [361, 31, 411, 85, 420, 49, 371], ⟨areaIndex (4,6,7), true, (13433/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [362, 32, 412, 86, 418, 17, 8], ⟨areaIndex (5,1,6), true, (212723/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (5,1,6), true, (212723/1000000)⟩, ⟨areaIndex (4,6,7), true, (13433/125000)⟩, ⟨areaIndex (3,6,8), true, (92209/500000)⟩, ⟨areaIndex (3,6,7), true, (27029/200000)⟩, ⟨areaIndex (3,4,6), true, (92147/500000)⟩, ⟨areaIndex (3,4,5), false, (271211/500000)⟩, ⟨areaIndex (3,5,1), false, (6729/10000)⟩, ⟨areaIndex (4,5,1), false, (16977/31250)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [361, 2, 413, 426, 47, 64, 50], ⟨areaIndex (4,1,6), true, (187123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [362, 3, 414, 427, 93, 61, 36], ⟨areaIndex (1,6,7), true, (161867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [363, 4, 415, 428, 416, 60, 47], ⟨areaIndex (1,6,9), true, (165107/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [360, 58, 397, 37, 435, 50, 417], ⟨areaIndex (0,1,6), true, (97263/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [361, 376, 95, 55, 436, 51, 418], ⟨areaIndex (0,1,7), true, (27427/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 384, 393, 34, 417, 39, 409], ⟨areaIndex (2,6,7), true, (20973/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [11, 385, 394, 35, 415, 411, 23], ⟨areaIndex (2,7,9), true, (4619/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [12, 386, 395, 36, 15, 13], ⟨areaIndex (3,1,7), false, (558991/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,1,7), false, (558991/1000000)⟩, ⟨areaIndex (2,7,9), true, (4619/12500)⟩, ⟨areaIndex (2,6,7), true, (20973/200000)⟩, ⟨areaIndex (0,1,7), true, (27427/250000)⟩, ⟨areaIndex (0,1,6), true, (97263/1000000)⟩, ⟨areaIndex (1,6,9), true, (165107/1000000)⟩, ⟨areaIndex (1,6,7), true, (161867/1000000)⟩, ⟨areaIndex (4,1,6), true, (187123/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [13, 387, 396, 37, 66, 64, 378], ⟨areaIndex (1,7,9), true, (91571/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [14, 388, 397, 38, 391, 64, 48], ⟨areaIndex (6,7,9), true, (19577/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 9, 395, 14, 444, 33, 442], ⟨areaIndex (0,2,6), true, (135707/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [17, 11, 396, 39, 19, 21], ⟨areaIndex (4,1,6), false, (378623/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 12, 397, 40, 18], ⟨areaIndex (5,1,6), false, (421863/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [363, 381, 91, 401, 18, 403], ⟨areaIndex (3,4,7), false, (43641/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [364, 382, 92, 402, 26, 23], ⟨areaIndex (5,1,7), true, (27981/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 13, 18, 400, 405, 65, 388], ⟨areaIndex (4,6,8), true, (52603/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (4,6,8), true, (52603/500000)⟩, ⟨areaIndex (5,1,7), true, (27981/200000)⟩, ⟨areaIndex (3,4,7), false, (43641/125000)⟩, ⟨areaIndex (5,1,6), false, (421863/1000000)⟩, ⟨areaIndex (4,1,6), false, (378623/1000000)⟩, ⟨areaIndex (0,2,6), true, (135707/1000000)⟩, ⟨areaIndex (6,7,9), true, (19577/125000)⟩, ⟨areaIndex (1,7,9), true, (91571/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [364, 13, 398, 401, 404, 1, 383], ⟨areaIndex (5,6,7), true, (99321/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 2, 393, 396, 59, 57, 13], ⟨areaIndex (0,6,7), true, (22267/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [25, 3, 394, 397, 62, 38, 64], ⟨areaIndex (0,7,8), true, (41091/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [26, 4, 395, 398, 409, 80, 30], ⟨areaIndex (3,7,8), true, (193447/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [27, 5, 396, 399, 4, 73, 57], ⟨areaIndex (6,7,8), true, (148403/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [366, 12, 393, 397, 40, 426], ⟨areaIndex (2,4,7), true, (183621/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [367, 13, 394, 398, 428, 38, 37], ⟨areaIndex (2,7,8), true, (25791/125000)⟩⟩, ⟨.polynomial 52, [12, 436, 56], ⟨areaIndex (0,2,8), true, (48849/125000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,2,8), true, (48849/125000)⟩, ⟨areaIndex (2,7,8), true, (25791/125000)⟩, ⟨areaIndex (2,4,7), true, (183621/1000000)⟩, ⟨areaIndex (6,7,8), true, (148403/1000000)⟩, ⟨areaIndex (3,7,8), true, (193447/1000000)⟩, ⟨areaIndex (0,7,8), true, (41091/250000)⟩, ⟨areaIndex (0,6,7), true, (22267/200000)⟩, ⟨areaIndex (5,6,7), true, (99321/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 52, [387, 13, 437], ⟨areaIndex (2,6,8), false, (111/320)⟩⟩, ⟨.polynomial 53, [451, 7, 28], ⟨areaIndex (0,3,7), true, (8487/25000)⟩⟩, ⟨.polynomial 54, [452, 439, 28], ⟨areaIndex (0,3,8), true, (185209/500000)⟩⟩, ⟨.polynomial 55, [54, 8, 395], ⟨areaIndex (0,5,8), true, (198649/500000)⟩⟩, ⟨.polynomial 95, [6, 340, 407], ⟨areaIndex (2,4,5), true, (396027/1000000)⟩⟩, ⟨.polynomial 96, [63, 54, 28], ⟨areaIndex (2,4,1), true, (89461/200000)⟩⟩, ⟨.polynomial 56, [434, 55, 30], ⟨areaIndex (2,5,1), true, (4037/10000)⟩⟩, ⟨.polynomial 57, [343, 8, 399], ⟨areaIndex (2,5,8), true, (209367/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,5,8), true, (209367/500000)⟩, ⟨areaIndex (2,5,1), true, (4037/10000)⟩, ⟨areaIndex (2,4,1), true, (89461/200000)⟩, ⟨areaIndex (2,4,5), true, (396027/1000000)⟩, ⟨areaIndex (0,5,8), true, (198649/500000)⟩, ⟨areaIndex (0,3,8), true, (185209/500000)⟩, ⟨areaIndex (0,3,7), true, (8487/25000)⟩, ⟨areaIndex (2,6,8), false, (111/320)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 87, [36, 417, 31], ⟨areaIndex (3,4,1), true, (464417/1000000)⟩⟩, ⟨.polynomial 88, [61, 418, 33], ⟨areaIndex (3,5,1), true, (5797/12500)⟩⟩, ⟨.polynomial 1, [422, 14, 402], ⟨areaIndex (3,5,8), true, (379447/1000000)⟩⟩, ⟨.polynomial 60, [420, 38, 33], ⟨areaIndex (3,1,7), true, (97503/250000)⟩⟩, ⟨.polynomial 61, [421, 38, 73], ⟨areaIndex (3,1,8), true, (80761/200000)⟩⟩, ⟨.polynomial 62, [422, 419, 34], ⟨areaIndex (3,1,9), true, (351107/1000000)⟩⟩, ⟨.polynomial 63, [417, 39, 21], ⟨areaIndex (4,5,6), true, (59957/200000)⟩⟩, ⟨.polynomial 64, [415, 411, 30], ⟨areaIndex (4,1,9), true, (184571/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (4,1,9), true, (184571/500000)⟩, ⟨areaIndex (4,5,6), true, (59957/200000)⟩, ⟨areaIndex (3,1,9), true, (351107/1000000)⟩, ⟨areaIndex (3,1,8), true, (80761/200000)⟩, ⟨areaIndex (3,1,7), true, (97503/250000)⟩, ⟨areaIndex (3,5,8), true, (379447/1000000)⟩, ⟨areaIndex (3,5,1), true, (5797/12500)⟩, ⟨areaIndex (3,4,1), true, (464417/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 65, [41, 412, 30], ⟨areaIndex (4,6,9), true, (8927/25000)⟩⟩, ⟨.polynomial 66, [26, 409, 76], ⟨areaIndex (5,1,8), true, (198157/500000)⟩⟩, ⟨.polynomial 67, [25, 410, 21], ⟨areaIndex (5,6,8), true, (85181/250000)⟩⟩, ⟨.polynomial 68, [8, 5, 79, 6, 49], ⟨areaIndex (3,8,9), true, (322991/1000000)⟩⟩, ⟨.polynomial 8, [14, 416, 449, 420, 389], ⟨areaIndex (2,4,7), true, (184407/1000000)⟩⟩, ⟨.polynomial 9, [12, 418, 435, 421, 31], ⟨areaIndex (4,1,8), true, (148483/1000000)⟩⟩, ⟨.polynomial 10, [13, 418, 59, 422, 391], ⟨areaIndex (3,4,7), true, (71023/500000)⟩⟩, ⟨.polynomial 70, [15, 424, 64, 425, 406], ⟨areaIndex (5,8,9), true, (104077/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (5,8,9), true, (104077/1000000)⟩, ⟨areaIndex (3,4,7), true, (71023/500000)⟩, ⟨areaIndex (4,1,8), true, (148483/1000000)⟩, ⟨areaIndex (2,4,7), true, (184407/1000000)⟩, ⟨areaIndex (3,8,9), true, (322991/1000000)⟩, ⟨areaIndex (5,6,8), true, (85181/250000)⟩, ⟨areaIndex (5,1,8), true, (198157/500000)⟩, ⟨areaIndex (4,6,9), true, (8927/25000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 14, [480, 8, 462, 18, 402], ⟨areaIndex (0,4,1), true, (27161/200000)⟩⟩, ⟨.polynomial 89, [468, 86, 45, 7, 36], ⟨areaIndex (0,1,8), true, (59617/500000)⟩⟩, ⟨.polynomial 72, [13, 10, 12, 4, 58], ⟨areaIndex (1,8,9), true, (148929/500000)⟩⟩, ⟨.polynomial 73, [24, 424, 32, 441, 393], ⟨areaIndex (0,4,8), true, (130641/1000000)⟩⟩, ⟨.polynomial 15, [82, 12, 466, 457, 412], ⟨areaIndex (2,1,9), true, (74307/500000)⟩⟩, ⟨.polynomial 17, [459, 94, 389, 42, 458, 466, 406], ⟨areaIndex (0,4,6), true, (107277/1000000)⟩⟩, ⟨.polynomial 74, [14, 480, 16, 0, 67, 50, 62], ⟨areaIndex (0,6,9), true, (83151/500000)⟩⟩, ⟨.polynomial 18, [21, 468, 13, 481, 20, 51, 404], ⟨areaIndex (0,5,6), true, (16941/100000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,5,6), true, (16941/100000)⟩, ⟨areaIndex (0,6,9), true, (83151/500000)⟩, ⟨areaIndex (0,4,6), true, (107277/1000000)⟩, ⟨areaIndex (2,1,9), true, (74307/500000)⟩, ⟨areaIndex (0,4,8), true, (130641/1000000)⟩, ⟨areaIndex (1,8,9), true, (148929/500000)⟩, ⟨areaIndex (0,1,8), true, (59617/500000)⟩, ⟨areaIndex (0,4,1), true, (27161/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 100, [352, 469, 441, 32, 468, 6, 417], ⟨areaIndex (2,1,6), true, (6193/62500)⟩⟩, ⟨.polynomial 20, [461, 95, 451, 29, 74, 470, 420], ⟨areaIndex (5,6,9), true, (87251/500000)⟩⟩, ⟨.polynomial 76, [54, 26, 471, 27, 8, 462, 422], ⟨areaIndex (1,6,8), true, (129507/1000000)⟩⟩, ⟨.polynomial 101, [17, 471, 22, 463, 24, 2, 65], ⟨areaIndex (2,6,8), true, (83229/500000)⟩⟩, ⟨.polynomial 77, [25, 454, 12, 472, 16, 464, 35], ⟨areaIndex (3,5,9), true, (216233/1000000)⟩⟩, ⟨.polynomial 24, [437, 26, 434, 27, 15, 449, 66], ⟨areaIndex (1,7,8), true, (42507/250000)⟩⟩, ⟨.polynomial 78, [33, 447, 23, 358, 466, 29, 68], ⟨areaIndex (2,4,6), true, (82457/500000)⟩⟩, ⟨.polynomial 26, [440, 325, 80, 16, 468, 451, 422], ⟨areaIndex (3,7,9), true, (46011/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,7,9), true, (46011/250000)⟩, ⟨areaIndex (2,4,6), true, (82457/500000)⟩, ⟨areaIndex (1,7,8), true, (42507/250000)⟩, ⟨areaIndex (3,5,9), true, (216233/1000000)⟩, ⟨areaIndex (2,6,8), true, (83229/500000)⟩, ⟨areaIndex (1,6,8), true, (129507/1000000)⟩, ⟨areaIndex (5,6,9), true, (87251/500000)⟩, ⟨areaIndex (2,1,6), true, (6193/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 97, [38, 18, 44, 15, 37, 440, 72], ⟨areaIndex (0,7,8), true, (164517/1000000)⟩⟩, ⟨.polynomial 102, [38, 25, 21, 16, 86, 19, 73], ⟨areaIndex (0,8,9), true, (343927/1000000)⟩⟩, ⟨.polynomial 90, [498, 25, 13, 12, 480, 3, 54], ⟨areaIndex (0,2,9), true, (170323/1000000)⟩⟩, ⟨.polynomial 98, [30, 439, 23, 443, 29, 440, 411], ⟨areaIndex (3,4,7), true, (72641/500000)⟩⟩, ⟨.polynomial 103, [478, 10, 24, 472, 477, 25, 421], ⟨areaIndex (3,5,6), true, (161243/1000000)⟩⟩, ⟨.polynomial 91, [42, 436, 3, 457, 90, 437, 416], ⟨areaIndex (0,5,7), true, (71611/500000)⟩⟩, ⟨.polynomial 99, [33, 437, 19, 458, 32, 438, 417], ⟨areaIndex (5,1,7), true, (28379/200000)⟩⟩, ⟨.polynomial 92, [505, 12, 481, 67, 47, 456, 432], ⟨areaIndex (2,1,6), true, (49891/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,1,6), true, (49891/500000)⟩, ⟨areaIndex (5,1,7), true, (28379/200000)⟩, ⟨areaIndex (0,5,7), true, (71611/500000)⟩, ⟨areaIndex (3,5,6), true, (161243/1000000)⟩, ⟨areaIndex (3,4,7), true, (72641/500000)⟩, ⟨areaIndex (0,2,9), true, (170323/1000000)⟩, ⟨areaIndex (0,8,9), true, (343927/1000000)⟩, ⟨areaIndex (0,7,8), true, (164517/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 80, [26, 454, 35, 31, 462, 69, 80], ⟨areaIndex (6,8,9), true, (128321/500000)⟩⟩, ⟨.polynomial 81, [62, 19, 10], ⟨areaIndex (0,2,4), true, (203949/500000)⟩⟩, ⟨.polynomial 33, [500, 20, 78], ⟨areaIndex (0,3,4), true, (384571/1000000)⟩⟩, ⟨.polynomial 82, [501, 20, 457], ⟨areaIndex (0,3,9), true, (176151/500000)⟩⟩, ⟨.polynomial 35, [6, 11, 444], ⟨areaIndex (0,5,8), true, (400739/1000000)⟩⟩, ⟨.polynomial 93, [14, 5, 76], ⟨areaIndex (2,4,1), true, (451819/1000000)⟩⟩, ⟨.polynomial 94, [482, 6, 78], ⟨areaIndex (2,5,1), true, (81101/200000)⟩⟩, ⟨.polynomial 38, [483, 473, 21], ⟨areaIndex (2,5,9), true, (180251/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,5,9), true, (180251/500000)⟩, ⟨areaIndex (2,5,1), true, (81101/200000)⟩, ⟨areaIndex (2,4,1), true, (451819/1000000)⟩, ⟨areaIndex (0,5,8), true, (400739/1000000)⟩, ⟨areaIndex (0,3,9), true, (176151/500000)⟩, ⟨areaIndex (0,3,4), true, (384571/1000000)⟩, ⟨areaIndex (0,2,4), true, (203949/500000)⟩, ⟨areaIndex (6,8,9), true, (128321/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 104, [8, 74, 78], ⟨areaIndex (2,1,7), true, (183257/500000)⟩⟩, ⟨.polynomial 83, [9, 21, 22], ⟨areaIndex (2,1,8), true, (395747/1000000)⟩⟩, ⟨.polynomial 84, [22, 476, 9], ⟨areaIndex (2,8,9), true, (5161/10000)⟩⟩, ⟨.polynomial 40, [15, 471, 462], ⟨areaIndex (3,4,5), true, (165641/500000)⟩⟩, ⟨.polynomial 41, [16, 20, 456], ⟨areaIndex (3,4,9), true, (211163/500000)⟩⟩, ⟨.polynomial 85, [16, 470, 85], ⟨areaIndex (3,5,1), true, (233483/500000)⟩⟩, ⟨.polynomial 43, [471, 88, 27], ⟨areaIndex (3,1,8), true, (16277/40000)⟩⟩, ⟨.polynomial 44, [466, 463, 16], ⟨areaIndex (4,5,1), true, (65579/200000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,5,1), true, (65579/200000)⟩, ⟨areaIndex (3,1,8), true, (16277/40000)⟩, ⟨areaIndex (3,5,1), true, (233483/500000)⟩, ⟨areaIndex (3,4,9), true, (211163/500000)⟩, ⟨areaIndex (3,4,5), true, (165641/500000)⟩, ⟨areaIndex (2,8,9), true, (5161/10000)⟩, ⟨areaIndex (2,1,8), true, (395747/1000000)⟩, ⟨areaIndex (2,1,7), true, (183257/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 46, [17, 456, 26], ⟨areaIndex (5,1,8), true, (404923/1000000)⟩⟩, ⟨.polynomial 48, [1], ⟨areaIndex (3,4,1), false, (134421/200000)⟩⟩, ⟨.polynomial 48, [57], ⟨areaIndex (4,5,1), false, (535583/1000000)⟩⟩, ⟨.polynomial 49, [7], ⟨areaIndex (3,5,1), false, (334359/500000)⟩⟩, ⟨.polynomial 49, [6], ⟨areaIndex (3,4,5), false, (266517/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [457, 497, 37, 82, 18, 433, 9], ⟨areaIndex (3,4,6), true, (23251/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [458, 498, 38, 83, 67, 504, 59], ⟨areaIndex (3,6,8), true, (23341/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [458, 35, 508, 84, 517, 50, 468], ⟨areaIndex (4,6,7), true, (107769/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (4,6,7), true, (107769/1000000)⟩, ⟨areaIndex (3,6,8), true, (23341/125000)⟩, ⟨areaIndex (3,4,6), true, (23251/125000)⟩, ⟨areaIndex (3,4,5), false, (266517/500000)⟩, ⟨areaIndex (3,5,1), false, (334359/500000)⟩, ⟨areaIndex (4,5,1), false, (535583/1000000)⟩, ⟨areaIndex (3,4,1), false, (134421/200000)⟩, ⟨areaIndex (5,1,8), true, (404923/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [459, 36, 509, 85, 515, 17, 7], ⟨areaIndex (5,1,6), true, (54259/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [460, 37, 510, 86, 92, 16, 35], ⟨areaIndex (1,6,7), true, (165423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [459, 3, 511, 524, 49, 65, 52], ⟨areaIndex (4,1,6), true, (190949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [460, 4, 512, 525, 513, 61, 48], ⟨areaIndex (1,6,9), true, (167803/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [457, 59, 494, 37, 532, 51, 514], ⟨areaIndex (0,1,6), true, (97541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [458, 473, 94, 56, 533, 52, 515], ⟨areaIndex (0,1,7), true, (55523/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [458, 5, 30, 506, 364, 490, 66], ⟨areaIndex (3,6,7), true, (1359/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 482, 491, 35, 515, 40, 507], ⟨areaIndex (2,6,7), true, (105547/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,6,7), true, (105547/1000000)⟩, ⟨areaIndex (3,6,7), true, (1359/10000)⟩, ⟨areaIndex (0,1,7), true, (55523/500000)⟩, ⟨areaIndex (0,1,6), true, (97541/1000000)⟩, ⟨areaIndex (1,6,9), true, (167803/1000000)⟩, ⟨areaIndex (4,1,6), true, (190949/1000000)⟩, ⟨areaIndex (1,6,7), true, (165423/1000000)⟩, ⟨areaIndex (5,1,6), true, (54259/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [11, 483, 492, 36, 513, 509, 24], ⟨areaIndex (2,7,9), true, (18681/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [12, 484, 493, 37, 15, 13], ⟨areaIndex (3,1,7), false, (276959/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [13, 485, 494, 38, 68, 66, 476], ⟨areaIndex (1,7,9), true, (186211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [14, 486, 495, 39, 489, 66, 49], ⟨areaIndex (6,7,9), true, (20161/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 9, 493, 14, 542, 34, 540], ⟨areaIndex (0,2,6), true, (34143/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [17, 12, 494, 40, 19, 21], ⟨areaIndex (4,1,6), false, (185487/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 13, 495, 41, 18], ⟨areaIndex (5,1,6), false, (16579/40000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [461, 479, 91, 499, 18, 501], ⟨areaIndex (3,4,7), false, (342821/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (3,4,7), false, (342821/1000000)⟩, ⟨areaIndex (5,1,6), false, (16579/40000)⟩, ⟨areaIndex (4,1,6), false, (185487/500000)⟩, ⟨areaIndex (0,2,6), true, (34143/250000)⟩, ⟨areaIndex (6,7,9), true, (20161/125000)⟩, ⟨areaIndex (1,7,9), true, (186211/1000000)⟩, ⟨areaIndex (3,1,7), false, (276959/500000)⟩, ⟨areaIndex (2,7,9), true, (18681/50000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [462, 480, 92, 500, 26, 23], ⟨areaIndex (5,1,7), true, (35771/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 15, 10, 498, 503, 67, 486], ⟨areaIndex (4,6,8), true, (26653/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [462, 14, 496, 499, 502, 1, 481], ⟨areaIndex (5,6,7), true, (399/4000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [24, 2, 491, 494, 63, 38, 65], ⟨areaIndex (0,7,8), true, (85581/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [25, 3, 492, 495, 506, 81, 29], ⟨areaIndex (3,7,8), true, (789/4000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [26, 4, 493, 496, 3, 74, 58], ⟨areaIndex (6,7,8), true, (151239/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [463, 11, 490, 494, 40, 523], ⟨areaIndex (2,4,7), true, (11571/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [464, 12, 491, 495, 525, 37, 36], ⟨areaIndex (2,7,8), true, (210279/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,7,8), true, (210279/1000000)⟩, ⟨areaIndex (2,4,7), true, (11571/62500)⟩, ⟨areaIndex (6,7,8), true, (151239/1000000)⟩, ⟨areaIndex (3,7,8), true, (789/4000)⟩, ⟨areaIndex (0,7,8), true, (85581/500000)⟩, ⟨areaIndex (5,6,7), true, (399/4000)⟩, ⟨areaIndex (4,6,8), true, (26653/250000)⟩, ⟨areaIndex (5,1,7), true, (35771/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 52, [11, 533, 60], ⟨areaIndex (0,2,8), true, (39603/100000)⟩⟩, ⟨.polynomial 52, [484, 12, 534], ⟨areaIndex (2,6,8), false, (34601/100000)⟩⟩, ⟨.polynomial 54, [548, 535, 27], ⟨areaIndex (0,3,8), true, (46591/125000)⟩⟩, ⟨.polynomial 55, [53, 7, 491], ⟨areaIndex (0,5,8), true, (50923/125000)⟩⟩, ⟨.polynomial 95, [5, 436, 503], ⟨areaIndex (2,4,5), true, (198771/500000)⟩⟩, ⟨.polynomial 96, [62, 53, 26], ⟨areaIndex (2,4,1), true, (91129/200000)⟩⟩, ⟨.polynomial 56, [530, 54, 29], ⟨areaIndex (2,5,1), true, (204909/500000)⟩⟩, ⟨.polynomial 57, [439, 7, 495], ⟨areaIndex (2,5,8), true, (84537/200000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,5,8), true, (84537/200000)⟩, ⟨areaIndex (2,5,1), true, (204909/500000)⟩, ⟨areaIndex (2,4,1), true, (91129/200000)⟩, ⟨areaIndex (2,4,5), true, (198771/500000)⟩, ⟨areaIndex (0,5,8), true, (50923/125000)⟩, ⟨areaIndex (0,3,8), true, (46591/125000)⟩, ⟨areaIndex (2,6,8), false, (34601/100000)⟩, ⟨areaIndex (0,2,8), true, (39603/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 87, [34, 513, 29], ⟨areaIndex (3,4,1), true, (469957/1000000)⟩⟩, ⟨.polynomial 88, [60, 514, 32], ⟨areaIndex (3,5,1), true, (471279/1000000)⟩⟩, ⟨.polynomial 1, [518, 13, 498], ⟨areaIndex (3,5,8), true, (1533/4000)⟩⟩, ⟨.polynomial 60, [516, 28, 33], ⟨areaIndex (3,1,7), true, (394323/1000000)⟩⟩, ⟨.polynomial 61, [517, 37, 73], ⟨areaIndex (3,1,8), true, (81847/200000)⟩⟩, ⟨.polynomial 62, [518, 515, 33], ⟨areaIndex (3,1,9), true, (353803/1000000)⟩⟩, ⟨.polynomial 63, [513, 38, 19], ⟨areaIndex (4,5,6), true, (300519/1000000)⟩⟩, ⟨.polynomial 64, [511, 507, 28], ⟨areaIndex (4,1,9), true, (372211/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (4,1,9), true, (372211/1000000)⟩, ⟨areaIndex (4,5,6), true, (300519/1000000)⟩, ⟨areaIndex (3,1,9), true, (353803/1000000)⟩, ⟨areaIndex (3,1,8), true, (81847/200000)⟩, ⟨areaIndex (3,1,7), true, (394323/1000000)⟩, ⟨areaIndex (3,5,8), true, (1533/4000)⟩, ⟨areaIndex (3,5,1), true, (471279/1000000)⟩, ⟨areaIndex (3,4,1), true, (469957/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 65, [40, 508, 28], ⟨areaIndex (4,6,9), true, (362057/1000000)⟩⟩, ⟨.polynomial 66, [24, 505, 75], ⟨areaIndex (5,1,8), true, (12691/31250)⟩⟩, ⟨.polynomial 67, [23, 506, 20], ⟨areaIndex (5,6,8), true, (343989/1000000)⟩⟩, ⟨.polynomial 68, [8, 5, 78, 6, 47], ⟨areaIndex (3,8,9), true, (41887/125000)⟩⟩, ⟨.polynomial 8, [14, 512, 545, 516, 485], ⟨areaIndex (2,4,7), true, (92877/500000)⟩⟩, ⟨.polynomial 9, [12, 514, 531, 517, 29], ⟨areaIndex (4,1,8), true, (76359/500000)⟩⟩, ⟨.polynomial 70, [14, 519, 62, 520, 501], ⟨areaIndex (5,8,9), true, (105559/1000000)⟩⟩, ⟨.polynomial 14, [575, 7, 557, 17, 497], ⟨areaIndex (0,4,1), true, (137703/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,4,1), true, (137703/1000000)⟩, ⟨areaIndex (5,8,9), true, (105559/1000000)⟩, ⟨areaIndex (4,1,8), true, (76359/500000)⟩, ⟨areaIndex (2,4,7), true, (92877/500000)⟩, ⟨areaIndex (3,8,9), true, (41887/125000)⟩, ⟨areaIndex (5,6,8), true, (343989/1000000)⟩, ⟨areaIndex (5,1,8), true, (12691/31250)⟩, ⟨areaIndex (4,6,9), true, (362057/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 89, [563, 85, 43, 6, 33], ⟨areaIndex (0,1,8), true, (124631/1000000)⟩⟩, ⟨.polynomial 72, [12, 9, 11, 3, 55], ⟨areaIndex (1,8,9), true, (153513/500000)⟩⟩, ⟨.polynomial 73, [23, 519, 30, 536, 488], ⟨areaIndex (0,4,8), true, (66433/500000)⟩⟩, ⟨.polynomial 15, [80, 11, 561, 552, 507], ⟨areaIndex (2,1,9), true, (38107/250000)⟩⟩, ⟨.polynomial 17, [554, 93, 484, 39, 553, 561, 501], ⟨areaIndex (0,4,6), true, (107809/1000000)⟩⟩, ⟨.polynomial 74, [13, 575, 15, 0, 64, 48, 59], ⟨areaIndex (0,6,9), true, (84773/500000)⟩⟩, ⟨.polynomial 18, [20, 563, 12, 576, 19, 49, 499], ⟨areaIndex (0,5,6), true, (86217/500000)⟩⟩, ⟨.polynomial 100, [447, 564, 536, 30, 563, 6, 512], ⟨areaIndex (2,1,6), true, (100807/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,1,6), true, (100807/1000000)⟩, ⟨areaIndex (0,5,6), true, (86217/500000)⟩, ⟨areaIndex (0,6,9), true, (84773/500000)⟩, ⟨areaIndex (0,4,6), true, (107809/1000000)⟩, ⟨areaIndex (2,1,9), true, (38107/250000)⟩, ⟨areaIndex (0,4,8), true, (66433/500000)⟩, ⟨areaIndex (1,8,9), true, (153513/500000)⟩, ⟨areaIndex (0,1,8), true, (124631/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 20, [556, 86, 546, 28, 72, 565, 515], ⟨areaIndex (5,6,9), true, (179641/1000000)⟩⟩, ⟨.polynomial 76, [52, 25, 566, 26, 8, 557, 517], ⟨areaIndex (1,6,8), true, (65893/500000)⟩⟩, ⟨.polynomial 101, [16, 566, 21, 558, 23, 2, 62], ⟨areaIndex (2,6,8), true, (34233/200000)⟩⟩, ⟨.polynomial 77, [24, 549, 12, 567, 15, 559, 33], ⟨areaIndex (3,5,9), true, (221447/1000000)⟩⟩, ⟨.polynomial 105, [42, 89, 569, 561, 9, 550, 509], ⟨areaIndex (0,4,6), true, (108451/1000000)⟩⟩, ⟨.polynomial 24, [533, 26, 530, 27, 15, 545, 64], ⟨areaIndex (1,7,8), true, (175737/1000000)⟩⟩, ⟨.polynomial 78, [33, 543, 23, 454, 562, 29, 66], ⟨areaIndex (2,4,6), true, (522/3125)⟩⟩, ⟨.polynomial 26, [536, 421, 79, 91, 564, 547, 518], ⟨areaIndex (3,7,9), true, (93593/500000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (3,7,9), true, (93593/500000)⟩, ⟨areaIndex (2,4,6), true, (522/3125)⟩, ⟨areaIndex (1,7,8), true, (175737/1000000)⟩, ⟨areaIndex (0,4,6), true, (108451/1000000)⟩, ⟨areaIndex (3,5,9), true, (221447/1000000)⟩, ⟨areaIndex (2,6,8), true, (34233/200000)⟩, ⟨areaIndex (1,6,8), true, (65893/500000)⟩, ⟨areaIndex (5,6,9), true, (179641/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 102, [37, 24, 20, 16, 84, 18, 70], ⟨areaIndex (0,8,9), true, (355123/1000000)⟩⟩, ⟨.polynomial 90, [593, 24, 13, 4, 575, 2, 51], ⟨areaIndex (0,2,9), true, (177201/1000000)⟩⟩, ⟨.polynomial 106, [590, 538, 581, 94, 589, 541, 70], ⟨areaIndex (0,4,7), true, (46699/500000)⟩⟩, ⟨.polynomial 98, [30, 535, 23, 539, 29, 536, 507], ⟨areaIndex (3,4,7), true, (148009/1000000)⟩⟩, ⟨.polynomial 103, [574, 11, 24, 568, 573, 25, 517], ⟨areaIndex (3,5,6), true, (10257/62500)⟩⟩, ⟨.polynomial 91, [42, 532, 4, 553, 89, 533, 512], ⟨areaIndex (0,5,7), true, (29117/200000)⟩⟩, ⟨.polynomial 107, [576, 533, 83, 554, 575, 534, 513], ⟨areaIndex (2,5,7), true, (1197/10000)⟩⟩, ⟨.polynomial 99, [34, 534, 21, 555, 33, 535, 514], ⟨areaIndex (5,1,7), true, (72113/500000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (5,1,7), true, (72113/500000)⟩, ⟨areaIndex (2,5,7), true, (1197/10000)⟩, ⟨areaIndex (0,5,7), true, (29117/200000)⟩, ⟨areaIndex (3,5,6), true, (10257/62500)⟩, ⟨areaIndex (3,4,7), true, (148009/1000000)⟩, ⟨areaIndex (0,4,7), true, (46699/500000)⟩, ⟨areaIndex (0,2,9), true, (177201/1000000)⟩, ⟨areaIndex (0,8,9), true, (355123/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 92, [602, 14, 578, 67, 47, 553, 529], ⟨areaIndex (2,1,6), true, (50521/500000)⟩⟩, ⟨.polynomial 80, [27, 551, 36, 32, 559, 69, 79], ⟨areaIndex (6,8,9), true, (132401/500000)⟩⟩, ⟨.polynomial 81, [61, 13, 11], ⟨areaIndex (0,2,4), true, (412063/1000000)⟩⟩, ⟨.polynomial 33, [597, 14, 77], ⟨areaIndex (0,3,4), true, (387459/1000000)⟩⟩, ⟨.polynomial 82, [598, 22, 554], ⟨areaIndex (0,3,9), true, (177773/500000)⟩⟩, ⟨.polynomial 35, [7, 57, 541], ⟨areaIndex (0,5,8), true, (409747/1000000)⟩⟩, ⟨.polynomial 93, [15, 5, 75], ⟨areaIndex (2,4,1), true, (459031/1000000)⟩⟩, ⟨.polynomial 94, [579, 6, 78], ⟨areaIndex (2,5,1), true, (205539/500000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,5,1), true, (205539/500000)⟩, ⟨areaIndex (2,4,1), true, (459031/1000000)⟩, ⟨areaIndex (0,5,8), true, (409747/1000000)⟩, ⟨areaIndex (0,3,9), true, (177773/500000)⟩, ⟨areaIndex (0,3,4), true, (387459/1000000)⟩, ⟨areaIndex (0,2,4), true, (412063/1000000)⟩, ⟨areaIndex (6,8,9), true, (132401/500000)⟩, ⟨areaIndex (2,1,6), true, (50521/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 38, [580, 570, 23], ⟨areaIndex (2,5,9), true, (365641/1000000)⟩⟩, ⟨.polynomial 104, [8, 73, 79], ⟨areaIndex (2,1,7), true, (93003/250000)⟩⟩, ⟨.polynomial 83, [9, 23, 24], ⟨areaIndex (2,1,8), true, (403993/1000000)⟩⟩, ⟨.polynomial 84, [24, 573, 9], ⟨areaIndex (2,8,9), true, (528967/1000000)⟩⟩, ⟨.polynomial 40, [16, 568, 559], ⟨areaIndex (3,4,5), true, (334009/1000000)⟩⟩, ⟨.polynomial 41, [17, 21, 553], ⟨areaIndex (3,4,9), true, (85639/200000)⟩⟩, ⟨.polynomial 85, [17, 567, 85], ⟨areaIndex (3,5,1), true, (118537/250000)⟩⟩, ⟨.polynomial 43, [568, 88, 29], ⟨areaIndex (3,1,8), true, (205757/500000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,1,8), true, (205757/500000)⟩, ⟨areaIndex (3,5,1), true, (118537/250000)⟩, ⟨areaIndex (3,4,9), true, (85639/200000)⟩, ⟨areaIndex (3,4,5), true, (334009/1000000)⟩, ⟨areaIndex (2,8,9), true, (528967/1000000)⟩, ⟨areaIndex (2,1,8), true, (403993/1000000)⟩, ⟨areaIndex (2,1,7), true, (93003/250000)⟩, ⟨areaIndex (2,5,9), true, (365641/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 44, [563, 560, 16], ⟨areaIndex (4,5,1), true, (165113/500000)⟩⟩, ⟨.polynomial 46, [17, 553, 27], ⟨areaIndex (5,1,8), true, (412963/1000000)⟩⟩, ⟨.polynomial 48, [1], ⟨areaIndex (3,4,1), false, (334887/500000)⟩⟩, ⟨.polynomial 48, [58], ⟨areaIndex (4,5,1), false, (530043/1000000)⟩⟩, ⟨.polynomial 49, [7], ⟨areaIndex (3,5,1), false, (665991/1000000)⟩⟩, ⟨.polynomial 49, [6], ⟨areaIndex (3,4,5), false, (131463/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [554, 594, 39, 81, 18, 530, 9], ⟨areaIndex (3,4,6), true, (187223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [555, 595, 40, 82, 68, 601, 60], ⟨areaIndex (3,6,8), true, (188151/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (3,6,8), true, (188151/1000000)⟩, ⟨areaIndex (3,4,6), true, (187223/1000000)⟩, ⟨areaIndex (3,4,5), false, (131463/250000)⟩, ⟨areaIndex (3,5,1), false, (665991/1000000)⟩, ⟨areaIndex (4,5,1), false, (530043/1000000)⟩, ⟨areaIndex (3,4,1), false, (334887/500000)⟩, ⟨areaIndex (5,1,8), true, (412963/1000000)⟩, ⟨areaIndex (4,5,1), true, (165113/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [555, 37, 605, 83, 29, 51, 565], ⟨areaIndex (4,6,7), true, (21621/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [556, 38, 606, 84, 612, 17, 7], ⟨areaIndex (5,1,6), true, (220313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [557, 39, 607, 85, 92, 16, 36], ⟨areaIndex (1,6,7), true, (168561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [556, 3, 608, 621, 51, 66, 53], ⟨areaIndex (4,1,6), true, (193813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [557, 4, 609, 622, 610, 62, 50], ⟨areaIndex (1,6,9), true, (4243/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [554, 60, 591, 38, 629, 53, 611], ⟨areaIndex (0,1,6), true, (97743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [555, 570, 93, 57, 630, 54, 612], ⟨areaIndex (0,1,7), true, (22411/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [555, 5, 30, 603, 461, 587, 67], ⟨areaIndex (3,6,7), true, (136529/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (3,6,7), true, (136529/1000000)⟩, ⟨areaIndex (0,1,7), true, (22411/200000)⟩, ⟨areaIndex (0,1,6), true, (97743/1000000)⟩, ⟨areaIndex (1,6,9), true, (4243/25000)⟩, ⟨areaIndex (4,1,6), true, (193813/1000000)⟩, ⟨areaIndex (1,6,7), true, (168561/1000000)⟩, ⟨areaIndex (5,1,6), true, (220313/1000000)⟩, ⟨areaIndex (4,6,7), true, (21621/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 579, 588, 36, 612, 41, 604], ⟨areaIndex (2,6,7), true, (53047/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 580, 589, 37, 14, 12], ⟨areaIndex (3,1,7), false, (34391/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [12, 581, 590, 38, 68, 66, 572], ⟨areaIndex (1,7,9), true, (23563/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [13, 582, 591, 39, 585, 66, 50], ⟨areaIndex (6,7,9), true, (16497/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 8, 589, 13, 638, 33, 636], ⟨areaIndex (0,2,6), true, (68651/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 11, 590, 40, 15, 17], ⟨areaIndex (4,5,6), false, (454641/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [17, 12, 591, 41, 19, 21], ⟨areaIndex (4,1,6), false, (365089/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 13, 592, 42, 18], ⟨areaIndex (5,1,6), false, (408879/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (5,1,6), false, (408879/1000000)⟩, ⟨areaIndex (4,1,6), false, (365089/1000000)⟩, ⟨areaIndex (4,5,6), false, (454641/1000000)⟩, ⟨areaIndex (0,2,6), true, (68651/500000)⟩, ⟨areaIndex (6,7,9), true, (16497/100000)⟩, ⟨areaIndex (1,7,9), true, (23563/125000)⟩, ⟨areaIndex (3,1,7), false, (34391/62500)⟩, ⟨areaIndex (2,6,7), true, (53047/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [558, 576, 91, 596, 18, 598], ⟨areaIndex (3,4,7), false, (84499/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [559, 577, 92, 597, 26, 23], ⟨areaIndex (5,1,7), true, (72791/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 15, 10, 595, 600, 68, 583], ⟨areaIndex (4,6,8), true, (107817/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [559, 14, 593, 596, 599, 1, 578], ⟨areaIndex (5,6,7), true, (100087/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [24, 2, 588, 591, 65, 38, 67], ⟨areaIndex (0,7,8), true, (88459/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [25, 3, 589, 592, 603, 82, 29], ⟨areaIndex (3,7,8), true, (49953/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [26, 4, 590, 593, 3, 75, 60], ⟨areaIndex (6,7,8), true, (7673/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [560, 12, 587, 591, 40, 620], ⟨areaIndex (2,4,7), true, (186301/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (2,4,7), true, (186301/1000000)⟩, ⟨areaIndex (6,7,8), true, (7673/50000)⟩, ⟨areaIndex (3,7,8), true, (49953/250000)⟩, ⟨areaIndex (0,7,8), true, (88459/500000)⟩, ⟨areaIndex (5,6,7), true, (100087/1000000)⟩, ⟨areaIndex (4,6,8), true, (107817/1000000)⟩, ⟨areaIndex (5,1,7), true, (72791/500000)⟩, ⟨areaIndex (3,4,7), false, (84499/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [561, 13, 588, 592, 622, 37, 36], ⟨areaIndex (2,7,8), true, (21369/100000)⟩⟩, ⟨.polynomial 52, [12, 630, 62], ⟨areaIndex (0,2,8), true, (401467/1000000)⟩⟩, ⟨.polynomial 52, [581, 13, 631], ⟨areaIndex (2,6,8), false, (1079/3125)⟩⟩, ⟨.polynomial 54, [645, 632, 27], ⟨areaIndex (0,3,8), true, (374151/1000000)⟩⟩, ⟨.polynomial 55, [54, 7, 588], ⟨areaIndex (0,5,8), true, (415503/1000000)⟩⟩, ⟨.polynomial 95, [5, 54, 600], ⟨areaIndex (2,4,5), true, (399001/1000000)⟩⟩, ⟨.polynomial 96, [63, 53, 26], ⟨areaIndex (2,4,1), true, (92379/200000)⟩⟩, ⟨.polynomial 56, [627, 54, 29], ⟨areaIndex (2,5,1), true, (82871/200000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (2,5,1), true, (82871/200000)⟩, ⟨areaIndex (2,4,1), true, (92379/200000)⟩, ⟨areaIndex (2,4,5), true, (399001/1000000)⟩, ⟨areaIndex (0,5,8), true, (415503/1000000)⟩, ⟨areaIndex (0,3,8), true, (374151/1000000)⟩, ⟨areaIndex (2,6,8), false, (1079/3125)⟩, ⟨areaIndex (0,2,8), true, (401467/1000000)⟩, ⟨areaIndex (2,7,8), true, (21369/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 57, [57, 7, 592], ⟨areaIndex (2,5,8), true, (42639/100000)⟩⟩, ⟨.polynomial 87, [34, 610, 29], ⟨areaIndex (3,4,1), true, (118509/250000)⟩⟩, ⟨.polynomial 88, [61, 611, 32], ⟨areaIndex (3,5,1), true, (19097/40000)⟩⟩, ⟨.polynomial 1, [615, 13, 595], ⟨areaIndex (3,5,8), true, (96453/250000)⟩⟩, ⟨.polynomial 60, [613, 28, 33], ⟨areaIndex (3,1,7), true, (39809/100000)⟩⟩, ⟨.polynomial 61, [614, 37, 75], ⟨areaIndex (3,1,8), true, (412937/1000000)⟩⟩, ⟨.polynomial 62, [615, 612, 33], ⟨areaIndex (3,1,9), true, (8893/25000)⟩⟩, ⟨.polynomial 63, [610, 38, 19], ⟨areaIndex (4,5,6), true, (37649/125000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (4,5,6), true, (37649/125000)⟩, ⟨areaIndex (3,1,9), true, (8893/25000)⟩, ⟨areaIndex (3,1,8), true, (412937/1000000)⟩, ⟨areaIndex (3,1,7), true, (39809/100000)⟩, ⟨areaIndex (3,5,8), true, (96453/250000)⟩, ⟨areaIndex (3,5,1), true, (19097/40000)⟩, ⟨areaIndex (3,4,1), true, (118509/250000)⟩, ⟨areaIndex (2,5,8), true, (42639/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 64, [608, 604, 29], ⟨areaIndex (4,1,9), true, (46813/125000)⟩⟩, ⟨.polynomial 65, [40, 605, 29], ⟨areaIndex (4,6,9), true, (14643/40000)⟩⟩, ⟨.polynomial 66, [24, 602, 76], ⟨areaIndex (5,1,8), true, (414319/1000000)⟩⟩, ⟨.polynomial 67, [23, 603, 20], ⟨areaIndex (5,6,8), true, (346547/1000000)⟩⟩, ⟨.polynomial 68, [8, 5, 80, 6, 47], ⟨areaIndex (3,8,9), true, (2747/8000)⟩⟩, ⟨.polynomial 8, [14, 609, 642, 613, 582], ⟨areaIndex (2,4,7), true, (46691/250000)⟩⟩, ⟨.polynomial 9, [12, 611, 628, 614, 29], ⟨areaIndex (4,1,8), true, (7801/50000)⟩⟩, ⟨.polynomial 71, [12, 607, 627, 4, 589], ⟨areaIndex (5,1,7), true, (146343/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (5,1,7), true, (146343/1000000)⟩, ⟨areaIndex (4,1,8), true, (7801/50000)⟩, ⟨areaIndex (2,4,7), true, (46691/250000)⟩, ⟨areaIndex (3,8,9), true, (2747/8000)⟩, ⟨areaIndex (5,6,8), true, (346547/1000000)⟩, ⟨areaIndex (5,1,8), true, (414319/1000000)⟩, ⟨areaIndex (4,6,9), true, (14643/40000)⟩, ⟨areaIndex (4,1,9), true, (46813/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 108, [618, 87, 617, 4, 34], ⟨areaIndex (5,8,9), true, (21527/200000)⟩⟩, ⟨.polynomial 14, [673, 8, 655, 18, 595], ⟨areaIndex (0,4,1), true, (34781/250000)⟩⟩, ⟨.polynomial 89, [661, 88, 44, 7, 34], ⟨areaIndex (0,1,8), true, (64509/500000)⟩⟩, ⟨.polynomial 72, [13, 10, 12, 4, 56], ⟨areaIndex (1,8,9), true, (78439/250000)⟩⟩, ⟨.polynomial 73, [24, 617, 31, 634, 586], ⟨areaIndex (0,4,8), true, (134619/1000000)⟩⟩, ⟨.polynomial 15, [83, 12, 659, 650, 605], ⟨areaIndex (2,1,9), true, (155963/1000000)⟩⟩, ⟨.polynomial 74, [13, 672, 15, 89, 64, 48, 59], ⟨areaIndex (0,6,9), true, (21511/125000)⟩⟩, ⟨.polynomial 18, [20, 660, 12, 673, 19, 49, 596], ⟨areaIndex (0,5,6), true, (43711/250000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,5,6), true, (43711/250000)⟩, ⟨areaIndex (0,6,9), true, (21511/125000)⟩, ⟨areaIndex (2,1,9), true, (155963/1000000)⟩, ⟨areaIndex (0,4,8), true, (134619/1000000)⟩, ⟨areaIndex (1,8,9), true, (78439/250000)⟩, ⟨areaIndex (0,1,8), true, (64509/500000)⟩, ⟨areaIndex (0,4,1), true, (34781/250000)⟩, ⟨areaIndex (5,8,9), true, (21527/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 100, [544, 661, 633, 30, 660, 5, 609], ⟨areaIndex (2,1,6), true, (51197/500000)⟩⟩, ⟨.polynomial 20, [653, 88, 643, 28, 72, 662, 612], ⟨areaIndex (5,6,9), true, (183593/1000000)⟩⟩, ⟨.polynomial 76, [52, 25, 663, 26, 7, 654, 614], ⟨areaIndex (1,6,8), true, (66819/500000)⟩⟩, ⟨.polynomial 101, [16, 663, 21, 655, 23, 2, 62], ⟨areaIndex (2,6,8), true, (43709/250000)⟩⟩, ⟨.polynomial 77, [24, 646, 11, 664, 15, 656, 33], ⟨areaIndex (3,5,9), true, (45079/200000)⟩⟩, ⟨.polynomial 105, [42, 91, 666, 658, 8, 647, 606], ⟨areaIndex (0,4,6), true, (109717/1000000)⟩⟩, ⟨.polynomial 24, [630, 26, 627, 27, 15, 642, 64], ⟨areaIndex (1,7,8), true, (180261/1000000)⟩⟩, ⟨.polynomial 25, [631, 2, 627, 28, 22, 643, 65], ⟨areaIndex (1,7,9), true, (190531/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (1,7,9), true, (190531/1000000)⟩, ⟨areaIndex (1,7,8), true, (180261/1000000)⟩, ⟨areaIndex (0,4,6), true, (109717/1000000)⟩, ⟨areaIndex (3,5,9), true, (45079/200000)⟩, ⟨areaIndex (2,6,8), true, (43709/250000)⟩, ⟨areaIndex (1,6,8), true, (66819/500000)⟩, ⟨areaIndex (5,6,9), true, (183593/1000000)⟩, ⟨areaIndex (2,1,6), true, (51197/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 78, [34, 641, 24, 552, 660, 30, 67], ⟨areaIndex (2,4,6), true, (168601/1000000)⟩⟩, ⟨.polynomial 26, [634, 519, 80, 93, 662, 645, 616], ⟨areaIndex (3,7,9), true, (189713/1000000)⟩⟩, ⟨.polynomial 102, [38, 25, 21, 16, 85, 19, 71], ⟨areaIndex (0,8,9), true, (363353/1000000)⟩⟩, ⟨.polynomial 90, [691, 25, 13, 5, 673, 2, 52], ⟨areaIndex (0,2,9), true, (183069/1000000)⟩⟩, ⟨.polynomial 106, [688, 636, 679, 96, 687, 639, 71], ⟨areaIndex (0,4,7), true, (94161/1000000)⟩⟩, ⟨.polynomial 98, [31, 633, 24, 637, 30, 634, 605], ⟨areaIndex (3,4,7), true, (74941/500000)⟩⟩, ⟨.polynomial 103, [672, 12, 25, 666, 671, 26, 615], ⟨areaIndex (3,5,6), true, (10389/62500)⟩⟩, ⟨.polynomial 91, [43, 630, 4, 651, 90, 631, 610], ⟨areaIndex (0,5,7), true, (36831/250000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (0,5,7), true, (36831/250000)⟩, ⟨areaIndex (3,5,6), true, (10389/62500)⟩, ⟨areaIndex (3,4,7), true, (74941/500000)⟩, ⟨areaIndex (0,4,7), true, (94161/1000000)⟩, ⟨areaIndex (0,2,9), true, (183069/1000000)⟩, ⟨areaIndex (0,8,9), true, (363353/1000000)⟩, ⟨areaIndex (3,7,9), true, (189713/1000000)⟩, ⟨areaIndex (2,4,6), true, (168601/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 107, [674, 631, 84, 652, 673, 632, 611], ⟨areaIndex (2,5,7), true, (60717/500000)⟩⟩, ⟨.polynomial 80, [26, 647, 35, 31, 655, 68, 78], ⟨areaIndex (6,8,9), true, (135463/500000)⟩⟩, ⟨.polynomial 81, [61, 12, 9], ⟨areaIndex (0,2,4), true, (20781/50000)⟩⟩, ⟨.polynomial 33, [693, 13, 76], ⟨areaIndex (0,3,4), true, (19497/50000)⟩⟩, ⟨.polynomial 109, [694, 20, 5], ⟨areaIndex (0,3,5), true, (108517/250000)⟩⟩, ⟨.polynomial 82, [695, 22, 651], ⟨areaIndex (0,3,9), true, (44761/125000)⟩⟩, ⟨.polynomial 35, [6, 57, 638], ⟨areaIndex (0,5,8), true, (208621/500000)⟩⟩, ⟨.polynomial 93, [14, 22, 75], ⟨areaIndex (2,4,1), true, (58101/125000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (2,4,1), true, (58101/125000)⟩, ⟨areaIndex (0,5,8), true, (208621/500000)⟩, ⟨areaIndex (0,3,9), true, (44761/125000)⟩, ⟨areaIndex (0,3,5), true, (108517/250000)⟩, ⟨areaIndex (0,3,4), true, (19497/50000)⟩, ⟨areaIndex (0,2,4), true, (20781/50000)⟩, ⟨areaIndex (6,8,9), true, (135463/500000)⟩, ⟨areaIndex (2,5,7), true, (60717/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 94, [676, 23, 78], ⟨areaIndex (2,5,1), true, (415707/1000000)⟩⟩, ⟨.polynomial 38, [677, 667, 23], ⟨areaIndex (2,5,9), true, (369593/1000000)⟩⟩, ⟨.polynomial 104, [25, 73, 79], ⟨areaIndex (2,1,7), true, (377049/1000000)⟩⟩, ⟨.polynomial 83, [26, 23, 24], ⟨areaIndex (2,1,8), true, (102717/250000)⟩⟩, ⟨.polynomial 84, [24, 670, 10], ⟨areaIndex (2,8,9), true, (269381/500000)⟩⟩, ⟨.polynomial 40, [15, 665, 656], ⟨areaIndex (3,4,5), true, (167941/500000)⟩⟩, ⟨.polynomial 41, [16, 20, 650], ⟨areaIndex (3,4,9), true, (86519/200000)⟩⟩, ⟨.polynomial 85, [16, 664, 85], ⟨areaIndex (3,5,1), true, (479537/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (3,5,1), true, (479537/1000000)⟩, ⟨areaIndex (3,4,9), true, (86519/200000)⟩, ⟨areaIndex (3,4,5), true, (167941/500000)⟩, ⟨areaIndex (2,8,9), true, (269381/500000)⟩, ⟨areaIndex (2,1,8), true, (102717/250000)⟩, ⟨areaIndex (2,1,7), true, (377049/1000000)⟩, ⟨areaIndex (2,5,9), true, (369593/1000000)⟩, ⟨areaIndex (2,5,1), true, (415707/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 43, [665, 88, 29], ⟨areaIndex (3,1,8), true, (414789/1000000)⟩⟩, ⟨.polynomial 44, [660, 657, 41], ⟨areaIndex (4,5,1), true, (332343/1000000)⟩⟩, ⟨.polynomial 45, [658, 654, 26], ⟨areaIndex (4,1,9), true, (376531/1000000)⟩⟩, ⟨.polynomial 46, [43, 651, 28], ⟨areaIndex (5,1,8), true, (104901/250000)⟩⟩, ⟨.polynomial 48, [2], ⟨areaIndex (3,4,1), false, (667657/1000000)⟩⟩, ⟨.polynomial 48, [59], ⟨areaIndex (4,5,1), false, (131491/250000)⟩⟩, ⟨.polynomial 49, [8], ⟨areaIndex (3,5,1), false, (332059/500000)⟩⟩, ⟨.polynomial 49, [7], ⟨areaIndex (3,4,5), false, (520463/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (3,4,5), false, (520463/1000000)⟩, ⟨areaIndex (3,5,1), false, (332059/500000)⟩, ⟨areaIndex (4,5,1), false, (131491/250000)⟩, ⟨areaIndex (3,4,1), false, (667657/1000000)⟩, ⟨areaIndex (5,1,8), true, (104901/250000)⟩, ⟨areaIndex (4,1,9), true, (376531/1000000)⟩, ⟨areaIndex (4,5,1), true, (332343/1000000)⟩, ⟨areaIndex (3,1,8), true, (414789/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [652, 692, 40, 83, 20, 628, 10], ⟨areaIndex (3,4,6), true, (94087/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [653, 693, 41, 84, 69, 699, 61], ⟨areaIndex (3,6,8), true, (4729/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [653, 38, 703, 85, 29, 52, 663], ⟨areaIndex (4,6,7), true, (54251/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [654, 39, 704, 86, 710, 18, 7], ⟨areaIndex (5,1,6), true, (223051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [655, 40, 705, 87, 93, 17, 37], ⟨areaIndex (1,6,7), true, (171141/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [654, 3, 706, 719, 51, 67, 54], ⟨areaIndex (4,1,6), true, (195967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [655, 4, 707, 720, 708, 63, 50], ⟨areaIndex (1,6,9), true, (171117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [652, 61, 689, 38, 727, 53, 709], ⟨areaIndex (0,1,6), true, (97893/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,1,6), true, (97893/1000000)⟩, ⟨areaIndex (1,6,9), true, (171117/1000000)⟩, ⟨areaIndex (4,1,6), true, (195967/1000000)⟩, ⟨areaIndex (1,6,7), true, (171141/1000000)⟩, ⟨areaIndex (5,1,6), true, (223051/1000000)⟩, ⟨areaIndex (4,6,7), true, (54251/500000)⟩, ⟨areaIndex (3,6,8), true, (4729/25000)⟩, ⟨areaIndex (3,4,6), true, (94087/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [652, 4, 47, 700, 558, 684, 67], ⟨areaIndex (3,6,7), true, (8567/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [9, 676, 685, 35, 12, 10], ⟨areaIndex (3,1,7), false, (547337/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [10, 677, 686, 36, 67, 15, 668], ⟨areaIndex (1,7,9), true, (190607/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [11, 678, 687, 37, 681, 65, 49], ⟨areaIndex (6,7,9), true, (167883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 6, 685, 11, 734, 33, 732], ⟨areaIndex (0,2,6), true, (68969/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 9, 686, 38, 13, 15], ⟨areaIndex (4,5,6), false, (450463/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 10, 687, 39, 17, 20], ⟨areaIndex (4,1,6), false, (5633/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [16, 11, 688, 40, 16], ⟨areaIndex (5,1,6), false, (202447/500000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (5,1,6), false, (202447/500000)⟩, ⟨areaIndex (4,1,6), false, (5633/15625)⟩, ⟨areaIndex (4,5,6), false, (450463/1000000)⟩, ⟨areaIndex (0,2,6), true, (68969/500000)⟩, ⟨areaIndex (6,7,9), true, (167883/1000000)⟩, ⟨areaIndex (1,7,9), true, (190607/1000000)⟩, ⟨areaIndex (3,1,7), false, (547337/1000000)⟩, ⟨areaIndex (3,6,7), true, (8567/62500)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [654, 672, 90, 692, 16, 694], ⟨areaIndex (3,4,7), false, (41797/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [655, 673, 91, 693, 25, 21], ⟨areaIndex (5,1,7), true, (147557/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 13, 9, 691, 696, 67, 679], ⟨areaIndex (4,6,8), true, (54391/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [655, 12, 689, 692, 695, 1, 674], ⟨areaIndex (5,6,7), true, (100353/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [22, 2, 684, 687, 63, 37, 65], ⟨areaIndex (0,7,8), true, (11347/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [23, 3, 685, 688, 699, 81, 28], ⟨areaIndex (3,7,8), true, (25209/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [24, 4, 686, 689, 3, 74, 59], ⟨areaIndex (6,7,8), true, (77609/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [656, 12, 683, 687, 39, 716], ⟨areaIndex (2,4,7), true, (37447/200000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (2,4,7), true, (37447/200000)⟩, ⟨areaIndex (6,7,8), true, (77609/500000)⟩, ⟨areaIndex (3,7,8), true, (25209/125000)⟩, ⟨areaIndex (0,7,8), true, (11347/62500)⟩, ⟨areaIndex (5,6,7), true, (100353/1000000)⟩, ⟨areaIndex (4,6,8), true, (54391/500000)⟩, ⟨areaIndex (5,1,7), true, (147557/1000000)⟩, ⟨areaIndex (3,4,7), false, (41797/125000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [657, 13, 684, 688, 718, 36, 35], ⟨areaIndex (2,7,8), true, (3381/15625)⟩⟩, ⟨.polynomial 52, [12, 726, 61], ⟨areaIndex (0,2,8), true, (202887/500000)⟩⟩, ⟨.polynomial 52, [677, 13, 727], ⟨areaIndex (2,6,8), false, (86161/250000)⟩⟩, ⟨.polynomial 54, [741, 728, 25], ⟨areaIndex (0,3,8), true, (9379/25000)⟩⟩, ⟨.polynomial 55, [52, 7, 684], ⟨areaIndex (0,5,8), true, (105469/250000)⟩⟩, ⟨.polynomial 95, [5, 52, 696], ⟨areaIndex (2,4,5), true, (401669/1000000)⟩⟩, ⟨.polynomial 96, [61, 69, 24], ⟨areaIndex (2,4,1), true, (233481/500000)⟩⟩, ⟨.polynomial 56, [723, 70, 27], ⟨areaIndex (2,5,1), true, (83689/200000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (2,5,1), true, (83689/200000)⟩, ⟨areaIndex (2,4,1), true, (233481/500000)⟩, ⟨areaIndex (2,4,5), true, (401669/1000000)⟩, ⟨areaIndex (0,5,8), true, (105469/250000)⟩, ⟨areaIndex (0,3,8), true, (9379/25000)⟩, ⟨areaIndex (2,6,8), false, (86161/250000)⟩, ⟨areaIndex (0,2,8), true, (202887/500000)⟩, ⟨areaIndex (2,7,8), true, (3381/15625)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 57, [55, 7, 688], ⟨areaIndex (2,5,8), true, (215409/500000)⟩⟩, ⟨.polynomial 87, [32, 706, 27], ⟨areaIndex (3,4,1), true, (477141/1000000)⟩⟩, ⟨.polynomial 88, [59, 707, 30], ⟨areaIndex (3,5,1), true, (19291/40000)⟩⟩, ⟨.polynomial 1, [711, 13, 691], ⟨areaIndex (3,5,8), true, (48459/125000)⟩⟩, ⟨.polynomial 61, [709, 34, 73], ⟨areaIndex (3,1,8), true, (207899/500000)⟩⟩, ⟨.polynomial 62, [710, 707, 30], ⟨areaIndex (3,1,9), true, (357117/1000000)⟩⟩, ⟨.polynomial 63, [705, 35, 18], ⟨areaIndex (4,5,6), true, (60371/200000)⟩⟩, ⟨.polynomial 64, [703, 699, 28], ⟨areaIndex (4,1,9), true, (376607/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (4,1,9), true, (376607/1000000)⟩, ⟨areaIndex (4,5,6), true, (60371/200000)⟩, ⟨areaIndex (3,1,9), true, (357117/1000000)⟩, ⟨areaIndex (3,1,8), true, (207899/500000)⟩, ⟨areaIndex (3,5,8), true, (48459/125000)⟩, ⟨areaIndex (3,5,1), true, (19291/40000)⟩, ⟨areaIndex (3,4,1), true, (477141/1000000)⟩, ⟨areaIndex (2,5,8), true, (215409/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 65, [37, 700, 28], ⟨areaIndex (4,6,9), true, (73877/200000)⟩⟩, ⟨.polynomial 66, [23, 697, 74], ⟨areaIndex (5,1,8), true, (210409/500000)⟩⟩, ⟨.polynomial 67, [22, 698, 19], ⟨areaIndex (5,6,8), true, (348571/1000000)⟩⟩, ⟨.polynomial 68, [7, 5, 78, 6, 44], ⟨areaIndex (3,8,9), true, (349581/1000000)⟩⟩, ⟨.polynomial 8, [13, 704, 737, 708, 677], ⟨areaIndex (2,4,7), true, (187583/1000000)⟩⟩, ⟨.polynomial 9, [11, 706, 723, 709, 28], ⟨areaIndex (4,1,8), true, (158573/1000000)⟩⟩, ⟨.polynomial 71, [11, 702, 722, 4, 684], ⟨areaIndex (5,1,7), true, (29641/200000)⟩⟩, ⟨.polynomial 108, [713, 85, 712, 4, 33], ⟨areaIndex (5,8,9), true, (109867/1000000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (5,8,9), true, (109867/1000000)⟩, ⟨areaIndex (5,1,7), true, (29641/200000)⟩, ⟨areaIndex (4,1,8), true, (158573/1000000)⟩, ⟨areaIndex (2,4,7), true, (187583/1000000)⟩, ⟨areaIndex (3,8,9), true, (349581/1000000)⟩, ⟨areaIndex (5,6,8), true, (348571/1000000)⟩, ⟨areaIndex (5,1,8), true, (210409/500000)⟩, ⟨areaIndex (4,6,9), true, (73877/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 14, [768, 8, 750, 17, 690], ⟨areaIndex (0,4,1), true, (140317/1000000)⟩⟩, ⟨.polynomial 89, [756, 86, 41, 7, 33], ⟨areaIndex (0,1,8), true, (66219/500000)⟩⟩, ⟨.polynomial 72, [13, 10, 12, 4, 53], ⟨areaIndex (1,8,9), true, (319357/1000000)⟩⟩, ⟨.polynomial 73, [23, 712, 30, 729, 681], ⟨areaIndex (0,4,8), true, (67999/500000)⟩⟩, ⟨.polynomial 15, [80, 12, 754, 745, 700], ⟨areaIndex (2,1,9), true, (497/3125)⟩⟩, ⟨.polynomial 74, [13, 767, 15, 87, 62, 45, 56], ⟨areaIndex (0,6,9), true, (43643/250000)⟩⟩, ⟨.polynomial 18, [19, 755, 12, 768, 18, 46, 691], ⟨areaIndex (0,5,6), true, (176721/1000000)⟩⟩, ⟨.polynomial 100, [639, 756, 728, 29, 755, 5, 704], ⟨areaIndex (2,1,6), true, (51821/500000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (2,1,6), true, (51821/500000)⟩, ⟨areaIndex (0,5,6), true, (176721/1000000)⟩, ⟨areaIndex (0,6,9), true, (43643/250000)⟩, ⟨areaIndex (2,1,9), true, (497/3125)⟩, ⟨areaIndex (0,4,8), true, (67999/500000)⟩, ⟨areaIndex (1,8,9), true, (319357/1000000)⟩, ⟨areaIndex (0,1,8), true, (66219/500000)⟩, ⟨areaIndex (0,4,1), true, (140317/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 20, [748, 85, 738, 27, 70, 757, 707], ⟨areaIndex (5,6,9), true, (186591/1000000)⟩⟩, ⟨.polynomial 75, [17, 29, 19, 5, 66, 7, 60], ⟨areaIndex (0,8,9), true, (37017/100000)⟩⟩, ⟨.polynomial 76, [50, 25, 759, 26, 8, 750, 710], ⟨areaIndex (1,6,8), true, (135371/1000000)⟩⟩, ⟨.polynomial 101, [17, 759, 22, 751, 23, 3, 60], ⟨areaIndex (2,6,8), true, (35531/200000)⟩⟩, ⟨.polynomial 77, [24, 742, 12, 760, 16, 752, 33], ⟨areaIndex (3,5,9), true, (228589/1000000)⟩⟩, ⟨.polynomial 105, [42, 89, 762, 754, 9, 743, 702], ⟨areaIndex (0,4,6), true, (110787/1000000)⟩⟩, ⟨.polynomial 24, [726, 26, 723, 27, 16, 738, 62], ⟨areaIndex (1,7,8), true, (183783/1000000)⟩⟩, ⟨.polynomial 25, [727, 2, 723, 28, 23, 739, 63], ⟨areaIndex (1,7,9), true, (48579/250000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (1,7,9), true, (48579/250000)⟩, ⟨areaIndex (1,7,8), true, (183783/1000000)⟩, ⟨areaIndex (0,4,6), true, (110787/1000000)⟩, ⟨areaIndex (3,5,9), true, (228589/1000000)⟩, ⟨areaIndex (2,6,8), true, (35531/200000)⟩, ⟨areaIndex (1,6,8), true, (135371/1000000)⟩, ⟨areaIndex (0,8,9), true, (37017/100000)⟩, ⟨areaIndex (5,6,9), true, (186591/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 78, [34, 737, 25, 648, 756, 30, 65], ⟨areaIndex (2,4,6), true, (42497/250000)⟩⟩, ⟨.polynomial 90, [785, 24, 12, 3, 767, 0, 50], ⟨areaIndex (0,2,9), true, (188013/1000000)⟩⟩, ⟨.polynomial 106, [85, 730, 773, 92, 781, 733, 67], ⟨areaIndex (0,4,7), true, (23699/250000)⟩⟩, ⟨.polynomial 98, [30, 727, 23, 731, 29, 728, 699], ⟨areaIndex (3,4,7), true, (37823/250000)⟩⟩, ⟨.polynomial 103, [766, 11, 24, 760, 765, 25, 709], ⟨areaIndex (3,5,6), true, (33569/200000)⟩⟩, ⟨.polynomial 91, [41, 724, 11, 745, 87, 725, 704], ⟨areaIndex (0,5,7), true, (148721/1000000)⟩⟩, ⟨.polynomial 107, [768, 725, 81, 746, 767, 726, 705], ⟨areaIndex (2,5,7), true, (61377/500000)⟩⟩, ⟨.polynomial 80, [25, 741, 34, 30, 749, 64, 74], ⟨areaIndex (6,8,9), true, (137983/500000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (6,8,9), true, (137983/500000)⟩, ⟨areaIndex (2,5,7), true, (61377/500000)⟩, ⟨areaIndex (0,5,7), true, (148721/1000000)⟩, ⟨areaIndex (3,5,6), true, (33569/200000)⟩, ⟨areaIndex (3,4,7), true, (37823/250000)⟩, ⟨areaIndex (0,4,7), true, (23699/250000)⟩, ⟨areaIndex (0,2,9), true, (188013/1000000)⟩, ⟨areaIndex (2,4,6), true, (42497/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 81, [59, 10, 7], ⟨areaIndex (0,2,4), true, (418713/1000000)⟩⟩, ⟨.polynomial 33, [787, 11, 72], ⟨areaIndex (0,3,4), true, (391961/1000000)⟩⟩, ⟨.polynomial 109, [788, 19, 5], ⟨areaIndex (0,3,5), true, (218783/500000)⟩⟩, ⟨.polynomial 82, [789, 21, 745], ⟨areaIndex (0,3,9), true, (90143/250000)⟩⟩, ⟨.polynomial 35, [6, 55, 732], ⟨areaIndex (0,5,8), true, (423273/1000000)⟩⟩, ⟨.polynomial 93, [12, 21, 71], ⟨areaIndex (2,4,1), true, (469597/1000000)⟩⟩, ⟨.polynomial 94, [770, 22, 74], ⟨areaIndex (2,5,1), true, (419693/1000000)⟩⟩, ⟨.polynomial 38, [771, 761, 22], ⟨areaIndex (2,5,9), true, (372591/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (2,5,9), true, (372591/1000000)⟩, ⟨areaIndex (2,5,1), true, (419693/1000000)⟩, ⟨areaIndex (2,4,1), true, (469597/1000000)⟩, ⟨areaIndex (0,5,8), true, (423273/1000000)⟩, ⟨areaIndex (0,3,9), true, (90143/250000)⟩, ⟨areaIndex (0,3,5), true, (218783/500000)⟩, ⟨areaIndex (0,3,4), true, (391961/1000000)⟩, ⟨areaIndex (0,2,4), true, (418713/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 83, [24, 20, 21], ⟨areaIndex (2,1,8), true, (104167/250000)⟩⟩, ⟨.polynomial 84, [21, 763, 9], ⟨areaIndex (2,8,9), true, (546621/1000000)⟩⟩, ⟨.polynomial 40, [14, 758, 749], ⟨areaIndex (3,4,5), true, (84323/250000)⟩⟩, ⟨.polynomial 85, [14, 756, 79], ⟨areaIndex (3,5,1), true, (60487/125000)⟩⟩, ⟨.polynomial 43, [757, 82, 25], ⟨areaIndex (3,1,8), true, (417531/1000000)⟩⟩, ⟨.polynomial 44, [752, 749, 38], ⟨areaIndex (4,5,1), true, (66841/200000)⟩⟩, ⟨.polynomial 45, [750, 746, 22], ⟨areaIndex (4,1,9), true, (95079/250000)⟩⟩, ⟨.polynomial 46, [40, 743, 24], ⟨areaIndex (5,1,8), true, (106247/250000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (5,1,8), true, (106247/250000)⟩, ⟨areaIndex (4,1,9), true, (95079/250000)⟩, ⟨areaIndex (4,5,1), true, (66841/200000)⟩, ⟨areaIndex (3,1,8), true, (417531/1000000)⟩, ⟨areaIndex (3,5,1), true, (60487/125000)⟩, ⟨areaIndex (3,4,5), true, (84323/250000)⟩, ⟨areaIndex (2,8,9), true, (546621/1000000)⟩, ⟨areaIndex (2,1,8), true, (104167/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 48, [2], ⟨areaIndex (3,4,1), false, (133159/200000)⟩⟩, ⟨.polynomial 48, [55], ⟨areaIndex (4,5,1), false, (522859/1000000)⟩⟩, ⟨.polynomial 49, [7], ⟨areaIndex (3,5,1), false, (165677/250000)⟩⟩, ⟨.polynomial 49, [7], ⟨areaIndex (3,4,5), false, (64513/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [744, 784, 37, 79, 18, 720, 9], ⟨areaIndex (3,4,6), true, (188943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [745, 785, 38, 80, 65, 791, 57], ⟨areaIndex (3,6,8), true, (94969/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [745, 34, 795, 81, 45, 16, 48], ⟨areaIndex (4,1,6), true, (39579/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [746, 35, 796, 82, 28, 50, 756], ⟨areaIndex (4,6,7), true, (27209/250000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (4,6,7), true, (27209/250000)⟩, ⟨areaIndex (4,1,6), true, (39579/200000)⟩, ⟨areaIndex (3,6,8), true, (94969/500000)⟩, ⟨areaIndex (3,4,6), true, (188943/1000000)⟩, ⟨areaIndex (3,4,5), false, (64513/125000)⟩, ⟨areaIndex (3,5,1), false, (165677/250000)⟩, ⟨areaIndex (4,5,1), false, (522859/1000000)⟩, ⟨areaIndex (3,4,1), false, (133159/200000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [747, 36, 797, 83, 803, 17, 8], ⟨areaIndex (5,1,6), true, (112673/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [746, 3, 798, 811, 799, 59, 46], ⟨areaIndex (1,6,9), true, (21531/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [743, 57, 780, 33, 818, 49, 800], ⟨areaIndex (0,1,6), true, (4901/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [7, 766, 775, 31, 7], ⟨areaIndex (3,4,7), false, (41263/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [8, 767, 776, 32, 770, 59, 43], ⟨areaIndex (6,7,9), true, (170239/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 6, 774, 8, 823, 28, 821], ⟨areaIndex (0,2,6), true, (2164/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 5, 775, 33, 10, 12], ⟨areaIndex (4,5,6), false, (111797/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [12, 6, 776, 34, 14, 17], ⟨areaIndex (4,1,6), false, (71367/200000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (4,1,6), false, (71367/200000)⟩, ⟨areaIndex (4,5,6), false, (111797/250000)⟩, ⟨areaIndex (0,2,6), true, (2164/15625)⟩, ⟨areaIndex (6,7,9), true, (170239/1000000)⟩, ⟨areaIndex (3,4,7), false, (41263/125000)⟩, ⟨areaIndex (0,1,6), true, (4901/50000)⟩, ⟨areaIndex (1,6,9), true, (21531/125000)⟩, ⟨areaIndex (5,1,6), true, (112673/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [13, 7, 777, 35, 782, 770, 58], ⟨areaIndex (4,6,8), true, (109607/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 8, 778, 36, 14], ⟨areaIndex (5,1,6), false, (401863/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [744, 762, 84, 782, 22, 18], ⟨areaIndex (5,1,7), true, (29831/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [743, 9, 777, 780, 783, 0, 762], ⟨areaIndex (5,6,7), true, (12571/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [18, 1, 772, 775, 56, 31, 58], ⟨areaIndex (0,7,8), true, (185183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [19, 2, 773, 776, 787, 73, 24], ⟨areaIndex (3,7,8), true, (3174/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [20, 3, 774, 777, 5, 67, 51], ⟨areaIndex (6,7,8), true, (156693/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [744, 47, 771, 775, 33, 804], ⟨areaIndex (2,4,7), true, (23501/125000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (2,4,7), true, (23501/125000)⟩, ⟨areaIndex (6,7,8), true, (156693/1000000)⟩, ⟨areaIndex (3,7,8), true, (3174/15625)⟩, ⟨areaIndex (0,7,8), true, (185183/1000000)⟩, ⟨areaIndex (5,6,7), true, (12571/125000)⟩, ⟨areaIndex (5,1,7), true, (29831/200000)⟩, ⟨areaIndex (5,1,6), false, (401863/1000000)⟩, ⟨areaIndex (4,6,8), true, (109607/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [745, 48, 772, 776, 806, 31, 30], ⟨areaIndex (2,7,8), true, (21859/100000)⟩⟩, ⟨.polynomial 52, [11, 814, 53], ⟨areaIndex (0,2,8), true, (409151/1000000)⟩⟩, ⟨.polynomial 52, [765, 12, 815], ⟨areaIndex (2,6,8), false, (172043/500000)⟩⟩, ⟨.polynomial 110, [829, 53, 22], ⟨areaIndex (0,3,4), true, (39273/100000)⟩⟩, ⟨.polynomial 54, [830, 817, 22], ⟨areaIndex (0,3,8), true, (187969/500000)⟩⟩, ⟨.polynomial 55, [47, 8, 773], ⟨areaIndex (0,5,8), true, (53363/125000)⟩⟩, ⟨.polynomial 95, [6, 47, 785], ⟨areaIndex (2,4,5), true, (201881/500000)⟩⟩, ⟨.polynomial 96, [54, 63, 24], ⟨areaIndex (2,4,1), true, (18861/40000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (2,4,1), true, (18861/40000)⟩, ⟨areaIndex (2,4,5), true, (201881/500000)⟩, ⟨areaIndex (0,5,8), true, (53363/125000)⟩, ⟨areaIndex (0,3,8), true, (187969/500000)⟩, ⟨areaIndex (0,3,4), true, (39273/100000)⟩, ⟨areaIndex (2,6,8), false, (172043/500000)⟩, ⟨areaIndex (0,2,8), true, (409151/1000000)⟩, ⟨areaIndex (2,7,8), true, (21859/100000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 56, [812, 64, 23], ⟨areaIndex (2,5,1), true, (105497/250000)⟩⟩, ⟨.polynomial 57, [50, 8, 777], ⟨areaIndex (2,5,8), true, (54293/125000)⟩⟩, ⟨.polynomial 87, [29, 795, 27], ⟨areaIndex (3,4,1), true, (239919/500000)⟩⟩, ⟨.polynomial 88, [54, 796, 26], ⟨areaIndex (3,5,1), true, (486191/1000000)⟩⟩, ⟨.polynomial 1, [800, 14, 780], ⟨areaIndex (3,5,8), true, (24321/62500)⟩⟩, ⟨.polynomial 61, [798, 31, 66], ⟨areaIndex (3,1,8), true, (418309/1000000)⟩⟩, ⟨.polynomial 62, [799, 796, 28], ⟨areaIndex (3,1,9), true, (44781/125000)⟩⟩, ⟨.polynomial 63, [794, 31, 19], ⟨areaIndex (4,5,6), true, (75601/250000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (4,5,6), true, (75601/250000)⟩, ⟨areaIndex (3,1,9), true, (44781/125000)⟩, ⟨areaIndex (3,1,8), true, (418309/1000000)⟩, ⟨areaIndex (3,5,8), true, (24321/62500)⟩, ⟨areaIndex (3,5,1), true, (486191/1000000)⟩, ⟨areaIndex (3,4,1), true, (239919/500000)⟩, ⟨areaIndex (2,5,8), true, (54293/125000)⟩, ⟨areaIndex (2,5,1), true, (105497/250000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 65, [32, 788, 27], ⟨areaIndex (4,6,9), true, (14883/40000)⟩⟩, ⟨.polynomial 66, [22, 785, 66], ⟨areaIndex (5,1,8), true, (212969/500000)⟩⟩, ⟨.polynomial 67, [22, 786, 19], ⟨areaIndex (5,6,8), true, (350261/1000000)⟩⟩, ⟨.polynomial 68, [6, 4, 70, 5, 40], ⟨areaIndex (3,8,9), true, (354647/1000000)⟩⟩, ⟨.polynomial 111, [16, 793, 65, 810, 32], ⟨areaIndex (0,4,8), true, (2747/20000)⟩⟩, ⟨.polynomial 8, [13, 793, 826, 797, 766], ⟨areaIndex (2,4,7), true, (1177/6250)⟩⟩, ⟨.polynomial 9, [11, 795, 812, 798, 34], ⟨areaIndex (4,1,8), true, (32277/200000)⟩⟩, ⟨.polynomial 71, [11, 791, 811, 5, 773], ⟨areaIndex (5,1,7), true, (18711/125000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (5,1,7), true, (18711/125000)⟩, ⟨areaIndex (4,1,8), true, (32277/200000)⟩, ⟨areaIndex (2,4,7), true, (1177/6250)⟩, ⟨areaIndex (0,4,8), true, (2747/20000)⟩, ⟨areaIndex (3,8,9), true, (354647/1000000)⟩, ⟨areaIndex (5,6,8), true, (350261/1000000)⟩, ⟨areaIndex (5,1,8), true, (212969/500000)⟩, ⟨areaIndex (4,6,9), true, (14883/40000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 108, [802, 79, 801, 5, 33], ⟨areaIndex (5,8,9), true, (111647/1000000)⟩⟩, ⟨.polynomial 14, [857, 50, 839, 17, 779], ⟨areaIndex (0,4,1), true, (141693/1000000)⟩⟩, ⟨.polynomial 89, [845, 79, 39, 8, 32], ⟨areaIndex (0,1,8), true, (6761/50000)⟩⟩, ⟨.polynomial 72, [13, 52, 12, 4, 50], ⟨areaIndex (1,8,9), true, (40723/125000)⟩⟩, ⟨.polynomial 15, [74, 53, 842, 833, 788], ⟨areaIndex (2,1,9), true, (162089/1000000)⟩⟩, ⟨.polynomial 18, [17, 842, 11, 855, 16, 42, 778], ⟨areaIndex (0,5,6), true, (89109/500000)⟩⟩, ⟨.polynomial 100, [726, 843, 815, 28, 842, 3, 791], ⟨areaIndex (2,1,6), true, (104637/1000000)⟩⟩, ⟨.polynomial 20, [835, 85, 825, 25, 63, 844, 794], ⟨areaIndex (5,6,9), true, (188989/1000000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (5,6,9), true, (188989/1000000)⟩, ⟨areaIndex (2,1,6), true, (104637/1000000)⟩, ⟨areaIndex (0,5,6), true, (89109/500000)⟩, ⟨areaIndex (2,1,9), true, (162089/1000000)⟩, ⟨areaIndex (1,8,9), true, (40723/125000)⟩, ⟨areaIndex (0,1,8), true, (6761/50000)⟩, ⟨areaIndex (0,4,1), true, (141693/1000000)⟩, ⟨areaIndex (5,8,9), true, (111647/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 76, [45, 22, 845, 23, 5, 836, 796], ⟨areaIndex (1,6,8), true, (136803/1000000)⟩⟩, ⟨.polynomial 101, [15, 845, 19, 837, 20, 2, 54], ⟨areaIndex (2,6,8), true, (179917/1000000)⟩⟩, ⟨.polynomial 77, [21, 828, 9, 846, 14, 838, 31], ⟨areaIndex (3,5,9), true, (115603/500000)⟩⟩, ⟨.polynomial 105, [42, 81, 848, 840, 14, 829, 788], ⟨areaIndex (0,4,6), true, (111721/1000000)⟩⟩, ⟨.polynomial 24, [812, 23, 809, 24, 13, 824, 56], ⟨areaIndex (1,7,8), true, (186811/1000000)⟩⟩, ⟨.polynomial 25, [813, 2, 809, 25, 62, 825, 57], ⟨areaIndex (1,7,9), true, (197803/1000000)⟩⟩, ⟨.polynomial 78, [31, 823, 22, 734, 842, 27, 59], ⟨areaIndex (2,4,6), true, (42777/250000)⟩⟩, ⟨.polynomial 102, [34, 64, 19, 13, 75, 16, 62], ⟨areaIndex (0,8,9), true, (377619/1000000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (0,8,9), true, (377619/1000000)⟩, ⟨areaIndex (2,4,6), true, (42777/250000)⟩, ⟨areaIndex (1,7,9), true, (197803/1000000)⟩, ⟨areaIndex (1,7,8), true, (186811/1000000)⟩, ⟨areaIndex (0,4,6), true, (111721/1000000)⟩, ⟨areaIndex (3,5,9), true, (115603/500000)⟩, ⟨areaIndex (2,6,8), true, (179917/1000000)⟩, ⟨areaIndex (1,6,8), true, (136803/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 90, [872, 23, 11, 4, 854, 1, 48], ⟨areaIndex (0,2,9), true, (38463/200000)⟩⟩, ⟨.polynomial 106, [78, 817, 860, 85, 868, 820, 62], ⟨areaIndex (0,4,7), true, (95687/1000000)⟩⟩, ⟨.polynomial 98, [28, 814, 22, 818, 27, 815, 786], ⟨areaIndex (3,4,7), true, (76233/500000)⟩⟩, ⟨.polynomial 103, [853, 11, 23, 847, 852, 24, 796], ⟨areaIndex (3,5,6), true, (6767/40000)⟩⟩, ⟨.polynomial 91, [39, 811, 4, 832, 80, 812, 791], ⟨areaIndex (0,5,7), true, (30033/200000)⟩⟩, ⟨.polynomial 107, [855, 812, 75, 833, 854, 813, 792], ⟨areaIndex (2,5,7), true, (61907/500000)⟩⟩, ⟨.polynomial 81, [56, 10, 7], ⟨areaIndex (0,2,4), true, (16853/40000)⟩⟩, ⟨.polynomial 35, [2, 50, 815], ⟨areaIndex (0,5,8), true, (107087/250000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (0,5,8), true, (107087/250000)⟩, ⟨areaIndex (0,2,4), true, (16853/40000)⟩, ⟨areaIndex (2,5,7), true, (61907/500000)⟩, ⟨areaIndex (0,5,7), true, (30033/200000)⟩, ⟨areaIndex (3,5,6), true, (6767/40000)⟩, ⟨areaIndex (3,4,7), true, (76233/500000)⟩, ⟨areaIndex (0,4,7), true, (95687/1000000)⟩, ⟨areaIndex (0,2,9), true, (38463/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 93, [9, 17, 65], ⟨areaIndex (2,4,1), true, (11841/25000)⟩⟩, ⟨.polynomial 94, [853, 18, 64], ⟨areaIndex (2,5,1), true, (422983/1000000)⟩⟩, ⟨.polynomial 38, [854, 844, 18], ⟨areaIndex (2,5,9), true, (374989/1000000)⟩⟩, ⟨.polynomial 40, [8, 839, 830], ⟨areaIndex (3,4,5), true, (169233/500000)⟩⟩, ⟨.polynomial 85, [8, 837, 67], ⟨areaIndex (3,5,1), true, (487521/1000000)⟩⟩, ⟨.polynomial 43, [838, 71, 20], ⟨areaIndex (3,1,8), true, (419741/1000000)⟩⟩, ⟨.polynomial 44, [833, 830, 30], ⟨areaIndex (4,5,1), true, (41961/125000)⟩⟩, ⟨.polynomial 45, [831, 827, 17], ⟨areaIndex (4,1,9), true, (383803/1000000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (4,1,9), true, (383803/1000000)⟩, ⟨areaIndex (4,5,1), true, (41961/125000)⟩, ⟨areaIndex (3,1,8), true, (419741/1000000)⟩, ⟨areaIndex (3,5,1), true, (487521/1000000)⟩, ⟨areaIndex (3,4,5), true, (169233/500000)⟩, ⟨areaIndex (2,5,9), true, (374989/1000000)⟩, ⟨areaIndex (2,5,1), true, (422983/1000000)⟩, ⟨areaIndex (2,4,1), true, (11841/25000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 46, [32, 824, 19], ⟨areaIndex (5,1,8), true, (429499/1000000)⟩⟩, ⟨.polynomial 112, [5, 66], ⟨areaIndex (3,4,6), true, (190511/1000000)⟩⟩, ⟨.polynomial 48, [3], ⟨areaIndex (3,4,1), false, (83039/125000)⟩⟩, ⟨.polynomial 48, [48], ⟨areaIndex (4,5,1), false, (260081/500000)⟩⟩, ⟨.polynomial 49, [8], ⟨areaIndex (3,5,1), false, (330767/500000)⟩⟩, ⟨.polynomial 49, [8], ⟨areaIndex (3,4,5), false, (512479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [826, 866, 32, 72, 57, 872, 49], ⟨areaIndex (3,6,8), true, (7623/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [826, 29, 876, 73, 37, 14, 40], ⟨areaIndex (4,1,6), true, (40013/200000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (4,1,6), true, (40013/200000)⟩, ⟨areaIndex (3,6,8), true, (7623/40000)⟩, ⟨areaIndex (3,4,5), false, (512479/1000000)⟩, ⟨areaIndex (3,5,1), false, (330767/500000)⟩, ⟨areaIndex (4,5,1), false, (260081/500000)⟩, ⟨areaIndex (3,4,1), false, (83039/125000)⟩, ⟨areaIndex (3,4,6), true, (190511/1000000)⟩, ⟨areaIndex (5,1,8), true, (429499/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [827, 30, 877, 74, 22, 42, 837], ⟨areaIndex (4,6,7), true, (109241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [828, 31, 878, 75, 884, 15, 8], ⟨areaIndex (5,1,6), true, (45457/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [827, 3, 879, 892, 880, 51, 38], ⟨areaIndex (1,6,9), true, (173469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [824, 50, 861, 28, 899, 41, 881], ⟨areaIndex (0,1,6), true, (49083/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [6, 847, 856, 25, 6], ⟨areaIndex (3,4,7), false, (326479/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [7, 848, 857, 26, 851, 52, 37], ⟨areaIndex (6,7,9), true, (172201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 6, 855, 12, 904, 23, 902], ⟨areaIndex (0,2,6), true, (138963/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 5, 856, 27, 9, 11], ⟨areaIndex (4,5,6), false, (444397/1000000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (4,5,6), false, (444397/1000000)⟩, ⟨areaIndex (0,2,6), true, (138963/1000000)⟩, ⟨areaIndex (6,7,9), true, (172201/1000000)⟩, ⟨areaIndex (3,4,7), false, (326479/1000000)⟩, ⟨areaIndex (0,1,6), true, (49083/500000)⟩, ⟨areaIndex (1,6,9), true, (173469/1000000)⟩, ⟨areaIndex (5,1,6), true, (45457/200000)⟩, ⟨areaIndex (4,6,7), true, (109241/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [11, 6, 857, 28, 862, 850, 49], ⟨areaIndex (4,6,8), true, (13811/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [12, 7, 858, 29, 12], ⟨areaIndex (5,1,6), false, (399359/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [824, 842, 76, 862, 21, 17], ⟨areaIndex (5,1,7), true, (150491/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [823, 8, 857, 860, 863, 0, 842], ⟨areaIndex (5,6,7), true, (25187/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [16, 1, 852, 855, 55, 28, 49], ⟨areaIndex (0,7,8), true, (47061/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [17, 2, 853, 856, 867, 64, 23], ⟨areaIndex (3,7,8), true, (51091/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [18, 3, 854, 857, 5, 59, 45], ⟨areaIndex (6,7,8), true, (158061/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [824, 41, 851, 855, 30, 884], ⟨areaIndex (2,4,7), true, (94331/500000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (2,4,7), true, (94331/500000)⟩, ⟨areaIndex (6,7,8), true, (158061/1000000)⟩, ⟨areaIndex (3,7,8), true, (51091/250000)⟩, ⟨areaIndex (0,7,8), true, (47061/250000)⟩, ⟨areaIndex (5,6,7), true, (25187/250000)⟩, ⟨areaIndex (5,1,7), true, (150491/1000000)⟩, ⟨areaIndex (5,1,6), false, (399359/1000000)⟩, ⟨areaIndex (4,6,8), true, (13811/125000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 52, [9, 893, 46], ⟨areaIndex (0,2,8), true, (10297/25000)⟩⟩, ⟨.polynomial 52, [844, 10, 894], ⟨areaIndex (2,6,8), false, (343619/1000000)⟩⟩, ⟨.polynomial 110, [908, 46, 24], ⟨areaIndex (0,3,4), true, (12351/31250)⟩⟩, ⟨.polynomial 54, [909, 896, 20], ⟨areaIndex (0,3,8), true, (15063/40000)⟩⟩, ⟨.polynomial 55, [39, 7, 852], ⟨areaIndex (0,5,8), true, (431409/1000000)⟩⟩, ⟨.polynomial 95, [5, 39, 864], ⟨areaIndex (2,4,5), true, (101369/250000)⟩⟩, ⟨.polynomial 96, [47, 55, 22], ⟨areaIndex (2,4,1), true, (47581/100000)⟩⟩, ⟨.polynomial 87, [29, 872, 23], ⟨areaIndex (3,4,1), true, (60447/125000)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (3,4,1), true, (60447/125000)⟩, ⟨areaIndex (2,4,1), true, (47581/100000)⟩, ⟨areaIndex (2,4,5), true, (101369/250000)⟩, ⟨areaIndex (0,5,8), true, (431409/1000000)⟩, ⟨areaIndex (0,3,8), true, (15063/40000)⟩, ⟨areaIndex (0,3,4), true, (12351/31250)⟩, ⟨areaIndex (2,6,8), false, (343619/1000000)⟩, ⟨areaIndex (0,2,8), true, (10297/25000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 88, [44, 873, 22], ⟨areaIndex (3,5,1), true, (24473/50000)⟩⟩, ⟨.polynomial 1, [877, 11, 857], ⟨areaIndex (3,5,8), true, (97591/250000)⟩⟩, ⟨.polynomial 61, [875, 27, 57], ⟨areaIndex (3,1,8), true, (210189/500000)⟩⟩, ⟨.polynomial 62, [876, 873, 24], ⟨areaIndex (3,1,9), true, (359469/1000000)⟩⟩, ⟨.polynomial 63, [871, 27, 16], ⟨areaIndex (4,5,6), true, (302989/1000000)⟩⟩, ⟨.polynomial 65, [28, 865, 23], ⟨areaIndex (4,6,9), true, (187221/500000)⟩⟩, ⟨.polynomial 66, [19, 862, 57], ⟨areaIndex (5,1,8), true, (215151/500000)⟩⟩, ⟨.polynomial 67, [19, 863, 16], ⟨areaIndex (5,6,8), true, (351809/1000000)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (5,6,8), true, (351809/1000000)⟩, ⟨areaIndex (5,1,8), true, (215151/500000)⟩, ⟨areaIndex (4,6,9), true, (187221/500000)⟩, ⟨areaIndex (4,5,6), true, (302989/1000000)⟩, ⟨areaIndex (3,1,9), true, (359469/1000000)⟩, ⟨areaIndex (3,1,8), true, (210189/500000)⟩, ⟨areaIndex (3,5,8), true, (97591/250000)⟩, ⟨areaIndex (3,5,1), true, (24473/50000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 68, [6, 4, 61, 5, 35], ⟨areaIndex (3,8,9), true, (1122/3125)⟩⟩, ⟨.polynomial 111, [14, 870, 55, 887, 28], ⟨areaIndex (0,4,8), true, (139841/1000000)⟩⟩, ⟨.polynomial 9, [10, 871, 888, 874, 29], ⟨areaIndex (4,1,8), true, (82121/500000)⟩⟩, ⟨.polynomial 71, [10, 867, 887, 4, 849], ⟨areaIndex (5,1,7), true, (150941/1000000)⟩⟩, ⟨.polynomial 108, [878, 68, 877, 4, 28], ⟨areaIndex (5,8,9), true, (56587/500000)⟩⟩, ⟨.polynomial 14, [933, 45, 915, 14, 855], ⟨areaIndex (0,4,1), true, (28597/200000)⟩⟩, ⟨.polynomial 89, [921, 69, 34, 7, 28], ⟨areaIndex (0,1,8), true, (137629/1000000)⟩⟩, ⟨.polynomial 100, [799, 916, 888, 22, 915, 0, 864], ⟨areaIndex (2,1,6), true, (26367/250000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (2,1,6), true, (26367/250000)⟩, ⟨areaIndex (0,1,8), true, (137629/1000000)⟩, ⟨areaIndex (0,4,1), true, (28597/200000)⟩, ⟨areaIndex (5,8,9), true, (56587/500000)⟩, ⟨areaIndex (5,1,7), true, (150941/1000000)⟩, ⟨areaIndex (4,1,8), true, (82121/500000)⟩, ⟨areaIndex (0,4,8), true, (139841/1000000)⟩, ⟨areaIndex (3,8,9), true, (1122/3125)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 20, [908, 64, 898, 19, 53, 917, 867], ⟨areaIndex (5,6,9), true, (47827/250000)⟩⟩, ⟨.polynomial 101, [10, 917, 14, 909, 15, 1, 44], ⟨areaIndex (2,6,8), true, (90913/500000)⟩⟩, ⟨.polynomial 77, [16, 900, 5, 918, 9, 910, 24], ⟨areaIndex (3,5,9), true, (46691/200000)⟩⟩, ⟨.polynomial 105, [34, 66, 920, 912, 9, 901, 860], ⟨areaIndex (0,4,6), true, (28179/250000)⟩⟩, ⟨.polynomial 25, [884, 1, 880, 19, 52, 896, 46], ⟨areaIndex (1,7,9), true, (200837/1000000)⟩⟩, ⟨.polynomial 78, [23, 894, 16, 805, 913, 21, 48], ⟨areaIndex (2,4,6), true, (172269/1000000)⟩⟩, ⟨.polynomial 98, [19, 882, 13, 886, 18, 883, 854], ⟨areaIndex (3,4,7), true, (76751/500000)⟩⟩, ⟨.polynomial 81, [40, 3, 1], ⟨areaIndex (0,2,4), true, (105987/250000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (0,2,4), true, (105987/250000)⟩, ⟨areaIndex (3,4,7), true, (76751/500000)⟩, ⟨areaIndex (2,4,6), true, (172269/1000000)⟩, ⟨areaIndex (1,7,9), true, (200837/1000000)⟩, ⟨areaIndex (0,4,6), true, (28179/250000)⟩, ⟨areaIndex (3,5,9), true, (46691/200000)⟩, ⟨areaIndex (2,6,8), true, (90913/500000)⟩, ⟨areaIndex (5,6,9), true, (47827/250000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 113, [41, 925, 6], ⟨areaIndex (0,2,8), true, (413789/1000000)⟩⟩, ⟨.polynomial 93, [3, 9, 49], ⟨areaIndex (2,4,1), true, (238901/500000)⟩⟩, ⟨.polynomial 38, [918, 908, 9], ⟨areaIndex (2,5,9), true, (94327/250000)⟩⟩, ⟨.polynomial 40, [4, 903, 894], ⟨areaIndex (3,4,5), true, (169751/500000)⟩⟩, ⟨.polynomial 44, [895, 892, 16], ⟨areaIndex (4,5,1), true, (336941/1000000)⟩⟩, ⟨.polynomial 45, [893, 889, 8], ⟨areaIndex (4,1,9), true, (386837/1000000)⟩⟩, ⟨.polynomial 112, [2, 46], ⟨areaIndex (3,4,6), true, (9601/50000)⟩⟩, ⟨.polynomial 48, [2], ⟨areaIndex (3,4,1), false, (663059/1000000)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (3,4,1), false, (663059/1000000)⟩, ⟨areaIndex (3,4,6), true, (9601/50000)⟩, ⟨areaIndex (4,1,9), true, (386837/1000000)⟩, ⟨areaIndex (4,5,1), true, (336941/1000000)⟩, ⟨areaIndex (3,4,5), true, (169751/500000)⟩, ⟨areaIndex (2,5,9), true, (94327/250000)⟩, ⟨areaIndex (2,4,1), true, (238901/500000)⟩, ⟨areaIndex (0,2,8), true, (413789/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [883, 14, 933, 49, 18, 6, 21], ⟨areaIndex (4,1,6), true, (40443/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [878, 27, 915, 11, 953, 19, 935], ⟨areaIndex (0,1,6), true, (98303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [2, 1, 907, 3, 956, 10, 954], ⟨areaIndex (0,2,6), true, (69709/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [873, 891, 45, 911, 935, 927, 17], ⟨areaIndex (2,6,7), true, (107577/1000000)⟩⟩]
def state108 : List Endpoint := [⟨areaIndex (2,6,7), true, (107577/1000000)⟩, ⟨areaIndex (0,2,6), true, (69709/500000)⟩, ⟨areaIndex (0,1,6), true, (98303/1000000)⟩, ⟨areaIndex (4,1,6), true, (40443/200000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-413789/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-94327/250000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-97591/250000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-386837/1000000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
def factor21 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor22 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,4,5,6) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 7]), (-1,[1, 7]), (-1,[6])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-15063/40000),[])]
def factor25 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-279/1000),[])]
def factor26 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-69709/500000),[])]
def factor31 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-98303/1000000),[])]
def factor32 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-107577/1000000),[])]
def factor33 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-90913/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state108, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,8), true, (413789/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((413789/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,9), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (94327/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((94327/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨areaIndex (3,5,8), true, (97591/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((97591/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (386837/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((386837/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,6) [7] false (by decide +kernel)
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
  · have he := hb (⟨areaIndex (0,3,8), true, (15063/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((15063/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,9), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,6), true, (69709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((69709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (98303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((98303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (107577/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((107577/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,8), true, (90913/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((90913/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((322443/1000000),(46733/100000)), ((232789/1000000),(47971/125000)), ((34013/62500),(304719/500000)), ((532651/1000000),(664499/1000000)), ((610097/1000000),(10912/15625)), ((564067/1000000),(664499/1000000)), ((325789/1000000),(420389/1000000)), ((251389/1000000),(373421/1000000)), ((677887/1000000),(740181/1000000)), ((3087/5000),(140899/200000)), ((1527/1600),1), ((75141/250000),(116041/250000)), ((232789/1000000),(16053/50000)), ((232953/250000),1)]

def box0 : Box := [((19437/100000),(31657/55000)), ((68169/500000),(31657/55000)), ((433303/1000000),(220/251)), ((23343/55000),(220/251)), ((248569/500000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(627797/1000000)), ((31/251),(241291/500000)), ((526303/1000000),(220/251)), ((258709/500000),(837147/1000000)), ((143781/200000),1), ((125649/1000000),(31657/55000)), ((68169/500000),(499187/1000000)), ((789563/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(19437/100000)⟩, ⟨0,10,true,(143781/200000)⟩, ⟨1,1,true,(68169/500000)⟩, ⟨2,12,true,(68169/500000)⟩, ⟨3,11,true,(125649/1000000)⟩, ⟨4,12,false,(53609/100000)⟩, ⟨5,4,true,(248569/500000)⟩, ⟨5,12,false,(499187/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((19437/100000),(31657/55000)), ((68169/500000),(56949/100000)), ((433303/1000000),(762203/1000000)), ((23343/55000),(220/251)), ((248569/500000),(220/251)), ((23343/55000),(50081/62500)), ((43301/200000),(124929/200000)), ((74297/500000),(241291/500000)), ((526303/1000000),(220/251)), ((258709/500000),(837147/1000000)), ((831687/1000000),1), ((125649/1000000),(31657/55000)), ((68169/500000),(499187/1000000)), ((162251/200000),1)]
def cutGroup1 : List Cut := [⟨6,2,false,(43807/50000)⟩, ⟨7,2,false,(762203/1000000)⟩, ⟨7,10,true,(831687/1000000)⟩, ⟨8,5,false,(50081/62500)⟩, ⟨8,13,true,(162251/200000)⟩, ⟨9,1,false,(56949/100000)⟩, ⟨9,7,true,(74297/500000)⟩, ⟨10,6,false,(124929/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((19437/100000),(31657/55000)), ((68169/500000),(56949/100000)), ((248569/500000),(762203/1000000)), ((23343/55000),(50081/62500)), ((248569/500000),(762203/1000000)), ((23343/55000),(50081/62500)), ((114669/500000),(124929/200000)), ((74297/500000),(241291/500000)), ((139833/250000),(849791/1000000)), ((258709/500000),(83183/100000)), ((831687/1000000),1), ((74297/500000),(31657/55000)), ((68169/500000),(499187/1000000)), ((162251/200000),1)]
def cutGroup2 : List Cut := [⟨11,6,true,(114669/500000)⟩, ⟨12,8,true,(139833/250000)⟩, ⟨13,9,false,(83183/100000)⟩, ⟨14,8,false,(849791/1000000)⟩, ⟨15,3,false,(50081/62500)⟩, ⟨16,2,true,(248569/500000)⟩, ⟨16,4,false,(762203/1000000)⟩, ⟨17,11,true,(74297/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((122039/500000),(255971/500000)), ((153231/1000000),(255971/500000)), ((248569/500000),(762203/1000000)), ((109829/250000),(762203/1000000)), ((248569/500000),(762203/1000000)), ((23343/55000),(50081/62500)), ((114669/500000),(144337/250000)), ((74297/500000),(241291/500000)), ((139833/250000),(849791/1000000)), ((258709/500000),(83183/100000)), ((831687/1000000),1), ((74297/500000),(31657/55000)), ((153231/1000000),(499187/1000000)), ((162251/200000),1)]
def cutGroup3 : List Cut := [⟨18,12,true,(153231/1000000)⟩, ⟨19,1,true,(153231/1000000)⟩, ⟨20,3,false,(762203/1000000)⟩, ⟨21,1,false,(255971/500000)⟩, ⟨21,3,true,(109829/250000)⟩, ⟨22,0,false,(255971/500000)⟩, ⟨23,6,false,(144337/250000)⟩, ⟨0,0,true,(122039/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((122039/500000),(255971/500000)), ((1669/10000),(483203/1000000)), ((248569/500000),(762203/1000000)), ((109829/250000),(762203/1000000)), ((248569/500000),(762203/1000000)), ((21519/50000),(50081/62500)), ((114669/500000),(144337/250000)), ((74297/500000),(241291/500000)), ((139833/250000),(849791/1000000)), ((258709/500000),(83183/100000)), ((831687/1000000),1), ((239649/1000000),(31657/55000)), ((1669/10000),(483529/1000000)), ((833033/1000000),1)]
def cutGroup4 : List Cut := [⟨1,1,true,(1669/10000)⟩, ⟨1,5,true,(425739/1000000)⟩, ⟨24,11,true,(239649/1000000)⟩, ⟨2,5,true,(21519/50000)⟩, ⟨2,12,true,(1669/10000)⟩, ⟨25,1,false,(483203/1000000)⟩, ⟨4,12,false,(483529/1000000)⟩, ⟨4,13,true,(833033/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((122039/500000),(255971/500000)), ((1669/10000),(483203/1000000)), ((248569/500000),(10912/15625)), ((109829/250000),(762203/1000000)), ((34013/62500),(762203/1000000)), ((21519/50000),(360973/500000)), ((114669/500000),(144337/250000)), ((174987/1000000),(241291/500000)), ((139833/250000),(167103/200000)), ((258709/500000),(83183/100000)), ((449391/500000),1), ((239649/1000000),(567153/1000000)), ((1669/10000),(76979/200000)), ((833033/1000000),1)]
def cutGroup5 : List Cut := [⟨5,4,true,(34013/62500)⟩, ⟨5,12,false,(76979/200000)⟩, ⟨7,2,false,(10912/15625)⟩, ⟨7,10,true,(449391/500000)⟩, ⟨8,5,false,(360973/500000)⟩, ⟨9,7,true,(174987/1000000)⟩, ⟨26,8,false,(167103/200000)⟩, ⟨26,11,false,(567153/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((122039/500000),(255971/500000)), ((1669/10000),(483203/1000000)), ((248569/500000),(10912/15625)), ((109829/250000),(360973/500000)), ((34013/62500),(762203/1000000)), ((21519/50000),(360973/500000)), ((2599/10000),(257991/500000)), ((174987/1000000),(225409/500000)), ((19219/31250),(412987/500000)), ((264189/500000),(760463/1000000)), ((449391/500000),1), ((239649/1000000),(567153/1000000)), ((1669/10000),(76979/200000)), ((833033/1000000),1)]
def cutGroup6 : List Cut := [⟨27,9,true,(264189/500000)⟩, ⟨28,7,false,(225409/500000)⟩, ⟨10,6,false,(257991/500000)⟩, ⟨11,6,true,(2599/10000)⟩, ⟨12,8,true,(19219/31250)⟩, ⟨13,9,false,(760463/1000000)⟩, ⟨14,8,false,(412987/500000)⟩, ⟨15,3,false,(360973/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((122039/500000),(240161/500000)), ((1669/10000),(483203/1000000)), ((34013/62500),(10912/15625)), ((443689/1000000),(360973/500000)), ((34013/62500),(10912/15625)), ((242851/500000),(360973/500000)), ((2599/10000),(257991/500000)), ((174987/1000000),(225409/500000)), ((19219/31250),(412987/500000)), ((264189/500000),(760463/1000000)), ((449391/500000),1), ((239649/1000000),(258953/500000)), ((97307/500000),(76979/200000)), ((833033/1000000),1)]
def cutGroup7 : List Cut := [⟨15,5,true,(109829/250000)⟩, ⟨16,2,true,(34013/62500)⟩, ⟨16,4,false,(10912/15625)⟩, ⟨29,3,true,(443689/1000000)⟩, ⟨29,11,false,(258953/500000)⟩, ⟨18,0,false,(240161/500000)⟩, ⟨18,5,true,(242851/500000)⟩, ⟨18,12,true,(97307/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((322443/1000000),(46733/100000)), ((232789/1000000),(46733/100000)), ((34013/62500),(10912/15625)), ((46189/100000),(10912/15625)), ((34013/62500),(10912/15625)), ((104289/200000),(360973/500000)), ((2599/10000),(257991/500000)), ((174987/1000000),(225409/500000)), ((19219/31250),(412987/500000)), ((264189/500000),(760463/1000000)), ((449391/500000),1), ((239649/1000000),(258953/500000)), ((97307/500000),(76979/200000)), ((833033/1000000),1)]
def cutGroup8 : List Cut := [⟨19,1,true,(97307/500000)⟩, ⟨20,3,false,(10912/15625)⟩, ⟨21,1,false,(46733/100000)⟩, ⟨21,3,true,(46189/100000)⟩, ⟨22,0,false,(46733/100000)⟩, ⟨0,0,true,(322443/1000000)⟩, ⟨1,1,true,(232789/1000000)⟩, ⟨1,5,true,(104289/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((322443/1000000),(46733/100000)), ((232789/1000000),(52421/125000)), ((34013/62500),(10912/15625)), ((126151/250000),(10912/15625)), ((610097/1000000),(10912/15625)), ((564067/1000000),(360973/500000)), ((2599/10000),(257991/500000)), ((174987/1000000),(225409/500000)), ((19219/31250),(412987/500000)), ((264189/500000),(760463/1000000)), ((449391/500000),1), ((75141/250000),(258953/500000)), ((232789/1000000),(16053/50000)), ((36183/40000),1)]
def cutGroup9 : List Cut := [⟨24,11,true,(75141/250000)⟩, ⟨2,5,true,(564067/1000000)⟩, ⟨2,12,true,(232789/1000000)⟩, ⟨25,1,false,(52421/125000)⟩, ⟨4,13,true,(36183/40000)⟩, ⟨5,4,true,(610097/1000000)⟩, ⟨5,12,false,(16053/50000)⟩, ⟨6,3,true,(126151/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((322443/1000000),(46733/100000)), ((232789/1000000),(403147/1000000)), ((34013/62500),(304719/500000)), ((126151/250000),(10912/15625)), ((610097/1000000),(10912/15625)), ((564067/1000000),(664499/1000000)), ((33177/125000),(257991/500000)), ((123457/500000),(225409/500000)), ((19219/31250),(412987/500000)), ((264189/500000),(760463/1000000)), ((1527/1600),1), ((75141/250000),(61791/125000)), ((232789/1000000),(16053/50000)), ((232953/250000),1)]
def cutGroup10 : List Cut := [⟨6,11,false,(61791/125000)⟩, ⟨7,2,false,(304719/500000)⟩, ⟨7,10,true,(1527/1600)⟩, ⟨8,5,false,(664499/1000000)⟩, ⟨8,13,true,(232953/250000)⟩, ⟨30,6,true,(33177/125000)⟩, ⟨9,1,false,(403147/1000000)⟩, ⟨9,7,true,(123457/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((322443/1000000),(46733/100000)), ((232789/1000000),(403147/1000000)), ((34013/62500),(304719/500000)), ((256387/500000),(10912/15625)), ((610097/1000000),(10912/15625)), ((564067/1000000),(664499/1000000)), ((71847/250000),(420389/1000000)), ((123457/500000),(373421/1000000)), ((19219/31250),(773339/1000000)), ((3087/5000),(760463/1000000)), ((1527/1600),1), ((75141/250000),(116041/250000)), ((232789/1000000),(16053/50000)), ((232953/250000),1)]
def cutGroup11 : List Cut := [⟨31,6,true,(71847/250000)⟩, ⟨26,3,true,(256387/500000)⟩, ⟨26,8,false,(773339/1000000)⟩, ⟨26,11,false,(116041/250000)⟩, ⟨32,6,false,(515401/1000000)⟩, ⟨27,9,true,(3087/5000)⟩, ⟨28,7,false,(373421/1000000)⟩, ⟨10,6,false,(420389/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨11,1,false,(47971/125000)⟩, ⟨11,6,true,(325789/1000000)⟩, ⟨12,8,true,(677887/1000000)⟩, ⟨13,3,true,(532651/1000000)⟩, ⟨13,9,false,(140899/200000)⟩, ⟨14,8,false,(740181/1000000)⟩, ⟨33,7,true,(251389/1000000)⟩, ⟨15,3,false,(664499/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmpppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state108, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmpppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state108, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hbox hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor16.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor16 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmpppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR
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
  exact coordinate_false p hbox hs hstate108


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpmpppmmm.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmpppmmmp
