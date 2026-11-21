module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmppm

/-! The scalar contradiction of the AB/EF route Rpmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmppmp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩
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
  have hf5 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (6,0,3) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (1,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (7,0,4) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb9 := (Bracket.fact (3,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb10 := (Bracket.fact (6,2,1) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,8,5) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb13 := (Bracket.fact (4,6,0) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb14 := (Bracket.fact (6,8,2) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,9,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,9,0) true) :: tb14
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
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 9) (W 0) := ⟨Bracket.read_sound (b := (2,9,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (9,0,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 9) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 6) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 9 0 true
            [(1,[0, 12]), (-1,[0, 1]), (1,[1, 13])] ((31657/55000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 2) (W 9) (W 0) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb21 := (Bracket.fact (2,9,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (9,3,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,1,6), false, (1765637509063/6902500000000)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,3,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,1,8), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,9), true, (19290539353/94909375000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (279/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (279/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,2,9), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,6) false (1765637509063/6902500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((1765637509063/6902500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (19290539353/94909375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-19290539353/94909375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,2,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 1 9 0 2 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (1,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,0,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 4 1 0 3 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 5 6 4 1 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 1 7 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 1 9 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,0,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C104

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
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
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel false (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [68, 60, 67, 64, 17], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 1, [69, 45, 66, 52, 18], ⟨areaIndex (2,3,9), true, (125347/1000000)⟩⟩, ⟨.polynomial 2, [70, 38, 1, 53, 15], ⟨areaIndex (2,3,1), true, (107401/1000000)⟩⟩, ⟨.polynomial 3, [67, 41, 66, 43, 17], ⟨areaIndex (3,5,8), true, (117951/1000000)⟩⟩, ⟨.polynomial 4, [68, 36, 3, 39, 10], ⟨areaIndex (0,3,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 5, [44, 32, 43, 34, 12], ⟨areaIndex (4,1,8), true, (22731/200000)⟩⟩, ⟨.polynomial 6, [53, 40, 52, 42, 16], ⟨areaIndex (5,1,7), true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [6, 31, 62, 43, 9], ⟨areaIndex (0,5,1), true, (21567/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,5,1), true, (21567/200000)⟩, ⟨areaIndex (5,1,7), true, (120173/1000000)⟩, ⟨areaIndex (4,1,8), true, (22731/200000)⟩, ⟨areaIndex (0,3,6), true, (107401/1000000)⟩, ⟨areaIndex (3,5,8), true, (117951/1000000)⟩, ⟨areaIndex (2,3,1), true, (107401/1000000)⟩, ⟨areaIndex (2,3,9), true, (125347/1000000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [6, 32, 50, 41, 10], ⟨areaIndex (2,5,9), true, (129707/1000000)⟩⟩, ⟨.polynomial 9, [30, 77, 50, 73, 0, 4, 20], ⟨areaIndex (2,5,6), true, (103799/1000000)⟩⟩, ⟨.polynomial 10, [46, 63, 42, 69, 45, 66, 22], ⟨areaIndex (5,1,6), true, (50573/250000)⟩⟩, ⟨.polynomial 11, [6, 56, 64, 62, 74, 1, 28], ⟨areaIndex (3,6,8), true, (61501/500000)⟩⟩, ⟨.polynomial 12, [48, 53, 36, 62, 45, 55, 14], ⟨areaIndex (2,5,6), true, (71839/500000)⟩⟩, ⟨.polynomial 13, [75, 48, 71, 53, 74, 49, 26], ⟨areaIndex (4,1,6), true, (14543/125000)⟩⟩, ⟨.polynomial 14, [76, 48, 40, 78, 71, 54, 20], ⟨areaIndex (0,4,7), true, (3019/31250)⟩⟩, ⟨.polynomial 15, [37, 14, 68, 51, 74, 47, 18], ⟨areaIndex (0,5,6), true, (174033/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,6), true, (174033/1000000)⟩, ⟨areaIndex (0,4,7), true, (3019/31250)⟩, ⟨areaIndex (4,1,6), true, (14543/125000)⟩, ⟨areaIndex (2,5,6), true, (71839/500000)⟩, ⟨areaIndex (3,6,8), true, (61501/500000)⟩, ⟨areaIndex (5,1,6), true, (50573/250000)⟩, ⟨areaIndex (2,5,6), true, (103799/1000000)⟩, ⟨areaIndex (2,5,9), true, (129707/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [3, 47, 38, 13, 61, 48, 22], ⟨areaIndex (2,6,8), true, (4381/40000)⟩⟩, ⟨.polynomial 17, [68, 43, 51, 65, 63, 56, 18], ⟨areaIndex (2,3,7), true, (18223/100000)⟩⟩, ⟨.polynomial 18, [53, 44, 41, 57, 52, 4, 19], ⟨areaIndex (3,6,7), true, (132453/1000000)⟩⟩, ⟨.polynomial 19, [55, 44, 50, 47, 15, 45, 19], ⟨areaIndex (3,4,7), true, (1511/12500)⟩⟩, ⟨.polynomial 20, [7, 75, 4, 62, 86, 44, 37], ⟨areaIndex (1,6,9), true, (102269/1000000)⟩⟩, ⟨.polynomial 21, [57, 75, 13, 2, 20, 44, 34], ⟨areaIndex (1,6,7), true, (101187/1000000)⟩⟩, ⟨.polynomial 22, [58, 75, 14, 10, 21, 44, 35], ⟨areaIndex (1,6,8), true, (122533/1000000)⟩⟩, ⟨.polynomial 23, [91, 44, 74, 75, 87, 64, 40], ⟨areaIndex (3,6,9), true, (71839/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,6,9), true, (71839/500000)⟩, ⟨areaIndex (1,6,8), true, (122533/1000000)⟩, ⟨areaIndex (1,6,7), true, (101187/1000000)⟩, ⟨areaIndex (1,6,9), true, (102269/1000000)⟩, ⟨areaIndex (3,4,7), true, (1511/12500)⟩, ⟨areaIndex (3,6,7), true, (132453/1000000)⟩, ⟨areaIndex (2,3,7), true, (18223/100000)⟩, ⟨areaIndex (2,6,8), true, (4381/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 8, 11], ⟨areaIndex (0,2,5), true, (410711/1000000)⟩⟩, ⟨.polynomial 25, [20, 79, 6], ⟨areaIndex (0,3,7), true, (166427/500000)⟩⟩, ⟨.polynomial 26, [21, 79, 14], ⟨areaIndex (0,3,8), true, (323403/1000000)⟩⟩, ⟨.polynomial 27, [9, 73, 61], ⟨areaIndex (2,3,5), true, (36823/100000)⟩⟩, ⟨.polynomial 28, [15, 71, 17], ⟨areaIndex (2,5,1), true, (43897/100000)⟩⟩, ⟨.polynomial 29, [72, 70, 8], ⟨areaIndex (2,1,9), true, (288269/1000000)⟩⟩, ⟨.polynomial 30, [62, 11, 8], ⟨areaIndex (3,1,7), true, (4083/12500)⟩⟩, ⟨.polynomial 31, [63, 19, 8], ⟨areaIndex (3,1,8), true, (67707/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,1,8), true, (67707/200000)⟩, ⟨areaIndex (3,1,7), true, (4083/12500)⟩, ⟨areaIndex (2,1,9), true, (288269/1000000)⟩, ⟨areaIndex (2,5,1), true, (43897/100000)⟩, ⟨areaIndex (2,3,5), true, (36823/100000)⟩, ⟨areaIndex (0,3,8), true, (323403/1000000)⟩, ⟨areaIndex (0,3,7), true, (166427/500000)⟩, ⟨areaIndex (0,2,5), true, (410711/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [60, 58, 25], ⟨areaIndex (4,5,1), true, (306173/1000000)⟩⟩, ⟨.polynomial 33, [26, 53, 51], ⟨areaIndex (5,1,8), true, (306173/1000000)⟩⟩, ⟨.polynomial 34, [8, 46], ⟨areaIndex (0,7,8), true, (18197/125000)⟩⟩, ⟨.polynomial 35, [7, 44], ⟨areaIndex (2,3,4), true, (119863/1000000)⟩⟩, ⟨.polynomial 36, [5, 39], ⟨areaIndex (1,7,8), true, (4253/40000)⟩⟩, ⟨.polynomial 37, [1], ⟨areaIndex (2,3,1), true, (119863/1000000)⟩⟩, ⟨.polynomial 38, [30], ⟨areaIndex (0,3,1), true, (21567/200000)⟩⟩, ⟨.polynomial 39, [6], ⟨areaIndex (3,4,1), false, (693827/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,4,1), false, (693827/1000000)⟩, ⟨areaIndex (0,3,1), true, (21567/200000)⟩, ⟨areaIndex (2,3,1), true, (119863/1000000)⟩, ⟨areaIndex (1,7,8), true, (4253/40000)⟩, ⟨areaIndex (2,3,4), true, (119863/1000000)⟩, ⟨areaIndex (0,7,8), true, (18197/125000)⟩, ⟨areaIndex (5,1,8), true, (306173/1000000)⟩, ⟨areaIndex (4,5,1), true, (306173/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [76], ⟨areaIndex (3,4,5), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [58, 28, 25, 107, 96, 11, 65], ⟨areaIndex (1,6,9), true, (142251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [57, 83, 94, 108, 106, 14, 75], ⟨areaIndex (3,5,6), true, (360471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [56, 0, 27, 38, 16, 39], ⟨areaIndex (3,6,8), true, (147457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [56, 0, 97, 39, 106, 83, 38], ⟨areaIndex (4,1,6), true, (150403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [57, 1, 98, 40, 30, 25, 70], ⟨areaIndex (4,6,7), true, (98429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [58, 2, 99, 41, 38, 82, 12], ⟨areaIndex (5,1,6), true, (239553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 3, 100, 42, 104, 16, 10], ⟨areaIndex (1,6,7), true, (33309/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,6,7), true, (33309/250000)⟩, ⟨areaIndex (5,1,6), true, (239553/1000000)⟩, ⟨areaIndex (4,6,7), true, (98429/1000000)⟩, ⟨areaIndex (4,1,6), true, (150403/1000000)⟩, ⟨areaIndex (3,6,8), true, (147457/1000000)⟩, ⟨areaIndex (3,5,6), true, (360471/1000000)⟩, ⟨areaIndex (1,6,9), true, (142251/1000000)⟩, ⟨areaIndex (3,4,5), false, (153/500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [58, 82, 94, 30, 19, 84], ⟨areaIndex (5,1,7), true, (13993/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [57, 7, 90, 92, 13, 88, 86], ⟨areaIndex (3,4,6), true, (36509/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [58, 8, 91, 93, 22, 86, 83], ⟨areaIndex (3,5,6), true, (184053/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [59, 9, 92, 94, 33, 20, 81], ⟨areaIndex (3,6,7), true, (152803/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [60, 10, 93, 95, 98, 3, 71], ⟨areaIndex (5,6,7), true, (50291/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 8, 85, 3, 12, 54], ⟨areaIndex (4,5,6), false, (219997/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [60, 7, 86, 3, 122, 29, 121], ⟨areaIndex (0,2,6), true, (12671/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [61, 8, 87, 4, 119, 16], ⟨areaIndex (0,3,6), true, (29731/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,3,6), true, (29731/250000)⟩, ⟨areaIndex (0,2,6), true, (12671/100000)⟩, ⟨areaIndex (4,5,6), false, (219997/500000)⟩, ⟨areaIndex (5,6,7), true, (50291/500000)⟩, ⟨areaIndex (3,6,7), true, (152803/1000000)⟩, ⟨areaIndex (3,5,6), true, (184053/500000)⟩, ⟨areaIndex (3,4,6), true, (36509/200000)⟩, ⟨areaIndex (5,1,7), true, (13993/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [62, 9, 88, 5, 69, 48], ⟨areaIndex (0,5,6), false, (3701/10000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [63, 10, 89, 6, 97, 96], ⟨areaIndex (3,4,6), true, (191349/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [64, 11, 90, 7, 64], ⟨areaIndex (3,5,6), false, (271971/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,8, false⟩, [65, 12, 91, 8, 55, 27], ⟨areaIndex (3,6,8), true, (154691/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [66, 13, 92, 9, 20, 27], ⟨areaIndex (4,1,6), false, (296333/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [67, 14, 93, 10, 99, 88, 55], ⟨areaIndex (4,6,8), true, (50837/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [68, 15, 94, 11, 68], ⟨areaIndex (5,1,6), false, (415389/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [69, 14, 32, 97, 101, 90, 57], ⟨areaIndex (4,7,8), true, (95191/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,7,8), true, (95191/1000000)⟩, ⟨areaIndex (5,1,6), false, (415389/1000000)⟩, ⟨areaIndex (4,6,8), true, (50837/500000)⟩, ⟨areaIndex (4,1,6), false, (296333/1000000)⟩, ⟨areaIndex (3,6,8), true, (154691/1000000)⟩, ⟨areaIndex (3,5,6), false, (271971/500000)⟩, ⟨areaIndex (3,4,6), true, (191349/1000000)⟩, ⟨areaIndex (0,5,6), false, (3701/10000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 11, 12, 98, 128, 48], ⟨areaIndex (0,5,7), true, (39521/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [6, 12, 13, 99, 26, 57, 123], ⟨areaIndex (0,1,7), true, (9991/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [7, 13, 14, 100, 72, 70], ⟨areaIndex (3,1,7), false, (76037/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 14, 15, 101, 103, 20], ⟨areaIndex (5,1,7), true, (169287/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,8, true⟩, [9, 15, 16, 102, 36, 68, 45], ⟨areaIndex (1,7,8), false, (228537/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [74, 88, 99, 103, 119, 56, 110], ⟨areaIndex (2,6,7), true, (99259/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [3, 22, 18, 102, 103, 94, 89], ⟨areaIndex (5,6,9), true, (133739/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [72, 3, 97, 99, 132, 55, 129], ⟨areaIndex (0,6,7), true, (26523/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,6,7), true, (26523/250000)⟩, ⟨areaIndex (5,6,9), true, (133739/1000000)⟩, ⟨areaIndex (2,6,7), true, (99259/1000000)⟩, ⟨areaIndex (1,7,8), false, (228537/500000)⟩, ⟨areaIndex (5,1,7), true, (169287/1000000)⟩, ⟨areaIndex (3,1,7), false, (76037/125000)⟩, ⟨areaIndex (0,1,7), true, (9991/100000)⟩, ⟨areaIndex (0,5,7), true, (39521/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [73, 4, 98, 100, 10, 94, 49], ⟨areaIndex (6,7,8), true, (26739/200000)⟩⟩, ⟨.polynomial 41, [18, 57, 60], ⟨areaIndex (0,2,5), true, (444421/1000000)⟩⟩, ⟨.polynomial 42, [19, 2, 4], ⟨areaIndex (0,2,7), true, (332061/1000000)⟩⟩, ⟨.polynomial 43, [20, 128, 58], ⟨areaIndex (0,2,8), true, (65847/200000)⟩⟩, ⟨.polynomial 44, [20, 137, 18], ⟨areaIndex (0,3,4), true, (403273/1000000)⟩⟩, ⟨.polynomial 45, [21, 5, 25], ⟨areaIndex (0,3,7), true, (377819/1000000)⟩⟩, ⟨.polynomial 46, [22, 131, 18], ⟨areaIndex (0,3,8), true, (73323/200000)⟩⟩, ⟨.polynomial 46, [91, 23, 132], ⟨areaIndex (3,6,8), false, (181829/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,6,8), false, (181829/500000)⟩, ⟨areaIndex (0,3,8), true, (73323/200000)⟩, ⟨areaIndex (0,3,7), true, (377819/1000000)⟩, ⟨areaIndex (0,3,4), true, (403273/1000000)⟩, ⟨areaIndex (0,2,8), true, (65847/200000)⟩, ⟨areaIndex (0,2,7), true, (332061/1000000)⟩, ⟨areaIndex (0,2,5), true, (444421/1000000)⟩, ⟨areaIndex (6,7,8), true, (26739/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [65, 15, 108], ⟨areaIndex (0,4,5), true, (86923/250000)⟩⟩, ⟨.polynomial 48, [16, 46, 101], ⟨areaIndex (0,5,8), true, (19833/50000)⟩⟩, ⟨.polynomial 49, [24, 114, 37], ⟨areaIndex (3,4,1), true, (6793/15625)⟩⟩, ⟨.polynomial 50, [32, 115, 36], ⟨areaIndex (3,5,1), true, (700659/1000000)⟩⟩, ⟨.polynomial 51, [116, 32, 36], ⟨areaIndex (3,1,7), true, (379039/1000000)⟩⟩, ⟨.polynomial 52, [117, 25, 62], ⟨areaIndex (3,1,8), true, (23139/62500)⟩⟩, ⟨.polynomial 53, [118, 62, 44], ⟨areaIndex (3,1,9), true, (378929/1000000)⟩⟩, ⟨.polynomial 54, [115, 113, 19], ⟨areaIndex (4,5,1), true, (355287/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,5,1), true, (355287/1000000)⟩, ⟨areaIndex (3,1,9), true, (378929/1000000)⟩, ⟨areaIndex (3,1,8), true, (23139/62500)⟩, ⟨areaIndex (3,1,7), true, (379039/1000000)⟩, ⟨areaIndex (3,5,1), true, (700659/1000000)⟩, ⟨areaIndex (3,4,1), true, (6793/15625)⟩, ⟨areaIndex (0,5,8), true, (19833/50000)⟩, ⟨areaIndex (0,4,5), true, (86923/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [116, 42, 35], ⟨areaIndex (4,5,6), true, (292011/1000000)⟩⟩, ⟨.polynomial 56, [36, 109, 16], ⟨areaIndex (5,6,8), true, (327277/1000000)⟩⟩, ⟨.polynomial 0, [158, 82, 157, 154, 107], ⟨areaIndex (0,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 57, [155, 144, 35, 9, 103], ⟨areaIndex (0,5,6), true, (194089/1000000)⟩⟩, ⟨.polynomial 58, [84, 145, 10, 150, 35], ⟨areaIndex (0,1,8), true, (126771/1000000)⟩⟩, ⟨.polynomial 59, [133, 7, 131, 9, 53], ⟨areaIndex (3,5,8), true, (79909/500000)⟩⟩, ⟨.polynomial 60, [17, 121, 13, 132, 53], ⟨areaIndex (0,4,8), true, (114117/500000)⟩⟩, ⟨.polynomial 5, [12, 122, 133, 7, 54], ⟨areaIndex (4,1,8), true, (240109/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,1,8), true, (240109/1000000)⟩, ⟨areaIndex (0,4,8), true, (114117/500000)⟩, ⟨areaIndex (3,5,8), true, (79909/500000)⟩, ⟨areaIndex (0,1,8), true, (126771/1000000)⟩, ⟨areaIndex (0,5,6), true, (194089/1000000)⟩, ⟨areaIndex (0,3,1), true, (108073/1000000)⟩, ⟨areaIndex (5,6,8), true, (327277/1000000)⟩, ⟨areaIndex (4,5,6), true, (292011/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [160, 43, 4, 130, 37], ⟨areaIndex (0,5,7), true, (161513/1000000)⟩⟩, ⟨.polynomial 62, [13, 124, 3, 9, 97], ⟨areaIndex (3,4,5), true, (29057/200000)⟩⟩, ⟨.polynomial 63, [14, 45, 132, 51, 39], ⟨areaIndex (5,1,7), true, (85259/500000)⟩⟩, ⟨.polynomial 7, [8, 123, 154, 15, 101], ⟨areaIndex (0,5,1), true, (109003/1000000)⟩⟩, ⟨.polynomial 64, [0, 55, 158, 12, 37], ⟨areaIndex (0,4,1), true, (119011/1000000)⟩⟩, ⟨.polynomial 65, [18, 125, 14, 13, 107], ⟨areaIndex (4,1,9), true, (12483/62500)⟩⟩, ⟨.polynomial 66, [16, 0, 15, 6, 62], ⟨areaIndex (1,8,9), true, (59427/250000)⟩⟩, ⟨.polynomial 67, [11, 135, 161, 52, 40], ⟨areaIndex (0,3,6), true, (125867/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,3,6), true, (125867/1000000)⟩, ⟨areaIndex (1,8,9), true, (59427/250000)⟩, ⟨areaIndex (4,1,9), true, (12483/62500)⟩, ⟨areaIndex (0,4,1), true, (119011/1000000)⟩, ⟨areaIndex (0,5,1), true, (109003/1000000)⟩, ⟨areaIndex (5,1,7), true, (85259/500000)⟩, ⟨areaIndex (3,4,5), true, (29057/200000)⟩, ⟨areaIndex (0,5,7), true, (161513/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [0, 14, 157, 53, 24], ⟨areaIndex (0,5,6), true, (51853/250000)⟩⟩, ⟨.polynomial 68, [1, 15, 158, 54, 48], ⟨areaIndex (3,6,8), true, (101901/500000)⟩⟩, ⟨.polynomial 69, [23, 159, 10, 2, 144, 164, 109], ⟨areaIndex (0,4,6), true, (114931/1000000)⟩⟩, ⟨.polynomial 70, [131, 3, 20, 2, 140, 165, 113], ⟨areaIndex (0,6,9), true, (132627/1000000)⟩⟩, ⟨.polynomial 71, [135, 30, 14, 93, 146, 11, 67], ⟨areaIndex (0,7,8), true, (214371/1000000)⟩⟩, ⟨.polynomial 72, [71, 162, 141, 33, 159, 16, 121], ⟨areaIndex (2,1,6), true, (46523/500000)⟩⟩, ⟨.polynomial 73, [12, 17, 22, 31, 26, 15, 70], ⟨areaIndex (0,5,8), true, (222379/500000)⟩⟩, ⟨.polynomial 10, [27, 164, 143, 0, 60, 18, 123], ⟨areaIndex (5,1,6), true, (133073/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (5,1,6), true, (133073/500000)⟩, ⟨areaIndex (0,5,8), true, (222379/500000)⟩, ⟨areaIndex (2,1,6), true, (46523/500000)⟩, ⟨areaIndex (0,7,8), true, (214371/1000000)⟩, ⟨areaIndex (0,6,9), true, (132627/1000000)⟩, ⟨areaIndex (0,4,6), true, (114931/1000000)⟩, ⟨areaIndex (3,6,8), true, (101901/500000)⟩, ⟨areaIndex (0,5,6), true, (51853/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 12, [28, 153, 136, 162, 145, 2, 114], ⟨areaIndex (2,5,6), true, (72297/500000)⟩⟩, ⟨.polynomial 14, [12, 147, 139, 177, 47, 15, 119], ⟨areaIndex (0,4,7), true, (12853/125000)⟩⟩, ⟨.polynomial 74, [172, 20, 167, 30, 21, 63, 127], ⟨areaIndex (1,6,8), true, (144541/1000000)⟩⟩, ⟨.polynomial 75, [34, 147, 26, 24, 8, 31, 75], ⟨areaIndex (0,5,6), true, (208151/1000000)⟩⟩, ⟨.polynomial 15, [26, 25, 169, 32, 5, 148, 59], ⟨areaIndex (3,1,8), true, (11981/31250)⟩⟩, ⟨.polynomial 76, [29, 11, 21, 66, 144, 149, 117], ⟨areaIndex (3,4,6), true, (100939/500000)⟩⟩, ⟨.polynomial 77, [14, 22, 12, 17, 171, 35, 130], ⟨areaIndex (4,1,6), true, (164891/1000000)⟩⟩, ⟨.polynomial 17, [91, 145, 153, 167, 165, 36, 120], ⟨areaIndex (2,3,7), true, (198317/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,7), true, (198317/1000000)⟩, ⟨areaIndex (4,1,6), true, (164891/1000000)⟩, ⟨areaIndex (3,4,6), true, (100939/500000)⟩, ⟨areaIndex (3,1,8), true, (11981/31250)⟩, ⟨areaIndex (0,5,6), true, (208151/1000000)⟩, ⟨areaIndex (1,6,8), true, (144541/1000000)⟩, ⟨areaIndex (0,4,7), true, (12853/125000)⟩, ⟨areaIndex (2,5,6), true, (72297/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 18, [69, 146, 67, 37, 154, 1, 121], ⟨areaIndex (3,6,7), true, (162091/1000000)⟩⟩, ⟨.polynomial 19, [37, 57, 4, 149, 27, 147, 121], ⟨areaIndex (3,4,7), true, (139653/1000000)⟩⟩, ⟨.polynomial 78, [148, 32, 58, 10, 26, 69, 68], ⟨areaIndex (1,7,8), true, (181643/1000000)⟩⟩, ⟨.polynomial 79, [27, 157, 6, 151, 161, 24, 83], ⟨areaIndex (5,7,8), true, (106429/1000000)⟩⟩, ⟨.polynomial 80, [192, 12, 96, 182, 50, 156, 137], ⟨areaIndex (2,1,6), true, (22893/200000)⟩⟩, ⟨.polynomial 81, [27, 10, 152, 157, 163, 13, 64], ⟨areaIndex (3,5,8), true, (183577/1000000)⟩⟩, ⟨.polynomial 82, [22, 3, 20, 60, 179, 41, 138], ⟨areaIndex (1,6,7), true, (6817/50000)⟩⟩, ⟨.polynomial 83, [154, 42, 1, 153, 165, 28, 58], ⟨areaIndex (3,4,5), true, (149169/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,4,5), true, (149169/1000000)⟩, ⟨areaIndex (1,6,7), true, (6817/50000)⟩, ⟨areaIndex (3,5,8), true, (183577/1000000)⟩, ⟨areaIndex (2,1,6), true, (22893/200000)⟩, ⟨areaIndex (5,7,8), true, (106429/1000000)⟩, ⟨areaIndex (1,7,8), true, (181643/1000000)⟩, ⟨areaIndex (3,4,7), true, (139653/1000000)⟩, ⟨areaIndex (3,6,7), true, (162091/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [155, 43, 2, 154, 166, 29, 87], ⟨areaIndex (1,7,8), true, (44563/200000)⟩⟩, ⟨.polynomial 84, [25, 26, 23, 184, 182, 42, 141], ⟨areaIndex (1,6,9), true, (18267/125000)⟩⟩, ⟨.polynomial 23, [198, 59, 102, 22, 194, 171, 147], ⟨areaIndex (3,6,9), true, (182343/1000000)⟩⟩, ⟨.polynomial 85, [27, 24, 13], ⟨areaIndex (0,3,4), true, (110669/250000)⟩⟩, ⟨.polynomial 86, [28, 16, 81], ⟨areaIndex (0,3,5), true, (175531/250000)⟩⟩, ⟨.polynomial 25, [29, 61, 12], ⟨areaIndex (0,3,7), true, (7881/20000)⟩⟩, ⟨.polynomial 26, [30, 187, 28], ⟨areaIndex (0,3,8), true, (422669/1000000)⟩⟩, ⟨.polynomial 87, [38, 26, 11], ⟨areaIndex (0,5,8), true, (482313/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,5,8), true, (482313/1000000)⟩, ⟨areaIndex (0,3,8), true, (422669/1000000)⟩, ⟨areaIndex (0,3,7), true, (7881/20000)⟩, ⟨areaIndex (0,3,5), true, (175531/250000)⟩, ⟨areaIndex (0,3,4), true, (110669/250000)⟩, ⟨areaIndex (3,6,9), true, (182343/1000000)⟩, ⟨areaIndex (1,6,9), true, (18267/125000)⟩, ⟨areaIndex (1,7,8), true, (44563/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [16, 182, 170], ⟨areaIndex (2,3,5), true, (384317/1000000)⟩⟩, ⟨.polynomial 88, [19, 169, 18], ⟨areaIndex (3,4,1), true, (459769/1000000)⟩⟩, ⟨.polynomial 89, [87, 170, 26], ⟨areaIndex (3,5,1), true, (181813/250000)⟩⟩, ⟨.polynomial 30, [171, 18, 12], ⟨areaIndex (3,1,7), true, (391431/1000000)⟩⟩, ⟨.polynomial 90, [172, 9, 10], ⟨areaIndex (3,1,9), true, (421479/1000000)⟩⟩, ⟨.polynomial 32, [169, 167, 42], ⟨areaIndex (4,5,1), true, (178259/500000)⟩⟩, ⟨.polynomial 33, [43, 18, 13], ⟨areaIndex (5,1,8), true, (249881/500000)⟩⟩, ⟨.polynomial 91, [92, 89], ⟨areaIndex (3,4,6), true, (104891/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,4,6), true, (104891/500000)⟩, ⟨areaIndex (5,1,8), true, (249881/500000)⟩, ⟨areaIndex (4,5,1), true, (178259/500000)⟩, ⟨areaIndex (3,1,9), true, (421479/1000000)⟩, ⟨areaIndex (3,1,7), true, (391431/1000000)⟩, ⟨areaIndex (3,5,1), true, (181813/250000)⟩, ⟨areaIndex (3,4,1), true, (459769/1000000)⟩, ⟨areaIndex (2,3,5), true, (384317/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [44], ⟨areaIndex (0,3,1), true, (109003/1000000)⟩⟩, ⟨.polynomial 39, [3], ⟨areaIndex (3,4,1), false, (321741/500000)⟩⟩, ⟨.polynomial 40, [18], ⟨areaIndex (3,5,1), false, (850831/1000000)⟩⟩, ⟨.polynomial 40, [8], ⟨areaIndex (3,4,5), false, (68187/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [163, 189, 40, 93, 15, 11, 181], ⟨areaIndex (3,5,6), true, (371633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [162, 0, 33, 45, 14, 23], ⟨areaIndex (3,6,8), true, (205573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [163, 184, 53, 16, 55, 188, 177], ⟨areaIndex (4,7,8), true, (26837/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [163, 1, 204, 47, 19, 56], ⟨areaIndex (0,4,6), true, (24287/200000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,6), true, (24287/200000)⟩, ⟨areaIndex (4,7,8), true, (26837/250000)⟩, ⟨areaIndex (3,6,8), true, (205573/1000000)⟩, ⟨areaIndex (3,5,6), true, (371633/1000000)⟩, ⟨areaIndex (3,4,5), false, (68187/250000)⟩, ⟨areaIndex (3,5,1), false, (850831/1000000)⟩, ⟨areaIndex (3,4,1), false, (321741/500000)⟩, ⟨areaIndex (0,3,1), true, (109003/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [164, 2, 205, 48, 19, 16], ⟨areaIndex (0,5,6), true, (218917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,8, true⟩, [165, 3, 206, 49, 169, 202], ⟨areaIndex (2,6,8), false, (341689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [166, 4, 207, 50, 53, 16, 58], ⟨areaIndex (4,1,6), true, (4011/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [167, 5, 208, 51, 41, 33, 4], ⟨areaIndex (4,6,7), true, (109763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [168, 6, 209, 52, 56, 17, 13], ⟨areaIndex (5,1,6), true, (294347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [169, 7, 210, 53, 91, 17, 28], ⟨areaIndex (1,6,7), true, (173889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [170, 8, 211, 54, 213, 17, 55], ⟨areaIndex (1,6,9), true, (88859/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [167, 0, 200, 34, 22, 20, 192], ⟨areaIndex (3,5,6), true, (47993/125000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,5,6), true, (47993/125000)⟩, ⟨areaIndex (1,6,9), true, (88859/500000)⟩, ⟨areaIndex (1,6,7), true, (173889/1000000)⟩, ⟨areaIndex (5,1,6), true, (294347/1000000)⟩, ⟨areaIndex (4,6,7), true, (109763/1000000)⟩, ⟨areaIndex (4,1,6), true, (4011/20000)⟩, ⟨areaIndex (2,6,8), false, (341689/1000000)⟩, ⟨areaIndex (0,5,6), true, (218917/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [168, 1, 201, 35, 40, 20, 190], ⟨areaIndex (3,6,7), true, (173737/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [169, 2, 202, 36, 207, 62, 180], ⟨areaIndex (5,6,7), true, (4221/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 7, 194, 18, 16], ⟨areaIndex (3,4,6), false, (87483/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [17, 8, 195, 19, 35, 16], ⟨areaIndex (3,5,6), false, (110283/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [17, 7, 196, 4, 31, 19], ⟨areaIndex (0,3,6), true, (62967/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [18, 8, 197, 5, 178, 65], ⟨areaIndex (0,5,6), false, (41997/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [19, 9, 198, 6, 38, 28], ⟨areaIndex (3,4,6), true, (223779/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [20, 10, 199, 7, 20], ⟨areaIndex (3,1,6), false, (8627/50000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,1,6), false, (8627/50000)⟩, ⟨areaIndex (3,4,6), true, (223779/1000000)⟩, ⟨areaIndex (0,5,6), false, (41997/125000)⟩, ⟨areaIndex (0,3,6), true, (62967/500000)⟩, ⟨areaIndex (3,5,6), false, (110283/250000)⟩, ⟨areaIndex (3,4,6), false, (87483/250000)⟩, ⟨areaIndex (5,6,7), true, (4221/40000)⟩, ⟨areaIndex (3,6,7), true, (173737/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [21, 11, 200, 8, 22, 26], ⟨areaIndex (4,1,6), false, (243801/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [22, 12, 201, 9, 22], ⟨areaIndex (5,1,6), false, (373887/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,6, true⟩, [6, 8, 9, 204, 5, 4], ⟨areaIndex (0,6,7), false, (3093/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,4, true⟩, [7, 9, 10, 205, 23, 8], ⟨areaIndex (3,4,7), false, (9433/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,5, true⟩, [8, 10, 11, 206, 8], ⟨areaIndex (3,5,7), false, (16187/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [9, 11, 12, 207, 26, 5], ⟨areaIndex (3,1,7), false, (504303/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [10, 12, 13, 208, 46, 85], ⟨areaIndex (4,5,7), true, (19449/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 17, 14, 207, 243, 242, 100], ⟨areaIndex (0,2,6), true, (27417/200000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,2,6), true, (27417/200000)⟩, ⟨areaIndex (4,5,7), true, (19449/200000)⟩, ⟨areaIndex (3,1,7), false, (504303/1000000)⟩, ⟨areaIndex (3,5,7), false, (16187/100000)⟩, ⟨areaIndex (3,4,7), false, (9433/40000)⟩, ⟨areaIndex (0,6,7), false, (3093/20000)⟩, ⟨areaIndex (5,1,6), false, (373887/1000000)⟩, ⟨areaIndex (4,1,6), false, (243801/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, true⟩, [2, 18, 15, 208, 30, 4], ⟨areaIndex (3,4,6), false, (173213/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [3, 19, 16, 209, 30, 4], ⟨areaIndex (3,5,6), false, (430403/1000000)⟩⟩, ⟨.polynomial 44, [13, 26, 11], ⟨areaIndex (0,3,4), true, (117787/250000)⟩⟩, ⟨.polynomial 92, [14, 26, 19], ⟨areaIndex (0,3,5), true, (145759/200000)⟩⟩, ⟨.polynomial 46, [192, 15, 233], ⟨areaIndex (3,6,8), false, (44581/125000)⟩⟩, ⟨.polynomial 49, [14, 213, 26], ⟨areaIndex (3,4,1), true, (517329/1000000)⟩⟩, ⟨.polynomial 50, [22, 214, 25], ⟨areaIndex (3,5,1), true, (771291/1000000)⟩⟩, ⟨.polynomial 55, [8, 27, 21], ⟨areaIndex (4,5,6), true, (312533/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,5,6), true, (312533/1000000)⟩, ⟨areaIndex (3,5,1), true, (771291/1000000)⟩, ⟨areaIndex (3,4,1), true, (517329/1000000)⟩, ⟨areaIndex (3,6,8), false, (44581/125000)⟩, ⟨areaIndex (0,3,5), true, (145759/200000)⟩, ⟨areaIndex (0,3,4), true, (117787/250000)⟩, ⟨areaIndex (3,5,6), false, (430403/1000000)⟩, ⟨areaIndex (3,4,6), false, (173213/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [252, 84, 251, 4, 201], ⟨areaIndex (0,3,1), true, (2823/25000)⟩⟩, ⟨.polynomial 93, [6, 238, 20, 90, 197], ⟨areaIndex (0,4,6), true, (63031/500000)⟩⟩, ⟨.polynomial 4, [6, 218, 1, 26, 39], ⟨areaIndex (0,3,6), true, (16327/125000)⟩⟩, ⟨.polynomial 94, [59, 219, 5, 27, 40], ⟨areaIndex (3,4,6), true, (249753/1000000)⟩⟩, ⟨.polynomial 95, [0, 215, 226, 4, 40], ⟨areaIndex (4,6,8), true, (47931/250000)⟩⟩, ⟨.polynomial 63, [6, 27, 223, 32, 11], ⟨areaIndex (5,1,7), true, (7897/31250)⟩⟩, ⟨.polynomial 96, [7, 32, 222, 0, 16], ⟨areaIndex (5,1,6), true, (312551/1000000)⟩⟩, ⟨.polynomial 97, [15, 7, 5, 78, 25], ⟨areaIndex (2,4,6), true, (181773/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,6), true, (181773/1000000)⟩, ⟨areaIndex (5,1,6), true, (312551/1000000)⟩, ⟨areaIndex (5,1,7), true, (7897/31250)⟩, ⟨areaIndex (4,6,8), true, (47931/250000)⟩, ⟨areaIndex (3,4,6), true, (249753/1000000)⟩, ⟨areaIndex (0,3,6), true, (16327/125000)⟩, ⟨areaIndex (0,4,6), true, (63031/500000)⟩, ⟨areaIndex (0,3,1), true, (2823/25000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 98, [16, 3, 245, 0, 38], ⟨areaIndex (0,4,6), true, (126393/1000000)⟩⟩, ⟨.polynomial 99, [6, 9, 0, 33, 16], ⟨areaIndex (0,5,6), true, (128959/500000)⟩⟩, ⟨.polynomial 99, [7, 10, 1, 34, 28], ⟨areaIndex (3,4,6), true, (13297/50000)⟩⟩, ⟨.polynomial 100, [2, 227, 253, 0, 26], ⟨areaIndex (0,3,6), true, (74829/500000)⟩⟩, ⟨.polynomial 101, [0, 7, 249, 1, 15], ⟨areaIndex (0,4,6), true, (74899/500000)⟩⟩, ⟨.polynomial 67, [3, 229, 255, 37, 27], ⟨areaIndex (0,3,6), true, (31931/200000)⟩⟩, ⟨.polynomial 68, [32, 17, 251, 38, 0], ⟨areaIndex (5,6,8), false, (131719/250000)⟩⟩, ⟨.polynomial 102, [2, 8, 257, 15, 30], ⟨areaIndex (0,5,6), true, (155629/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,5,6), true, (155629/500000)⟩, ⟨areaIndex (5,6,8), false, (131719/250000)⟩, ⟨areaIndex (0,3,6), true, (31931/200000)⟩, ⟨areaIndex (0,4,6), true, (74899/500000)⟩, ⟨areaIndex (0,3,6), true, (74829/500000)⟩, ⟨areaIndex (3,4,6), true, (13297/50000)⟩, ⟨areaIndex (0,5,6), true, (128959/500000)⟩, ⟨areaIndex (0,4,6), true, (126393/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 102, [34, 31, 258, 16, 9], ⟨areaIndex (0,4,6), false, (169079/1000000)⟩⟩, ⟨.polynomial 103, [4, 39, 1, 45, 30], ⟨areaIndex (4,5,6), true, (323129/1000000)⟩⟩, ⟨.polynomial 104, [2, 13, 255, 0, 3], ⟨areaIndex (0,4,6), true, (170299/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,6), true, (170299/1000000)⟩, ⟨areaIndex (4,5,6), true, (323129/1000000)⟩, ⟨areaIndex (0,4,6), false, (169079/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ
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
  exact false_of_endpoints (index := areaIndex (0,4,6))
    (l := 0) (u := 2) (low := (170299/1000000)) (high := (169079/1000000))
    hstate25 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmppmp
