module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmppm

/-! The scalar contradiction of the AB/EF route Rpmppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmppmmmp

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

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf10 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb11 := (Bracket.fact (7,2,5) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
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
  have hf19 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (7,9,2) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (7,9,3) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (1,8,9), false, (69/100)⟩, ⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,8,9), false, (69/100)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,8), false, (31657/55000)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (5,8,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (279/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (279/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,7), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (93/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,9), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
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
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 3 8 0 2 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 1 9 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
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
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨2,3,4,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 6 8 0 2 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 6 9 0 2 3 4
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,2,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,2,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,5,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,0,4,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,0,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 2 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 2 9 0 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.six 2 9 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 4 7 2 1 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.six 4 7 3 1 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 5 7 0 3 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 5 7 3 1 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.six 6 8 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.six 0 8 2 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.six 3 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.six 1 6 0 2 3 8
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.six 2 9 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C105

namespace C106
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C106

namespace C107
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨0,2,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨2,0,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,0,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,3,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C119

namespace C120
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C120

namespace C121
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C121

namespace C122
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C122

namespace C123
def rel : Relation := Relation.six 2 8 3 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C123

namespace C124
def rel : Relation := Relation.six 4 7 0 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C124

namespace C125
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C125

namespace C126
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C126

namespace C127
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C127

namespace C128
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C128

namespace C129
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C129

namespace C130
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C130

namespace C131
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨4,3,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨5,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨1,0,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨1,3,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨6,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨6,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨8,0,2,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨8,0,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C157

namespace C158
def rel : Relation := Relation.six 0 5 4 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C158

namespace C159
def rel : Relation := Relation.six 0 8 2 3 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C159

namespace C160
def rel : Relation := Relation.six 0 8 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C160

namespace C161
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C161

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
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
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel false (by decide) (by decide +kernel),
    equation_clause hs C106.rel false (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel true (by decide) (by decide +kernel),
    equation_clause hs C109.rel false (by decide) (by decide +kernel),
    equation_clause hs C110.rel false (by decide) (by decide +kernel),
    equation_clause hs C111.rel true (by decide) (by decide +kernel),
    equation_clause hs C112.rel false (by decide) (by decide +kernel),
    equation_clause hs C113.rel true (by decide) (by decide +kernel),
    equation_clause hs C114.rel false (by decide) (by decide +kernel),
    equation_clause hs C115.rel false (by decide) (by decide +kernel),
    equation_clause hs C116.rel true (by decide) (by decide +kernel),
    equation_clause hs C117.rel false (by decide) (by decide +kernel),
    equation_clause hs C118.rel true (by decide) (by decide +kernel),
    equation_clause hs C119.rel false (by decide) (by decide +kernel),
    equation_clause hs C120.rel false (by decide) (by decide +kernel),
    equation_clause hs C121.rel false (by decide) (by decide +kernel),
    equation_clause hs C122.rel false (by decide) (by decide +kernel),
    equation_clause hs C123.rel true (by decide) (by decide +kernel),
    equation_clause hs C124.rel false (by decide) (by decide +kernel),
    equation_clause hs C125.rel true (by decide) (by decide +kernel),
    equation_clause hs C126.rel true (by decide) (by decide +kernel),
    equation_clause hs C127.rel true (by decide) (by decide +kernel),
    equation_clause hs C128.rel true (by decide) (by decide +kernel),
    equation_clause hs C129.rel false (by decide) (by decide +kernel),
    equation_clause hs C130.rel false (by decide) (by decide +kernel),
    equation_clause hs C131.rel true (by decide) (by decide +kernel),
    equation_clause hs C132.rel true (by decide) (by decide +kernel),
    equation_clause hs C133.rel false (by decide) (by decide +kernel),
    equation_clause hs C134.rel true (by decide) (by decide +kernel),
    equation_clause hs C135.rel true (by decide) (by decide +kernel),
    equation_clause hs C136.rel false (by decide) (by decide +kernel),
    equation_clause hs C137.rel true (by decide) (by decide +kernel),
    equation_clause hs C138.rel true (by decide) (by decide +kernel),
    equation_clause hs C139.rel false (by decide) (by decide +kernel),
    equation_clause hs C140.rel false (by decide) (by decide +kernel),
    equation_clause hs C141.rel true (by decide) (by decide +kernel),
    equation_clause hs C142.rel false (by decide) (by decide +kernel),
    equation_clause hs C143.rel false (by decide) (by decide +kernel),
    equation_clause hs C144.rel true (by decide) (by decide +kernel),
    equation_clause hs C145.rel true (by decide) (by decide +kernel),
    equation_clause hs C146.rel true (by decide) (by decide +kernel),
    equation_clause hs C147.rel false (by decide) (by decide +kernel),
    equation_clause hs C148.rel false (by decide) (by decide +kernel),
    equation_clause hs C149.rel true (by decide) (by decide +kernel),
    equation_clause hs C150.rel false (by decide) (by decide +kernel),
    equation_clause hs C151.rel false (by decide) (by decide +kernel),
    equation_clause hs C152.rel false (by decide) (by decide +kernel),
    equation_clause hs C153.rel true (by decide) (by decide +kernel),
    equation_clause hs C154.rel true (by decide) (by decide +kernel),
    equation_clause hs C155.rel true (by decide) (by decide +kernel),
    equation_clause hs C156.rel true (by decide) (by decide +kernel),
    equation_clause hs C157.rel false (by decide) (by decide +kernel),
    equation_clause hs C158.rel false (by decide) (by decide +kernel),
    equation_clause hs C159.rel true (by decide) (by decide +kernel),
    equation_clause hs C160.rel false (by decide) (by decide +kernel),
    equation_clause hs C161.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 75, 61], ⟨areaIndex (3,6,8), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [11, 49, 45], ⟨areaIndex (1,6,9), false, (194791/500000)⟩⟩, ⟨.polynomial 2, [11, 40, 34], ⟨areaIndex (3,4,7), false, (194791/500000)⟩⟩, ⟨.polynomial 3, [10, 41, 24], ⟨areaIndex (3,7,8), false, (194791/500000)⟩⟩, ⟨.polynomial 4, [7, 36, 33], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 5, [7, 34, 30], ⟨areaIndex (1,7,9), false, (194791/500000)⟩⟩, ⟨.polynomial 6, [86, 43, 83, 62, 19], ⟨areaIndex (2,3,5), true, (22731/200000)⟩⟩, ⟨.polynomial 7, [61, 36, 60, 39, 10], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (2,3,5), true, (22731/200000)⟩, ⟨areaIndex (1,7,9), false, (194791/500000)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩, ⟨areaIndex (3,7,8), false, (194791/500000)⟩, ⟨areaIndex (3,4,7), false, (194791/500000)⟩, ⟨areaIndex (1,6,9), false, (194791/500000)⟩, ⟨areaIndex (3,6,8), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [51, 37, 50, 40, 11], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 9, [51, 35, 50, 38, 6], ⟨areaIndex (4,1,8), true, (30879/250000)⟩⟩, ⟨.polynomial 10, [87, 42, 82, 48, 19], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩, ⟨.polynomial 11, [50, 43, 49, 44, 20], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 12, [51, 32, 50, 35, 7], ⟨areaIndex (3,5,9), true, (30879/250000)⟩⟩, ⟨.polynomial 13, [92, 41, 75, 66, 23], ⟨areaIndex (0,4,1), true, (22731/200000)⟩⟩, ⟨.polynomial 14, [53, 75, 38, 89, 51, 79, 20], ⟨areaIndex (0,5,6), true, (33103/250000)⟩⟩, ⟨.polynomial 15, [57, 59, 43, 72, 55, 63, 20], ⟨areaIndex (2,4,6), true, (33103/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,4,6), true, (33103/250000)⟩, ⟨areaIndex (0,5,6), true, (33103/250000)⟩, ⟨areaIndex (0,4,1), true, (22731/200000)⟩, ⟨areaIndex (3,5,9), true, (30879/250000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (0,5,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,8), true, (30879/250000)⟩, ⟨areaIndex (3,4,7), true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 53, 42, 93, 85, 54, 25], ⟨areaIndex (0,7,8), true, (128681/1000000)⟩⟩, ⟨.polynomial 17, [87, 4, 42, 94, 85, 55, 26], ⟨areaIndex (0,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 18, [47, 55, 44, 57, 8, 56, 27], ⟨areaIndex (1,7,8), true, (33403/250000)⟩⟩, ⟨.polynomial 19, [48, 6, 44, 58, 47, 57, 28], ⟨areaIndex (1,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 20, [71, 94, 5, 76, 98, 57, 36], ⟨areaIndex (3,6,8), true, (18611/200000)⟩⟩, ⟨.polynomial 21, [71, 49, 41, 74, 70, 50, 24], ⟨areaIndex (2,7,9), true, (128681/1000000)⟩⟩, ⟨.polynomial 22, [60, 12, 43, 64, 59, 51, 25], ⟨areaIndex (3,7,8), true, (33403/250000)⟩⟩, ⟨.polynomial 23, [61, 51, 43, 65, 10, 52, 26], ⟨areaIndex (3,7,9), true, (33403/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,7,9), true, (33403/250000)⟩, ⟨areaIndex (3,7,8), true, (33403/250000)⟩, ⟨areaIndex (2,7,9), true, (128681/1000000)⟩, ⟨areaIndex (3,6,8), true, (18611/200000)⟩, ⟨areaIndex (1,7,9), true, (33403/250000)⟩, ⟨areaIndex (1,7,8), true, (33403/250000)⟩, ⟨areaIndex (0,7,9), true, (33403/250000)⟩, ⟨areaIndex (0,7,8), true, (128681/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [8, 86, 95, 70, 102, 52, 41], ⟨areaIndex (1,6,9), true, (18611/200000)⟩⟩, ⟨.polynomial 25, [103, 96, 9], ⟨areaIndex (0,2,4), true, (79603/250000)⟩⟩, ⟨.polynomial 26, [101, 87, 5], ⟨areaIndex (0,3,8), true, (55811/200000)⟩⟩, ⟨.polynomial 27, [97, 9, 52], ⟨areaIndex (0,4,9), true, (79903/250000)⟩⟩, ⟨.polynomial 28, [17, 11, 49], ⟨areaIndex (0,5,8), true, (41917/125000)⟩⟩, ⟨.polynomial 29, [21, 7, 54], ⟨areaIndex (2,4,9), true, (41917/125000)⟩⟩, ⟨.polynomial 30, [78, 74, 5], ⟨areaIndex (2,1,9), true, (55811/200000)⟩⟩, ⟨.polynomial 31, [22, 69, 63], ⟨areaIndex (3,4,5), true, (59931/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,5), true, (59931/200000)⟩, ⟨areaIndex (2,1,9), true, (55811/200000)⟩, ⟨areaIndex (2,4,9), true, (41917/125000)⟩, ⟨areaIndex (0,5,8), true, (41917/125000)⟩, ⟨areaIndex (0,4,9), true, (79903/250000)⟩, ⟨areaIndex (0,3,8), true, (55811/200000)⟩, ⟨areaIndex (0,2,4), true, (79603/250000)⟩, ⟨areaIndex (1,6,9), true, (18611/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [23, 8, 57], ⟨areaIndex (3,4,9), true, (340267/1000000)⟩⟩, ⟨.polynomial 33, [71, 10, 54], ⟨areaIndex (3,5,8), true, (79903/250000)⟩⟩, ⟨.polynomial 34, [70, 13, 52], ⟨areaIndex (3,1,8), true, (55811/200000)⟩⟩, ⟨.polynomial 35, [71, 69, 10], ⟨areaIndex (3,1,9), true, (55811/200000)⟩⟩, ⟨.polynomial 36, [68, 65, 24], ⟨areaIndex (4,5,1), true, (59931/200000)⟩⟩, ⟨.polynomial 37, [66, 62, 17], ⟨areaIndex (4,1,9), true, (79903/250000)⟩⟩, ⟨.polynomial 38, [26, 59, 19], ⟨areaIndex (5,1,8), true, (340267/1000000)⟩⟩, ⟨.polynomial 39, [2], ⟨areaIndex (3,4,1), false, (140069/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,4,1), false, (140069/200000)⟩, ⟨areaIndex (5,1,8), true, (340267/1000000)⟩, ⟨areaIndex (4,1,9), true, (79903/250000)⟩, ⟨areaIndex (4,5,1), true, (59931/200000)⟩, ⟨areaIndex (3,1,9), true, (55811/200000)⟩, ⟨areaIndex (3,1,8), true, (55811/200000)⟩, ⟨areaIndex (3,5,8), true, (79903/250000)⟩, ⟨areaIndex (3,4,9), true, (340267/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [8], ⟨areaIndex (3,5,1), false, (140069/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [58, 25, 112, 119, 103, 10, 3], ⟨areaIndex (1,6,9), true, (7431/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [58, 93, 27, 120, 15, 98, 8], ⟨areaIndex (3,6,8), true, (7431/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 88, 104, 121, 29, 96, 33], ⟨areaIndex (4,1,6), true, (8273/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 89, 105, 122, 114, 36, 70], ⟨areaIndex (4,6,7), true, (96337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [60, 90, 106, 123, 109, 92, 26], ⟨areaIndex (1,6,7), true, (64807/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [60, 90, 106, 124, 123, 39, 33], ⟨areaIndex (3,5,6), true, (8273/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,4, true⟩, [60, 4, 108, 122, 64, 106, 99], ⟨areaIndex (2,4,6), false, (436973/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,4,6), false, (436973/1000000)⟩, ⟨areaIndex (3,5,6), true, (8273/50000)⟩, ⟨areaIndex (1,6,7), true, (64807/500000)⟩, ⟨areaIndex (4,6,7), true, (96337/1000000)⟩, ⟨areaIndex (4,1,6), true, (8273/50000)⟩, ⟨areaIndex (3,6,8), true, (7431/50000)⟩, ⟨areaIndex (1,6,9), true, (7431/50000)⟩, ⟨areaIndex (3,5,1), false, (140069/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [61, 5, 109, 123, 115, 87, 9], ⟨areaIndex (5,1,6), true, (186501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [62, 6, 110, 124, 115, 36, 68], ⟨areaIndex (5,6,9), true, (9793/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [62, 82, 39, 120, 23, 91, 16], ⟨areaIndex (3,7,8), true, (7431/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [62, 72, 34, 40, 131, 44, 107], ⟨areaIndex (2,3,7), true, (3001/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,5, false⟩, [62, 10, 96, 100, 68, 119, 118], ⟨areaIndex (0,5,6), false, (436973/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [63, 11, 97, 101, 112, 95, 20], ⟨areaIndex (3,4,6), true, (186501/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [64, 12, 98, 102, 2, 89, 30], ⟨areaIndex (3,6,7), true, (131667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [64, 87, 93, 46, 128, 27, 121], ⟨areaIndex (0,7,9), true, (39917/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,7,9), true, (39917/250000)⟩, ⟨areaIndex (3,6,7), true, (131667/1000000)⟩, ⟨areaIndex (3,4,6), true, (186501/1000000)⟩, ⟨areaIndex (0,5,6), false, (436973/1000000)⟩, ⟨areaIndex (2,3,7), true, (3001/31250)⟩, ⟨areaIndex (3,7,8), true, (7431/50000)⟩, ⟨areaIndex (5,6,9), true, (9793/100000)⟩, ⟨areaIndex (5,1,6), true, (186501/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [65, 88, 94, 47, 111, 26, 105], ⟨areaIndex (2,7,9), true, (26431/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [66, 89, 95, 48, 21, 19, 80], ⟨areaIndex (1,7,9), true, (39919/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [67, 90, 96, 49, 92, 85, 8], ⟨areaIndex (6,7,9), true, (62013/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 15, 95, 5, 139, 33, 138], ⟨areaIndex (0,2,6), true, (30733/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [20, 16, 96, 6, 69, 63], ⟨areaIndex (4,5,6), false, (9983/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [21, 17, 97, 7, 48, 91, 84], ⟨areaIndex (5,6,9), true, (100209/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [21, 13, 98, 15, 103, 93, 52], ⟨areaIndex (4,6,8), true, (100209/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [70, 84, 12, 101, 140, 34], ⟨areaIndex (0,5,7), true, (122757/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,5,7), true, (122757/1000000)⟩, ⟨areaIndex (4,6,8), true, (100209/1000000)⟩, ⟨areaIndex (5,6,9), true, (100209/1000000)⟩, ⟨areaIndex (4,5,6), false, (9983/20000)⟩, ⟨areaIndex (0,2,6), true, (30733/250000)⟩, ⟨areaIndex (6,7,9), true, (62013/500000)⟩, ⟨areaIndex (1,7,9), true, (39919/250000)⟩, ⟨areaIndex (2,7,9), true, (26431/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [71, 85, 13, 102, 73, 105], ⟨areaIndex (3,4,7), false, (93639/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [72, 86, 14, 103, 104, 26], ⟨areaIndex (5,1,7), true, (61777/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [71, 24, 100, 102, 104, 0, 86], ⟨areaIndex (5,6,7), true, (48559/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [70, 1, 96, 99, 136, 38, 130], ⟨areaIndex (0,7,8), true, (26431/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [71, 2, 97, 100, 109, 34, 33], ⟨areaIndex (3,7,8), true, (39919/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [72, 3, 98, 101, 6, 91, 87], ⟨areaIndex (6,7,8), true, (623/5000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [9, 3, 25, 102, 56, 137, 135], ⟨areaIndex (0,1,7), true, (48509/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [73, 13, 96, 100, 124, 41], ⟨areaIndex (2,4,7), true, (122757/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,4,7), true, (122757/1000000)⟩, ⟨areaIndex (0,1,7), true, (48509/500000)⟩, ⟨areaIndex (6,7,8), true, (623/5000)⟩, ⟨areaIndex (3,7,8), true, (39919/250000)⟩, ⟨areaIndex (0,7,8), true, (26431/200000)⟩, ⟨areaIndex (5,6,7), true, (48559/500000)⟩, ⟨areaIndex (5,1,7), true, (61777/500000)⟩, ⟨areaIndex (3,4,7), false, (93639/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [74, 14, 97, 101, 114, 39], ⟨areaIndex (3,4,7), true, (61777/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [75, 15, 98, 102, 76, 96], ⟨areaIndex (5,1,7), false, (93639/250000)⟩⟩, ⟨.polynomial 41, [149, 145, 20], ⟨areaIndex (0,3,4), true, (372501/1000000)⟩⟩, ⟨.polynomial 0, [150, 136, 32], ⟨areaIndex (0,3,8), true, (16731/50000)⟩⟩, ⟨.polynomial 42, [146, 20, 101], ⟨areaIndex (0,4,9), true, (86417/250000)⟩⟩, ⟨.polynomial 43, [13, 9, 98], ⟨areaIndex (0,5,8), true, (43489/125000)⟩⟩, ⟨.polynomial 44, [6, 21, 103], ⟨areaIndex (2,4,9), true, (43489/125000)⟩⟩, ⟨.polynomial 45, [130, 127, 30], ⟨areaIndex (2,5,1), true, (372501/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,5,1), true, (372501/1000000)⟩, ⟨areaIndex (2,4,9), true, (43489/125000)⟩, ⟨areaIndex (0,5,8), true, (43489/125000)⟩, ⟨areaIndex (0,4,9), true, (86417/250000)⟩, ⟨areaIndex (0,3,8), true, (16731/50000)⟩, ⟨areaIndex (0,3,4), true, (372501/1000000)⟩, ⟨areaIndex (5,1,7), false, (93639/250000)⟩, ⟨areaIndex (3,4,7), true, (61777/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 1, [128, 124, 38], ⟨areaIndex (2,1,9), true, (16731/50000)⟩⟩, ⟨.polynomial 46, [27, 117, 37], ⟨areaIndex (3,4,1), true, (444961/1000000)⟩⟩, ⟨.polynomial 47, [9, 58, 107], ⟨areaIndex (3,4,9), true, (175083/500000)⟩⟩, ⟨.polynomial 48, [36, 119, 34], ⟨areaIndex (3,5,1), true, (444961/1000000)⟩⟩, ⟨.polynomial 3, [122, 15, 105], ⟨areaIndex (3,5,8), true, (86419/250000)⟩⟩, ⟨.polynomial 49, [121, 30, 39], ⟨areaIndex (3,1,7), true, (354281/1000000)⟩⟩, ⟨.polynomial 50, [122, 43, 104], ⟨areaIndex (3,1,8), true, (16731/50000)⟩⟩, ⟨.polynomial 51, [123, 121, 45], ⟨areaIndex (3,1,9), true, (16731/50000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,1,9), true, (16731/50000)⟩, ⟨areaIndex (3,1,8), true, (16731/50000)⟩, ⟨areaIndex (3,1,7), true, (354281/1000000)⟩, ⟨areaIndex (3,5,8), true, (86419/250000)⟩, ⟨areaIndex (3,5,1), true, (444961/1000000)⟩, ⟨areaIndex (3,4,9), true, (175083/500000)⟩, ⟨areaIndex (3,4,1), true, (444961/1000000)⟩, ⟨areaIndex (2,1,9), true, (16731/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [117, 113, 30], ⟨areaIndex (4,1,9), true, (86419/250000)⟩⟩, ⟨.polynomial 52, [44, 114, 30], ⟨areaIndex (4,6,9), true, (313363/1000000)⟩⟩, ⟨.polynomial 53, [24, 111, 71], ⟨areaIndex (5,1,8), true, (175083/500000)⟩⟩, ⟨.polynomial 54, [24, 112, 21], ⟨areaIndex (5,6,8), true, (157359/500000)⟩⟩, ⟨.polynomial 55, [159, 153, 14, 157, 39], ⟨areaIndex (0,1,8), true, (46919/500000)⟩⟩, ⟨.polynomial 56, [152, 137, 150, 14, 45], ⟨areaIndex (2,3,9), true, (46919/500000)⟩⟩, ⟨.polynomial 6, [174, 9, 171, 150, 107], ⟨areaIndex (2,3,5), true, (31107/250000)⟩⟩, ⟨.polynomial 57, [20, 121, 165, 136, 30], ⟨areaIndex (0,4,8), true, (115581/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,8), true, (115581/1000000)⟩, ⟨areaIndex (2,3,5), true, (31107/250000)⟩, ⟨areaIndex (2,3,9), true, (46919/500000)⟩, ⟨areaIndex (0,1,8), true, (46919/500000)⟩, ⟨areaIndex (5,6,8), true, (157359/500000)⟩, ⟨areaIndex (5,1,8), true, (175083/500000)⟩, ⟨areaIndex (4,6,9), true, (313363/1000000)⟩, ⟨areaIndex (4,1,9), true, (86419/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [149, 121, 17, 125, 98], ⟨areaIndex (2,4,7), true, (124789/1000000)⟩⟩, ⟨.polynomial 9, [15, 123, 138, 126, 32], ⟨areaIndex (4,1,8), true, (33393/250000)⟩⟩, ⟨.polynomial 59, [16, 123, 15, 127, 100], ⟨areaIndex (3,4,7), true, (128473/1000000)⟩⟩, ⟨.polynomial 60, [176, 120, 21, 137, 106], ⟨areaIndex (0,5,7), true, (124789/1000000)⟩⟩, ⟨.polynomial 61, [20, 120, 150, 123, 26], ⟨areaIndex (2,5,9), true, (115581/1000000)⟩⟩, ⟨.polynomial 62, [17, 122, 139, 10, 108], ⟨areaIndex (5,1,7), true, (128473/1000000)⟩⟩, ⟨.polynomial 12, [18, 122, 140, 125, 28], ⟨areaIndex (3,5,9), true, (33393/250000)⟩⟩, ⟨.polynomial 13, [182, 14, 165, 156, 113], ⟨areaIndex (0,4,1), true, (31107/250000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,4,1), true, (31107/250000)⟩, ⟨areaIndex (3,5,9), true, (33393/250000)⟩, ⟨areaIndex (5,1,7), true, (128473/1000000)⟩, ⟨areaIndex (2,5,9), true, (115581/1000000)⟩, ⟨areaIndex (0,5,7), true, (124789/1000000)⟩, ⟨areaIndex (3,4,7), true, (128473/1000000)⟩, ⟨areaIndex (4,1,8), true, (33393/250000)⟩, ⟨areaIndex (2,4,7), true, (124789/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [15, 179, 16, 175, 21, 169, 64], ⟨areaIndex (0,6,9), true, (34209/250000)⟩⟩, ⟨.polynomial 14, [21, 166, 14, 180, 20, 170, 111], ⟨areaIndex (0,5,6), true, (961/6250)⟩⟩, ⟨.polynomial 15, [24, 150, 17, 163, 23, 154, 111], ⟨areaIndex (2,4,6), true, (961/6250)⟩⟩, ⟨.polynomial 64, [16, 164, 20, 158, 22, 155, 66], ⟨areaIndex (2,6,8), true, (34209/250000)⟩⟩, ⟨.polynomial 16, [178, 23, 134, 185, 12, 146, 117], ⟨areaIndex (0,7,8), true, (143103/1000000)⟩⟩, ⟨.polynomial 18, [138, 24, 135, 25, 11, 147, 118], ⟨areaIndex (1,7,8), true, (149329/1000000)⟩⟩, ⟨.polynomial 21, [160, 21, 130, 163, 9, 139, 113], ⟨areaIndex (2,7,9), true, (143103/1000000)⟩⟩, ⟨.polynomial 23, [149, 22, 131, 29, 8, 140, 114], ⟨areaIndex (3,7,9), true, (149329/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,7,9), true, (149329/1000000)⟩, ⟨areaIndex (2,7,9), true, (143103/1000000)⟩, ⟨areaIndex (1,7,8), true, (149329/1000000)⟩, ⟨areaIndex (0,7,8), true, (143103/1000000)⟩, ⟨areaIndex (2,6,8), true, (34209/250000)⟩, ⟨areaIndex (2,4,6), true, (961/6250)⟩, ⟨areaIndex (0,5,6), true, (961/6250)⟩, ⟨areaIndex (0,6,9), true, (34209/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 65, [32, 173, 179, 4, 191, 20, 128], ⟨areaIndex (1,6,8), true, (27767/250000)⟩⟩, ⟨.polynomial 66, [193, 23, 172, 8, 38, 157, 130], ⟨areaIndex (3,6,9), true, (22177/200000)⟩⟩, ⟨.polynomial 25, [54, 185, 7], ⟨areaIndex (0,2,4), true, (92423/250000)⟩⟩, ⟨.polynomial 67, [190, 10, 1], ⟨areaIndex (0,3,9), true, (340721/1000000)⟩⟩, ⟨.polynomial 28, [16, 7, 137], ⟨areaIndex (0,5,8), true, (90223/250000)⟩⟩, ⟨.polynomial 29, [20, 6, 142], ⟨areaIndex (2,4,9), true, (90223/250000)⟩⟩, ⟨.polynomial 68, [166, 10, 5], ⟨areaIndex (2,1,8), true, (42613/125000)⟩⟩, ⟨.polynomial 31, [20, 157, 151], ⟨areaIndex (3,4,5), true, (314473/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,4,5), true, (314473/1000000)⟩, ⟨areaIndex (2,1,8), true, (42613/125000)⟩, ⟨areaIndex (2,4,9), true, (90223/250000)⟩, ⟨areaIndex (0,5,8), true, (90223/250000)⟩, ⟨areaIndex (0,3,9), true, (340721/1000000)⟩, ⟨areaIndex (0,2,4), true, (92423/250000)⟩, ⟨areaIndex (3,6,9), true, (22177/200000)⟩, ⟨areaIndex (1,6,8), true, (27767/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [21, 8, 145], ⟨areaIndex (3,4,9), true, (185401/500000)⟩⟩, ⟨.polynomial 34, [157, 78, 8], ⟨areaIndex (3,1,8), true, (22043/62500)⟩⟩, ⟨.polynomial 35, [158, 8, 80], ⟨areaIndex (3,1,9), true, (70501/200000)⟩⟩, ⟨.polynomial 36, [155, 152, 21], ⟨areaIndex (4,5,1), true, (314473/1000000)⟩⟩, ⟨.polynomial 38, [22, 145, 14], ⟨areaIndex (5,1,8), true, (185401/500000)⟩⟩, ⟨.polynomial 39, [1], ⟨areaIndex (3,4,1), false, (685527/1000000)⟩⟩, ⟨.polynomial 39, [44], ⟨areaIndex (4,5,1), false, (555039/1000000)⟩⟩, ⟨.polynomial 40, [7], ⟨areaIndex (3,5,1), false, (685527/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,5,1), false, (685527/1000000)⟩, ⟨areaIndex (4,5,1), false, (555039/1000000)⟩, ⟨areaIndex (3,4,1), false, (685527/1000000)⟩, ⟨areaIndex (5,1,8), true, (185401/500000)⟩, ⟨areaIndex (4,5,1), true, (314473/1000000)⟩, ⟨areaIndex (3,1,9), true, (70501/200000)⟩, ⟨areaIndex (3,1,8), true, (22043/62500)⟩, ⟨areaIndex (3,4,9), true, (185401/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [44], ⟨areaIndex (3,4,5), false, (555039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [146, 22, 200, 69, 191, 48, 40], ⟨areaIndex (1,6,9), true, (170583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [146, 181, 24, 70, 54, 186, 45], ⟨areaIndex (3,6,8), true, (170583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [146, 23, 192, 71, 198, 51, 6], ⟨areaIndex (5,1,6), true, (197493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [146, 176, 27, 72, 57, 191, 11], ⟨areaIndex (3,4,6), true, (197493/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [146, 2, 194, 208, 29, 51, 35], ⟨areaIndex (4,1,6), true, (35539/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [147, 3, 195, 209, 204, 35, 160], ⟨areaIndex (4,6,7), true, (98731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [148, 4, 196, 210, 64, 49, 25], ⟨areaIndex (1,6,7), true, (147037/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,6,7), true, (147037/1000000)⟩, ⟨areaIndex (4,6,7), true, (98731/1000000)⟩, ⟨areaIndex (4,1,6), true, (35539/200000)⟩, ⟨areaIndex (3,4,6), true, (197493/1000000)⟩, ⟨areaIndex (5,1,6), true, (197493/1000000)⟩, ⟨areaIndex (3,6,8), true, (170583/1000000)⟩, ⟨areaIndex (1,6,9), true, (170583/1000000)⟩, ⟨areaIndex (3,4,5), false, (555039/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [147, 157, 27, 36, 216, 41, 192], ⟨areaIndex (2,3,7), true, (98131/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [147, 7, 181, 185, 42, 53, 34], ⟨areaIndex (3,5,6), true, (35539/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [148, 8, 182, 186, 1, 52, 26], ⟨areaIndex (3,6,7), true, (14779/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [10, 171, 177, 40, 23, 62, 205], ⟨areaIndex (0,7,9), true, (176843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [11, 172, 178, 41, 46, 22, 39], ⟨areaIndex (2,7,9), true, (143617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [12, 173, 179, 42, 18, 52, 164], ⟨areaIndex (1,7,9), true, (89409/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [13, 174, 180, 43, 28, 52, 80], ⟨areaIndex (6,7,9), true, (137713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 9, 179, 10, 223, 28, 222], ⟨areaIndex (0,2,6), true, (16317/125000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,2,6), true, (16317/125000)⟩, ⟨areaIndex (6,7,9), true, (137713/1000000)⟩, ⟨areaIndex (1,7,9), true, (89409/500000)⟩, ⟨areaIndex (2,7,9), true, (143617/1000000)⟩, ⟨areaIndex (0,7,9), true, (176843/1000000)⟩, ⟨areaIndex (3,6,7), true, (14779/100000)⟩, ⟨areaIndex (3,5,6), true, (35539/200000)⟩, ⟨areaIndex (2,3,7), true, (98131/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [18, 10, 180, 11, 18], ⟨areaIndex (3,4,6), false, (25927/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,8, false⟩, [19, 11, 181, 12, 152, 176, 146], ⟨areaIndex (5,6,8), false, (322241/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [20, 12, 182, 13, 43, 176, 169], ⟨areaIndex (5,6,9), true, (25879/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [155, 172, 35, 48, 204, 40, 191], ⟨areaIndex (2,6,7), true, (10381/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [20, 16, 184, 10, 189, 179, 50], ⟨areaIndex (4,6,8), true, (25879/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [21, 17, 185, 11, 157, 179, 151], ⟨areaIndex (4,6,9), false, (322241/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [22, 18, 186, 12, 22], ⟨areaIndex (5,1,6), false, (25927/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [158, 172, 82, 189, 228, 34], ⟨areaIndex (0,5,7), true, (63443/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,5,7), true, (63443/500000)⟩, ⟨areaIndex (5,1,6), false, (25927/62500)⟩, ⟨areaIndex (4,6,9), false, (322241/500000)⟩, ⟨areaIndex (4,6,8), true, (25879/250000)⟩, ⟨areaIndex (2,6,7), true, (10381/100000)⟩, ⟨areaIndex (5,6,9), true, (25879/250000)⟩, ⟨areaIndex (5,6,8), false, (322241/500000)⟩, ⟨areaIndex (3,4,6), false, (25927/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [159, 173, 83, 190, 23, 193], ⟨areaIndex (3,4,7), false, (360651/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [160, 174, 84, 191, 69, 28], ⟨areaIndex (5,1,7), true, (131807/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [159, 24, 40, 190, 192, 0, 174], ⟨areaIndex (5,6,7), true, (24809/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [28, 1, 184, 187, 59, 38, 62], ⟨areaIndex (0,7,8), true, (143747/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [29, 2, 185, 188, 197, 71, 34], ⟨areaIndex (3,7,8), true, (178849/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [30, 3, 186, 189, 8, 65, 44], ⟨areaIndex (6,7,8), true, (140169/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [160, 16, 183, 187, 211, 40], ⟨areaIndex (2,4,7), true, (63443/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [161, 17, 184, 188, 77, 38], ⟨areaIndex (3,4,7), true, (131807/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,7), true, (131807/1000000)⟩, ⟨areaIndex (2,4,7), true, (63443/500000)⟩, ⟨areaIndex (6,7,8), true, (140169/1000000)⟩, ⟨areaIndex (3,7,8), true, (178849/1000000)⟩, ⟨areaIndex (0,7,8), true, (143747/1000000)⟩, ⟨areaIndex (5,6,7), true, (24809/250000)⟩, ⟨areaIndex (5,1,7), true, (131807/1000000)⟩, ⟨areaIndex (3,4,7), false, (360651/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [162, 18, 185, 189, 33, 183], ⟨areaIndex (5,1,7), false, (360651/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 18, 186, 26, 57, 226, 223], ⟨areaIndex (0,1,7), true, (19943/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [163, 52, 183, 8, 56, 227, 223], ⟨areaIndex (0,6,7), true, (10381/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [17, 5, 184, 8, 68, 220, 219], ⟨areaIndex (2,3,7), true, (19967/200000)⟩⟩, ⟨.polynomial 69, [20, 1, 16], ⟨areaIndex (0,2,7), true, (84539/250000)⟩⟩, ⟨.polynomial 70, [21, 226, 57], ⟨areaIndex (0,2,8), true, (90093/250000)⟩⟩, ⟨.polynomial 71, [22, 61, 210], ⟨areaIndex (0,2,9), true, (90093/250000)⟩⟩, ⟨.polynomial 41, [242, 238, 34], ⟨areaIndex (0,3,4), true, (383493/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,4), true, (383493/1000000)⟩, ⟨areaIndex (0,2,9), true, (90093/250000)⟩, ⟨areaIndex (0,2,8), true, (90093/250000)⟩, ⟨areaIndex (0,2,7), true, (84539/250000)⟩, ⟨areaIndex (2,3,7), true, (19967/200000)⟩, ⟨areaIndex (0,6,7), true, (10381/100000)⟩, ⟨areaIndex (0,1,7), true, (19943/200000)⟩, ⟨areaIndex (5,1,7), false, (360651/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 72, [243, 62, 30], ⟨areaIndex (0,3,5), true, (84891/200000)⟩⟩, ⟨.polynomial 0, [244, 230, 38], ⟨areaIndex (0,3,8), true, (356583/1000000)⟩⟩, ⟨.polynomial 43, [18, 14, 191], ⟨areaIndex (0,5,8), true, (363633/1000000)⟩⟩, ⟨.polynomial 73, [64, 219, 37], ⟨areaIndex (2,4,1), true, (84891/200000)⟩⟩, ⟨.polynomial 44, [13, 31, 197], ⟨areaIndex (2,4,9), true, (363503/1000000)⟩⟩, ⟨.polynomial 45, [224, 221, 41], ⟨areaIndex (2,5,1), true, (383493/1000000)⟩⟩, ⟨.polynomial 1, [222, 218, 44], ⟨areaIndex (2,1,9), true, (356583/1000000)⟩⟩, ⟨.polynomial 46, [42, 211, 41], ⟨areaIndex (3,4,1), true, (117047/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,4,1), true, (117047/250000)⟩, ⟨areaIndex (2,1,9), true, (356583/1000000)⟩, ⟨areaIndex (2,5,1), true, (383493/1000000)⟩, ⟨areaIndex (2,4,9), true, (363503/1000000)⟩, ⟨areaIndex (2,4,1), true, (84891/200000)⟩, ⟨areaIndex (0,5,8), true, (363633/1000000)⟩, ⟨areaIndex (0,3,8), true, (356583/1000000)⟩, ⟨areaIndex (0,3,5), true, (84891/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 47, [16, 64, 201], ⟨areaIndex (3,4,9), true, (46767/125000)⟩⟩, ⟨.polynomial 48, [39, 213, 45], ⟨areaIndex (3,5,1), true, (117047/250000)⟩⟩, ⟨.polynomial 3, [216, 21, 199], ⟨areaIndex (3,5,8), true, (364849/1000000)⟩⟩, ⟨.polynomial 49, [215, 40, 43], ⟨areaIndex (3,1,7), true, (387827/1000000)⟩⟩, ⟨.polynomial 50, [216, 49, 67], ⟨areaIndex (3,1,8), true, (374651/1000000)⟩⟩, ⟨.polynomial 51, [217, 67, 51], ⟨areaIndex (3,1,9), true, (93617/250000)⟩⟩, ⟨.polynomial 5, [211, 207, 40], ⟨areaIndex (4,1,9), true, (182409/500000)⟩⟩, ⟨.polynomial 52, [48, 208, 40], ⟨areaIndex (4,6,9), true, (82361/250000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,6,9), true, (82361/250000)⟩, ⟨areaIndex (4,1,9), true, (182409/500000)⟩, ⟨areaIndex (3,1,9), true, (93617/250000)⟩, ⟨areaIndex (3,1,8), true, (374651/1000000)⟩, ⟨areaIndex (3,1,7), true, (387827/1000000)⟩, ⟨areaIndex (3,5,8), true, (364849/1000000)⟩, ⟨areaIndex (3,5,1), true, (117047/250000)⟩, ⟨areaIndex (3,4,9), true, (46767/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 53, [30, 205, 74], ⟨areaIndex (5,1,8), true, (46767/125000)⟩⟩, ⟨.polynomial 54, [30, 206, 27], ⟨areaIndex (5,6,8), true, (66481/200000)⟩⟩, ⟨.polynomial 74, [245, 72, 243, 9, 41], ⟨areaIndex (2,3,9), true, (21747/200000)⟩⟩, ⟨.polynomial 75, [244, 8, 243, 49, 186], ⟨areaIndex (2,3,5), true, (64757/500000)⟩⟩, ⟨.polynomial 76, [9, 6, 85, 7, 60], ⟨areaIndex (3,8,9), true, (272297/1000000)⟩⟩, ⟨.polynomial 57, [21, 215, 259, 230, 36], ⟨areaIndex (0,4,8), true, (122871/1000000)⟩⟩, ⟨.polynomial 58, [18, 215, 17, 219, 192], ⟨areaIndex (2,4,7), true, (63657/500000)⟩⟩, ⟨.polynomial 9, [15, 217, 232, 220, 38], ⟨areaIndex (4,1,8), true, (144711/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,1,8), true, (144711/1000000)⟩, ⟨areaIndex (2,4,7), true, (63657/500000)⟩, ⟨areaIndex (0,4,8), true, (122871/1000000)⟩, ⟨areaIndex (3,8,9), true, (272297/1000000)⟩, ⟨areaIndex (2,3,5), true, (64757/500000)⟩, ⟨areaIndex (2,3,9), true, (21747/200000)⟩, ⟨areaIndex (5,6,8), true, (66481/200000)⟩, ⟨areaIndex (5,1,8), true, (46767/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 60, [23, 213, 21, 230, 199], ⟨areaIndex (0,5,7), true, (25467/200000)⟩⟩, ⟨.polynomial 61, [19, 213, 243, 216, 32], ⟨areaIndex (2,5,9), true, (122871/1000000)⟩⟩, ⟨.polynomial 12, [16, 214, 232, 217, 33], ⟨areaIndex (3,5,9), true, (144711/1000000)⟩⟩, ⟨.polynomial 77, [260, 12, 257, 61, 193], ⟨areaIndex (0,4,1), true, (129507/1000000)⟩⟩, ⟨.polynomial 78, [263, 83, 261, 11, 45], ⟨areaIndex (0,1,8), true, (13597/125000)⟩⟩, ⟨.polynomial 79, [16, 14, 15, 5, 71], ⟨areaIndex (1,8,9), true, (139213/500000)⟩⟩, ⟨.polynomial 80, [22, 259, 6, 273, 239, 263, 204], ⟨areaIndex (0,4,6), true, (47571/500000)⟩⟩, ⟨.polynomial 63, [16, 274, 17, 0, 22, 264, 73], ⟨areaIndex (0,6,9), true, (152219/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,6,9), true, (152219/1000000)⟩, ⟨areaIndex (0,4,6), true, (47571/500000)⟩, ⟨areaIndex (1,8,9), true, (139213/500000)⟩, ⟨areaIndex (0,1,8), true, (13597/125000)⟩, ⟨areaIndex (0,4,1), true, (129507/1000000)⟩, ⟨areaIndex (3,5,9), true, (144711/1000000)⟩, ⟨areaIndex (2,5,9), true, (122871/1000000)⟩, ⟨areaIndex (0,5,7), true, (25467/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 14, [22, 261, 15, 275, 21, 265, 206], ⟨areaIndex (0,5,6), true, (32541/200000)⟩⟩, ⟨.polynomial 81, [18, 31, 19, 11, 24, 4, 75], ⟨areaIndex (0,8,9), true, (316247/1000000)⟩⟩, ⟨.polynomial 15, [26, 246, 19, 259, 25, 250, 207], ⟨areaIndex (2,4,6), true, (162701/1000000)⟩⟩, ⟨.polynomial 64, [18, 260, 22, 254, 24, 251, 75], ⟨areaIndex (2,6,8), true, (75539/500000)⟩⟩, ⟨.polynomial 82, [26, 248, 227, 261, 9, 252, 209], ⟨areaIndex (2,5,6), true, (47571/500000)⟩⟩, ⟨.polynomial 83, [22, 261, 23, 257, 28, 86, 79], ⟨areaIndex (2,8,9), true, (143173/500000)⟩⟩, ⟨.polynomial 84, [271, 0, 267, 31, 9, 250, 220], ⟨areaIndex (1,6,8), true, (121457/1000000)⟩⟩, ⟨.polynomial 85, [22, 20, 26, 13, 28, 32, 79], ⟨areaIndex (2,8,9), true, (158137/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,8,9), true, (158137/500000)⟩, ⟨areaIndex (1,6,8), true, (121457/1000000)⟩, ⟨areaIndex (2,8,9), true, (143173/500000)⟩, ⟨areaIndex (2,5,6), true, (47571/500000)⟩, ⟨areaIndex (2,6,8), true, (75539/500000)⟩, ⟨areaIndex (2,4,6), true, (162701/1000000)⟩, ⟨areaIndex (0,8,9), true, (316247/1000000)⟩, ⟨areaIndex (0,5,6), true, (32541/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 18, [237, 29, 234, 30, 16, 246, 79], ⟨areaIndex (1,7,8), true, (163827/1000000)⟩⟩, ⟨.polynomial 23, [247, 26, 229, 33, 14, 238, 82], ⟨areaIndex (3,7,9), true, (81911/500000)⟩⟩, ⟨.polynomial 86, [289, 235, 272, 19, 43, 239, 220], ⟨areaIndex (0,4,7), true, (1466/15625)⟩⟩, ⟨.polynomial 87, [92, 236, 3, 240, 36, 237, 211], ⟨areaIndex (2,4,7), true, (136637/1000000)⟩⟩, ⟨.polynomial 88, [31, 237, 23, 241, 30, 238, 212], ⟨areaIndex (3,4,7), true, (137669/1000000)⟩⟩, ⟨.polynomial 89, [293, 234, 269, 20, 47, 251, 226], ⟨areaIndex (2,5,7), true, (23457/250000)⟩⟩, ⟨.polynomial 90, [44, 234, 12, 252, 98, 235, 218], ⟨areaIndex (0,5,7), true, (136609/1000000)⟩⟩, ⟨.polynomial 91, [34, 235, 17, 253, 33, 236, 219], ⟨areaIndex (5,1,7), true, (27699/200000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (5,1,7), true, (27699/200000)⟩, ⟨areaIndex (0,5,7), true, (136609/1000000)⟩, ⟨areaIndex (2,5,7), true, (23457/250000)⟩, ⟨areaIndex (3,4,7), true, (137669/1000000)⟩, ⟨areaIndex (2,4,7), true, (136637/1000000)⟩, ⟨areaIndex (0,4,7), true, (1466/15625)⟩, ⟨areaIndex (3,7,9), true, (81911/500000)⟩, ⟨areaIndex (1,7,8), true, (163827/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 92, [239, 85, 34, 30, 21, 9, 88], ⟨areaIndex (6,8,9), true, (57589/250000)⟩⟩, ⟨.polynomial 93, [297, 0, 273, 17, 47, 261, 232], ⟨areaIndex (3,6,9), true, (119429/1000000)⟩⟩, ⟨.polynomial 94, [293, 19, 85], ⟨areaIndex (0,3,4), true, (77127/200000)⟩⟩, ⟨.polynomial 67, [294, 19, 1], ⟨areaIndex (0,3,9), true, (45581/125000)⟩⟩, ⟨.polynomial 27, [9, 80, 245], ⟨areaIndex (0,4,9), true, (363667/1000000)⟩⟩, ⟨.polynomial 95, [16, 269, 89], ⟨areaIndex (2,5,1), true, (77127/200000)⟩⟩, ⟨.polynomial 68, [270, 18, 15], ⟨areaIndex (2,1,8), true, (73107/200000)⟩⟩, ⟨.polynomial 31, [10, 261, 255], ⟨areaIndex (3,4,5), true, (323669/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,5), true, (323669/1000000)⟩, ⟨areaIndex (2,1,8), true, (73107/200000)⟩, ⟨areaIndex (2,5,1), true, (77127/200000)⟩, ⟨areaIndex (0,4,9), true, (363667/1000000)⟩, ⟨areaIndex (0,3,9), true, (45581/125000)⟩, ⟨areaIndex (0,3,4), true, (77127/200000)⟩, ⟨areaIndex (3,6,9), true, (119429/1000000)⟩, ⟨areaIndex (6,8,9), true, (57589/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 32, [11, 14, 249], ⟨areaIndex (3,4,9), true, (394491/1000000)⟩⟩, ⟨.polynomial 34, [261, 94, 18], ⟨areaIndex (3,1,8), true, (4813/12500)⟩⟩, ⟨.polynomial 35, [262, 8, 96], ⟨areaIndex (3,1,9), true, (95753/250000)⟩⟩, ⟨.polynomial 36, [259, 256, 11], ⟨areaIndex (4,5,1), true, (64899/200000)⟩⟩, ⟨.polynomial 38, [12, 249, 19], ⟨areaIndex (5,1,8), true, (197661/500000)⟩⟩, ⟨.polynomial 39, [1], ⟨areaIndex (3,4,1), false, (135101/200000)⟩⟩, ⟨.polynomial 39, [54], ⟨areaIndex (4,5,1), false, (132953/250000)⟩⟩, ⟨.polynomial 40, [7], ⟨areaIndex (3,5,1), false, (676331/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,5,1), false, (676331/1000000)⟩, ⟨areaIndex (4,5,1), false, (132953/250000)⟩, ⟨areaIndex (3,4,1), false, (135101/200000)⟩, ⟨areaIndex (5,1,8), true, (197661/500000)⟩, ⟨areaIndex (4,5,1), true, (64899/200000)⟩, ⟨areaIndex (3,1,9), true, (95753/250000)⟩, ⟨areaIndex (3,1,8), true, (4813/12500)⟩, ⟨areaIndex (3,4,9), true, (394491/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 40, [54], ⟨areaIndex (3,4,5), false, (132953/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [250, 30, 34, 89, 295, 58, 50], ⟨areaIndex (1,6,9), true, (180767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [250, 29, 33, 90, 64, 290, 55], ⟨areaIndex (3,6,8), true, (180773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [250, 31, 296, 91, 302, 13, 6], ⟨areaIndex (5,1,6), true, (104423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [250, 280, 36, 92, 17, 295, 11], ⟨areaIndex (3,4,6), true, (208657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [250, 2, 298, 312, 41, 61, 45], ⟨areaIndex (4,1,6), true, (93343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [251, 3, 299, 313, 76, 58, 29], ⟨areaIndex (1,6,7), true, (1253/8000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [249, 5, 283, 287, 51, 61, 44], ⟨areaIndex (3,5,6), true, (18669/100000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,5,6), true, (18669/100000)⟩, ⟨areaIndex (1,6,7), true, (1253/8000)⟩, ⟨areaIndex (4,1,6), true, (93343/500000)⟩, ⟨areaIndex (3,4,6), true, (208657/1000000)⟩, ⟨areaIndex (5,1,6), true, (104423/500000)⟩, ⟨areaIndex (3,6,8), true, (180773/1000000)⟩, ⟨areaIndex (1,6,9), true, (180767/1000000)⟩, ⟨areaIndex (3,4,5), false, (132953/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [250, 6, 284, 288, 76, 60, 30], ⟨areaIndex (3,6,7), true, (78353/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [8, 273, 279, 28, 21, 20, 307], ⟨areaIndex (0,7,9), true, (46959/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [9, 274, 280, 29, 12, 10], ⟨areaIndex (3,1,7), false, (278957/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [10, 275, 281, 30, 16, 60, 266], ⟨areaIndex (1,7,9), true, (191249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [11, 276, 282, 31, 26, 60, 97], ⟨areaIndex (6,7,9), true, (145807/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [15, 7, 281, 8, 15], ⟨areaIndex (3,4,6), false, (395819/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,8, false⟩, [16, 8, 282, 9, 253, 277, 247], ⟨areaIndex (5,6,8), false, (638081/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [15, 11, 283, 7, 255, 277, 249], ⟨areaIndex (4,6,9), false, (25533/40000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,6,9), false, (25533/40000)⟩, ⟨areaIndex (5,6,8), false, (638081/1000000)⟩, ⟨areaIndex (3,4,6), false, (395819/1000000)⟩, ⟨areaIndex (6,7,9), true, (145807/1000000)⟩, ⟨areaIndex (1,7,9), true, (191249/1000000)⟩, ⟨areaIndex (3,1,7), false, (278957/500000)⟩, ⟨areaIndex (0,7,9), true, (46959/250000)⟩, ⟨areaIndex (3,6,7), true, (78353/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [16, 12, 284, 8, 16], ⟨areaIndex (5,1,6), false, (396641/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [256, 270, 92, 287, 16, 290], ⟨areaIndex (3,4,7), false, (34493/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [257, 271, 93, 288, 72, 21], ⟨areaIndex (5,1,7), true, (69761/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [8, 12, 10, 287, 331, 330, 86], ⟨areaIndex (0,2,6), true, (26773/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 13, 11, 288, 293, 60, 278], ⟨areaIndex (4,6,8), true, (26881/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [10, 14, 12, 289, 58, 276, 273], ⟨areaIndex (5,6,9), true, (26879/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [260, 47, 19, 290, 41, 283, 280], ⟨areaIndex (4,6,7), true, (50431/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [260, 21, 37, 291, 293, 4, 275], ⟨areaIndex (5,6,7), true, (25263/250000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (5,6,7), true, (25263/250000)⟩, ⟨areaIndex (4,6,7), true, (50431/500000)⟩, ⟨areaIndex (5,6,9), true, (26879/250000)⟩, ⟨areaIndex (4,6,8), true, (26881/250000)⟩, ⟨areaIndex (0,2,6), true, (26773/200000)⟩, ⟨areaIndex (5,1,7), true, (69761/500000)⟩, ⟨areaIndex (3,4,7), false, (34493/100000)⟩, ⟨areaIndex (5,1,6), false, (396641/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [25, 5, 285, 288, 297, 77, 30], ⟨areaIndex (3,7,8), true, (191609/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [26, 6, 286, 289, 4, 71, 50], ⟨areaIndex (6,7,8), true, (74643/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [260, 14, 283, 287, 82, 33], ⟨areaIndex (3,4,7), true, (139387/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [261, 15, 284, 288, 28, 282], ⟨areaIndex (5,1,7), false, (34493/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [12, 15, 285, 5, 64, 325, 322], ⟨areaIndex (0,1,7), true, (50669/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [14, 3, 282, 5, 73, 318, 317], ⟨areaIndex (2,3,7), true, (50771/500000)⟩⟩, ⟨.polynomial 70, [10, 323, 58], ⟨areaIndex (0,2,8), true, (377943/1000000)⟩⟩, ⟨.polynomial 71, [11, 63, 307], ⟨areaIndex (0,2,9), true, (94771/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,2,9), true, (94771/250000)⟩, ⟨areaIndex (0,2,8), true, (377943/1000000)⟩, ⟨areaIndex (2,3,7), true, (50771/500000)⟩, ⟨areaIndex (0,1,7), true, (50669/500000)⟩, ⟨areaIndex (5,1,7), false, (34493/100000)⟩, ⟨areaIndex (3,4,7), true, (139387/1000000)⟩, ⟨areaIndex (6,7,8), true, (74643/500000)⟩, ⟨areaIndex (3,7,8), true, (191609/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 41, [339, 65, 27], ⟨areaIndex (0,3,4), true, (396799/1000000)⟩⟩, ⟨.polynomial 0, [340, 326, 30], ⟨areaIndex (0,3,8), true, (366773/1000000)⟩⟩, ⟨.polynomial 45, [61, 314, 30], ⟨areaIndex (2,5,1), true, (99247/250000)⟩⟩, ⟨.polynomial 1, [315, 311, 33], ⟨areaIndex (2,1,9), true, (366767/1000000)⟩⟩, ⟨.polynomial 46, [31, 304, 30], ⟨areaIndex (3,4,1), true, (488343/1000000)⟩⟩, ⟨.polynomial 47, [10, 59, 294], ⟨areaIndex (3,4,9), true, (396209/1000000)⟩⟩, ⟨.polynomial 48, [30, 306, 34], ⟨areaIndex (3,5,1), true, (61067/125000)⟩⟩, ⟨.polynomial 3, [309, 14, 292], ⟨areaIndex (3,5,8), true, (377609/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,5,8), true, (377609/1000000)⟩, ⟨areaIndex (3,5,1), true, (61067/125000)⟩, ⟨areaIndex (3,4,9), true, (396209/1000000)⟩, ⟨areaIndex (3,4,1), true, (488343/1000000)⟩, ⟨areaIndex (2,1,9), true, (366767/1000000)⟩, ⟨areaIndex (2,5,1), true, (99247/250000)⟩, ⟨areaIndex (0,3,8), true, (366773/1000000)⟩, ⟨areaIndex (0,3,4), true, (396799/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 49, [308, 31, 33], ⟨areaIndex (3,1,7), true, (406331/1000000)⟩⟩, ⟨.polynomial 50, [309, 38, 66], ⟨areaIndex (3,1,8), true, (39523/100000)⟩⟩, ⟨.polynomial 51, [310, 56, 40], ⟨areaIndex (3,1,9), true, (98299/250000)⟩⟩, ⟨.polynomial 5, [304, 300, 31], ⟨areaIndex (4,1,9), true, (377249/1000000)⟩⟩, ⟨.polynomial 52, [21, 301, 31], ⟨areaIndex (4,6,9), true, (339669/1000000)⟩⟩, ⟨.polynomial 53, [26, 298, 68], ⟨areaIndex (5,1,8), true, (396349/1000000)⟩⟩, ⟨.polynomial 54, [22, 299, 20], ⟨areaIndex (5,6,8), true, (171669/500000)⟩⟩, ⟨.polynomial 74, [338, 61, 336, 9, 33], ⟨areaIndex (2,3,9), true, (1893/15625)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,3,9), true, (1893/15625)⟩, ⟨areaIndex (5,6,8), true, (171669/500000)⟩, ⟨areaIndex (5,1,8), true, (396349/1000000)⟩, ⟨areaIndex (4,6,9), true, (339669/1000000)⟩, ⟨areaIndex (4,1,9), true, (377249/1000000)⟩, ⟨areaIndex (3,1,9), true, (98299/250000)⟩, ⟨areaIndex (3,1,8), true, (39523/100000)⟩, ⟨areaIndex (3,1,7), true, (406331/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 75, [337, 8, 336, 40, 279], ⟨areaIndex (2,3,5), true, (134707/1000000)⟩⟩, ⟨.polynomial 76, [9, 6, 86, 7, 49], ⟨areaIndex (3,8,9), true, (152047/500000)⟩⟩, ⟨.polynomial 57, [17, 308, 71, 323, 32], ⟨areaIndex (0,4,8), true, (132281/1000000)⟩⟩, ⟨.polynomial 9, [14, 309, 324, 312, 33], ⟨areaIndex (4,1,8), true, (156741/1000000)⟩⟩, ⟨.polynomial 61, [17, 304, 70, 307, 24], ⟨areaIndex (2,5,9), true, (132333/1000000)⟩⟩, ⟨.polynomial 12, [14, 305, 323, 308, 25], ⟨areaIndex (3,5,9), true, (156793/1000000)⟩⟩, ⟨.polynomial 77, [351, 10, 348, 48, 284], ⟨areaIndex (0,4,1), true, (134621/1000000)⟩⟩, ⟨.polynomial 78, [354, 80, 352, 9, 38], ⟨areaIndex (0,1,8), true, (121409/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,1,8), true, (121409/1000000)⟩, ⟨areaIndex (0,4,1), true, (134621/1000000)⟩, ⟨areaIndex (3,5,9), true, (156793/1000000)⟩, ⟨areaIndex (2,5,9), true, (132333/1000000)⟩, ⟨areaIndex (4,1,8), true, (156741/1000000)⟩, ⟨areaIndex (0,4,8), true, (132281/1000000)⟩, ⟨areaIndex (3,8,9), true, (152047/500000)⟩, ⟨areaIndex (2,3,5), true, (134707/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 79, [14, 12, 13, 4, 58], ⟨areaIndex (1,8,9), true, (311959/1000000)⟩⟩, ⟨.polynomial 80, [20, 350, 5, 364, 330, 354, 295], ⟨areaIndex (0,4,6), true, (2487/25000)⟩⟩, ⟨.polynomial 63, [14, 365, 15, 0, 20, 355, 60], ⟨areaIndex (0,6,9), true, (16439/100000)⟩⟩, ⟨.polynomial 14, [20, 352, 13, 366, 19, 356, 297], ⟨areaIndex (0,5,6), true, (85081/500000)⟩⟩, ⟨.polynomial 96, [350, 353, 328, 29, 349, 4, 305], ⟨areaIndex (2,1,6), true, (95709/1000000)⟩⟩, ⟨.polynomial 97, [350, 91, 337, 27, 13, 354, 308], ⟨areaIndex (3,6,9), true, (64967/500000)⟩⟩, ⟨.polynomial 81, [18, 28, 19, 11, 24, 6, 64], ⟨areaIndex (0,8,9), true, (4413/12500)⟩⟩, ⟨.polynomial 15, [26, 339, 19, 352, 25, 2, 300], ⟨areaIndex (2,4,6), true, (21453/125000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,4,6), true, (21453/125000)⟩, ⟨areaIndex (0,8,9), true, (4413/12500)⟩, ⟨areaIndex (3,6,9), true, (64967/500000)⟩, ⟨areaIndex (2,1,6), true, (95709/1000000)⟩, ⟨areaIndex (0,5,6), true, (85081/500000)⟩, ⟨areaIndex (0,6,9), true, (16439/100000)⟩, ⟨areaIndex (0,4,6), true, (2487/25000)⟩, ⟨areaIndex (1,8,9), true, (311959/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 64, [18, 353, 22, 91, 24, 3, 64], ⟨areaIndex (2,6,8), true, (32707/200000)⟩⟩, ⟨.polynomial 82, [26, 341, 320, 354, 11, 4, 302], ⟨areaIndex (2,5,6), true, (100129/1000000)⟩⟩, ⟨.polynomial 83, [22, 354, 23, 350, 28, 75, 68], ⟨areaIndex (2,8,9), true, (32047/100000)⟩⟩, ⟨.polynomial 84, [364, 0, 360, 31, 11, 343, 313], ⟨areaIndex (1,6,8), true, (130657/1000000)⟩⟩, ⟨.polynomial 85, [22, 20, 26, 15, 28, 32, 68], ⟨areaIndex (2,8,9), true, (353103/1000000)⟩⟩, ⟨.polynomial 18, [330, 29, 327, 30, 17, 339, 68], ⟨areaIndex (1,7,8), true, (1431/8000)⟩⟩, ⟨.polynomial 98, [381, 8, 364, 359, 38, 338, 312], ⟨areaIndex (0,3,6), true, (97271/1000000)⟩⟩, ⟨.polynomial 23, [341, 27, 323, 34, 17, 332, 72], ⟨areaIndex (3,7,9), true, (44697/250000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,7,9), true, (44697/250000)⟩, ⟨areaIndex (0,3,6), true, (97271/1000000)⟩, ⟨areaIndex (1,7,8), true, (1431/8000)⟩, ⟨areaIndex (2,8,9), true, (353103/1000000)⟩, ⟨areaIndex (1,6,8), true, (130657/1000000)⟩, ⟨areaIndex (2,8,9), true, (32047/100000)⟩, ⟨areaIndex (2,5,6), true, (100129/1000000)⟩, ⟨areaIndex (2,6,8), true, (32707/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 86, [383, 329, 366, 92, 40, 333, 314], ⟨areaIndex (0,4,7), true, (49177/500000)⟩⟩, ⟨.polynomial 87, [82, 330, 4, 334, 37, 331, 305], ⟨areaIndex (2,4,7), true, (146293/1000000)⟩⟩, ⟨.polynomial 88, [32, 331, 24, 335, 31, 332, 306], ⟨areaIndex (3,4,7), true, (36813/250000)⟩⟩, ⟨.polynomial 89, [387, 328, 363, 92, 44, 345, 320], ⟨areaIndex (2,5,7), true, (19633/200000)⟩⟩, ⟨.polynomial 90, [42, 328, 13, 346, 88, 329, 312], ⟨areaIndex (0,5,7), true, (73083/500000)⟩⟩, ⟨.polynomial 91, [35, 329, 20, 347, 34, 330, 313], ⟨areaIndex (5,1,7), true, (18539/125000)⟩⟩, ⟨.polynomial 99, [390, 10, 366, 375, 47, 346, 323], ⟨areaIndex (2,1,6), true, (97203/1000000)⟩⟩, ⟨.polynomial 25, [59, 21, 15], ⟨areaIndex (0,2,4), true, (404969/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,2,4), true, (404969/1000000)⟩, ⟨areaIndex (2,1,6), true, (97203/1000000)⟩, ⟨areaIndex (5,1,7), true, (18539/125000)⟩, ⟨areaIndex (0,5,7), true, (73083/500000)⟩, ⟨areaIndex (2,5,7), true, (19633/200000)⟩, ⟨areaIndex (3,4,7), true, (36813/250000)⟩, ⟨areaIndex (2,4,7), true, (146293/1000000)⟩, ⟨areaIndex (0,4,7), true, (49177/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 94, [9, 22, 75], ⟨areaIndex (0,3,4), true, (12669/31250)⟩⟩, ⟨.polynomial 26, [10, 374, 78], ⟨areaIndex (0,3,8), true, (92761/250000)⟩⟩, ⟨.polynomial 26, [11, 327, 375], ⟨areaIndex (3,6,8), false, (385311/1000000)⟩⟩, ⟨.polynomial 67, [12, 24, 21], ⟨areaIndex (0,3,9), true, (78319/200000)⟩⟩, ⟨.polynomial 27, [11, 74, 341], ⟨areaIndex (0,4,9), true, (37919/100000)⟩⟩, ⟨.polynomial 95, [19, 6, 81], ⟨areaIndex (2,5,1), true, (203089/500000)⟩⟩, ⟨.polynomial 68, [7, 21, 18], ⟨areaIndex (2,1,8), true, (78279/200000)⟩⟩, ⟨.polynomial 30, [8, 363, 85], ⟨areaIndex (2,1,9), true, (37097/100000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,1,9), true, (37097/100000)⟩, ⟨areaIndex (2,1,8), true, (78279/200000)⟩, ⟨areaIndex (2,5,1), true, (203089/500000)⟩, ⟨areaIndex (0,4,9), true, (37919/100000)⟩, ⟨areaIndex (0,3,9), true, (78319/200000)⟩, ⟨areaIndex (3,6,8), false, (385311/1000000)⟩, ⟨areaIndex (0,3,8), true, (92761/250000)⟩, ⟨areaIndex (0,3,4), true, (12669/31250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 30, [9, 330, 364], ⟨areaIndex (1,6,9), false, (385379/1000000)⟩⟩, ⟨.polynomial 31, [14, 359, 353], ⟨areaIndex (3,4,5), true, (83313/250000)⟩⟩, ⟨.polynomial 32, [15, 18, 347], ⟨areaIndex (3,4,9), true, (2619/6250)⟩⟩, ⟨.polynomial 34, [359, 88, 23], ⟨areaIndex (3,1,8), true, (40443/100000)⟩⟩, ⟨.polynomial 35, [360, 30, 90], ⟨areaIndex (3,1,9), true, (403701/1000000)⟩⟩, ⟨.polynomial 36, [357, 354, 15], ⟨areaIndex (4,5,1), true, (41789/125000)⟩⟩, ⟨.polynomial 38, [16, 347, 24], ⟨areaIndex (5,1,8), true, (420187/1000000)⟩⟩, ⟨.polynomial 39, [1], ⟨areaIndex (3,4,1), false, (83211/125000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,4,1), false, (83211/125000)⟩, ⟨areaIndex (5,1,8), true, (420187/1000000)⟩, ⟨areaIndex (4,5,1), true, (41789/125000)⟩, ⟨areaIndex (3,1,9), true, (403701/1000000)⟩, ⟨areaIndex (3,1,8), true, (40443/100000)⟩, ⟨areaIndex (3,4,9), true, (2619/6250)⟩, ⟨areaIndex (3,4,5), true, (83313/250000)⟩, ⟨areaIndex (1,6,9), false, (385379/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 39, [59], ⟨areaIndex (4,5,1), false, (511657/1000000)⟩⟩, ⟨.polynomial 40, [7], ⟨areaIndex (3,5,1), false, (166687/250000)⟩⟩, ⟨.polynomial 40, [59], ⟨areaIndex (3,4,5), false, (63933/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [347, 33, 39, 79, 17, 387, 59], ⟨areaIndex (3,6,8), true, (47141/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [347, 35, 393, 80, 399, 14, 5], ⟨areaIndex (5,1,6), true, (13731/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [348, 36, 394, 81, 395, 13, 44], ⟨areaIndex (1,6,9), true, (188837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [348, 378, 43, 82, 21, 393, 11], ⟨areaIndex (3,4,6), true, (43861/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [348, 3, 396, 32, 48, 66, 51], ⟨areaIndex (4,1,6), true, (24439/125000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (4,1,6), true, (24439/125000)⟩, ⟨areaIndex (3,4,6), true, (43861/200000)⟩, ⟨areaIndex (1,6,9), true, (188837/1000000)⟩, ⟨areaIndex (5,1,6), true, (13731/62500)⟩, ⟨areaIndex (3,6,8), true, (47141/250000)⟩, ⟨areaIndex (3,4,5), false, (63933/125000)⟩, ⟨areaIndex (3,5,1), false, (166687/250000)⟩, ⟨areaIndex (4,5,1), false, (511657/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [349, 4, 397, 33, 31, 29, 362], ⟨areaIndex (4,6,7), true, (103519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [350, 5, 398, 34, 76, 64, 35], ⟨areaIndex (1,6,7), true, (4093/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [348, 4, 382, 27, 57, 67, 52], ⟨areaIndex (3,5,6), true, (97803/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [349, 5, 383, 28, 77, 66, 35], ⟨areaIndex (3,6,7), true, (163833/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [9, 372, 378, 33, 24, 23, 406], ⟨areaIndex (0,7,9), true, (49833/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [10, 373, 379, 34, 10], ⟨areaIndex (3,4,7), false, (40683/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 374, 380, 35, 14, 12], ⟨areaIndex (3,1,7), false, (13633/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [12, 375, 381, 36, 72, 17], ⟨areaIndex (5,1,7), true, (149619/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (5,1,7), true, (149619/1000000)⟩, ⟨areaIndex (3,1,7), false, (13633/25000)⟩, ⟨areaIndex (3,4,7), false, (40683/125000)⟩, ⟨areaIndex (0,7,9), true, (49833/250000)⟩, ⟨areaIndex (3,6,7), true, (163833/1000000)⟩, ⟨areaIndex (3,5,6), true, (97803/500000)⟩, ⟨areaIndex (1,6,7), true, (4093/25000)⟩, ⟨areaIndex (4,6,7), true, (103519/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [13, 376, 382, 37, 19, 68, 367], ⟨areaIndex (1,7,9), true, (10059/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [14, 377, 383, 38, 51, 68, 91], ⟨areaIndex (6,7,9), true, (38451/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 10, 382, 11, 426, 34, 425], ⟨areaIndex (0,2,6), true, (136583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [19, 11, 383, 12, 19], ⟨areaIndex (3,4,6), false, (47147/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,8, false⟩, [20, 12, 384, 13, 355, 379, 349], ⟨areaIndex (5,6,8), false, (9869/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [19, 16, 385, 10, 357, 379, 351], ⟨areaIndex (4,6,9), false, (631909/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [20, 17, 386, 11, 20], ⟨areaIndex (5,1,6), false, (189071/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 13, 11, 387, 392, 67, 377], ⟨areaIndex (4,6,8), true, (2243/20000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (4,6,8), true, (2243/20000)⟩, ⟨areaIndex (5,1,6), false, (189071/500000)⟩, ⟨areaIndex (4,6,9), false, (631909/1000000)⟩, ⟨areaIndex (5,6,8), false, (9869/15625)⟩, ⟨areaIndex (3,4,6), false, (47147/125000)⟩, ⟨areaIndex (0,2,6), true, (136583/1000000)⟩, ⟨areaIndex (6,7,9), true, (38451/250000)⟩, ⟨areaIndex (1,7,9), true, (10059/50000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [9, 14, 12, 388, 66, 375, 372], ⟨areaIndex (5,6,9), true, (14019/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [358, 19, 59, 389, 391, 9, 373], ⟨areaIndex (5,6,7), true, (103661/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [25, 10, 383, 386, 32, 85], ⟨areaIndex (3,4,7), true, (29867/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [26, 11, 384, 387, 396, 83, 31], ⟨areaIndex (3,7,8), true, (201337/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,1, true⟩, [27, 12, 385, 388, 27], ⟨areaIndex (5,1,7), false, (325657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [28, 13, 386, 389, 5, 78, 57], ⟨areaIndex (6,7,8), true, (31507/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 12, 383, 21, 71, 423, 420], ⟨areaIndex (0,1,7), true, (10313/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [10, 1, 380, 5, 78, 416, 415], ⟨areaIndex (2,3,7), true, (51701/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,3,7), true, (51701/500000)⟩, ⟨areaIndex (0,1,7), true, (10313/100000)⟩, ⟨areaIndex (6,7,8), true, (31507/200000)⟩, ⟨areaIndex (5,1,7), false, (325657/1000000)⟩, ⟨areaIndex (3,7,8), true, (201337/1000000)⟩, ⟨areaIndex (3,4,7), true, (29867/200000)⟩, ⟨areaIndex (5,6,7), true, (103661/1000000)⟩, ⟨areaIndex (5,6,9), true, (14019/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 70, [13, 421, 63], ⟨areaIndex (0,2,8), true, (196559/500000)⟩⟩, ⟨.polynomial 71, [14, 70, 405], ⟨areaIndex (0,2,9), true, (393973/1000000)⟩⟩, ⟨.polynomial 41, [59, 72, 27], ⟨areaIndex (0,3,4), true, (52007/125000)⟩⟩, ⟨.polynomial 0, [60, 424, 31], ⟨areaIndex (0,3,8), true, (75767/200000)⟩⟩, ⟨.polynomial 45, [66, 53, 31], ⟨areaIndex (2,5,1), true, (104257/250000)⟩⟩, ⟨.polynomial 1, [54, 409, 31], ⟨areaIndex (2,1,9), true, (2369/6250)⟩⟩, ⟨.polynomial 46, [31, 402, 30], ⟨areaIndex (3,4,1), true, (507817/1000000)⟩⟩, ⟨.polynomial 47, [12, 63, 392], ⟨areaIndex (3,4,9), true, (421123/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,4,9), true, (421123/1000000)⟩, ⟨areaIndex (3,4,1), true, (507817/1000000)⟩, ⟨areaIndex (2,1,9), true, (2369/6250)⟩, ⟨areaIndex (2,5,1), true, (104257/250000)⟩, ⟨areaIndex (0,3,8), true, (75767/200000)⟩, ⟨areaIndex (0,3,4), true, (52007/125000)⟩, ⟨areaIndex (0,2,9), true, (393973/1000000)⟩, ⟨areaIndex (0,2,8), true, (196559/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 48, [29, 404, 35], ⟨areaIndex (3,5,1), true, (254151/500000)⟩⟩, ⟨.polynomial 3, [407, 13, 390], ⟨areaIndex (3,5,8), true, (387337/1000000)⟩⟩, ⟨.polynomial 49, [406, 30, 32], ⟨areaIndex (3,1,7), true, (420553/1000000)⟩⟩, ⟨.polynomial 50, [407, 39, 71], ⟨areaIndex (3,1,8), true, (412221/1000000)⟩⟩, ⟨.polynomial 51, [408, 78, 38], ⟨areaIndex (3,1,9), true, (411771/1000000)⟩⟩, ⟨.polynomial 5, [402, 398, 28], ⟨areaIndex (4,1,9), true, (19359/50000)⟩⟩, ⟨.polynomial 52, [37, 399, 28], ⟨areaIndex (4,6,9), true, (350323/1000000)⟩⟩, ⟨.polynomial 53, [31, 396, 73], ⟨areaIndex (5,1,8), true, (210747/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (5,1,8), true, (210747/500000)⟩, ⟨areaIndex (4,6,9), true, (350323/1000000)⟩, ⟨areaIndex (4,1,9), true, (19359/50000)⟩, ⟨areaIndex (3,1,9), true, (411771/1000000)⟩, ⟨areaIndex (3,1,8), true, (412221/1000000)⟩, ⟨areaIndex (3,1,7), true, (420553/1000000)⟩, ⟨areaIndex (3,5,8), true, (387337/1000000)⟩, ⟨areaIndex (3,5,1), true, (254151/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 54, [22, 397, 18], ⟨areaIndex (5,6,8), true, (88549/250000)⟩⟩, ⟨.polynomial 74, [436, 83, 434, 9, 29], ⟨areaIndex (2,3,9), true, (135873/1000000)⟩⟩, ⟨.polynomial 75, [435, 8, 434, 39, 63], ⟨areaIndex (2,3,5), true, (140701/1000000)⟩⟩, ⟨.polynomial 76, [9, 6, 93, 7, 49], ⟨areaIndex (3,8,9), true, (6723/20000)⟩⟩, ⟨.polynomial 57, [17, 406, 75, 421, 38], ⟨areaIndex (0,4,8), true, (14699/100000)⟩⟩, ⟨.polynomial 9, [14, 407, 422, 410, 39], ⟨areaIndex (4,1,8), true, (1073/6250)⟩⟩, ⟨.polynomial 61, [17, 402, 74, 405, 25], ⟨areaIndex (2,5,9), true, (147127/1000000)⟩⟩, ⟨.polynomial 12, [14, 403, 421, 406, 26], ⟨areaIndex (3,5,9), true, (171717/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (3,5,9), true, (171717/1000000)⟩, ⟨areaIndex (2,5,9), true, (147127/1000000)⟩, ⟨areaIndex (4,1,8), true, (1073/6250)⟩, ⟨areaIndex (0,4,8), true, (14699/100000)⟩, ⟨areaIndex (3,8,9), true, (6723/20000)⟩, ⟨areaIndex (2,3,5), true, (140701/1000000)⟩, ⟨areaIndex (2,3,9), true, (135873/1000000)⟩, ⟨areaIndex (5,6,8), true, (88549/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 77, [449, 10, 446, 48, 63], ⟨areaIndex (0,4,1), true, (28123/200000)⟩⟩, ⟨.polynomial 78, [452, 85, 450, 9, 34], ⟨areaIndex (0,1,8), true, (27159/200000)⟩⟩, ⟨.polynomial 79, [14, 12, 13, 4, 58], ⟨areaIndex (1,8,9), true, (10811/31250)⟩⟩, ⟨.polynomial 80, [20, 448, 5, 84, 428, 452, 393], ⟨areaIndex (0,4,6), true, (105181/1000000)⟩⟩, ⟨.polynomial 63, [14, 85, 15, 0, 20, 453, 60], ⟨areaIndex (0,6,9), true, (180469/1000000)⟩⟩, ⟨.polynomial 14, [20, 450, 13, 86, 19, 454, 395], ⟨areaIndex (0,5,6), true, (36027/200000)⟩⟩, ⟨.polynomial 96, [448, 451, 426, 29, 447, 4, 403], ⟨areaIndex (2,1,6), true, (20097/200000)⟩⟩, ⟨.polynomial 97, [448, 96, 435, 27, 13, 452, 406], ⟨areaIndex (3,6,9), true, (70103/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,6,9), true, (70103/500000)⟩, ⟨areaIndex (2,1,6), true, (20097/200000)⟩, ⟨areaIndex (0,5,6), true, (36027/200000)⟩, ⟨areaIndex (0,6,9), true, (180469/1000000)⟩, ⟨areaIndex (0,4,6), true, (105181/1000000)⟩, ⟨areaIndex (1,8,9), true, (10811/31250)⟩, ⟨areaIndex (0,1,8), true, (27159/200000)⟩, ⟨areaIndex (0,4,1), true, (28123/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 81, [18, 28, 19, 11, 24, 6, 64], ⟨areaIndex (0,8,9), true, (397167/1000000)⟩⟩, ⟨.polynomial 15, [26, 437, 19, 450, 25, 2, 398], ⟨areaIndex (2,4,6), true, (90979/500000)⟩⟩, ⟨.polynomial 64, [18, 451, 22, 96, 24, 3, 64], ⟨areaIndex (2,6,8), true, (179071/1000000)⟩⟩, ⟨.polynomial 82, [26, 439, 418, 452, 11, 4, 400], ⟨areaIndex (2,5,6), true, (26513/250000)⟩⟩, ⟨.polynomial 83, [22, 452, 23, 448, 28, 77, 68], ⟨areaIndex (2,8,9), true, (359219/1000000)⟩⟩, ⟨.polynomial 84, [462, 0, 458, 31, 11, 441, 411], ⟨areaIndex (1,6,8), true, (5649/40000)⟩⟩, ⟨.polynomial 85, [22, 20, 26, 15, 28, 32, 68], ⟨areaIndex (2,8,9), true, (397053/1000000)⟩⟩, ⟨.polynomial 18, [428, 29, 425, 30, 17, 437, 68], ⟨areaIndex (1,7,8), true, (194071/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (1,7,8), true, (194071/1000000)⟩, ⟨areaIndex (2,8,9), true, (397053/1000000)⟩, ⟨areaIndex (1,6,8), true, (5649/40000)⟩, ⟨areaIndex (2,8,9), true, (359219/1000000)⟩, ⟨areaIndex (2,5,6), true, (26513/250000)⟩, ⟨areaIndex (2,6,8), true, (179071/1000000)⟩, ⟨areaIndex (2,4,6), true, (90979/500000)⟩, ⟨areaIndex (0,8,9), true, (397167/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 98, [479, 8, 462, 457, 38, 436, 410], ⟨areaIndex (0,3,6), true, (12667/125000)⟩⟩, ⟨.polynomial 23, [439, 27, 421, 34, 17, 430, 72], ⟨areaIndex (3,7,9), true, (6059/31250)⟩⟩, ⟨.polynomial 86, [481, 427, 464, 96, 40, 431, 412], ⟨areaIndex (0,4,7), true, (1279/12500)⟩⟩, ⟨.polynomial 87, [84, 428, 4, 432, 37, 429, 403], ⟨areaIndex (2,4,7), true, (157357/1000000)⟩⟩, ⟨.polynomial 88, [32, 429, 24, 433, 31, 430, 404], ⟨areaIndex (3,4,7), true, (78183/500000)⟩⟩, ⟨.polynomial 89, [485, 426, 461, 96, 44, 443, 418], ⟨areaIndex (2,5,7), true, (102161/1000000)⟩⟩, ⟨.polynomial 91, [34, 426, 19, 444, 33, 427, 410], ⟨areaIndex (5,1,7), true, (19711/125000)⟩⟩, ⟨.polynomial 99, [487, 9, 463, 472, 46, 443, 420], ⟨areaIndex (2,1,6), true, (101363/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,1,6), true, (101363/1000000)⟩, ⟨areaIndex (5,1,7), true, (19711/125000)⟩, ⟨areaIndex (2,5,7), true, (102161/1000000)⟩, ⟨areaIndex (3,4,7), true, (78183/500000)⟩, ⟨areaIndex (2,4,7), true, (157357/1000000)⟩, ⟨areaIndex (0,4,7), true, (1279/12500)⟩, ⟨areaIndex (3,7,9), true, (6059/31250)⟩, ⟨areaIndex (0,3,6), true, (12667/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 25, [61, 20, 14], ⟨areaIndex (0,2,4), true, (211861/500000)⟩⟩, ⟨.polynomial 94, [8, 21, 74], ⟨areaIndex (0,3,4), true, (212911/500000)⟩⟩, ⟨.polynomial 26, [9, 471, 78], ⟨areaIndex (0,3,8), true, (3829/10000)⟩⟩, ⟨.polynomial 26, [10, 424, 472], ⟨areaIndex (3,6,8), false, (190623/500000)⟩⟩, ⟨.polynomial 67, [11, 23, 20], ⟨areaIndex (0,3,9), true, (422011/1000000)⟩⟩, ⟨.polynomial 27, [10, 72, 438], ⟨areaIndex (0,4,9), true, (98663/250000)⟩⟩, ⟨.polynomial 100, [10, 8, 446], ⟨areaIndex (2,4,5), true, (176259/500000)⟩⟩, ⟨.polynomial 95, [19, 7, 82], ⟨areaIndex (2,5,1), true, (427111/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,5,1), true, (427111/1000000)⟩, ⟨areaIndex (2,4,5), true, (176259/500000)⟩, ⟨areaIndex (0,4,9), true, (98663/250000)⟩, ⟨areaIndex (0,3,9), true, (422011/1000000)⟩, ⟨areaIndex (3,6,8), false, (190623/500000)⟩, ⟨areaIndex (0,3,8), true, (3829/10000)⟩, ⟨areaIndex (0,3,4), true, (212911/500000)⟩, ⟨areaIndex (0,2,4), true, (211861/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 68, [8, 21, 18], ⟨areaIndex (2,1,8), true, (421659/1000000)⟩⟩, ⟨.polynomial 30, [9, 461, 83], ⟨areaIndex (2,1,9), true, (479/1250)⟩⟩, ⟨.polynomial 30, [10, 428, 462], ⟨areaIndex (1,6,9), false, (381219/1000000)⟩⟩, ⟨.polynomial 31, [14, 457, 451], ⟨areaIndex (3,4,5), true, (171183/500000)⟩⟩, ⟨.polynomial 101, [92, 47, 422], ⟨areaIndex (3,4,9), false, (829499/1000000)⟩⟩, ⟨.polynomial 32, [16, 19, 446], ⟨areaIndex (3,4,9), true, (221627/500000)⟩⟩, ⟨.polynomial 34, [458, 90, 24], ⟨areaIndex (3,1,8), true, (422789/1000000)⟩⟩, ⟨.polynomial 35, [459, 31, 89], ⟨areaIndex (3,1,9), true, (422043/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,1,9), true, (422043/1000000)⟩, ⟨areaIndex (3,1,8), true, (422789/1000000)⟩, ⟨areaIndex (3,4,9), true, (221627/500000)⟩, ⟨areaIndex (3,4,9), false, (829499/1000000)⟩, ⟨areaIndex (3,4,5), true, (171183/500000)⟩, ⟨areaIndex (1,6,9), false, (381219/1000000)⟩, ⟨areaIndex (2,1,9), true, (479/1250)⟩, ⟨areaIndex (2,1,8), true, (421659/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 36, [456, 453, 17], ⟨areaIndex (4,5,1), true, (42961/125000)⟩⟩, ⟨.polynomial 38, [18, 446, 25], ⟨areaIndex (5,1,8), true, (444759/1000000)⟩⟩, ⟨.polynomial 39, [1], ⟨areaIndex (3,4,1), false, (82039/125000)⟩⟩, ⟨.polynomial 39, [60], ⟨areaIndex (4,5,1), false, (492183/1000000)⟩⟩, ⟨.polynomial 40, [8], ⟨areaIndex (3,5,1), false, (328817/500000)⟩⟩, ⟨.polynomial 40, [60], ⟨areaIndex (3,4,5), false, (245849/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [445, 35, 491, 83, 497, 14, 4], ⟨areaIndex (5,1,6), true, (46091/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [446, 36, 492, 84, 493, 13, 44], ⟨areaIndex (1,6,9), true, (199913/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (1,6,9), true, (199913/1000000)⟩, ⟨areaIndex (5,1,6), true, (46091/200000)⟩, ⟨areaIndex (3,4,5), false, (245849/500000)⟩, ⟨areaIndex (3,5,1), false, (328817/500000)⟩, ⟨areaIndex (4,5,1), false, (492183/1000000)⟩, ⟨areaIndex (3,4,1), false, (82039/125000)⟩, ⟨areaIndex (5,1,8), true, (444759/1000000)⟩, ⟨areaIndex (4,5,1), true, (42961/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [446, 476, 43, 85, 22, 491, 10], ⟨areaIndex (3,4,6), true, (229889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [447, 477, 44, 86, 22, 489, 53], ⟨areaIndex (3,6,8), true, (197539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [447, 0, 495, 33, 49, 67, 52], ⟨areaIndex (4,1,6), true, (41083/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [448, 1, 496, 34, 32, 30, 461], ⟨areaIndex (4,6,7), true, (106437/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [449, 2, 497, 35, 77, 65, 36], ⟨areaIndex (1,6,7), true, (42607/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [447, 5, 481, 29, 58, 68, 53], ⟨areaIndex (3,5,6), true, (102779/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [448, 6, 482, 30, 78, 67, 36], ⟨areaIndex (3,6,7), true, (8529/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [9, 471, 477, 34, 26, 25, 505], ⟨areaIndex (0,7,9), true, (212283/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,7,9), true, (212283/1000000)⟩, ⟨areaIndex (3,6,7), true, (8529/50000)⟩, ⟨areaIndex (3,5,6), true, (102779/500000)⟩, ⟨areaIndex (1,6,7), true, (42607/250000)⟩, ⟨areaIndex (4,6,7), true, (106437/1000000)⟩, ⟨areaIndex (4,1,6), true, (41083/200000)⟩, ⟨areaIndex (3,6,8), true, (197539/1000000)⟩, ⟨areaIndex (3,4,6), true, (229889/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [10, 472, 478, 35, 10], ⟨areaIndex (3,4,7), false, (152849/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [11, 473, 479, 36, 14, 12], ⟨areaIndex (3,1,7), false, (532999/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [12, 474, 480, 37, 73, 17], ⟨areaIndex (5,1,7), true, (32229/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [13, 475, 481, 38, 19, 69, 466], ⟨areaIndex (1,7,9), true, (52719/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [14, 476, 482, 39, 52, 69, 91], ⟨areaIndex (6,7,9), true, (32501/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 10, 481, 12, 525, 36, 524], ⟨areaIndex (0,2,6), true, (139863/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [19, 11, 482, 13, 19], ⟨areaIndex (3,4,6), false, (357897/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [18, 16, 483, 9, 26, 477, 449], ⟨areaIndex (4,6,9), false, (154919/250000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,6,9), false, (154919/250000)⟩, ⟨areaIndex (3,4,6), false, (357897/1000000)⟩, ⟨areaIndex (0,2,6), true, (139863/1000000)⟩, ⟨areaIndex (6,7,9), true, (32501/200000)⟩, ⟨areaIndex (1,7,9), true, (52719/250000)⟩, ⟨areaIndex (5,1,7), true, (32229/200000)⟩, ⟨areaIndex (3,1,7), false, (532999/1000000)⟩, ⟨areaIndex (3,4,7), false, (152849/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [19, 17, 484, 10, 19], ⟨areaIndex (5,1,6), false, (89769/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 12, 10, 485, 490, 67, 475], ⟨areaIndex (4,6,8), true, (5909/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [8, 13, 11, 486, 66, 473, 470], ⟨areaIndex (5,6,9), true, (118169/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [456, 19, 59, 487, 489, 8, 471], ⟨areaIndex (5,6,7), true, (53423/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 9, 481, 484, 64, 62, 517], ⟨areaIndex (0,6,7), true, (28363/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [25, 10, 482, 485, 33, 86], ⟨areaIndex (3,4,7), true, (32129/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [26, 11, 483, 486, 495, 84, 31], ⟨areaIndex (3,7,8), true, (210931/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,1, true⟩, [27, 12, 484, 487, 27], ⟨areaIndex (5,1,7), false, (306183/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (5,1,7), false, (306183/1000000)⟩, ⟨areaIndex (3,7,8), true, (210931/1000000)⟩, ⟨areaIndex (3,4,7), true, (32129/200000)⟩, ⟨areaIndex (0,6,7), true, (28363/250000)⟩, ⟨areaIndex (5,6,7), true, (53423/500000)⟩, ⟨areaIndex (5,6,9), true, (118169/1000000)⟩, ⟨areaIndex (4,6,8), true, (5909/50000)⟩, ⟨areaIndex (5,1,6), false, (89769/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [28, 13, 485, 488, 6, 79, 58], ⟨areaIndex (6,7,8), true, (16713/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 12, 482, 21, 72, 522, 519], ⟨areaIndex (0,1,7), true, (52743/500000)⟩⟩, ⟨.polynomial 70, [12, 519, 63], ⟨areaIndex (0,2,8), true, (205967/500000)⟩⟩, ⟨.polynomial 71, [13, 70, 503], ⟨areaIndex (0,2,9), true, (103333/250000)⟩⟩, ⟨.polynomial 41, [59, 72, 27], ⟨areaIndex (0,3,4), true, (218203/500000)⟩⟩, ⟨.polynomial 102, [60, 8, 22], ⟨areaIndex (0,3,7), true, (48171/125000)⟩⟩, ⟨.polynomial 0, [61, 523, 28], ⟨areaIndex (0,3,8), true, (627/1600)⟩⟩, ⟨.polynomial 73, [69, 55, 28], ⟨areaIndex (2,4,1), true, (15273/31250)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,4,1), true, (15273/31250)⟩, ⟨areaIndex (0,3,8), true, (627/1600)⟩, ⟨areaIndex (0,3,7), true, (48171/125000)⟩, ⟨areaIndex (0,3,4), true, (218203/500000)⟩, ⟨areaIndex (0,2,9), true, (103333/250000)⟩, ⟨areaIndex (0,2,8), true, (205967/500000)⟩, ⟨areaIndex (0,1,7), true, (52743/500000)⟩, ⟨areaIndex (6,7,8), true, (16713/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 45, [68, 56, 33], ⟨areaIndex (2,5,1), true, (43787/100000)⟩⟩, ⟨.polynomial 1, [57, 509, 33], ⟨areaIndex (2,1,9), true, (98569/250000)⟩⟩, ⟨.polynomial 46, [33, 502, 31], ⟨areaIndex (3,4,1), true, (33019/62500)⟩⟩, ⟨.polynomial 47, [13, 65, 492], ⟨areaIndex (3,4,9), true, (447533/1000000)⟩⟩, ⟨.polynomial 48, [30, 504, 37], ⟨areaIndex (3,5,1), true, (529013/1000000)⟩⟩, ⟨.polynomial 3, [507, 14, 490], ⟨areaIndex (3,5,8), true, (396931/1000000)⟩⟩, ⟨.polynomial 49, [506, 31, 33], ⟨areaIndex (3,1,7), true, (54251/125000)⟩⟩, ⟨.polynomial 50, [507, 37, 73], ⟨areaIndex (3,1,8), true, (107941/250000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (3,1,8), true, (107941/250000)⟩, ⟨areaIndex (3,1,7), true, (54251/125000)⟩, ⟨areaIndex (3,5,8), true, (396931/1000000)⟩, ⟨areaIndex (3,5,1), true, (529013/1000000)⟩, ⟨areaIndex (3,4,9), true, (447533/1000000)⟩, ⟨areaIndex (3,4,1), true, (33019/62500)⟩, ⟨areaIndex (2,1,9), true, (98569/250000)⟩, ⟨areaIndex (2,5,1), true, (43787/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 51, [508, 80, 40], ⟨areaIndex (3,1,9), true, (433119/1000000)⟩⟩, ⟨.polynomial 5, [502, 498, 29], ⟨areaIndex (4,1,9), true, (99219/250000)⟩⟩, ⟨.polynomial 52, [38, 499, 29], ⟨areaIndex (4,6,9), true, (180971/500000)⟩⟩, ⟨.polynomial 53, [32, 496, 75], ⟨areaIndex (5,1,8), true, (56027/125000)⟩⟩, ⟨.polynomial 54, [24, 497, 19], ⟨areaIndex (5,6,8), true, (5734/15625)⟩⟩, ⟨.polynomial 74, [536, 85, 534, 9, 30], ⟨areaIndex (2,3,9), true, (38181/250000)⟩⟩, ⟨.polynomial 75, [535, 8, 534, 40, 66], ⟨areaIndex (2,3,5), true, (146969/1000000)⟩⟩, ⟨.polynomial 76, [9, 6, 95, 7, 50], ⟨areaIndex (3,8,9), true, (187079/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (3,8,9), true, (187079/500000)⟩, ⟨areaIndex (2,3,5), true, (146969/1000000)⟩, ⟨areaIndex (2,3,9), true, (38181/250000)⟩, ⟨areaIndex (5,6,8), true, (5734/15625)⟩, ⟨areaIndex (5,1,8), true, (56027/125000)⟩, ⟨areaIndex (4,6,9), true, (180971/500000)⟩, ⟨areaIndex (4,1,9), true, (99219/250000)⟩, ⟨areaIndex (3,1,9), true, (433119/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 57, [19, 506, 77, 521, 39], ⟨areaIndex (0,4,8), true, (40973/250000)⟩⟩, ⟨.polynomial 103, [540, 99, 17, 522, 54], ⟨areaIndex (2,4,8), true, (93581/1000000)⟩⟩, ⟨.polynomial 7, [67, 511, 18, 514, 54], ⟨areaIndex (2,4,7), true, (79479/500000)⟩⟩, ⟨.polynomial 9, [16, 509, 524, 512, 42], ⟨areaIndex (4,1,8), true, (94507/500000)⟩⟩, ⟨.polynomial 61, [19, 504, 78, 507, 28], ⟨areaIndex (2,5,9), true, (41007/250000)⟩⟩, ⟨.polynomial 12, [16, 505, 523, 508, 29], ⟨areaIndex (3,5,9), true, (18893/100000)⟩⟩, ⟨.polynomial 77, [551, 12, 548, 51, 67], ⟨areaIndex (0,4,1), true, (146931/1000000)⟩⟩, ⟨.polynomial 78, [554, 89, 552, 11, 38], ⟨areaIndex (0,1,8), true, (19083/125000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,1,8), true, (19083/125000)⟩, ⟨areaIndex (0,4,1), true, (146931/1000000)⟩, ⟨areaIndex (3,5,9), true, (18893/100000)⟩, ⟨areaIndex (2,5,9), true, (41007/250000)⟩, ⟨areaIndex (4,1,8), true, (94507/500000)⟩, ⟨areaIndex (2,4,7), true, (79479/500000)⟩, ⟨areaIndex (2,4,8), true, (93581/1000000)⟩, ⟨areaIndex (0,4,8), true, (40973/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 79, [16, 14, 15, 4, 61], ⟨areaIndex (1,8,9), true, (192913/500000)⟩⟩, ⟨.polynomial 104, [29, 512, 551, 4, 499], ⟨areaIndex (0,5,9), true, (93287/1000000)⟩⟩, ⟨.polynomial 80, [23, 551, 6, 89, 531, 555, 496], ⟨areaIndex (0,4,6), true, (223/2000)⟩⟩, ⟨.polynomial 63, [17, 90, 18, 0, 23, 556, 64], ⟨areaIndex (0,6,9), true, (49569/250000)⟩⟩, ⟨.polynomial 14, [23, 553, 16, 91, 22, 557, 498], ⟨areaIndex (0,5,6), true, (190627/1000000)⟩⟩, ⟨.polynomial 96, [551, 554, 529, 34, 550, 5, 506], ⟨areaIndex (2,1,6), true, (106251/1000000)⟩⟩, ⟨.polynomial 97, [551, 101, 538, 31, 16, 555, 509], ⟨areaIndex (3,6,9), true, (76083/500000)⟩⟩, ⟨.polynomial 81, [21, 32, 22, 14, 27, 7, 68], ⟨areaIndex (0,8,9), true, (224613/500000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,8,9), true, (224613/500000)⟩, ⟨areaIndex (3,6,9), true, (76083/500000)⟩, ⟨areaIndex (2,1,6), true, (106251/1000000)⟩, ⟨areaIndex (0,5,6), true, (190627/1000000)⟩, ⟨areaIndex (0,6,9), true, (49569/250000)⟩, ⟨areaIndex (0,4,6), true, (223/2000)⟩, ⟨areaIndex (0,5,9), true, (93287/1000000)⟩, ⟨areaIndex (1,8,9), true, (192913/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 15, [29, 540, 22, 553, 28, 2, 501], ⟨areaIndex (2,4,6), true, (48403/250000)⟩⟩, ⟨.polynomial 64, [21, 554, 25, 101, 27, 3, 68], ⟨areaIndex (2,6,8), true, (98571/500000)⟩⟩, ⟨.polynomial 82, [29, 542, 521, 555, 12, 4, 503], ⟨areaIndex (2,5,6), true, (112929/1000000)⟩⟩, ⟨.polynomial 83, [25, 555, 26, 17, 31, 82, 72], ⟨areaIndex (2,8,9), true, (405519/1000000)⟩⟩, ⟨.polynomial 105, [576, 544, 536, 40, 565, 22, 510], ⟨areaIndex (0,3,6), true, (106487/1000000)⟩⟩, ⟨.polynomial 84, [566, 1, 562, 35, 13, 545, 515], ⟨areaIndex (1,6,8), true, (76947/500000)⟩⟩, ⟨.polynomial 85, [26, 24, 30, 17, 32, 36, 73], ⟨areaIndex (2,8,9), true, (112439/250000)⟩⟩, ⟨.polynomial 18, [532, 33, 529, 34, 19, 541, 73], ⟨areaIndex (1,7,8), true, (210883/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (1,7,8), true, (210883/1000000)⟩, ⟨areaIndex (2,8,9), true, (112439/250000)⟩, ⟨areaIndex (1,6,8), true, (76947/500000)⟩, ⟨areaIndex (0,3,6), true, (106487/1000000)⟩, ⟨areaIndex (2,8,9), true, (405519/1000000)⟩, ⟨areaIndex (2,5,6), true, (112929/1000000)⟩, ⟨areaIndex (2,6,8), true, (98571/500000)⟩, ⟨areaIndex (2,4,6), true, (48403/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 106, [42, 20, 49, 17, 41, 533, 77], ⟨areaIndex (0,7,8), true, (106867/500000)⟩⟩, ⟨.polynomial 23, [543, 31, 525, 38, 19, 534, 77], ⟨areaIndex (3,7,9), true, (42103/200000)⟩⟩, ⟨.polynomial 86, [585, 531, 568, 23, 46, 535, 516], ⟨areaIndex (0,4,7), true, (53747/500000)⟩⟩, ⟨.polynomial 87, [90, 532, 4, 536, 41, 533, 507], ⟨areaIndex (2,4,7), true, (170593/1000000)⟩⟩, ⟨.polynomial 88, [36, 533, 28, 537, 35, 534, 508], ⟨areaIndex (3,4,7), true, (167001/1000000)⟩⟩, ⟨.polynomial 90, [46, 529, 13, 547, 96, 530, 513], ⟨areaIndex (0,5,7), true, (34049/200000)⟩⟩, ⟨.polynomial 91, [38, 530, 21, 548, 37, 531, 54], ⟨areaIndex (3,8,9), true, (37989/100000)⟩⟩, ⟨.polynomial 91, [39, 531, 22, 549, 38, 532, 515], ⟨areaIndex (5,1,7), true, (168573/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (5,1,7), true, (168573/1000000)⟩, ⟨areaIndex (3,8,9), true, (37989/100000)⟩, ⟨areaIndex (0,5,7), true, (34049/200000)⟩, ⟨areaIndex (3,4,7), true, (167001/1000000)⟩, ⟨areaIndex (2,4,7), true, (170593/1000000)⟩, ⟨areaIndex (0,4,7), true, (53747/500000)⟩, ⟨areaIndex (3,7,9), true, (42103/200000)⟩, ⟨areaIndex (0,7,8), true, (106867/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 99, [592, 10, 568, 577, 53, 548, 525], ⟨areaIndex (2,1,6), true, (2129/20000)⟩⟩, ⟨.polynomial 25, [67, 22, 16], ⟨areaIndex (0,2,4), true, (17799/40000)⟩⟩, ⟨.polynomial 94, [13, 23, 81], ⟨areaIndex (0,3,4), true, (111969/250000)⟩⟩, ⟨.polynomial 26, [14, 576, 81], ⟨areaIndex (0,3,8), true, (198513/500000)⟩⟩, ⟨.polynomial 67, [15, 24, 21], ⟨areaIndex (0,3,9), true, (456929/1000000)⟩⟩, ⟨.polynomial 27, [10, 77, 542], ⟨areaIndex (0,4,9), true, (412777/1000000)⟩⟩, ⟨.polynomial 95, [19, 5, 87], ⟨areaIndex (2,5,1), true, (224917/500000)⟩⟩, ⟨.polynomial 68, [6, 21, 17], ⟨areaIndex (2,1,8), true, (228743/500000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,1,8), true, (228743/500000)⟩, ⟨areaIndex (2,5,1), true, (224917/500000)⟩, ⟨areaIndex (0,4,9), true, (412777/1000000)⟩, ⟨areaIndex (0,3,9), true, (456929/1000000)⟩, ⟨areaIndex (0,3,8), true, (198513/500000)⟩, ⟨areaIndex (0,3,4), true, (111969/250000)⟩, ⟨areaIndex (0,2,4), true, (17799/40000)⟩, ⟨areaIndex (2,1,6), true, (2129/20000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 30, [7, 564, 88], ⟨areaIndex (2,1,9), true, (399363/1000000)⟩⟩, ⟨.polynomial 31, [12, 559, 553], ⟨areaIndex (3,4,5), true, (353001/1000000)⟩⟩, ⟨.polynomial 101, [95, 49, 524], ⟨areaIndex (3,4,9), false, (31951/40000)⟩⟩, ⟨.polynomial 32, [14, 17, 548], ⟨areaIndex (3,4,9), true, (117629/250000)⟩⟩, ⟨.polynomial 34, [560, 90, 22], ⟨areaIndex (3,1,8), true, (444433/1000000)⟩⟩, ⟨.polynomial 35, [561, 30, 93], ⟨areaIndex (3,1,9), true, (445079/1000000)⟩⟩, ⟨.polynomial 36, [558, 555, 14], ⟨areaIndex (4,5,1), true, (354573/1000000)⟩⟩, ⟨.polynomial 38, [15, 548, 23], ⟨areaIndex (5,1,8), true, (59057/125000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (5,1,8), true, (59057/125000)⟩, ⟨areaIndex (4,5,1), true, (354573/1000000)⟩, ⟨areaIndex (3,1,9), true, (445079/1000000)⟩, ⟨areaIndex (3,1,8), true, (444433/1000000)⟩, ⟨areaIndex (3,4,9), true, (117629/250000)⟩, ⟨areaIndex (3,4,9), false, (31951/40000)⟩, ⟨areaIndex (3,4,5), true, (353001/1000000)⟩, ⟨areaIndex (2,1,9), true, (399363/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 39, [1], ⟨areaIndex (3,4,1), false, (645427/1000000)⟩⟩, ⟨.polynomial 39, [62], ⟨areaIndex (4,5,1), false, (29481/62500)⟩⟩, ⟨.polynomial 40, [8], ⟨areaIndex (3,5,1), false, (646999/1000000)⟩⟩, ⟨.polynomial 40, [62], ⟨areaIndex (3,4,5), false, (470987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,4, true⟩, [547, 34, 593, 86, 18, 51], ⟨areaIndex (0,4,6), true, (111721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [548, 35, 594, 87, 26, 25, 559], ⟨areaIndex (4,6,7), true, (110501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [549, 36, 595, 88, 601, 15, 6], ⟨areaIndex (5,1,6), true, (242861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [550, 37, 596, 89, 597, 14, 46], ⟨areaIndex (1,6,9), true, (42731/200000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (1,6,9), true, (42731/200000)⟩, ⟨areaIndex (5,1,6), true, (242861/1000000)⟩, ⟨areaIndex (4,6,7), true, (110501/1000000)⟩, ⟨areaIndex (0,4,6), true, (111721/1000000)⟩, ⟨areaIndex (3,4,5), false, (470987/1000000)⟩, ⟨areaIndex (3,5,1), false, (646999/1000000)⟩, ⟨areaIndex (4,5,1), false, (29481/62500)⟩, ⟨areaIndex (3,4,1), false, (645427/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [550, 580, 44, 90, 21, 595, 12], ⟨areaIndex (3,4,6), true, (242073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [551, 581, 45, 91, 21, 593, 26], ⟨areaIndex (3,6,8), true, (42367/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [551, 0, 599, 37, 51, 71, 54], ⟨areaIndex (4,1,6), true, (216337/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [552, 1, 600, 38, 81, 68, 35], ⟨areaIndex (1,6,7), true, (89033/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [551, 561, 35, 30, 620, 61, 596], ⟨areaIndex (2,3,7), true, (1327/12500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [551, 5, 585, 28, 62, 72, 55], ⟨areaIndex (3,5,6), true, (108229/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [552, 6, 586, 29, 1, 71, 36], ⟨areaIndex (3,6,7), true, (2788/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [11, 575, 581, 34, 26, 25, 53], ⟨areaIndex (0,7,9), true, (14261/62500)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,7,9), true, (14261/62500)⟩, ⟨areaIndex (3,6,7), true, (2788/15625)⟩, ⟨areaIndex (3,5,6), true, (108229/500000)⟩, ⟨areaIndex (2,3,7), true, (1327/12500)⟩, ⟨areaIndex (1,6,7), true, (89033/500000)⟩, ⟨areaIndex (4,1,6), true, (216337/1000000)⟩, ⟨areaIndex (3,6,8), true, (42367/200000)⟩, ⟨areaIndex (3,4,6), true, (242073/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [12, 576, 582, 35, 12], ⟨areaIndex (3,4,7), false, (284987/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [13, 577, 583, 36, 16, 14], ⟨areaIndex (3,1,7), false, (259467/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [14, 578, 584, 37, 77, 19], ⟨areaIndex (5,1,7), true, (17447/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [15, 579, 585, 38, 21, 73, 570], ⟨areaIndex (1,7,9), true, (222523/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [16, 580, 586, 39, 53, 73, 97], ⟨areaIndex (6,7,9), true, (21627/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [20, 10, 585, 12, 629, 35, 628], ⟨areaIndex (0,2,6), true, (35929/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [21, 11, 586, 13, 21], ⟨areaIndex (3,4,6), false, (33609/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [22, 12, 587, 14, 29, 20], ⟨areaIndex (3,5,6), false, (57209/200000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (3,5,6), false, (57209/200000)⟩, ⟨areaIndex (3,4,6), false, (33609/100000)⟩, ⟨areaIndex (0,2,6), true, (35929/250000)⟩, ⟨areaIndex (6,7,9), true, (21627/125000)⟩, ⟨areaIndex (1,7,9), true, (222523/1000000)⟩, ⟨areaIndex (5,1,7), true, (17447/100000)⟩, ⟨areaIndex (3,1,7), false, (259467/500000)⟩, ⟨areaIndex (3,4,7), false, (284987/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [21, 17, 588, 10, 23, 25], ⟨areaIndex (4,1,6), false, (57151/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [22, 18, 589, 11, 30, 583, 555], ⟨areaIndex (4,6,9), false, (7449/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [23, 19, 590, 12, 23], ⟨areaIndex (5,1,6), false, (337541/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 15, 12, 591, 596, 71, 581], ⟨areaIndex (4,6,8), true, (126013/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [10, 16, 13, 592, 70, 579, 576], ⟨areaIndex (5,6,9), true, (125917/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [562, 21, 62, 593, 595, 10, 577], ⟨areaIndex (5,6,7), true, (55483/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [28, 11, 587, 590, 25, 65, 623], ⟨areaIndex (0,6,7), true, (29793/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [29, 12, 588, 591, 37, 92], ⟨areaIndex (3,4,7), true, (86879/500000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,4,7), true, (86879/500000)⟩, ⟨areaIndex (0,6,7), true, (29793/250000)⟩, ⟨areaIndex (5,6,7), true, (55483/500000)⟩, ⟨areaIndex (5,6,9), true, (125917/1000000)⟩, ⟨areaIndex (4,6,8), true, (126013/1000000)⟩, ⟨areaIndex (5,1,6), false, (337541/1000000)⟩, ⟨areaIndex (4,6,9), false, (7449/12500)⟩, ⟨areaIndex (4,1,6), false, (57151/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [30, 13, 589, 592, 31, 29], ⟨areaIndex (3,1,7), false, (103771/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [31, 14, 590, 593, 602, 91, 36], ⟨areaIndex (3,7,8), true, (55553/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,1, true⟩, [32, 15, 591, 594, 32], ⟨areaIndex (5,1,7), false, (4464/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [33, 16, 592, 595, 7, 86, 61], ⟨areaIndex (6,7,8), true, (89509/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [10, 15, 589, 30, 77, 629, 626], ⟨areaIndex (0,1,7), true, (54329/500000)⟩⟩, ⟨.polynomial 107, [15, 32, 68], ⟨areaIndex (0,2,4), true, (449049/1000000)⟩⟩, ⟨.polynomial 108, [16, 73, 67], ⟨areaIndex (0,2,5), true, (55909/125000)⟩⟩, ⟨.polynomial 41, [66, 34, 30], ⟨areaIndex (0,3,4), true, (460281/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (0,3,4), true, (460281/1000000)⟩, ⟨areaIndex (0,2,5), true, (55909/125000)⟩, ⟨areaIndex (0,2,4), true, (449049/1000000)⟩, ⟨areaIndex (0,1,7), true, (54329/500000)⟩, ⟨areaIndex (6,7,8), true, (89509/500000)⟩, ⟨areaIndex (5,1,7), false, (4464/15625)⟩, ⟨areaIndex (3,7,8), true, (55553/250000)⟩, ⟨areaIndex (3,1,7), false, (103771/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 72, [67, 75, 26], ⟨areaIndex (0,3,5), true, (128393/250000)⟩⟩, ⟨.polynomial 102, [68, 10, 26], ⟨areaIndex (0,3,7), true, (404091/1000000)⟩⟩, ⟨.polynomial 0, [69, 631, 32], ⟨areaIndex (0,3,8), true, (205661/500000)⟩⟩, ⟨.polynomial 42, [64, 27, 596], ⟨areaIndex (0,4,9), true, (42867/100000)⟩⟩, ⟨.polynomial 73, [75, 59, 33], ⟨areaIndex (2,4,1), true, (516399/1000000)⟩⟩, ⟨.polynomial 45, [74, 60, 38], ⟨areaIndex (2,5,1), true, (2889/6250)⟩⟩, ⟨.polynomial 1, [61, 618, 38], ⟨areaIndex (2,1,9), true, (82621/200000)⟩⟩, ⟨.polynomial 2, [15, 613, 607], ⟨areaIndex (3,4,5), true, (179879/500000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (3,4,5), true, (179879/500000)⟩, ⟨areaIndex (2,1,9), true, (82621/200000)⟩, ⟨areaIndex (2,5,1), true, (2889/6250)⟩, ⟨areaIndex (2,4,1), true, (516399/1000000)⟩, ⟨areaIndex (0,4,9), true, (42867/100000)⟩, ⟨areaIndex (0,3,8), true, (205661/500000)⟩, ⟨areaIndex (0,3,7), true, (404091/1000000)⟩, ⟨areaIndex (0,3,5), true, (128393/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 46, [39, 612, 37], ⟨areaIndex (3,4,1), true, (55141/100000)⟩⟩, ⟨.polynomial 47, [17, 71, 602], ⟨areaIndex (3,4,9), true, (477273/1000000)⟩⟩, ⟨.polynomial 48, [36, 614, 43], ⟨areaIndex (3,5,1), true, (552319/1000000)⟩⟩, ⟨.polynomial 3, [617, 17, 600], ⟨areaIndex (3,5,8), true, (102053/250000)⟩⟩, ⟨.polynomial 49, [616, 37, 40], ⟨areaIndex (3,1,7), true, (224749/500000)⟩⟩, ⟨.polynomial 50, [617, 43, 79], ⟨areaIndex (3,1,8), true, (458729/1000000)⟩⟩, ⟨.polynomial 51, [618, 87, 46], ⟨areaIndex (3,1,9), true, (458821/1000000)⟩⟩, ⟨.polynomial 4, [615, 612, 36], ⟨areaIndex (4,5,1), true, (36047/100000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (4,5,1), true, (36047/100000)⟩, ⟨areaIndex (3,1,9), true, (458821/1000000)⟩, ⟨areaIndex (3,1,8), true, (458729/1000000)⟩, ⟨areaIndex (3,1,7), true, (224749/500000)⟩, ⟨areaIndex (3,5,8), true, (102053/250000)⟩, ⟨areaIndex (3,5,1), true, (552319/1000000)⟩, ⟨areaIndex (3,4,9), true, (477273/1000000)⟩, ⟨areaIndex (3,4,1), true, (55141/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 5, [613, 609, 36], ⟨areaIndex (4,1,9), true, (408523/1000000)⟩⟩, ⟨.polynomial 52, [51, 610, 36], ⟨areaIndex (4,6,9), true, (376517/1000000)⟩⟩, ⟨.polynomial 53, [39, 607, 82], ⟨areaIndex (5,1,8), true, (478353/1000000)⟩⟩, ⟨.polynomial 54, [29, 608, 23], ⟨areaIndex (5,6,8), true, (47873/125000)⟩⟩, ⟨.polynomial 109, [22, 649, 38, 107, 603], ⟨areaIndex (0,4,6), true, (113477/1000000)⟩⟩, ⟨.polynomial 110, [22, 633, 39, 104, 603], ⟨areaIndex (2,5,6), true, (14153/125000)⟩⟩, ⟨.polynomial 111, [649, 48, 647, 14, 39], ⟨areaIndex (2,3,5), true, (31889/200000)⟩⟩, ⟨.polynomial 74, [650, 96, 648, 13, 40], ⟨areaIndex (2,3,9), true, (174173/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,3,9), true, (174173/1000000)⟩, ⟨areaIndex (2,3,5), true, (31889/200000)⟩, ⟨areaIndex (2,5,6), true, (14153/125000)⟩, ⟨areaIndex (0,4,6), true, (113477/1000000)⟩, ⟨areaIndex (5,6,8), true, (47873/125000)⟩, ⟨areaIndex (5,1,8), true, (478353/1000000)⟩, ⟨areaIndex (4,6,9), true, (376517/1000000)⟩, ⟨areaIndex (4,1,9), true, (408523/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 112, [50, 10, 12, 628, 61], ⟨areaIndex (3,6,8), true, (212147/1000000)⟩⟩, ⟨.polynomial 76, [13, 10, 107, 11, 62], ⟨areaIndex (3,8,9), true, (423437/1000000)⟩⟩, ⟨.polynomial 57, [26, 620, 87, 635, 49], ⟨areaIndex (0,4,8), true, (92641/500000)⟩⟩, ⟨.polynomial 103, [654, 111, 22, 636, 66], ⟨areaIndex (2,4,8), true, (101643/1000000)⟩⟩, ⟨.polynomial 8, [20, 625, 19, 628, 66], ⟨areaIndex (3,4,7), true, (89823/500000)⟩⟩, ⟨.polynomial 9, [20, 623, 638, 626, 52], ⟨areaIndex (4,1,8), true, (21029/100000)⟩⟩, ⟨.polynomial 113, [29, 621, 665, 112, 67], ⟨areaIndex (0,5,9), true, (50489/500000)⟩⟩, ⟨.polynomial 114, [8, 52, 25, 637, 68], ⟨areaIndex (2,5,7), true, (54719/500000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (2,5,7), true, (54719/500000)⟩, ⟨areaIndex (0,5,9), true, (50489/500000)⟩, ⟨areaIndex (4,1,8), true, (21029/100000)⟩, ⟨areaIndex (3,4,7), true, (89823/500000)⟩, ⟨areaIndex (2,4,8), true, (101643/1000000)⟩, ⟨areaIndex (0,4,8), true, (92641/500000)⟩, ⟨areaIndex (3,8,9), true, (423437/1000000)⟩, ⟨areaIndex (3,6,8), true, (212147/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 61, [26, 620, 0, 623, 37], ⟨areaIndex (2,5,9), true, (186093/1000000)⟩⟩, ⟨.polynomial 12, [22, 621, 639, 624, 38], ⟨areaIndex (3,5,9), true, (13129/62500)⟩⟩, ⟨.polynomial 115, [669, 63, 667, 18, 47], ⟨areaIndex (0,4,1), true, (158923/1000000)⟩⟩, ⟨.polynomial 78, [670, 101, 668, 16, 48], ⟨areaIndex (0,1,8), true, (87099/500000)⟩⟩, ⟨.polynomial 79, [22, 19, 21, 6, 75], ⟨areaIndex (1,8,9), true, (439843/1000000)⟩⟩, ⟨.polynomial 116, [16, 641, 670, 68, 52], ⟨areaIndex (0,3,6), true, (23143/200000)⟩⟩, ⟨.polynomial 117, [663, 71, 16, 642, 54], ⟨areaIndex (2,1,6), true, (115771/1000000)⟩⟩, ⟨.polynomial 118, [37, 636, 42, 10, 46], ⟨areaIndex (0,4,7), true, (2201/20000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (0,4,7), true, (2201/20000)⟩, ⟨areaIndex (2,1,6), true, (115771/1000000)⟩, ⟨areaIndex (0,3,6), true, (23143/200000)⟩, ⟨areaIndex (1,8,9), true, (439843/1000000)⟩, ⟨areaIndex (0,1,8), true, (87099/500000)⟩, ⟨areaIndex (0,4,1), true, (158923/1000000)⟩, ⟨areaIndex (3,5,9), true, (13129/62500)⟩, ⟨areaIndex (2,5,9), true, (186093/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 119, [646, 60, 27, 628, 45], ⟨areaIndex (3,7,9), true, (54689/250000)⟩⟩, ⟨.polynomial 120, [33, 674, 25, 3, 30, 20, 80], ⟨areaIndex (0,5,6), true, (213571/1000000)⟩⟩, ⟨.polynomial 80, [33, 671, 12, 4, 651, 675, 616], ⟨areaIndex (0,4,6), true, (122121/1000000)⟩⟩, ⟨.polynomial 63, [26, 5, 28, 0, 33, 676, 82], ⟨areaIndex (0,6,9), true, (9153/40000)⟩⟩, ⟨.polynomial 97, [669, 116, 656, 41, 20, 673, 627], ⟨areaIndex (3,6,9), true, (33437/200000)⟩⟩, ⟨.polynomial 81, [28, 42, 30, 18, 35, 9, 84], ⟨areaIndex (0,8,9), true, (520873/1000000)⟩⟩, ⟨.polynomial 121, [38, 7, 30, 671, 37, 24, 83], ⟨areaIndex (2,4,6), true, (212683/1000000)⟩⟩, ⟨.polynomial 64, [28, 672, 33, 25, 35, 8, 84], ⟨areaIndex (2,6,8), true, (222079/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (2,6,8), true, (222079/1000000)⟩, ⟨areaIndex (2,4,6), true, (212683/1000000)⟩, ⟨areaIndex (0,8,9), true, (520873/1000000)⟩, ⟨areaIndex (3,6,9), true, (33437/200000)⟩, ⟨areaIndex (0,6,9), true, (9153/40000)⟩, ⟨areaIndex (0,4,6), true, (122121/1000000)⟩, ⟨areaIndex (0,5,6), true, (213571/1000000)⟩, ⟨areaIndex (3,7,9), true, (54689/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 82, [37, 660, 639, 673, 14, 9, 621], ⟨areaIndex (2,5,6), true, (122223/1000000)⟩⟩, ⟨.polynomial 122, [36, 661, 69, 674, 8, 10, 622], ⟨areaIndex (2,6,7), true, (1591/12500)⟩⟩, ⟨.polynomial 123, [32, 674, 5, 22, 40, 2, 67], ⟨areaIndex (2,8,9), true, (117529/250000)⟩⟩, ⟨.polynomial 84, [684, 0, 680, 44, 15, 663, 633], ⟨areaIndex (1,6,8), true, (170853/1000000)⟩⟩, ⟨.polynomial 85, [33, 28, 38, 19, 40, 45, 89], ⟨areaIndex (2,8,9), true, (130339/250000)⟩⟩, ⟨.polynomial 17, [13, 19, 646, 52, 49, 659, 89], ⟨areaIndex (0,7,9), true, (3674/15625)⟩⟩, ⟨.polynomial 18, [651, 42, 648, 43, 24, 660, 90], ⟨areaIndex (1,7,8), true, (231187/1000000)⟩⟩, ⟨.polynomial 19, [652, 21, 648, 44, 38, 661, 91], ⟨areaIndex (1,7,9), true, (57801/250000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (1,7,9), true, (57801/250000)⟩, ⟨areaIndex (1,7,8), true, (231187/1000000)⟩, ⟨areaIndex (0,7,9), true, (3674/15625)⟩, ⟨areaIndex (2,8,9), true, (130339/250000)⟩, ⟨areaIndex (1,6,8), true, (170853/1000000)⟩, ⟨areaIndex (2,8,9), true, (117529/250000)⟩, ⟨areaIndex (2,6,7), true, (1591/12500)⟩, ⟨areaIndex (2,5,6), true, (122223/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 106, [54, 26, 62, 21, 53, 653, 95], ⟨areaIndex (0,7,8), true, (245641/1000000)⟩⟩, ⟨.polynomial 22, [663, 27, 646, 48, 45, 654, 95], ⟨areaIndex (3,7,8), true, (11533/50000)⟩⟩, ⟨.polynomial 23, [664, 41, 646, 49, 24, 655, 96], ⟨areaIndex (3,7,9), true, (230677/1000000)⟩⟩, ⟨.polynomial 124, [694, 93, 692, 659, 17, 656, 72], ⟨areaIndex (0,4,7), true, (3591/31250)⟩⟩, ⟨.polynomial 87, [108, 653, 7, 657, 53, 654, 628], ⟨areaIndex (2,4,7), true, (18761/100000)⟩⟩, ⟨.polynomial 88, [47, 654, 35, 658, 46, 655, 629], ⟨areaIndex (3,4,7), true, (180741/1000000)⟩⟩, ⟨.polynomial 90, [59, 650, 16, 668, 113, 651, 634], ⟨areaIndex (0,5,7), true, (187229/1000000)⟩⟩, ⟨.polynomial 91, [49, 651, 26, 669, 48, 652, 635], ⟨areaIndex (5,1,7), true, (22869/125000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (5,1,7), true, (22869/125000)⟩, ⟨areaIndex (0,5,7), true, (187229/1000000)⟩, ⟨areaIndex (3,4,7), true, (180741/1000000)⟩, ⟨areaIndex (2,4,7), true, (18761/100000)⟩, ⟨areaIndex (0,4,7), true, (3591/31250)⟩, ⟨areaIndex (3,7,9), true, (230677/1000000)⟩, ⟨areaIndex (3,7,8), true, (11533/50000)⟩, ⟨areaIndex (0,7,8), true, (245641/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 25, [82, 21, 17], ⟨areaIndex (0,2,4), true, (11963/25000)⟩⟩, ⟨.polynomial 125, [83, 23, 16], ⟨areaIndex (0,2,5), true, (47951/100000)⟩⟩, ⟨.polynomial 94, [28, 23, 97], ⟨areaIndex (0,3,4), true, (479909/1000000)⟩⟩, ⟨.polynomial 126, [29, 25, 93], ⟨areaIndex (0,3,5), true, (34109/62500)⟩⟩, ⟨.polynomial 67, [30, 24, 23], ⟨areaIndex (0,3,9), true, (20469/40000)⟩⟩, ⟨.polynomial 27, [9, 15, 662], ⟨areaIndex (0,4,9), true, (55381/125000)⟩⟩, ⟨.polynomial 127, [23, 31, 99], ⟨areaIndex (2,4,1), true, (544791/1000000)⟩⟩, ⟨.polynomial 128, [32, 21, 99], ⟨areaIndex (2,1,7), true, (421117/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (2,1,7), true, (421117/1000000)⟩, ⟨areaIndex (2,4,1), true, (544791/1000000)⟩, ⟨areaIndex (0,4,9), true, (55381/125000)⟩, ⟨areaIndex (0,3,9), true, (20469/40000)⟩, ⟨areaIndex (0,3,5), true, (34109/62500)⟩, ⟨areaIndex (0,3,4), true, (479909/1000000)⟩, ⟨areaIndex (0,2,5), true, (47951/100000)⟩, ⟨areaIndex (0,2,4), true, (11963/25000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 68, [33, 24, 20], ⟨areaIndex (2,1,8), true, (508703/1000000)⟩⟩, ⟨.polynomial 30, [34, 685, 105], ⟨areaIndex (2,1,9), true, (211213/500000)⟩⟩, ⟨.polynomial 31, [12, 680, 674], ⟨areaIndex (3,4,5), true, (366741/1000000)⟩⟩, ⟨.polynomial 32, [13, 16, 668], ⟨areaIndex (3,4,9), true, (252209/500000)⟩⟩, ⟨.polynomial 33, [682, 18, 665], ⟨areaIndex (3,5,8), true, (20833/50000)⟩⟩, ⟨.polynomial 34, [681, 52, 25], ⟨areaIndex (3,1,8), true, (119/250)⟩⟩, ⟨.polynomial 35, [682, 33, 110], ⟨areaIndex (3,1,9), true, (5923/12500)⟩⟩, ⟨.polynomial 129, [86, 643, 24], ⟨areaIndex (3,1,8), false, (2709/4000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (3,1,8), false, (2709/4000)⟩, ⟨areaIndex (3,1,9), true, (5923/12500)⟩, ⟨areaIndex (3,1,8), true, (119/250)⟩, ⟨areaIndex (3,5,8), true, (20833/50000)⟩, ⟨areaIndex (3,4,9), true, (252209/500000)⟩, ⟨areaIndex (3,4,5), true, (366741/1000000)⟩, ⟨areaIndex (2,1,9), true, (211213/500000)⟩, ⟨areaIndex (2,1,8), true, (508703/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 130, [87, 21, 642], ⟨areaIndex (3,1,9), false, (2118/3125)⟩⟩, ⟨.polynomial 36, [681, 678, 17], ⟨areaIndex (4,5,1), true, (46119/125000)⟩⟩, ⟨.polynomial 37, [679, 675, 26], ⟨areaIndex (4,1,9), true, (104301/250000)⟩⟩, ⟨.polynomial 39, [1], ⟨areaIndex (3,4,1), false, (78881/125000)⟩⟩, ⟨.polynomial 39, [75], ⟨areaIndex (4,5,1), false, (44859/100000)⟩⟩, ⟨.polynomial 40, [10], ⟨areaIndex (3,5,1), false, (633259/1000000)⟩⟩, ⟨.polynomial 40, [75], ⟨areaIndex (3,4,5), false, (447681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,4, true⟩, [670, 39, 716, 105, 22, 60], ⟨areaIndex (0,4,6), true, (123579/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,4,6), true, (123579/1000000)⟩, ⟨areaIndex (3,4,5), false, (447681/1000000)⟩, ⟨areaIndex (3,5,1), false, (633259/1000000)⟩, ⟨areaIndex (4,5,1), false, (44859/100000)⟩, ⟨areaIndex (3,4,1), false, (78881/125000)⟩, ⟨areaIndex (4,1,9), true, (104301/250000)⟩, ⟨areaIndex (4,5,1), true, (46119/125000)⟩, ⟨areaIndex (3,1,9), false, (2118/3125)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [671, 40, 717, 106, 53, 17, 58], ⟨areaIndex (4,1,6), true, (46819/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [672, 41, 718, 107, 29, 28, 683], ⟨areaIndex (4,6,7), true, (116741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [673, 42, 719, 108, 93, 18, 35], ⟨areaIndex (1,6,7), true, (189737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [674, 43, 720, 109, 721, 17, 54], ⟨areaIndex (1,6,9), true, (232829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, false⟩, [674, 704, 48, 110, 26, 59], ⟨areaIndex (2,5,6), true, (61971/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [675, 705, 49, 111, 26, 720, 17], ⟨areaIndex (3,4,6), true, (258241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [676, 706, 50, 112, 26, 71, 60], ⟨areaIndex (3,5,6), true, (469/2000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [674, 684, 38, 32, 743, 72, 719], ⟨areaIndex (2,3,7), true, (111621/1000000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (2,3,7), true, (111621/1000000)⟩, ⟨areaIndex (3,5,6), true, (469/2000)⟩, ⟨areaIndex (3,4,6), true, (258241/1000000)⟩, ⟨areaIndex (2,5,6), true, (61971/500000)⟩, ⟨areaIndex (1,6,9), true, (232829/1000000)⟩, ⟨areaIndex (1,6,7), true, (189737/1000000)⟩, ⟨areaIndex (4,6,7), true, (116741/1000000)⟩, ⟨areaIndex (4,1,6), true, (46819/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [674, 4, 708, 57, 0, 83, 37], ⟨areaIndex (3,6,7), true, (2377/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [10, 697, 703, 35, 28, 27, 66], ⟨areaIndex (0,7,9), true, (128683/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [11, 698, 704, 36, 11], ⟨areaIndex (3,4,7), false, (261681/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [12, 699, 705, 37, 15, 13], ⟨areaIndex (3,1,7), false, (501249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [13, 700, 706, 38, 89, 18], ⟨areaIndex (5,1,7), true, (95691/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [14, 701, 707, 39, 22, 18, 692], ⟨areaIndex (1,7,9), true, (239463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [15, 702, 708, 40, 57, 84, 113], ⟨areaIndex (6,7,9), true, (46637/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 14, 707, 9, 751, 38, 750], ⟨areaIndex (0,2,6), true, (29963/200000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (0,2,6), true, (29963/200000)⟩, ⟨areaIndex (6,7,9), true, (46637/250000)⟩, ⟨areaIndex (1,7,9), true, (239463/1000000)⟩, ⟨areaIndex (5,1,7), true, (95691/500000)⟩, ⟨areaIndex (3,1,7), false, (501249/1000000)⟩, ⟨areaIndex (3,4,7), false, (261681/1000000)⟩, ⟨areaIndex (0,7,9), true, (128683/500000)⟩, ⟨areaIndex (3,6,7), true, (2377/12500)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [20, 15, 708, 10, 20], ⟨areaIndex (3,4,6), false, (303953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [21, 16, 709, 11, 30, 19], ⟨areaIndex (3,5,6), false, (25097/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, true⟩, [22, 17, 710, 12, 30, 25], ⟨areaIndex (3,6,9), false, (50423/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [23, 18, 711, 13, 96, 25], ⟨areaIndex (5,1,6), true, (259263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [24, 19, 712, 14, 29, 25], ⟨areaIndex (1,6,9), true, (237261/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,8, false⟩, [23, 1, 713, 14, 32, 31], ⟨areaIndex (3,6,8), true, (14841/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [24, 2, 714, 15, 26, 28], ⟨areaIndex (4,1,6), false, (62627/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [25, 3, 715, 16, 25], ⟨areaIndex (5,1,6), false, (305759/1000000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (5,1,6), false, (305759/1000000)⟩, ⟨areaIndex (4,1,6), false, (62627/250000)⟩, ⟨areaIndex (3,6,8), true, (14841/62500)⟩, ⟨areaIndex (1,6,9), true, (237261/1000000)⟩, ⟨areaIndex (5,1,6), true, (259263/1000000)⟩, ⟨areaIndex (3,6,9), false, (50423/200000)⟩, ⟨areaIndex (3,5,6), false, (25097/100000)⟩, ⟨areaIndex (3,4,6), false, (303953/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 21, 15, 716, 721, 82, 706], ⟨areaIndex (4,6,8), true, (17187/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [13, 22, 16, 717, 79, 704, 701], ⟨areaIndex (5,6,9), true, (4291/31250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [33, 5, 69, 718, 720, 13, 702], ⟨areaIndex (5,6,7), true, (29317/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [30, 14, 712, 715, 40, 106], ⟨areaIndex (3,4,7), true, (190347/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [31, 15, 713, 716, 3, 96, 64], ⟨areaIndex (6,7,8), true, (39061/200000)⟩⟩, ⟨.polynomial 107, [13, 29, 70], ⟨areaIndex (0,2,4), true, (486077/1000000)⟩⟩, ⟨.polynomial 108, [14, 76, 25], ⟨areaIndex (0,2,5), true, (15229/31250)⟩⟩, ⟨.polynomial 70, [702, 15, 748], ⟨areaIndex (2,6,8), false, (332767/1000000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (2,6,8), false, (332767/1000000)⟩, ⟨areaIndex (0,2,5), true, (15229/31250)⟩, ⟨areaIndex (0,2,4), true, (486077/1000000)⟩, ⟨areaIndex (6,7,8), true, (39061/200000)⟩, ⟨areaIndex (3,4,7), true, (190347/1000000)⟩, ⟨areaIndex (5,6,7), true, (29317/250000)⟩, ⟨areaIndex (5,6,9), true, (4291/31250)⟩, ⟨areaIndex (4,6,8), true, (17187/125000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 71, [702, 16, 732], ⟨areaIndex (0,6,9), false, (332767/1000000)⟩⟩, ⟨.polynomial 41, [83, 33, 27], ⟨areaIndex (0,3,4), true, (99507/200000)⟩⟩, ⟨.polynomial 0, [84, 751, 12], ⟨areaIndex (0,3,8), true, (446171/1000000)⟩⟩, ⟨.polynomial 42, [63, 25, 716], ⟨areaIndex (0,4,9), true, (232639/500000)⟩⟩, ⟨.polynomial 45, [31, 85, 16], ⟨areaIndex (2,5,1), true, (15593/31250)⟩⟩, ⟨.polynomial 1, [86, 737, 16], ⟨areaIndex (2,1,9), true, (27877/62500)⟩⟩, ⟨.polynomial 2, [10, 732, 726], ⟨areaIndex (3,4,5), true, (376347/1000000)⟩⟩, ⟨.polynomial 46, [33, 731, 38], ⟨areaIndex (3,4,1), true, (73167/125000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (3,4,1), true, (73167/125000)⟩, ⟨areaIndex (3,4,5), true, (376347/1000000)⟩, ⟨areaIndex (2,1,9), true, (27877/62500)⟩, ⟨areaIndex (2,5,1), true, (15593/31250)⟩, ⟨areaIndex (0,4,9), true, (232639/500000)⟩, ⟨areaIndex (0,3,8), true, (446171/1000000)⟩, ⟨areaIndex (0,3,4), true, (99507/200000)⟩, ⟨areaIndex (0,6,9), false, (332767/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 48, [33, 732, 20], ⟨areaIndex (3,5,1), true, (586763/1000000)⟩⟩, ⟨.polynomial 51, [733, 84, 20], ⟨areaIndex (3,1,9), true, (248723/500000)⟩⟩, ⟨.polynomial 4, [730, 727, 29], ⟨areaIndex (4,5,1), true, (188691/500000)⟩⟩, ⟨.polynomial 131, [731, 41, 16], ⟨areaIndex (4,5,6), true, (327009/1000000)⟩⟩, ⟨.polynomial 5, [729, 725, 30], ⟨areaIndex (4,1,9), true, (425463/1000000)⟩⟩, ⟨.polynomial 52, [43, 726, 30], ⟨areaIndex (4,6,9), true, (396289/1000000)⟩⟩, ⟨.polynomial 53, [33, 723, 79], ⟨areaIndex (5,1,8), true, (515569/1000000)⟩⟩, ⟨.polynomial 54, [20, 724, 18], ⟨areaIndex (5,6,8), true, (405573/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (5,6,8), true, (405573/1000000)⟩, ⟨areaIndex (5,1,8), true, (515569/1000000)⟩, ⟨areaIndex (4,6,9), true, (396289/1000000)⟩, ⟨areaIndex (4,1,9), true, (425463/1000000)⟩, ⟨areaIndex (4,5,6), true, (327009/1000000)⟩, ⟨areaIndex (4,5,1), true, (188691/500000)⟩, ⟨areaIndex (3,1,9), true, (248723/500000)⟩, ⟨areaIndex (3,5,1), true, (586763/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 109, [18, 765, 32, 109, 719], ⟨areaIndex (0,4,6), true, (31691/250000)⟩⟩, ⟨.polynomial 132, [0, 767, 13, 770, 16], ⟨areaIndex (0,4,1), true, (8273/50000)⟩⟩, ⟨.polynomial 133, [786, 12, 785, 114, 720], ⟨areaIndex (2,3,1), true, (10021/100000)⟩⟩, ⟨.polynomial 110, [20, 751, 35, 106, 721], ⟨areaIndex (2,5,6), true, (127177/1000000)⟩⟩, ⟨.polynomial 134, [788, 749, 18, 764, 721], ⟨areaIndex (2,3,4), true, (11927/125000)⟩⟩, ⟨.polynomial 111, [0, 46, 766, 14, 36], ⟨areaIndex (2,3,5), true, (188763/1000000)⟩⟩, ⟨.polynomial 135, [15, 746, 14, 47, 56], ⟨areaIndex (3,4,6), true, (272023/1000000)⟩⟩, ⟨.polynomial 136, [5, 11, 6, 12, 32], ⟨areaIndex (0,4,5), true, (203477/500000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (0,4,5), true, (203477/500000)⟩, ⟨areaIndex (3,4,6), true, (272023/1000000)⟩, ⟨areaIndex (2,3,5), true, (188763/1000000)⟩, ⟨areaIndex (2,3,4), true, (11927/125000)⟩, ⟨areaIndex (2,5,6), true, (127177/1000000)⟩, ⟨areaIndex (2,3,1), true, (10021/100000)⟩, ⟨areaIndex (0,4,1), true, (8273/50000)⟩, ⟨areaIndex (0,4,6), true, (31691/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 9, [16, 738, 753, 741, 45], ⟨areaIndex (4,1,8), true, (60269/250000)⟩⟩, ⟨.polynomial 137, [2, 739, 754, 55, 46], ⟨areaIndex (4,6,8), true, (34541/250000)⟩⟩, ⟨.polynomial 138, [4, 14, 6, 19, 40], ⟨areaIndex (2,4,5), true, (87333/200000)⟩⟩, ⟨.polynomial 139, [794, 738, 777, 22, 725], ⟨areaIndex (0,5,1), true, (2989/31250)⟩⟩, ⟨.polynomial 115, [0, 59, 781, 17, 36], ⟨areaIndex (0,4,1), true, (94007/500000)⟩⟩, ⟨.polynomial 140, [0, 97, 782, 4, 38], ⟨areaIndex (0,1,8), true, (3402/15625)⟩⟩, ⟨.polynomial 141, [0, 741, 780, 15, 718], ⟨areaIndex (0,5,1), true, (19767/200000)⟩⟩, ⟨.polynomial 142, [22, 62, 755, 20, 67], ⟨areaIndex (5,1,6), true, (273283/1000000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (5,1,6), true, (273283/1000000)⟩, ⟨areaIndex (0,5,1), true, (19767/200000)⟩, ⟨areaIndex (0,1,8), true, (3402/15625)⟩, ⟨areaIndex (0,4,1), true, (94007/500000)⟩, ⟨areaIndex (0,5,1), true, (2989/31250)⟩, ⟨areaIndex (2,4,5), true, (87333/200000)⟩, ⟨areaIndex (4,6,8), true, (34541/250000)⟩, ⟨areaIndex (4,1,8), true, (60269/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 143, [72, 41, 756, 7, 24], ⟨areaIndex (1,6,8), false, (125771/500000)⟩⟩, ⟨.polynomial 144, [757, 20, 23, 64, 69], ⟨areaIndex (1,6,9), true, (49447/200000)⟩⟩, ⟨.polynomial 145, [17, 2, 787, 22, 43], ⟨areaIndex (0,5,6), true, (259689/1000000)⟩⟩, ⟨.polynomial 146, [788, 9, 784, 66, 2], ⟨areaIndex (0,4,6), true, (137631/1000000)⟩⟩, ⟨.polynomial 147, [0, 2, 789, 22, 45], ⟨areaIndex (0,6,9), true, (282953/1000000)⟩⟩, ⟨.polynomial 147, [36, 46, 790, 23, 3], ⟨areaIndex (0,4,6), false, (37621/200000)⟩⟩, ⟨.polynomial 148, [787, 24, 1, 12, 0], ⟨areaIndex (6,8,9), true, (403757/1000000)⟩⟩, ⟨.polynomial 149, [792, 0, 788, 5, 38], ⟨areaIndex (1,6,8), true, (36387/200000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (1,6,8), true, (36387/200000)⟩, ⟨areaIndex (6,8,9), true, (403757/1000000)⟩, ⟨areaIndex (0,4,6), false, (37621/200000)⟩, ⟨areaIndex (0,6,9), true, (282953/1000000)⟩, ⟨areaIndex (0,4,6), true, (137631/1000000)⟩, ⟨areaIndex (0,5,6), true, (259689/1000000)⟩, ⟨areaIndex (1,6,9), true, (49447/200000)⟩, ⟨areaIndex (1,6,8), false, (125771/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 150, [785, 28, 20, 17, 54], ⟨areaIndex (2,4,6), true, (129511/500000)⟩⟩, ⟨.polynomial 151, [786, 72, 0, 765, 56], ⟨areaIndex (2,1,6), true, (75439/500000)⟩⟩, ⟨.polynomial 152, [787, 48, 774, 67, 55], ⟨areaIndex (2,5,6), true, (137153/1000000)⟩⟩, ⟨.polynomial 153, [0, 74, 1, 31, 51], ⟨areaIndex (2,4,6), true, (26637/100000)⟩⟩, ⟨.polynomial 154, [44, 53, 2, 18, 0], ⟨areaIndex (1,6,8), false, (58673/250000)⟩⟩, ⟨.polynomial 155, [2, 5, 3, 29, 53], ⟨areaIndex (2,6,8), true, (281741/1000000)⟩⟩, ⟨.polynomial 156, [16, 0, 795, 93, 749], ⟨areaIndex (1,6,8), true, (188769/1000000)⟩⟩, ⟨.polynomial 157, [17, 21, 796, 22, 2], ⟨areaIndex (0,4,8), true, (111853/500000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (0,4,8), true, (111853/500000)⟩, ⟨areaIndex (1,6,8), true, (188769/1000000)⟩, ⟨areaIndex (2,6,8), true, (281741/1000000)⟩, ⟨areaIndex (1,6,8), false, (58673/250000)⟩, ⟨areaIndex (2,4,6), true, (26637/100000)⟩, ⟨areaIndex (2,5,6), true, (137153/1000000)⟩, ⟨areaIndex (2,1,6), true, (75439/500000)⟩, ⟨areaIndex (2,4,6), true, (129511/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 158, [1, 24, 22, 17, 23, 13, 57], ⟨areaIndex (0,5,8), true, (15277/25000)⟩⟩, ⟨.polynomial 159, [27, 798, 6, 46, 794, 0, 63], ⟨areaIndex (0,2,8), true, (27011/50000)⟩⟩, ⟨.polynomial 159, [64, 753, 28, 799, 795, 1, 7], ⟨areaIndex (0,3,8), false, (255439/500000)⟩⟩, ⟨.polynomial 159, [65, 754, 29, 800, 8, 48, 796], ⟨areaIndex (0,5,8), false, (706507/1000000)⟩⟩, ⟨.polynomial 96, [33, 801, 776, 2, 797, 22, 1], ⟨areaIndex (2,1,6), true, (78109/500000)⟩⟩, ⟨.polynomial 160, [26, 23, 42, 3, 48, 5, 1], ⟨areaIndex (2,4,1), true, (290561/500000)⟩⟩, ⟨.polynomial 161, [63, 757, 1, 6, 10, 24, 803], ⟨areaIndex (2,4,1), false, (551019/1000000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (2,4,1), false, (551019/1000000)⟩, ⟨areaIndex (2,4,1), true, (290561/500000)⟩, ⟨areaIndex (2,1,6), true, (78109/500000)⟩, ⟨areaIndex (0,5,8), false, (706507/1000000)⟩, ⟨areaIndex (0,3,8), false, (255439/500000)⟩, ⟨areaIndex (0,2,8), true, (27011/50000)⟩, ⟨areaIndex (0,5,8), true, (15277/25000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hEQS hFQR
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
  exact false_of_endpoints (index := areaIndex (2,4,1))
    (l := 1) (u := 0) (low := (290561/500000)) (high := (551019/1000000))
    hstate92 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmppmmmp
