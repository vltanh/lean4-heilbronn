module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EFHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EFHABoundsRmpmmp

/-! The scalar contradiction of the EF/HA route Rmpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmmpp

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

open UpperSigns.EF_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (5,7,2) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,9) false, Bracket.fact (6,8,5) true, Bracket.fact (6,3,9) false, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,0,9) false, Bracket.fact (6,0,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,6,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: Bracket.fact (4,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) true hEPS, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-8201789249/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((1189412943/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((26334697693/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((11042309227/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-4839751/39062500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-247369764587/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((12755346231/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((4977968533483/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2078975193/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-6557/40000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-58365759661/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb12 := (Bracket.fact (6,0,5) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb13 := (Bracket.fact (6,0,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (3,7,9) false
    exact h
  let tb14 := (Bracket.fact (3,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb15 := (Bracket.fact (7,2,1) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,3,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 3) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 2) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 3 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,4,9)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,6,9)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,3,9) false
    exact h
  let tb18 := (Bracket.fact (6,3,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (6,8,5) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,6,9)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,8,9) false
    exact h
  let tb20 := (Bracket.fact (6,8,9) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,6,1)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (6,8,1) false
    exact h
  let tb21 := (Bracket.fact (6,8,1) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb22 := (Bracket.fact (7,8,0) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (5,7,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 5) (W 9) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 5) (p.vertex_edge_nonneg 1 6)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,2)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (9,7,2)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (5,7,2) true
    change 0 < sarea (W 5) (W 7) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb23 := (Bracket.fact (5,7,2) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 7) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht23 (by decide)) (Bracket.read_sound (b := (5,1,7)) (sg := true) ht23 (by decide))
    apply Bracket.fact_intro (4,1,7) true
    change 0 < sarea (W 4) (W 1) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb24 := (Bracket.fact (4,1,7) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  have hf24 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,7)) (sg := true) ht24 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht24 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb25 := (Bracket.fact (5,0,7) false) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  exact ht25

def seeds : List Endpoint := [⟨158, false, (16275939983/20000000000)⟩, ⟨459, false, (14131329009/31250000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨359, false, (182723/250000)⟩, ⟨358, false, (220813/500000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨134, false, (206418946893/250000000000)⟩, ⟨345, false, (220813/500000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨59, false, (158919857513/250000000000)⟩, ⟨14, false, (74249/100000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨25, false, (319855130219/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (47371242827/200000000000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (72531755519/200000000000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (279187/500000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87303708607/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (16275939983/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((16275939983/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (14131329009/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((14131329009/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (137972162989/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((137972162989/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (669037835571/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((669037835571/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (182723/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((182723/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (220813/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((220813/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (858699/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((858699/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (206418946893/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((206418946893/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (220813/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((220813/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (3079063207/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((3079063207/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (807271877789/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((807271877789/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (434238765297/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((434238765297/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (5398881989/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((5398881989/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (71333/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((71333/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (71333/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((71333/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (158919857513/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((158919857513/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (74249/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((74249/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (811738197921/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((811738197921/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (858699/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((858699/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (1482941297/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((1482941297/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (319855130219/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((319855130219/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (47371242827/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-47371242827/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (112027837011/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-112027837011/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (141301/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-141301/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (72531755519/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-72531755519/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (7575435287/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-7575435287/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (279187/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-279187/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (75144105061/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-75144105061/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (87303708607/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-87303708607/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 7 2 3 5 1
def clause : Clause := [[(-1,[235, 17]), (-1,[135, 27]), (1,[125, 37]), (-1,[123, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 4 6 9
def clause : Clause := [[(1,[46, 359]), (-1,[469, 35]), (-1,[69, 345]), (-1,[49, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(1,[146, 359]), (-1,[169, 345]), (-1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 6 3 5 1 8
def clause : Clause := [[(-1,[135, 468]), (1,[158, 346]), (-1,[138, 456]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(-1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 8 2 4 1 6
def clause : Clause := [[(-1,[124, 568]), (-1,[146, 258]), (-1,[126, 458]), (1,[246, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 9 3 4 1 7
def clause : Clause := [[(1,[134, 579]), (-1,[147, 359]), (-1,[137, 459]), (-1,[347, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 9 2 3 5 6
def clause : Clause := [[(1,[235, 169]), (-1,[356, 129]), (-1,[256, 139]), (-1,[236, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (1,[145, 369]), (-1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (3,4,5,7,0) true (1456849/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,5,9) 6
def clause : Clause := [[(1,[459]), (-1,[456]), (-1,[569]), (-1,[469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (-1,[356, 157]), (1,[357, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,4,6,7,9⟩
def clause : Clause := [[(-1,[456, 579]), (1,[457, 569]), (-1,[459, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 6 0 3 5 7
def clause : Clause := [[(1,[35, 267]), (-1,[357, 26]), (-1,[57, 236]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (-1,[126, 345]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [[(-1,[145, 368]), (1,[158, 346]), (-1,[148, 356]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 6 0 3 5 9
def clause : Clause := [[(-1,[35, 469]), (1,[359, 46]), (-1,[59, 346]), (-1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 5 6 0 2 3 9
def clause : Clause := [[(-1,[23, 569]), (1,[239, 56]), (-1,[39, 256]), (-1,[29, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 7 0 2 3 9
def clause : Clause := [[(-1,[23, 579]), (-1,[239, 57]), (1,[39, 257]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (-1,[135, 279]), (1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,1,7)
def clause : Clause := [[(-1,[13]), (1,[17]), (1,[37]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (4,5,6,9)
def clause : Clause := [[(-1,[456]), (-1,[469]), (1,[459]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.supportPent (7,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(-1,[235, 136]), (-1,[123, 356]), (1,[236, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,3,4,7,8⟩
def clause : Clause := [[(1,[345, 578]), (-1,[357, 458]), (-1,[358, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,4,5,1,9⟩
def clause : Clause := [[(-1,[456, 169]), (1,[146, 569]), (-1,[469, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 1 0 2 7 9
def clause : Clause := [[(1,[27, 139]), (-1,[279, 13]), (-1,[79, 123]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨3,2,5,1,7⟩
def clause : Clause := [[(-1,[235, 137]), (-1,[123, 357]), (1,[237, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(1,[134, 368]), (-1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [[(1,[235, 567]), (-1,[256, 357]), (-1,[257, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨5,3,4,6,7⟩
def clause : Clause := [[(-1,[345, 567]), (-1,[356, 457]), (1,[357, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(1,[14, 167]), (-1,[16, 147]), (-1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(1,[134, 167]), (-1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(-1,[135, 168]), (1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(1,[346, 168]), (-1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(-1,[356, 167]), (-1,[136, 567]), (1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,3,1,7,9⟩
def clause : Clause := [[(1,[136, 679]), (-1,[367, 169]), (-1,[369, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(1,[27, 379]), (-1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,2,3,5,6⟩
def clause : Clause := [[(-1,[237, 567]), (-1,[257, 367]), (1,[267, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,2,3,1,6⟩
def clause : Clause := [[(-1,[237, 167]), (1,[127, 367]), (-1,[267, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,3,1,6,9⟩
def clause : Clause := [[(-1,[137, 679]), (1,[367, 179]), (-1,[379, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(1,[457, 167]), (-1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(1,[157, 679]), (-1,[567, 179]), (-1,[579, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 5 3 4 6 7
def clause : Clause := [[(-1,[346, 257]), (-1,[467, 235]), (1,[367, 245]), (-1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (-1,[167, 235]), (1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(-1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 2 7 0 3 6 9
def clause : Clause := [[(-1,[36, 279]), (-1,[369, 27]), (-1,[69, 237]), (1,[39, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 7 3 4 1 6
def clause : Clause := [[(-1,[134, 267]), (-1,[146, 237]), (1,[136, 247]), (-1,[346, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(-1,[145, 279]), (-1,[159, 247]), (1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 7 5 1 6 9
def clause : Clause := [[(-1,[156, 279]), (1,[169, 257]), (-1,[569, 127]), (-1,[159, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 3 5 0 2 7 9
def clause : Clause := [[(-1,[27, 359]), (-1,[279, 35]), (-1,[79, 235]), (1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (-1,[16, 345]), (1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(1,[246, 357]), (-1,[467, 235]), (-1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (-1,[179, 345]), (1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [[(1,[467, 359]), (-1,[679, 345]), (-1,[479, 356]), (-1,[469, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 3 1 2 5 7 9
def clause : Clause := [[(1,[257, 139]), (-1,[579, 123]), (-1,[279, 135]), (-1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 3 1 4 5 6 7
def clause : Clause := [[(-1,[456, 137]), (-1,[567, 134]), (-1,[467, 135]), (1,[457, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (-1,[469, 135]), (1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 3 6 0 2 7 9
def clause : Clause := [[(-1,[27, 369]), (-1,[279, 36]), (-1,[79, 236]), (1,[29, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 3 6 2 1 7 9
def clause : Clause := [[(-1,[127, 369]), (-1,[179, 236]), (-1,[279, 136]), (1,[129, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 3 6 5 1 7 9
def clause : Clause := [[(-1,[157, 369]), (-1,[179, 356]), (1,[579, 136]), (-1,[159, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 3 7 4 5 1 6
def clause : Clause := [[(1,[145, 367]), (-1,[156, 347]), (-1,[146, 357]), (1,[456, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 3 7 4 5 6 9
def clause : Clause := [[(-1,[456, 379]), (-1,[569, 347]), (-1,[469, 357]), (1,[459, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 4 5 2 3 7 9
def clause : Clause := [[(-1,[237, 459]), (-1,[379, 245]), (1,[279, 345]), (1,[239, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 4 5 3 1 7 9
def clause : Clause := [[(-1,[137, 459]), (-1,[179, 345]), (-1,[379, 145]), (1,[139, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 4 1 0 2 3 9
def clause : Clause := [[(-1,[23, 149]), (-1,[239, 14]), (1,[39, 124]), (-1,[29, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 4 6 0 2 7 9
def clause : Clause := [[(-1,[27, 469]), (-1,[279, 46]), (-1,[79, 246]), (1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 4 6 3 5 7 9
def clause : Clause := [[(-1,[357, 469]), (-1,[579, 346]), (-1,[379, 456]), (1,[359, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 4 6 5 1 7 9
def clause : Clause := [[(-1,[157, 469]), (-1,[179, 456]), (1,[579, 146]), (-1,[159, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 4 7 2 3 5 8
def clause : Clause := [[(-1,[235, 478]), (-1,[358, 247]), (1,[258, 347]), (-1,[238, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 5 6 0 2 3 1
def clause : Clause := [[(-1,[23, 156]), (1,[123, 56]), (-1,[13, 256]), (-1,[12, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 5 6 0 2 3 7
def clause : Clause := [[(-1,[23, 567]), (1,[237, 56]), (-1,[37, 256]), (-1,[27, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 5 6 2 3 4 8
def clause : Clause := [[(1,[234, 568]), (-1,[348, 256]), (-1,[248, 356]), (-1,[238, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 5 6 2 3 7 9
def clause : Clause := [[(-1,[237, 569]), (-1,[379, 256]), (-1,[279, 356]), (1,[239, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 5 7 2 3 1 6
def clause : Clause := [[(-1,[123, 567]), (-1,[136, 257]), (1,[126, 357]), (-1,[236, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 5 7 2 3 6 9
def clause : Clause := [[(-1,[236, 579]), (-1,[369, 257]), (1,[269, 357]), (-1,[239, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 1 7 0 2 3 9
def clause : Clause := [[(-1,[23, 179]), (-1,[239, 17]), (1,[39, 127]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (-1,[469, 127]), (-1,[269, 147]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(1,[246]), (1,[269]), (-1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.1
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.2
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hO := p.occupied_ear 4 0 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hO := p.occupied_ear 4 0 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hO := p.occupied_ear 4 0 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 3 4 5 7 0 true (3/8) (66/125) (38/125) (1456849/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (3,4,5) true (3/8) (141301/1000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,5) true (141301/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-141301/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,5,7) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,7,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,7,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 40, 28], ⟨136, false, (672699/1000000)⟩⟩, ⟨.polynomial 1, [73, 65, 71, 67, 21], ⟨13, true, (15217/125000)⟩⟩, ⟨.polynomial 2, [74, 64, 70, 68, 19], ⟨25, true, (223881/1000000)⟩⟩, ⟨.polynomial 3, [75, 44, 1, 60, 21], ⟨123, true, (22943/200000)⟩⟩, ⟨.polynomial 4, [0, 42, 59, 45, 18], ⟨138, true, (21087/200000)⟩⟩, ⟨.polynomial 5, [50, 0, 47, 46, 12], ⟨358, true, (24053/250000)⟩⟩, ⟨.polynomial 6, [50, 39, 48, 41, 14], ⟨148, true, (153119/1000000)⟩⟩, ⟨.polynomial 7, [4, 47, 73, 58, 21], ⟨56, true, (50993/500000)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (50993/500000)⟩, ⟨148, true, (153119/1000000)⟩, ⟨358, true, (24053/250000)⟩, ⟨138, true, (21087/200000)⟩, ⟨123, true, (22943/200000)⟩, ⟨25, true, (223881/1000000)⟩, ⟨13, true, (15217/125000)⟩, ⟨136, false, (672699/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 48, 59, 49, 22], ⟨156, true, (137761/1000000)⟩⟩, ⟨.polynomial 9, [54, 36, 50, 41, 11], ⟨359, true, (374653/1000000)⟩⟩, ⟨.polynomial 9, [55, 37, 51, 42, 14], ⟨145, true, (17681/62500)⟩⟩, ⟨.polynomial 10, [64, 38, 58, 0, 21], ⟨149, true, (19203/125000)⟩⟩, ⟨.polynomial 11, [53, 35, 49, 3, 11], ⟨157, true, (11499/100000)⟩⟩, ⟨.polynomial 12, [70, 74, 54, 82, 9, 76, 23], ⟨37, true, (125307/1000000)⟩⟩, ⟨.polynomial 13, [68, 75, 3, 83, 67, 77, 24], ⟨47, true, (24117/200000)⟩⟩, ⟨.polynomial 14, [69, 75, 4, 83, 68, 77, 25], ⟨49, true, (297473/1000000)⟩⟩]
def state1 : List Endpoint := [⟨49, true, (297473/1000000)⟩, ⟨47, true, (24117/200000)⟩, ⟨37, true, (125307/1000000)⟩, ⟨157, true, (11499/100000)⟩, ⟨149, true, (19203/125000)⟩, ⟨145, true, (17681/62500)⟩, ⟨359, true, (374653/1000000)⟩, ⟨156, true, (137761/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [57, 62, 43, 72, 6, 64, 19], ⟨257, true, (40369/250000)⟩⟩, ⟨.polynomial 16, [46, 83, 76, 62, 1, 57, 21], ⟨46, true, (162837/1000000)⟩⟩, ⟨.polynomial 17, [40, 63, 47, 59, 6, 58, 22], ⟨146, true, (15729/125000)⟩⟩, ⟨.polynomial 18, [76, 0, 59, 72, 70, 63, 21], ⟨236, true, (27603/125000)⟩⟩, ⟨.polynomial 19, [60, 51, 46, 64, 59, 1, 22], ⟨367, true, (38699/250000)⟩⟩, ⟨.polynomial 20, [62, 51, 16, 55, 15, 2, 21], ⟨346, true, (21247/200000)⟩⟩, ⟨.polynomial 21, [63, 51, 49, 0, 58, 56, 26], ⟨146, true, (137323/1000000)⟩⟩, ⟨.polynomial 22, [76, 48, 0, 73, 72, 56, 23], ⟨246, true, (134369/1000000)⟩⟩]
def state2 : List Endpoint := [⟨246, true, (134369/1000000)⟩, ⟨146, true, (137323/1000000)⟩, ⟨346, true, (21247/200000)⟩, ⟨367, true, (38699/250000)⟩, ⟨236, true, (27603/125000)⟩, ⟨146, true, (15729/125000)⟩, ⟨46, true, (162837/1000000)⟩, ⟨257, true, (40369/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [55, 14, 61, 56, 67, 51, 31], ⟨579, true, (50151/500000)⟩⟩, ⟨.polynomial 24, [65, 72, 76, 61, 5, 52, 39], ⟨169, true, (50769/500000)⟩⟩, ⟨.polynomial 25, [71, 0, 67, 55, 70, 50, 28], ⟨369, true, (27307/125000)⟩⟩, ⟨.polynomial 26, [99, 2, 84, 85, 93, 73, 47], ⟨379, true, (136317/1000000)⟩⟩, ⟨.polynomial 27, [14, 86, 0], ⟨39, true, (5541/15625)⟩⟩, ⟨.polynomial 28, [11, 21, 63], ⟨45, true, (357823/1000000)⟩⟩, ⟨.polynomial 29, [93, 91, 17], ⟨15, true, (30099/100000)⟩⟩, ⟨.polynomial 30, [94, 89, 6], ⟨59, true, (143151/500000)⟩⟩]
def state3 : List Endpoint := [⟨59, true, (143151/500000)⟩, ⟨15, true, (30099/100000)⟩, ⟨45, true, (357823/1000000)⟩, ⟨39, true, (5541/15625)⟩, ⟨379, true, (136317/1000000)⟩, ⟨369, true, (27307/125000)⟩, ⟨169, true, (50769/500000)⟩, ⟨579, true, (50151/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨59, true, (143151/500000)⟩, ⟨15, true, (30099/100000)⟩, ⟨45, true, (357823/1000000)⟩, ⟨39, true, (5541/15625)⟩, ⟨379, true, (136317/1000000)⟩, ⟨369, true, (27307/125000)⟩, ⟨246, true, (134369/1000000)⟩, ⟨146, true, (137323/1000000)⟩, ⟨367, true, (38699/250000)⟩, ⟨236, true, (27603/125000)⟩, ⟨46, true, (162837/1000000)⟩, ⟨257, true, (40369/250000)⟩, ⟨47, true, (24117/200000)⟩, ⟨157, true, (11499/100000)⟩, ⟨156, true, (137761/1000000)⟩, ⟨56, true, (50993/500000)⟩, ⟨148, true, (153119/1000000)⟩, ⟨358, true, (24053/250000)⟩, ⟨138, true, (21087/200000)⟩, ⟨25, true, (223881/1000000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨459, false, (14131329009/31250000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨359, false, (182723/250000)⟩, ⟨358, false, (220813/500000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨59, false, (158919857513/250000000000)⟩, ⟨14, false, (74249/100000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (47371242827/200000000000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (279187/500000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87303708607/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 14, 15, 17, 19, 23, 24, 25, 26, 27, 29, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 59, 61, 63, 64, 65, 66, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 85, 87, 90, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [9, 57, 48], ⟨235, true, (50853/125000)⟩⟩, ⟨.polynomial 32, [12, 57, 14], ⟨125, true, (184733/500000)⟩⟩, ⟨.polynomial 33, [50, 7, 42], ⟨359, true, (50557/125000)⟩⟩, ⟨.polynomial 34, [50, 11, 42], ⟨136, true, (85199/250000)⟩⟩, ⟨.polynomial 35, [51, 8, 42], ⟨139, true, (322317/1000000)⟩⟩, ⟨.polynomial 36, [51, 12, 19], ⟨145, true, (92021/250000)⟩⟩, ⟨.polynomial 37, [7], ⟨13, true, (30099/100000)⟩⟩, ⟨.polynomial 38, [1], ⟨134, false, (157979/250000)⟩⟩]
def state4 : List Endpoint := [⟨134, false, (157979/250000)⟩, ⟨13, true, (30099/100000)⟩, ⟨145, true, (92021/250000)⟩, ⟨139, true, (322317/1000000)⟩, ⟨136, true, (85199/250000)⟩, ⟨359, true, (50557/125000)⟩, ⟨125, true, (184733/500000)⟩, ⟨235, true, (50853/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [57], ⟨345, false, (153/500)⟩⟩, ⟨.polynomial 40, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 41, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 42, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,3, true⟩, [49, 66, 72, 79, 82, 47], ⟨37, false, (237673/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,1, false⟩, [50, 67, 73, 80, 1, 2], ⟨17, false, (100101/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, false⟩, [51, 68, 74, 81, 24, 20, 56], ⟨467, true, (57397/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [49, 58, 76, 27, 15, 59, 56], ⟨579, true, (140509/1000000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (140509/1000000)⟩, ⟨467, true, (57397/500000)⟩, ⟨17, false, (100101/500000)⟩, ⟨37, false, (237673/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 0,3, false⟩, [49, 0, 76, 78, 80, 19], ⟨37, true, (133571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [49, 65, 74, 26, 84, 0, 79], ⟨67, true, (98289/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [50, 66, 75, 27, 16, 67], ⟨156, true, (17331/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [51, 67, 76, 28, 74, 14, 60], ⟨169, true, (73573/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [47, 58, 74, 76, 19, 69, 17], ⟨357, true, (459561/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [48, 59, 75, 77, 30, 17, 26], ⟨367, true, (241997/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [49, 60, 76, 78, 79, 3, 62], ⟨567, true, (101617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 66, 70, 74, 15], ⟨347, false, (111479/250000)⟩⟩]
def state6 : List Endpoint := [⟨347, false, (111479/250000)⟩, ⟨567, true, (101617/1000000)⟩, ⟨367, true, (241997/1000000)⟩, ⟨357, true, (459561/1000000)⟩, ⟨169, true, (73573/500000)⟩, ⟨156, true, (17331/125000)⟩, ⟨67, true, (98289/1000000)⟩, ⟨37, true, (133571/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [16, 67, 71, 75, 77, 50], ⟨357, false, (9143/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [17, 68, 72, 76, 16, 47], ⟨457, false, (434479/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [18, 69, 73, 77, 75, 20], ⟨157, true, (39077/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [19, 70, 74, 78, 24, 71, 68], ⟨579, true, (166211/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [54, 9, 24, 76, 78, 73, 44], ⟨468, true, (99511/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [55, 2, 76, 8, 93, 22], ⟨37, true, (110779/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [56, 3, 77, 9, 56], ⟨137, false, (24283/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, false⟩, [6, 8, 9, 79, 57, 0], ⟨136, false, (611697/1000000)⟩⟩]
def state7 : List Endpoint := [⟨136, false, (611697/1000000)⟩, ⟨137, false, (24283/100000)⟩, ⟨37, true, (110779/500000)⟩, ⟨468, true, (99511/1000000)⟩, ⟨579, true, (166211/1000000)⟩, ⟨157, true, (39077/250000)⟩, ⟨457, false, (434479/1000000)⟩, ⟨357, false, (9143/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [7, 9, 10, 80, 81, 5], ⟨156, true, (145361/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [56, 71, 37, 80, 103, 101, 99], ⟨27, true, (23771/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [56, 1, 41, 80, 99, 98, 27], ⟨36, true, (45599/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,8, false⟩, [57, 2, 42, 81, 85, 52, 53], ⟨368, true, (47947/500000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 5,9, false⟩, [10, 13, 21, 82, 80, 8], ⟨569, true, (10083/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,2, false⟩, [58, 0, 79, 83, 106, 56, 103], ⟨26, true, (20621/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 2,1, true⟩, [59, 1, 80, 84, 96, 36, 93], ⟨126, true, (343499/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 5,1, true⟩, [60, 2, 81, 85, 61, 80], ⟨156, false, (1911/6250)⟩⟩]
def state8 : List Endpoint := [⟨156, false, (1911/6250)⟩, ⟨126, true, (343499/1000000)⟩, ⟨26, true, (20621/100000)⟩, ⟨569, true, (10083/100000)⟩, ⟨368, true, (47947/500000)⟩, ⟨36, true, (45599/125000)⟩, ⟨27, true, (23771/200000)⟩, ⟨156, true, (145361/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨156, false, (1911/6250)⟩, ⟨126, true, (343499/1000000)⟩, ⟨26, true, (20621/100000)⟩, ⟨569, true, (10083/100000)⟩, ⟨368, true, (47947/500000)⟩, ⟨36, true, (45599/125000)⟩, ⟨27, true, (23771/200000)⟩, ⟨156, true, (145361/1000000)⟩, ⟨136, false, (611697/1000000)⟩, ⟨37, true, (110779/500000)⟩, ⟨468, true, (99511/1000000)⟩, ⟨579, true, (166211/1000000)⟩, ⟨157, true, (39077/250000)⟩, ⟨457, false, (434479/1000000)⟩, ⟨357, false, (9143/15625)⟩, ⟨347, false, (111479/250000)⟩, ⟨567, true, (101617/1000000)⟩, ⟨367, true, (241997/1000000)⟩, ⟨357, true, (459561/1000000)⟩, ⟨169, true, (73573/500000)⟩, ⟨67, true, (98289/1000000)⟩, ⟨467, true, (57397/500000)⟩, ⟨17, false, (100101/500000)⟩, ⟨37, false, (237673/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (157979/250000)⟩, ⟨13, true, (30099/100000)⟩, ⟨139, true, (322317/1000000)⟩, ⟨235, true, (50853/125000)⟩, ⟨45, true, (357823/1000000)⟩, ⟨379, true, (136317/1000000)⟩, ⟨369, true, (27307/125000)⟩, ⟨146, true, (137323/1000000)⟩, ⟨56, true, (50993/500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨459, false, (14131329009/31250000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨359, false, (182723/250000)⟩, ⟨358, false, (220813/500000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87303708607/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 27, 30, 31, 32, 33, 35, 39, 42, 44, 45, 47, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 81, 82, 83, 85, 86, 87, 88, 90, 92, 93, 94, 97, 98, 99, 100, 101, 102, 103, 105, 108, 109, 110] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [36, 3, 53, 56, 54, 12, 51], ⟨167, true, (106019/1000000)⟩⟩, ⟨.polynomial 43, [16, 24], ⟨34, false, (1059/1600)⟩⟩, ⟨.polynomial 44, [18, 1], ⟨135, true, (357243/500000)⟩⟩, ⟨.polynomial 45, [9, 69, 65], ⟨29, true, (60971/200000)⟩⟩, ⟨.polynomial 46, [9, 38, 62], ⟨35, true, (279889/500000)⟩⟩, ⟨.polynomial 47, [14, 71, 36], ⟨39, true, (3607/8000)⟩⟩, ⟨.polynomial 48, [74, 72, 17], ⟨59, true, (352211/1000000)⟩⟩, ⟨.polynomial 49, [74, 27, 6], ⟨16, true, (74327/250000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (74327/250000)⟩, ⟨59, true, (352211/1000000)⟩, ⟨39, true, (3607/8000)⟩, ⟨35, true, (279889/500000)⟩, ⟨29, true, (60971/200000)⟩, ⟨135, true, (357243/500000)⟩, ⟨34, false, (1059/1600)⟩, ⟨167, true, (106019/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [66, 40, 11], ⟨359, true, (206143/500000)⟩⟩, ⟨.polynomial 51, [66, 26, 8], ⟨136, true, (55127/125000)⟩⟩, ⟨.polynomial 52, [66, 43, 17], ⟨145, true, (93921/250000)⟩⟩, ⟨.polynomial 53, [67, 32, 27], ⟨457, true, (309411/1000000)⟩⟩, ⟨.polynomial 54, [68, 65, 15], ⟨459, true, (28683/100000)⟩⟩, ⟨.polynomial 2, [86, 6, 9, 8, 61], ⟨25, true, (250581/1000000)⟩⟩, ⟨.polynomial 3, [87, 11, 41, 43, 63], ⟨123, true, (10999/50000)⟩⟩, ⟨.polynomial 55, [10, 74, 84, 76, 13], ⟨358, true, (24627/250000)⟩⟩]
def state10 : List Endpoint := [⟨358, true, (24627/250000)⟩, ⟨123, true, (10999/50000)⟩, ⟨25, true, (250581/1000000)⟩, ⟨459, true, (28683/100000)⟩, ⟨457, true, (309411/1000000)⟩, ⟨145, true, (93921/250000)⟩, ⟨136, true, (55127/125000)⟩, ⟨359, true, (206143/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [11, 73, 43, 34, 57], ⟨37, true, (22171/100000)⟩⟩, ⟨.polynomial 4, [2, 1, 82, 14, 64], ⟨138, true, (123529/1000000)⟩⟩, ⟨.polynomial 57, [47, 46, 3, 9, 59], ⟨239, true, (129161/500000)⟩⟩, ⟨.polynomial 5, [80, 1, 78, 16, 45], ⟨358, true, (132773/1000000)⟩⟩, ⟨.polynomial 6, [80, 75, 79, 9, 45], ⟨148, true, (250369/1000000)⟩⟩, ⟨.polynomial 58, [18, 76, 1, 10, 56], ⟨345, true, (4467/31250)⟩⟩, ⟨.polynomial 59, [19, 38, 80, 34, 36], ⟨156, true, (148919/1000000)⟩⟩, ⟨.polynomial 60, [79, 34, 10, 39, 36], ⟨569, true, (102661/1000000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (102661/1000000)⟩, ⟨156, true, (148919/1000000)⟩, ⟨345, true, (4467/31250)⟩, ⟨148, true, (250369/1000000)⟩, ⟨358, true, (132773/1000000)⟩, ⟨239, true, (129161/500000)⟩, ⟨138, true, (123529/1000000)⟩, ⟨37, true, (22171/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [51, 23, 16, 81, 32], ⟨17, true, (12171/125000)⟩⟩, ⟨.polynomial 62, [10, 79, 89, 82, 51], ⟨127, true, (103727/1000000)⟩⟩, ⟨.polynomial 63, [23, 80, 83, 15, 52], ⟨157, true, (160441/1000000)⟩⟩, ⟨.polynomial 64, [87, 79, 55, 16, 68], ⟨149, true, (94773/500000)⟩⟩, ⟨.polynomial 65, [91, 18, 29, 86, 28], ⟨236, true, (119309/500000)⟩⟩, ⟨.polynomial 66, [47, 31, 97, 0, 12, 92, 78], ⟨267, true, (32043/200000)⟩⟩, ⟨.polynomial 67, [94, 88, 63, 59, 31, 8, 71], ⟨246, true, (43687/250000)⟩⟩, ⟨.polynomial 17, [50, 9, 84, 28, 3, 89, 70], ⟨146, true, (2247/15625)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (2247/15625)⟩, ⟨246, true, (43687/250000)⟩, ⟨267, true, (32043/200000)⟩, ⟨236, true, (119309/500000)⟩, ⟨149, true, (94773/500000)⟩, ⟨157, true, (160441/1000000)⟩, ⟨127, true, (103727/1000000)⟩, ⟨17, true, (12171/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [62, 89, 20, 59, 100, 92, 73], ⟨47, true, (195739/1000000)⟩⟩, ⟨.polynomial 69, [22, 37, 12, 91, 88, 23, 68], ⟨346, true, (123279/1000000)⟩⟩, ⟨.polynomial 18, [63, 2, 92, 98, 97, 94, 71], ⟨236, true, (263219/1000000)⟩⟩, ⟨.polynomial 70, [30, 88, 28, 1, 29, 91, 74], ⟨46, true, (47001/250000)⟩⟩, ⟨.polynomial 20, [33, 46, 18, 92, 16, 4, 71], ⟨346, true, (62473/500000)⟩⟩, ⟨.polynomial 21, [34, 90, 89, 0, 65, 93, 76], ⟨146, true, (147823/1000000)⟩⟩, ⟨.polynomial 71, [111, 14, 32, 101, 34, 96, 84], ⟨56, true, (13989/125000)⟩⟩, ⟨.polynomial 72, [112, 50, 20, 107, 35, 57, 87], ⟨257, true, (22123/100000)⟩⟩]
def state13 : List Endpoint := [⟨257, true, (22123/100000)⟩, ⟨56, true, (13989/125000)⟩, ⟨146, true, (147823/1000000)⟩, ⟨346, true, (62473/500000)⟩, ⟨46, true, (47001/250000)⟩, ⟨236, true, (263219/1000000)⟩, ⟨346, true, (123279/1000000)⟩, ⟨47, true, (195739/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨257, true, (22123/100000)⟩, ⟨56, true, (13989/125000)⟩, ⟨146, true, (147823/1000000)⟩, ⟨46, true, (47001/250000)⟩, ⟨236, true, (263219/1000000)⟩, ⟨47, true, (195739/1000000)⟩, ⟨246, true, (43687/250000)⟩, ⟨267, true, (32043/200000)⟩, ⟨157, true, (160441/1000000)⟩, ⟨127, true, (103727/1000000)⟩, ⟨17, true, (12171/125000)⟩, ⟨569, true, (102661/1000000)⟩, ⟨156, true, (148919/1000000)⟩, ⟨345, true, (4467/31250)⟩, ⟨148, true, (250369/1000000)⟩, ⟨358, true, (132773/1000000)⟩, ⟨138, true, (123529/1000000)⟩, ⟨37, true, (22171/100000)⟩, ⟨123, true, (10999/50000)⟩, ⟨25, true, (250581/1000000)⟩, ⟨136, true, (55127/125000)⟩, ⟨29, true, (60971/200000)⟩, ⟨135, true, (357243/500000)⟩, ⟨167, true, (106019/1000000)⟩, ⟨26, true, (20621/100000)⟩, ⟨36, true, (45599/125000)⟩, ⟨27, true, (23771/200000)⟩, ⟨579, true, (166211/1000000)⟩, ⟨457, false, (434479/1000000)⟩, ⟨357, true, (459561/1000000)⟩, ⟨169, true, (73573/500000)⟩, ⟨17, false, (100101/500000)⟩, ⟨37, false, (237673/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨235, true, (50853/125000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨459, false, (14131329009/31250000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨359, false, (182723/250000)⟩, ⟨358, false, (220813/500000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87303708607/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 7, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 30, 36, 37, 39, 42, 45, 46, 51, 53, 58, 59, 62, 63, 64, 69, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [13, 30, 22, 52, 59, 11, 37], ⟨369, true, (60467/250000)⟩⟩, ⟨.polynomial 73, [35, 51, 23, 61, 19, 28, 43], ⟨379, true, (17447/100000)⟩⟩, ⟨.polynomial 74, [27, 3, 59], ⟨35, true, (71213/125000)⟩⟩, ⟨.polynomial 75, [35, 34, 59], ⟨13, false, (145637/250000)⟩⟩, ⟨.polynomial 27, [21, 68, 2], ⟨39, true, (24459/50000)⟩⟩, ⟨.polynomial 76, [10, 15, 58], ⟨14, true, (386107/1000000)⟩⟩, ⟨.polynomial 29, [71, 16, 14], ⟨15, true, (350809/1000000)⟩⟩, ⟨.polynomial 31, [11, 68, 64], ⟨235, true, (449219/1000000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (449219/1000000)⟩, ⟨15, true, (350809/1000000)⟩, ⟨14, true, (386107/1000000)⟩, ⟨39, true, (24459/50000)⟩, ⟨13, false, (145637/250000)⟩, ⟨35, true, (71213/125000)⟩, ⟨379, true, (17447/100000)⟩, ⟨369, true, (60467/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [8, 17, 16], ⟨125, true, (242699/500000)⟩⟩, ⟨.polynomial 77, [18, 16, 32], ⟨126, true, (369961/1000000)⟩⟩, ⟨.polynomial 78, [19, 70, 60], ⟨129, true, (289727/1000000)⟩⟩, ⟨.polynomial 33, [68, 10, 22], ⟨359, true, (437529/1000000)⟩⟩, ⟨.polynomial 35, [68, 10, 62], ⟨139, true, (36047/100000)⟩⟩, ⟨.polynomial 36, [68, 15, 25], ⟨145, true, (194871/500000)⟩⟩, ⟨.polynomial 79, [69, 66, 25], ⟨459, true, (288661/1000000)⟩⟩, ⟨.polynomial 80, [44, 43], ⟨347, true, (13219/50000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (13219/50000)⟩, ⟨459, true, (288661/1000000)⟩, ⟨145, true, (194871/500000)⟩, ⟨139, true, (36047/100000)⟩, ⟨359, true, (437529/1000000)⟩, ⟨129, true, (289727/1000000)⟩, ⟨126, true, (369961/1000000)⟩, ⟨125, true, (242699/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [9], ⟨13, true, (350809/1000000)⟩⟩, ⟨.polynomial 37, [13], ⟨15, false, (145637/250000)⟩⟩, ⟨.polynomial 38, [4], ⟨134, false, (305129/500000)⟩⟩, ⟨.polynomial 39, [32], ⟨135, false, (26783/31250)⟩⟩, ⟨.polynomial 39, [42], ⟨345, false, (142757/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, false⟩, [70, 81, 85, 47, 24, 27, 73], ⟨467, true, (127639/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [4, 30, 32, 87, 46, 83, 12], ⟨267, true, (84197/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [69, 80, 84, 27, 49, 40, 88], ⟨67, true, (113151/1000000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (113151/1000000)⟩, ⟨267, true, (84197/500000)⟩, ⟨467, true, (127639/1000000)⟩, ⟨345, false, (142757/500000)⟩, ⟨135, false, (26783/31250)⟩, ⟨134, false, (305129/500000)⟩, ⟨15, false, (145637/250000)⟩, ⟨13, true, (350809/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [70, 81, 85, 28, 15, 46], ⟨156, true, (78217/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [71, 82, 86, 29, 14, 12, 76], ⟨169, true, (153519/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [67, 76, 86, 35, 18, 48, 14], ⟨357, true, (246009/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [68, 77, 87, 36, 31, 47, 26], ⟨367, true, (70873/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [69, 78, 88, 37, 89, 3, 39], ⟨567, true, (1672/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [10, 82, 85, 13, 12, 23], ⟨17, true, (112301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [11, 83, 86, 14, 48, 92], ⟨127, true, (6713/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [12, 84, 87, 15, 12], ⟨347, false, (212129/500000)⟩⟩]
def state17 : List Endpoint := [⟨347, false, (212129/500000)⟩, ⟨127, true, (6713/62500)⟩, ⟨17, true, (112301/1000000)⟩, ⟨567, true, (1672/15625)⟩, ⟨367, true, (70873/250000)⟩, ⟨357, true, (246009/500000)⟩, ⟨169, true, (153519/1000000)⟩, ⟨156, true, (78217/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [13, 85, 88, 16, 45, 12], ⟨357, false, (574051/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [14, 86, 89, 17, 12, 70], ⟨457, false, (42719/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [15, 87, 90, 18, 56, 20], ⟨157, true, (84139/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [16, 88, 91, 19, 75, 89, 70], ⟨578, false, (61889/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [17, 89, 92, 20, 24, 21, 87], ⟨579, true, (87661/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [17, 12, 57, 94, 95, 91, 51], ⟨468, true, (27519/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [18, 3, 94, 11, 35, 21], ⟨37, true, (263211/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, false⟩, [19, 4, 95, 12, 52, 98], ⟨347, true, (136381/500000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (136381/500000)⟩, ⟨37, true, (263211/1000000)⟩, ⟨468, true, (27519/250000)⟩, ⟨579, true, (87661/500000)⟩, ⟨578, false, (61889/100000)⟩, ⟨157, true, (84139/500000)⟩, ⟨457, false, (42719/100000)⟩, ⟨357, false, (574051/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨347, true, (136381/500000)⟩, ⟨37, true, (263211/1000000)⟩, ⟨468, true, (27519/250000)⟩, ⟨579, true, (87661/500000)⟩, ⟨578, false, (61889/100000)⟩, ⟨157, true, (84139/500000)⟩, ⟨457, false, (42719/100000)⟩, ⟨357, false, (574051/1000000)⟩, ⟨347, false, (212129/500000)⟩, ⟨127, true, (6713/62500)⟩, ⟨17, true, (112301/1000000)⟩, ⟨567, true, (1672/15625)⟩, ⟨367, true, (70873/250000)⟩, ⟨357, true, (246009/500000)⟩, ⟨169, true, (153519/1000000)⟩, ⟨67, true, (113151/1000000)⟩, ⟨267, true, (84197/500000)⟩, ⟨467, true, (127639/1000000)⟩, ⟨345, false, (142757/500000)⟩, ⟨135, false, (26783/31250)⟩, ⟨134, false, (305129/500000)⟩, ⟨13, true, (350809/1000000)⟩, ⟨459, true, (288661/1000000)⟩, ⟨139, true, (36047/100000)⟩, ⟨235, true, (449219/1000000)⟩, ⟨39, true, (24459/50000)⟩, ⟨35, true, (71213/125000)⟩, ⟨379, true, (17447/100000)⟩, ⟨369, true, (60467/250000)⟩, ⟨56, true, (13989/125000)⟩, ⟨146, true, (147823/1000000)⟩, ⟨345, true, (4467/31250)⟩, ⟨358, true, (132773/1000000)⟩, ⟨138, true, (123529/1000000)⟩, ⟨25, true, (250581/1000000)⟩, ⟨29, true, (60971/200000)⟩, ⟨135, true, (357243/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨459, false, (14131329009/31250000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨359, false, (182723/250000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (87303708607/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 25, 27, 32, 35, 37, 38, 39, 41, 42, 53, 55, 56, 59, 61, 62, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [19, 5, 58, 13, 19], ⟨137, false, (4919/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [20, 6, 59, 14, 20], ⟨157, false, (136019/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, false⟩, [9, 13, 14, 61, 21, 1], ⟨136, false, (295161/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, false⟩, [10, 14, 15, 62, 64, 43, 58], ⟨146, false, (65251/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [11, 15, 16, 63, 40, 9], ⟨156, true, (2507/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [46, 57, 32, 63, 76, 74, 40], ⟨27, true, (122449/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,8, false⟩, [46, 1, 36, 63, 66, 38, 39], ⟨368, true, (108797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 5,9, false⟩, [13, 18, 24, 64, 29, 10], ⟨569, true, (4419/40000)⟩⟩]
def state19 : List Endpoint := [⟨569, true, (4419/40000)⟩, ⟨368, true, (108797/1000000)⟩, ⟨27, true, (122449/1000000)⟩, ⟨156, true, (2507/15625)⟩, ⟨146, false, (65251/250000)⟩, ⟨136, false, (295161/500000)⟩, ⟨157, false, (136019/500000)⟩, ⟨137, false, (4919/25000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 0,2, false⟩, [47, 0, 62, 65, 78, 42, 43], ⟨26, true, (108509/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 0,3, false⟩, [48, 1, 63, 66, 77, 35, 34], ⟨36, true, (394713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [49, 2, 64, 67, 65, 15, 62], ⟨167, true, (108481/1000000)⟩⟩, ⟨.polynomial 45, [5, 77, 73], ⟨29, true, (308449/1000000)⟩⟩, ⟨.polynomial 46, [2, 41, 71], ⟨35, true, (4797/8000)⟩⟩, ⟨.polynomial 47, [14, 79, 40], ⟨39, true, (530681/1000000)⟩⟩, ⟨.polynomial 48, [81, 80, 17], ⟨59, true, (180661/500000)⟩⟩, ⟨.polynomial 49, [25, 30, 4], ⟨16, true, (333933/1000000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (333933/1000000)⟩, ⟨59, true, (180661/500000)⟩, ⟨39, true, (530681/1000000)⟩, ⟨35, true, (4797/8000)⟩, ⟨29, true, (308449/1000000)⟩, ⟨167, true, (108481/1000000)⟩, ⟨36, true, (394713/1000000)⟩, ⟨26, true, (108509/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 81, [25, 32, 5], ⟨126, true, (384283/1000000)⟩⟩, ⟨.polynomial 82, [17, 75, 72], ⟨134, true, (229381/500000)⟩⟩, ⟨.polynomial 83, [31, 76, 23], ⟨135, true, (47081/62500)⟩⟩, ⟨.polynomial 50, [78, 47, 11], ⟨359, true, (445343/1000000)⟩⟩, ⟨.polynomial 51, [78, 32, 9], ⟨136, true, (484973/1000000)⟩⟩, ⟨.polynomial 52, [78, 51, 16], ⟨145, true, (401271/1000000)⟩⟩, ⟨.polynomial 53, [79, 39, 33], ⟨457, true, (327647/1000000)⟩⟩, ⟨.polynomial 3, [94, 4, 44, 47, 73], ⟨123, true, (132553/500000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (132553/500000)⟩, ⟨457, true, (327647/1000000)⟩, ⟨145, true, (401271/1000000)⟩, ⟨136, true, (484973/1000000)⟩, ⟨359, true, (445343/1000000)⟩, ⟨135, true, (47081/62500)⟩, ⟨134, true, (229381/500000)⟩, ⟨126, true, (384283/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [11, 82, 45, 37, 43], ⟨37, true, (133229/500000)⟩⟩, ⟨.polynomial 84, [49, 4, 1, 84, 44], ⟨236, true, (282961/1000000)⟩⟩, ⟨.polynomial 4, [2, 58, 91, 7, 74], ⟨138, true, (29511/200000)⟩⟩, ⟨.polynomial 57, [51, 50, 3, 7, 46], ⟨239, true, (326691/1000000)⟩⟩, ⟨.polynomial 5, [59, 1, 88, 9, 48], ⟨358, true, (1867/12500)⟩⟩, ⟨.polynomial 6, [11, 85, 89, 7, 47], ⟨148, true, (280137/1000000)⟩⟩, ⟨.polynomial 58, [11, 86, 1, 8, 68], ⟨345, true, (159733/1000000)⟩⟩, ⟨.polynomial 85, [49, 35, 44, 87, 8], ⟨358, false, (7993/20000)⟩⟩]
def state22 : List Endpoint := [⟨358, false, (7993/20000)⟩, ⟨345, true, (159733/1000000)⟩, ⟨148, true, (280137/1000000)⟩, ⟨358, true, (1867/12500)⟩, ⟨239, true, (326691/1000000)⟩, ⟨138, true, (29511/200000)⟩, ⟨236, true, (282961/1000000)⟩, ⟨37, true, (133229/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [13, 43, 91, 37, 39], ⟨156, true, (83841/500000)⟩⟩, ⟨.polynomial 61, [54, 22, 17, 91, 30], ⟨17, true, (58537/500000)⟩⟩, ⟨.polynomial 62, [10, 89, 98, 92, 54], ⟨127, true, (22857/200000)⟩⟩, ⟨.polynomial 64, [17, 88, 58, 13, 54], ⟨149, true, (218551/1000000)⟩⟩, ⟨.polynomial 86, [93, 50, 90, 3, 32], ⟨569, true, (114449/1000000)⟩⟩, ⟨.polynomial 87, [50, 92, 95, 14, 35], ⟨347, true, (280213/1000000)⟩⟩, ⟨.polynomial 87, [51, 93, 96, 15, 46], ⟨157, true, (7187/40000)⟩⟩, ⟨.polynomial 66, [52, 30, 106, 13, 14, 102, 89], ⟨267, true, (183851/1000000)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (183851/1000000)⟩, ⟨157, true, (7187/40000)⟩, ⟨347, true, (280213/1000000)⟩, ⟨569, true, (114449/1000000)⟩, ⟨149, true, (218551/1000000)⟩, ⟨127, true, (22857/200000)⟩, ⟨17, true, (58537/500000)⟩, ⟨156, true, (83841/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨267, true, (183851/1000000)⟩, ⟨157, true, (7187/40000)⟩, ⟨347, true, (280213/1000000)⟩, ⟨569, true, (114449/1000000)⟩, ⟨149, true, (218551/1000000)⟩, ⟨127, true, (22857/200000)⟩, ⟨17, true, (58537/500000)⟩, ⟨156, true, (83841/500000)⟩, ⟨358, false, (7993/20000)⟩, ⟨345, true, (159733/1000000)⟩, ⟨148, true, (280137/1000000)⟩, ⟨358, true, (1867/12500)⟩, ⟨239, true, (326691/1000000)⟩, ⟨138, true, (29511/200000)⟩, ⟨37, true, (133229/500000)⟩, ⟨123, true, (132553/500000)⟩, ⟨145, true, (401271/1000000)⟩, ⟨136, true, (484973/1000000)⟩, ⟨135, true, (47081/62500)⟩, ⟨134, true, (229381/500000)⟩, ⟨126, true, (384283/1000000)⟩, ⟨59, true, (180661/500000)⟩, ⟨39, true, (530681/1000000)⟩, ⟨35, true, (4797/8000)⟩, ⟨29, true, (308449/1000000)⟩, ⟨167, true, (108481/1000000)⟩, ⟨36, true, (394713/1000000)⟩, ⟨368, true, (108797/1000000)⟩, ⟨146, false, (65251/250000)⟩, ⟨468, true, (27519/250000)⟩, ⟨579, true, (87661/500000)⟩, ⟨457, false, (42719/100000)⟩, ⟨357, true, (246009/500000)⟩, ⟨169, true, (153519/1000000)⟩, ⟨67, true, (113151/1000000)⟩, ⟨135, false, (26783/31250)⟩, ⟨13, true, (350809/1000000)⟩, ⟨139, true, (36047/100000)⟩, ⟨235, true, (449219/1000000)⟩, ⟨146, true, (147823/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨459, false, (14131329009/31250000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨359, false, (182723/250000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 33, 36, 42, 43, 46, 53, 54, 55, 59, 61, 63, 64, 70, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 67, [66, 62, 39, 38, 20, 9, 35], ⟨246, true, (201709/1000000)⟩⟩, ⟨.polynomial 17, [34, 10, 58, 19, 5, 63, 46], ⟨146, true, (15721/100000)⟩⟩, ⟨.polynomial 88, [66, 38, 70, 17, 26, 63, 46], ⟨27, true, (128491/1000000)⟩⟩, ⟨.polynomial 69, [19, 30, 13, 65, 62, 20, 44], ⟨346, true, (70541/500000)⟩⟩, ⟨.polynomial 18, [42, 2, 66, 70, 69, 23, 47], ⟨236, true, (28697/100000)⟩⟩, ⟨.polynomial 70, [28, 62, 26, 1, 27, 65, 50], ⟨46, true, (213567/1000000)⟩⟩, ⟨.polynomial 20, [24, 35, 19, 66, 17, 4, 47], ⟨346, true, (18451/125000)⟩⟩, ⟨.polynomial 21, [25, 64, 63, 0, 44, 67, 35], ⟨359, true, (56181/125000)⟩⟩]
def state24 : List Endpoint := [⟨359, true, (56181/125000)⟩, ⟨346, true, (18451/125000)⟩, ⟨46, true, (213567/1000000)⟩, ⟨236, true, (28697/100000)⟩, ⟨346, true, (70541/500000)⟩, ⟨27, true, (128491/1000000)⟩, ⟨146, true, (15721/100000)⟩, ⟨246, true, (201709/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 21, [26, 65, 64, 1, 45, 68, 53], ⟨146, true, (160499/1000000)⟩⟩, ⟨.polynomial 71, [81, 12, 31, 74, 33, 71, 59], ⟨56, true, (62161/500000)⟩⟩, ⟨.polynomial 72, [82, 40, 22, 79, 34, 42, 62], ⟨257, true, (122237/500000)⟩⟩, ⟨.polynomial 25, [20, 44, 29, 68, 30, 14, 54], ⟨369, true, (266509/1000000)⟩⟩, ⟨.polynomial 73, [50, 67, 30, 76, 27, 42, 59], ⟨379, true, (49027/250000)⟩⟩, ⟨.polynomial 74, [39, 3, 75], ⟨35, true, (122407/200000)⟩⟩, ⟨.polynomial 27, [28, 82, 1], ⟨39, true, (277783/500000)⟩⟩, ⟨.polynomial 29, [84, 21, 16], ⟨15, true, (389749/1000000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (389749/1000000)⟩, ⟨39, true, (277783/500000)⟩, ⟨35, true, (122407/200000)⟩, ⟨379, true, (49027/250000)⟩, ⟨369, true, (266509/1000000)⟩, ⟨257, true, (122237/500000)⟩, ⟨56, true, (62161/500000)⟩, ⟨146, true, (160499/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 89, [22, 50, 41], ⟨16, true, (169353/500000)⟩⟩, ⟨.polynomial 31, [12, 82, 79], ⟨235, true, (47297/100000)⟩⟩, ⟨.polynomial 90, [17, 83, 78], ⟨245, true, (387709/1000000)⟩⟩, ⟨.polynomial 32, [8, 24, 20], ⟨125, true, (269217/500000)⟩⟩, ⟨.polynomial 77, [25, 20, 45], ⟨126, true, (406617/1000000)⟩⟩, ⟨.polynomial 78, [26, 85, 76], ⟨129, true, (60057/200000)⟩⟩, ⟨.polynomial 91, [24, 83, 80], ⟨134, true, (466213/1000000)⟩⟩, ⟨.polynomial 92, [55, 84, 24], ⟨135, true, (764693/1000000)⟩⟩]
def state26 : List Endpoint := [⟨135, true, (764693/1000000)⟩, ⟨134, true, (466213/1000000)⟩, ⟨129, true, (60057/200000)⟩, ⟨126, true, (406617/1000000)⟩, ⟨125, true, (269217/500000)⟩, ⟨245, true, (387709/1000000)⟩, ⟨235, true, (47297/100000)⟩, ⟨16, true, (169353/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨135, true, (764693/1000000)⟩, ⟨134, true, (466213/1000000)⟩, ⟨129, true, (60057/200000)⟩, ⟨126, true, (406617/1000000)⟩, ⟨125, true, (269217/500000)⟩, ⟨245, true, (387709/1000000)⟩, ⟨235, true, (47297/100000)⟩, ⟨16, true, (169353/500000)⟩, ⟨15, true, (389749/1000000)⟩, ⟨39, true, (277783/500000)⟩, ⟨35, true, (122407/200000)⟩, ⟨379, true, (49027/250000)⟩, ⟨369, true, (266509/1000000)⟩, ⟨257, true, (122237/500000)⟩, ⟨56, true, (62161/500000)⟩, ⟨146, true, (160499/1000000)⟩, ⟨359, true, (56181/125000)⟩, ⟨46, true, (213567/1000000)⟩, ⟨236, true, (28697/100000)⟩, ⟨27, true, (128491/1000000)⟩, ⟨246, true, (201709/1000000)⟩, ⟨569, true, (114449/1000000)⟩, ⟨127, true, (22857/200000)⟩, ⟨156, true, (83841/500000)⟩, ⟨358, false, (7993/20000)⟩, ⟨345, true, (159733/1000000)⟩, ⟨148, true, (280137/1000000)⟩, ⟨358, true, (1867/12500)⟩, ⟨37, true, (133229/500000)⟩, ⟨123, true, (132553/500000)⟩, ⟨136, true, (484973/1000000)⟩, ⟨167, true, (108481/1000000)⟩, ⟨457, false, (42719/100000)⟩, ⟨357, true, (246009/500000)⟩, ⟨135, false, (26783/31250)⟩, ⟨159, false, (249/1000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨459, false, (14131329009/31250000000)⟩, ⟨359, false, (182723/250000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨235, false, (71333/100000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 27, 29, 31, 32, 33, 34, 35, 38, 39, 41, 49, 55, 56, 59, 64, 65, 66, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 93, [34, 16, 35], ⟨139, false, (20519/31250)⟩⟩, ⟨.polynomial 33, [55, 13, 22], ⟨359, true, (236979/500000)⟩⟩, ⟨.polynomial 35, [55, 13, 49], ⟨139, true, (95527/250000)⟩⟩, ⟨.polynomial 36, [55, 18, 26], ⟨145, true, (421181/1000000)⟩⟩, ⟨.polynomial 79, [56, 53, 25], ⟨459, true, (300449/1000000)⟩⟩, ⟨.polynomial 94, [11, 47], ⟨234, true, (160957/1000000)⟩⟩, ⟨.polynomial 80, [39, 38], ⟨347, true, (143279/500000)⟩⟩, ⟨.polynomial 37, [15], ⟨13, true, (389749/1000000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (389749/1000000)⟩, ⟨347, true, (143279/500000)⟩, ⟨234, true, (160957/1000000)⟩, ⟨459, true, (300449/1000000)⟩, ⟨145, true, (421181/1000000)⟩, ⟨139, true, (95527/250000)⟩, ⟨359, true, (236979/500000)⟩, ⟨139, false, (20519/31250)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [4], ⟨134, false, (578819/1000000)⟩⟩, ⟨.polynomial 38, [10], ⟨145, false, (533787/1000000)⟩⟩, ⟨.polynomial 39, [35], ⟨135, false, (840267/1000000)⟩⟩, ⟨.polynomial 39, [11], ⟨345, false, (235307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, false⟩, [58, 68, 71, 31, 29, 32, 61], ⟨467, true, (137933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [56, 67, 70, 31, 32, 41, 73], ⟨67, true, (120241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [57, 68, 71, 32, 18, 14], ⟨156, true, (84947/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [58, 69, 72, 33, 17, 12, 63], ⟨169, true, (39429/250000)⟩⟩]
def state28 : List Endpoint := [⟨169, true, (39429/250000)⟩, ⟨156, true, (84947/500000)⟩, ⟨67, true, (120241/1000000)⟩, ⟨467, true, (137933/1000000)⟩, ⟨345, false, (235307/1000000)⟩, ⟨135, false, (840267/1000000)⟩, ⟨145, false, (533787/1000000)⟩, ⟨134, false, (578819/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [55, 63, 72, 38, 22, 16, 14], ⟨357, true, (528269/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [56, 64, 73, 39, 35, 47, 29], ⟨367, true, (77903/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [57, 65, 74, 40, 75, 3, 39], ⟨567, true, (112491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [10, 69, 72, 12, 10], ⟨347, false, (392819/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [11, 70, 73, 13, 45, 9], ⟨357, false, (136147/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [12, 71, 74, 14, 9, 11], ⟨457, false, (200033/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 72, 75, 15, 22, 18], ⟨157, true, (23817/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [14, 73, 76, 16, 47, 74, 59], ⟨578, false, (601559/1000000)⟩⟩]
def state29 : List Endpoint := [⟨578, false, (601559/1000000)⟩, ⟨157, true, (23817/125000)⟩, ⟨457, false, (200033/500000)⟩, ⟨357, false, (136147/250000)⟩, ⟨347, false, (392819/1000000)⟩, ⟨567, true, (112491/1000000)⟩, ⟨367, true, (77903/250000)⟩, ⟨357, true, (528269/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [15, 74, 77, 17, 22, 19, 72], ⟨579, true, (9377/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 6,9, false⟩, [16, 75, 78, 18, 37, 74, 9], ⟨679, true, (152917/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [15, 11, 56, 80, 81, 77, 52], ⟨468, true, (7107/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, false⟩, [16, 4, 80, 10, 33, 56], ⟨237, true, (219017/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, false⟩, [17, 5, 81, 11, 53, 29], ⟨347, true, (310783/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [18, 6, 82, 12, 18], ⟨137, false, (60731/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [19, 7, 83, 13, 19], ⟨157, false, (109499/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,5, false⟩, [10, 12, 13, 85, 76, 91], ⟨56, false, (204831/1000000)⟩⟩]
def state30 : List Endpoint := [⟨56, false, (204831/1000000)⟩, ⟨157, false, (109499/500000)⟩, ⟨137, false, (60731/500000)⟩, ⟨347, true, (310783/1000000)⟩, ⟨237, true, (219017/1000000)⟩, ⟨468, true, (7107/62500)⟩, ⟨679, true, (152917/1000000)⟩, ⟨579, true, (9377/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [11, 13, 14, 86, 38, 4], ⟨236, true, (154017/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,7, true⟩, [12, 14, 15, 87, 5, 46], ⟨267, true, (185127/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, false⟩, [13, 15, 16, 88, 23, 4], ⟨136, false, (543949/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, false⟩, [14, 16, 17, 89, 73, 46], ⟨369, false, (421613/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,5, true⟩, [15, 17, 18, 90, 24, 14], ⟨456, false, (137117/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [16, 18, 19, 91, 37, 14], ⟨156, true, (95247/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [17, 19, 20, 92, 27, 7], ⟨156, false, (126687/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,7, true⟩, [18, 20, 21, 93, 18], ⟨567, false, (17497/125000)⟩⟩]
def state31 : List Endpoint := [⟨567, false, (17497/125000)⟩, ⟨156, false, (126687/500000)⟩, ⟨156, true, (95247/500000)⟩, ⟨456, false, (137117/1000000)⟩, ⟨369, false, (421613/1000000)⟩, ⟨136, false, (543949/1000000)⟩, ⟨267, true, (185127/1000000)⟩, ⟨236, true, (154017/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 5,9, false⟩, [19, 21, 22, 94, 38, 15], ⟨569, true, (129927/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,7, true⟩, [20, 22, 23, 95, 94, 10], ⟨167, false, (117153/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 73, 24, 95, 34, 49], ⟨17, true, (135637/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,5, true⟩, [8, 74, 25, 96, 49, 83, 100], ⟨257, false, (39803/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 75, 26, 97, 73, 47], ⟨127, true, (12239/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,9, true⟩, [10, 76, 27, 98, 44, 57], ⟨379, false, (367833/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [11, 77, 28, 99, 43, 30], ⟨179, true, (103169/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 5,8, false⟩, [25, 28, 34, 99, 98, 23], ⟨568, false, (9943/50000)⟩⟩]
def state32 : List Endpoint := [⟨568, false, (9943/50000)⟩, ⟨179, true, (103169/1000000)⟩, ⟨379, false, (367833/1000000)⟩, ⟨127, true, (12239/100000)⟩, ⟨257, false, (39803/100000)⟩, ⟨17, true, (135637/1000000)⟩, ⟨167, false, (117153/1000000)⟩, ⟨569, true, (129927/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨568, false, (9943/50000)⟩, ⟨179, true, (103169/1000000)⟩, ⟨379, false, (367833/1000000)⟩, ⟨127, true, (12239/100000)⟩, ⟨257, false, (39803/100000)⟩, ⟨17, true, (135637/1000000)⟩, ⟨167, false, (117153/1000000)⟩, ⟨569, true, (129927/1000000)⟩, ⟨567, false, (17497/125000)⟩, ⟨156, false, (126687/500000)⟩, ⟨156, true, (95247/500000)⟩, ⟨456, false, (137117/1000000)⟩, ⟨369, false, (421613/1000000)⟩, ⟨136, false, (543949/1000000)⟩, ⟨267, true, (185127/1000000)⟩, ⟨236, true, (154017/500000)⟩, ⟨56, false, (204831/1000000)⟩, ⟨157, false, (109499/500000)⟩, ⟨347, true, (310783/1000000)⟩, ⟨468, true, (7107/62500)⟩, ⟨679, true, (152917/1000000)⟩, ⟨579, true, (9377/50000)⟩, ⟨157, true, (23817/125000)⟩, ⟨357, false, (136147/250000)⟩, ⟨347, false, (392819/1000000)⟩, ⟨567, true, (112491/1000000)⟩, ⟨367, true, (77903/250000)⟩, ⟨357, true, (528269/1000000)⟩, ⟨169, true, (39429/250000)⟩, ⟨67, true, (120241/1000000)⟩, ⟨467, true, (137933/1000000)⟩, ⟨345, false, (235307/1000000)⟩, ⟨135, false, (840267/1000000)⟩, ⟨145, false, (533787/1000000)⟩, ⟨134, false, (578819/1000000)⟩, ⟨13, true, (389749/1000000)⟩, ⟨234, true, (160957/1000000)⟩, ⟨139, false, (20519/31250)⟩, ⟨245, true, (387709/1000000)⟩, ⟨39, true, (277783/500000)⟩, ⟨35, true, (122407/200000)⟩, ⟨257, true, (122237/500000)⟩, ⟨56, true, (62161/500000)⟩, ⟨146, true, (160499/1000000)⟩, ⟨345, true, (159733/1000000)⟩, ⟨358, true, (1867/12500)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨459, false, (14131329009/31250000000)⟩, ⟨359, false, (182723/250000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨235, false, (71333/100000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 47, 53, 57, 58, 61, 62, 63, 73, 75, 84, 85, 86, 87, 88, 89, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,9), 6, 0,3, false⟩, [47, 7, 56, 59, 68, 40, 39], ⟨36, true, (26067/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 6, 1,7, false⟩, [48, 8, 57, 60, 58, 23, 2], ⟨167, true, (2303/20000)⟩⟩, ⟨.polynomial 46, [1, 44, 63], ⟨35, true, (317197/500000)⟩⟩, ⟨.polynomial 48, [70, 69, 24], ⟨59, true, (18677/50000)⟩⟩, ⟨.polynomial 49, [9, 33, 2], ⟨16, true, (92757/250000)⟩⟩, ⟨.polynomial 95, [34, 71, 25], ⟨69, true, (183079/500000)⟩⟩, ⟨.polynomial 96, [21, 70, 67], ⟨235, true, (247017/500000)⟩⟩, ⟨.polynomial 97, [48, 10, 29], ⟨125, true, (2787/5000)⟩⟩]
def state33 : List Endpoint := [⟨125, true, (2787/5000)⟩, ⟨235, true, (247017/500000)⟩, ⟨69, true, (183079/500000)⟩, ⟨16, true, (92757/250000)⟩, ⟨59, true, (18677/50000)⟩, ⟨35, true, (317197/500000)⟩, ⟨167, true, (2303/20000)⟩, ⟨36, true, (26067/62500)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 81, [11, 22, 6], ⟨126, true, (422667/1000000)⟩⟩, ⟨.polynomial 82, [27, 69, 66], ⟨134, true, (496783/1000000)⟩⟩, ⟨.polynomial 83, [37, 70, 32], ⟨135, true, (162361/200000)⟩⟩, ⟨.polynomial 51, [71, 37, 9], ⟨136, true, (259881/500000)⟩⟩, ⟨.polynomial 51, [25, 72, 10], ⟨367, false, (335799/1000000)⟩⟩, ⟨.polynomial 52, [72, 56, 23], ⟨145, true, (443993/1000000)⟩⟩, ⟨.polynomial 53, [73, 44, 39], ⟨457, true, (5366/15625)⟩⟩, ⟨.polynomial 54, [74, 71, 22], ⟨459, true, (315927/1000000)⟩⟩]
def state34 : List Endpoint := [⟨459, true, (315927/1000000)⟩, ⟨457, true, (5366/15625)⟩, ⟨145, true, (443993/1000000)⟩, ⟨367, false, (335799/1000000)⟩, ⟨136, true, (259881/500000)⟩, ⟨135, true, (162361/200000)⟩, ⟨134, true, (496783/1000000)⟩, ⟨126, true, (422667/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 3, [86, 5, 51, 9, 70], ⟨123, true, (156077/500000)⟩⟩, ⟨.polynomial 98, [14, 5, 52, 78, 49], ⟨36, true, (13611/31250)⟩⟩, ⟨.polynomial 56, [15, 78, 53, 45, 50], ⟨37, true, (157623/500000)⟩⟩, ⟨.polynomial 99, [12, 79, 2, 46, 51], ⟨237, true, (250927/1000000)⟩⟩, ⟨.polynomial 4, [3, 65, 85, 9, 72], ⟨138, true, (85599/500000)⟩⟩, ⟨.polynomial 100, [65, 9, 11, 82, 53], ⟨346, true, (153789/1000000)⟩⟩, ⟨.polynomial 101, [66, 82, 12, 49, 54], ⟨347, true, (165001/500000)⟩⟩, ⟨.polynomial 5, [67, 2, 85, 12, 57], ⟨358, true, (88839/500000)⟩⟩]
def state35 : List Endpoint := [⟨358, true, (88839/500000)⟩, ⟨347, true, (165001/500000)⟩, ⟨346, true, (153789/1000000)⟩, ⟨138, true, (85599/500000)⟩, ⟨237, true, (250927/1000000)⟩, ⟨37, true, (157623/500000)⟩, ⟨36, true, (13611/31250)⟩, ⟨123, true, (156077/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 102, [2, 3, 86, 12, 58], ⟨368, true, (128997/1000000)⟩⟩, ⟨.polynomial 103, [61, 83, 63, 87, 56], ⟨248, true, (13553/62500)⟩⟩, ⟨.polynomial 6, [16, 84, 88, 12, 57], ⟨148, true, (371821/1000000)⟩⟩, ⟨.polynomial 104, [4, 85, 89, 12, 58], ⟨478, true, (266157/1000000)⟩⟩, ⟨.polynomial 105, [92, 55, 69, 89, 36], ⟨235, true, (51341/100000)⟩⟩, ⟨.polynomial 106, [67, 84, 21, 13, 62], ⟨259, true, (397451/1000000)⟩⟩, ⟨.polynomial 58, [19, 88, 6, 16, 76], ⟨345, true, (18971/100000)⟩⟩, ⟨.polynomial 9, [0, 86, 20, 15, 64], ⟨359, true, (513527/1000000)⟩⟩]
def state36 : List Endpoint := [⟨359, true, (513527/1000000)⟩, ⟨345, true, (18971/100000)⟩, ⟨259, true, (397451/1000000)⟩, ⟨235, true, (51341/100000)⟩, ⟨478, true, (266157/1000000)⟩, ⟨148, true, (371821/1000000)⟩, ⟨248, true, (13553/62500)⟩, ⟨368, true, (128997/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 107, [1, 57, 93, 17, 55], ⟨456, true, (97833/1000000)⟩⟩, ⟨.polynomial 59, [22, 58, 94, 55, 56], ⟨156, true, (8009/40000)⟩⟩, ⟨.polynomial 61, [69, 32, 29, 94, 47], ⟨17, true, (72971/500000)⟩⟩, ⟨.polynomial 108, [30, 92, 0, 78, 41], ⟨14, true, (247237/500000)⟩⟩, ⟨.polynomial 109, [24, 93, 96, 79, 42], ⟨134, true, (270007/500000)⟩⟩, ⟨.polynomial 109, [71, 43, 25, 94, 97], ⟨146, false, (104691/500000)⟩⟩, ⟨.polynomial 110, [51, 84, 17, 4, 27], ⟨168, false, (25153/50000)⟩⟩, ⟨.polynomial 65, [103, 27, 30, 100, 48], ⟨236, true, (69183/200000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (69183/200000)⟩, ⟨168, false, (25153/50000)⟩, ⟨146, false, (104691/500000)⟩, ⟨134, true, (270007/500000)⟩, ⟨14, true, (247237/500000)⟩, ⟨17, true, (72971/500000)⟩, ⟨156, true, (8009/40000)⟩, ⟨456, true, (97833/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨236, true, (69183/200000)⟩, ⟨168, false, (25153/50000)⟩, ⟨146, false, (104691/500000)⟩, ⟨134, true, (270007/500000)⟩, ⟨14, true, (247237/500000)⟩, ⟨17, true, (72971/500000)⟩, ⟨456, true, (97833/1000000)⟩, ⟨359, true, (513527/1000000)⟩, ⟨345, true, (18971/100000)⟩, ⟨259, true, (397451/1000000)⟩, ⟨235, true, (51341/100000)⟩, ⟨478, true, (266157/1000000)⟩, ⟨148, true, (371821/1000000)⟩, ⟨248, true, (13553/62500)⟩, ⟨368, true, (128997/1000000)⟩, ⟨358, true, (88839/500000)⟩, ⟨138, true, (85599/500000)⟩, ⟨237, true, (250927/1000000)⟩, ⟨37, true, (157623/500000)⟩, ⟨36, true, (13611/31250)⟩, ⟨123, true, (156077/500000)⟩, ⟨459, true, (315927/1000000)⟩, ⟨457, true, (5366/15625)⟩, ⟨145, true, (443993/1000000)⟩, ⟨367, false, (335799/1000000)⟩, ⟨136, true, (259881/500000)⟩, ⟨135, true, (162361/200000)⟩, ⟨69, true, (183079/500000)⟩, ⟨16, true, (92757/250000)⟩, ⟨59, true, (18677/50000)⟩, ⟨35, true, (317197/500000)⟩, ⟨167, true, (2303/20000)⟩, ⟨568, false, (9943/50000)⟩, ⟨379, false, (367833/1000000)⟩, ⟨257, false, (39803/100000)⟩, ⟨167, false, (117153/1000000)⟩, ⟨456, false, (137117/1000000)⟩, ⟨369, false, (421613/1000000)⟩, ⟨136, false, (543949/1000000)⟩, ⟨56, false, (204831/1000000)⟩, ⟨157, false, (109499/500000)⟩, ⟨468, true, (7107/62500)⟩, ⟨579, true, (9377/50000)⟩, ⟨357, false, (136147/250000)⟩, ⟨347, false, (392819/1000000)⟩, ⟨567, true, (112491/1000000)⟩, ⟨367, true, (77903/250000)⟩, ⟨357, true, (528269/1000000)⟩, ⟨169, true, (39429/250000)⟩, ⟨467, true, (137933/1000000)⟩, ⟨345, false, (235307/1000000)⟩, ⟨135, false, (840267/1000000)⟩, ⟨145, false, (533787/1000000)⟩, ⟨134, false, (578819/1000000)⟩, ⟨13, true, (389749/1000000)⟩, ⟨139, false, (20519/31250)⟩, ⟨257, true, (122237/500000)⟩, ⟨146, true, (160499/1000000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨359, false, (182723/250000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36, 37, 38, 40, 42, 44, 46, 51, 52, 53, 56, 57, 59, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 81, 83, 86, 88, 89, 90, 91, 93, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 111, [25, 41, 14, 57, 1], ⟨346, true, (158643/1000000)⟩⟩, ⟨.polynomial 112, [0, 49, 26, 66, 3], ⟨369, true, (87589/250000)⟩⟩, ⟨.polynomial 112, [1, 50, 27, 67, 39], ⟨146, true, (86997/500000)⟩⟩, ⟨.polynomial 113, [72, 34, 28, 48, 27], ⟨156, true, (25751/125000)⟩⟩, ⟨.polynomial 114, [50, 52, 2, 35, 42], ⟨679, true, (82259/500000)⟩⟩, ⟨.polynomial 86, [11, 53, 70, 1, 7], ⟨569, true, (165193/1000000)⟩⟩, ⟨.polynomial 115, [24, 77, 80, 23, 39], ⟨27, true, (71573/500000)⟩⟩, ⟨.polynomial 116, [24, 52, 63, 53, 50], ⟨267, true, (191719/1000000)⟩⟩]
def state38 : List Endpoint := [⟨267, true, (191719/1000000)⟩, ⟨27, true, (71573/500000)⟩, ⟨569, true, (165193/1000000)⟩, ⟨679, true, (82259/500000)⟩, ⟨156, true, (25751/125000)⟩, ⟨146, true, (86997/500000)⟩, ⟨369, true, (87589/250000)⟩, ⟨346, true, (158643/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 117, [25, 50, 79, 55, 41], ⟨257, true, (130749/500000)⟩⟩, ⟨.polynomial 117, [26, 51, 80, 56, 43], ⟨379, true, (241659/1000000)⟩⟩, ⟨.polynomial 118, [27, 41, 2, 78, 34], ⟨127, true, (139143/1000000)⟩⟩, ⟨.polynomial 87, [58, 77, 79, 33, 51], ⟨347, true, (185087/500000)⟩⟩, ⟨.polynomial 87, [56, 52, 59, 78, 34], ⟨137, false, (107441/1000000)⟩⟩, ⟨.polynomial 87, [57, 53, 60, 79, 81], ⟨457, false, (99187/250000)⟩⟩, ⟨.polynomial 119, [61, 45, 82, 59, 54], ⟨367, true, (10173/31250)⟩⟩, ⟨.polynomial 119, [62, 46, 83, 60, 39], ⟨157, true, (42461/200000)⟩⟩]
def state39 : List Endpoint := [⟨157, true, (42461/200000)⟩, ⟨367, true, (10173/31250)⟩, ⟨457, false, (99187/250000)⟩, ⟨137, false, (107441/1000000)⟩, ⟨347, true, (185087/500000)⟩, ⟨127, true, (139143/1000000)⟩, ⟨379, true, (241659/1000000)⟩, ⟨257, true, (130749/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 120, [84, 11, 6, 47, 40], ⟨179, true, (128431/1000000)⟩⟩, ⟨.polynomial 121, [3, 52, 83, 62, 1], ⟨467, false, (33931/200000)⟩⟩, ⟨.polynomial 122, [63, 1, 60, 49, 58], ⟨679, true, (164579/1000000)⟩⟩, ⟨.polynomial 123, [18, 10, 68, 29, 7, 91, 43], ⟨245, true, (436949/1000000)⟩⟩, ⟨.polynomial 124, [44, 81, 51, 30, 88, 92, 45], ⟨257, false, (195583/500000)⟩⟩, ⟨.polynomial 125, [51, 92, 28, 14, 50, 38, 84], ⟨257, true, (278709/1000000)⟩⟩, ⟨.polynomial 126, [41, 93, 20, 15, 49, 39, 85], ⟨267, true, (28109/125000)⟩⟩, ⟨.polynomial 127, [26, 0, 20, 40, 22, 12, 61], ⟨247, true, (34409/100000)⟩⟩]
def state40 : List Endpoint := [⟨247, true, (34409/100000)⟩, ⟨267, true, (28109/125000)⟩, ⟨257, true, (278709/1000000)⟩, ⟨257, false, (195583/500000)⟩, ⟨245, true, (436949/1000000)⟩, ⟨679, true, (164579/1000000)⟩, ⟨467, false, (33931/200000)⟩, ⟨179, true, (128431/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 128, [47, 95, 88, 0, 45, 13, 3], ⟨149, true, (149873/500000)⟩⟩, ⟨.polynomial 129, [21, 96, 19, 14, 89, 2, 4], ⟨169, true, (161203/1000000)⟩⟩, ⟨.polynomial 130, [19, 33, 97, 56, 100, 36, 69], ⟨29, true, (330993/1000000)⟩⟩, ⟨.polynomial 131, [31, 96, 24, 57, 55, 35, 78], ⟨46, true, (13493/50000)⟩⟩, ⟨.polynomial 132, [77, 38, 5, 36, 4, 97, 71], ⟨246, true, (66783/250000)⟩⟩, ⟨.polynomial 17, [3, 37, 94, 55, 4, 98, 88], ⟨146, true, (183277/1000000)⟩⟩, ⟨.polynomial 17, [4, 38, 95, 56, 5, 99, 32], ⟨359, true, (79971/125000)⟩⟩, ⟨.polynomial 133, [97, 0, 14, 39, 6, 78, 82], ⟨479, true, (288253/1000000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (288253/1000000)⟩, ⟨359, true, (79971/125000)⟩, ⟨146, true, (183277/1000000)⟩, ⟨246, true, (66783/250000)⟩, ⟨46, true, (13493/50000)⟩, ⟨29, true, (330993/1000000)⟩, ⟨169, true, (161203/1000000)⟩, ⟨149, true, (149873/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨479, true, (288253/1000000)⟩, ⟨146, true, (183277/1000000)⟩, ⟨246, true, (66783/250000)⟩, ⟨46, true, (13493/50000)⟩, ⟨29, true, (330993/1000000)⟩, ⟨257, true, (278709/1000000)⟩, ⟨257, false, (195583/500000)⟩, ⟨245, true, (436949/1000000)⟩, ⟨679, true, (164579/1000000)⟩, ⟨467, false, (33931/200000)⟩, ⟨179, true, (128431/1000000)⟩, ⟨157, true, (42461/200000)⟩, ⟨367, true, (10173/31250)⟩, ⟨457, false, (99187/250000)⟩, ⟨137, false, (107441/1000000)⟩, ⟨347, true, (185087/500000)⟩, ⟨127, true, (139143/1000000)⟩, ⟨379, true, (241659/1000000)⟩, ⟨569, true, (165193/1000000)⟩, ⟨156, true, (25751/125000)⟩, ⟨369, true, (87589/250000)⟩, ⟨236, true, (69183/200000)⟩, ⟨134, true, (270007/500000)⟩, ⟨14, true, (247237/500000)⟩, ⟨17, true, (72971/500000)⟩, ⟨456, true, (97833/1000000)⟩, ⟨345, true, (18971/100000)⟩, ⟨259, true, (397451/1000000)⟩, ⟨235, true, (51341/100000)⟩, ⟨478, true, (266157/1000000)⟩, ⟨148, true, (371821/1000000)⟩, ⟨248, true, (13553/62500)⟩, ⟨358, true, (88839/500000)⟩, ⟨138, true, (85599/500000)⟩, ⟨237, true, (250927/1000000)⟩, ⟨37, true, (157623/500000)⟩, ⟨36, true, (13611/31250)⟩, ⟨123, true, (156077/500000)⟩, ⟨457, true, (5366/15625)⟩, ⟨367, false, (335799/1000000)⟩, ⟨136, true, (259881/500000)⟩, ⟨135, true, (162361/200000)⟩, ⟨568, false, (9943/50000)⟩, ⟨167, false, (117153/1000000)⟩, ⟨456, false, (137117/1000000)⟩, ⟨136, false, (543949/1000000)⟩, ⟨56, false, (204831/1000000)⟩, ⟨468, true, (7107/62500)⟩, ⟨579, true, (9377/50000)⟩, ⟨357, false, (136147/250000)⟩, ⟨347, false, (392819/1000000)⟩, ⟨567, true, (112491/1000000)⟩, ⟨357, true, (528269/1000000)⟩, ⟨345, false, (235307/1000000)⟩, ⟨135, false, (840267/1000000)⟩, ⟨145, false, (533787/1000000)⟩, ⟨134, false, (578819/1000000)⟩, ⟨13, true, (389749/1000000)⟩, ⟨139, false, (20519/31250)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨359, false, (182723/250000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 28, 30, 32, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 64, 67, 68, 70, 71, 73, 74, 75, 76, 77, 79, 82, 83, 84, 85, 86, 87, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 134, [8, 26, 0, 69, 65, 52, 60], ⟨467, true, (146613/1000000)⟩⟩, ⟨.polynomial 88, [72, 58, 75, 38, 5, 69, 59], ⟨27, true, (18287/125000)⟩⟩, ⟨.polynomial 135, [9, 70, 40, 39, 7, 24, 56], ⟨247, true, (177529/500000)⟩⟩, ⟨.polynomial 136, [51, 40, 74, 44, 30, 71, 9], ⟨139, true, (10929/25000)⟩⟩, ⟨.polynomial 137, [29, 72, 55, 26, 3, 45, 49], ⟨457, true, (347213/1000000)⟩⟩, ⟨.polynomial 138, [30, 1, 23, 27, 70, 46, 50], ⟨459, true, (19071/50000)⟩⟩, ⟨.polynomial 139, [4, 26, 77, 42, 80, 27, 45], ⟨29, true, (184533/500000)⟩⟩, ⟨.polynomial 140, [68, 46, 23, 27, 17, 28, 47], ⟨279, false, (139017/1000000)⟩⟩]
def state42 : List Endpoint := [⟨279, false, (139017/1000000)⟩, ⟨29, true, (184533/500000)⟩, ⟨459, true, (19071/50000)⟩, ⟨457, true, (347213/1000000)⟩, ⟨139, true, (10929/25000)⟩, ⟨247, true, (177529/500000)⟩, ⟨27, true, (18287/125000)⟩, ⟨467, true, (146613/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 141, [19, 28, 18, 77, 72, 20, 53], ⟨579, true, (5359/25000)⟩⟩, ⟨.polynomial 142, [28, 24, 10, 61, 53, 23, 48], ⟨145, true, (471551/1000000)⟩⟩, ⟨.polynomial 143, [0, 27, 74, 25, 4, 78, 59], ⟨149, true, (337599/1000000)⟩⟩, ⟨.polynomial 144, [36, 28, 29, 26, 76, 63, 50], ⟨459, true, (199407/500000)⟩⟩, ⟨.polynomial 145, [46, 0, 29, 19, 4, 65, 25], ⟨239, true, (435929/1000000)⟩⟩, ⟨.polynomial 146, [81, 1, 23, 39, 30, 3, 26], ⟨139, true, (110529/250000)⟩⟩, ⟨.polynomial 147, [91, 3, 1, 37, 7, 36, 77], ⟨124, true, (549749/1000000)⟩⟩, ⟨.polynomial 18, [43, 16, 84, 0, 87, 37, 70], ⟨236, true, (183073/500000)⟩⟩]
def state43 : List Endpoint := [⟨236, true, (183073/500000)⟩, ⟨124, true, (549749/1000000)⟩, ⟨139, true, (110529/250000)⟩, ⟨239, true, (435929/1000000)⟩, ⟨459, true, (199407/500000)⟩, ⟨149, true, (337599/1000000)⟩, ⟨145, true, (471551/1000000)⟩, ⟨579, true, (5359/25000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨236, true, (183073/500000)⟩, ⟨139, true, (110529/250000)⟩, ⟨579, true, (5359/25000)⟩, ⟨457, true, (347213/1000000)⟩, ⟨247, true, (177529/500000)⟩, ⟨27, true, (18287/125000)⟩, ⟨146, true, (183277/1000000)⟩, ⟨246, true, (66783/250000)⟩, ⟨46, true, (13493/50000)⟩, ⟨467, false, (33931/200000)⟩, ⟨179, true, (128431/1000000)⟩, ⟨157, true, (42461/200000)⟩, ⟨379, true, (241659/1000000)⟩, ⟨569, true, (165193/1000000)⟩, ⟨156, true, (25751/125000)⟩, ⟨369, true, (87589/250000)⟩, ⟨134, true, (270007/500000)⟩, ⟨17, true, (72971/500000)⟩, ⟨456, true, (97833/1000000)⟩, ⟨235, true, (51341/100000)⟩, ⟨478, true, (266157/1000000)⟩, ⟨148, true, (371821/1000000)⟩, ⟨248, true, (13553/62500)⟩, ⟨358, true, (88839/500000)⟩, ⟨138, true, (85599/500000)⟩, ⟨37, true, (157623/500000)⟩, ⟨367, false, (335799/1000000)⟩, ⟨136, true, (259881/500000)⟩, ⟨135, true, (162361/200000)⟩, ⟨568, false, (9943/50000)⟩, ⟨167, false, (117153/1000000)⟩, ⟨56, false, (204831/1000000)⟩, ⟨468, true, (7107/62500)⟩, ⟨357, false, (136147/250000)⟩, ⟨347, false, (392819/1000000)⟩, ⟨567, true, (112491/1000000)⟩, ⟨357, true, (528269/1000000)⟩, ⟨145, false, (533787/1000000)⟩, ⟨134, false, (578819/1000000)⟩, ⟨13, true, (389749/1000000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨359, false, (182723/250000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 2, 7, 11, 13, 14, 17, 18, 19, 25, 26, 27, 33, 34, 35, 36, 38, 40, 41, 44, 45, 46, 47, 48, 49, 51, 55, 56, 57, 58, 59, 62, 63, 65, 66, 67, 68, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 19, [26, 37, 49, 46, 36, 6, 16], ⟨567, false, (6831/50000)⟩⟩, ⟨.polynomial 19, [27, 38, 50, 47, 36, 17, 37], ⟨146, false, (207943/1000000)⟩⟩, ⟨.polynomial 148, [7, 47, 53, 10, 56, 9, 11], ⟨29, true, (187279/500000)⟩⟩, ⟨.polynomial 20, [31, 35, 27, 21, 26, 9, 43], ⟨346, true, (174029/1000000)⟩⟩, ⟨.polynomial 21, [32, 49, 48, 0, 5, 22, 45], ⟨146, true, (92309/500000)⟩⟩, ⟨.polynomial 149, [41, 50, 7, 1, 17, 23, 46], ⟨467, true, (30121/200000)⟩⟩, ⟨.polynomial 150, [17, 51, 16, 24, 50, 0, 4], ⟨579, true, (222731/1000000)⟩⟩, ⟨.polynomial 151, [26, 27, 30, 11, 60, 10, 41], ⟨258, true, (118133/200000)⟩⟩]
def state44 : List Endpoint := [⟨258, true, (118133/200000)⟩, ⟨579, true, (222731/1000000)⟩, ⟨467, true, (30121/200000)⟩, ⟨146, true, (92309/500000)⟩, ⟨346, true, (174029/1000000)⟩, ⟨29, true, (187279/500000)⟩, ⟨146, false, (207943/1000000)⟩, ⟨567, false, (6831/50000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 152, [65, 22, 47, 60, 64, 57, 39], ⟨123, true, (156359/500000)⟩⟩, ⟨.polynomial 153, [66, 44, 34, 61, 14, 58, 40], ⟨237, true, (260629/1000000)⟩⟩, ⟨.polynomial 154, [60, 62, 32, 59, 63, 28, 39], ⟨234, true, (95329/500000)⟩⟩, ⟨.polynomial 155, [1, 24, 23, 63, 62, 60, 10], ⟨239, true, (271473/500000)⟩⟩, ⟨.polynomial 156, [33, 61, 36, 30, 62, 26, 50], ⟨568, true, (121777/1000000)⟩⟩, ⟨.polynomial 72, [70, 6, 1, 68, 10, 49, 56], ⟨257, true, (8287/25000)⟩⟩, ⟨.polynomial 157, [3, 25, 30, 0, 5, 17, 47], ⟨124, true, (301201/500000)⟩⟩, ⟨.polynomial 158, [6, 50, 42, 1, 15, 26, 48], ⟨126, true, (65463/125000)⟩⟩]
def state45 : List Endpoint := [⟨126, true, (65463/125000)⟩, ⟨124, true, (301201/500000)⟩, ⟨257, true, (8287/25000)⟩, ⟨568, true, (121777/1000000)⟩, ⟨239, true, (271473/500000)⟩, ⟨234, true, (95329/500000)⟩, ⟨237, true, (260629/1000000)⟩, ⟨123, true, (156359/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨126, true, (65463/125000)⟩, ⟨124, true, (301201/500000)⟩, ⟨257, true, (8287/25000)⟩, ⟨568, true, (121777/1000000)⟩, ⟨239, true, (271473/500000)⟩, ⟨258, true, (118133/200000)⟩, ⟨579, true, (222731/1000000)⟩, ⟨146, true, (92309/500000)⟩, ⟨29, true, (187279/500000)⟩, ⟨236, true, (183073/500000)⟩, ⟨179, true, (128431/1000000)⟩, ⟨369, true, (87589/250000)⟩, ⟨17, true, (72971/500000)⟩, ⟨167, false, (117153/1000000)⟩, ⟨357, false, (136147/250000)⟩, ⟨567, true, (112491/1000000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨469, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 8, 9, 11, 13, 16, 26, 31, 33, 46, 49, 51, 56, 58, 59, 61, 62, 63, 64, 73] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 159, [9, 6, 11, 2, 4, 15, 14], ⟨269, true, (118789/250000)⟩⟩, ⟨.polynomial 22, [2, 4, 8, 6, 1, 22, 17], ⟨246, true, (28399/100000)⟩⟩, ⟨.polynomial 160, [25, 12, 6, 14, 10, 24, 20], ⟨127, true, (77621/500000)⟩⟩, ⟨.polynomial 161, [20, 16, 22, 0, 2, 23, 13], ⟨246, false, (335727/1000000)⟩⟩, ⟨.polynomial 161, [21, 17, 2, 14, 23, 1, 24], ⟨269, false, (136651/250000)⟩⟩, ⟨.polynomial 161, [3, 15, 24, 2, 4, 25, 18], ⟨249, true, (10147/12500)⟩⟩, ⟨.polynomial 162, [0, 1, 25], ⟨246, true, (89539/250000)⟩⟩]
def state46 : List Endpoint := [⟨246, true, (89539/250000)⟩, ⟨249, true, (10147/12500)⟩, ⟨269, false, (136651/250000)⟩, ⟨246, false, (335727/1000000)⟩, ⟨127, true, (77621/500000)⟩, ⟨246, true, (28399/100000)⟩, ⟨269, true, (118789/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP hEPS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  exact false_of_endpoints (index := areaIndex (2,4,6))
    (l := 0) (u := 3) (low := (89539/250000)) (high := (335727/1000000))
    hstate46 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hEPS : OrientHolds true (Bracket.eval W (4,6,9))) : False := by
  have hbox := BoundsRmpmmp.bounds_hold p hc  hEHP hAQS hBFP hBQS hCFP
  exact Stage0.excluded p hc hbox hEHP hAQS hBFP hBQS hCFP hEPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmmpp
