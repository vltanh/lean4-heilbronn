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

/-! The scalar contradiction of the EF/HA route Rmpmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmmpmp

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (5,0,7) false, Bracket.fact (5,7,2) true, Bracket.fact (4,7,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) false, Bracket.fact (6,8,5) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,0,9) false, Bracket.fact (6,0,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,6,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,9) false, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: Bracket.fact (4,6,9) false :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) false hEPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  have hf17 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (6,8,5) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,6,1)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,8,1) false
    exact h
  let tb19 := (Bracket.fact (6,8,1) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb20 := (Bracket.fact (7,8,0) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (4,7,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 7) (W 8) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 7).le) (p.vertex_edge_nonneg 7 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,8,1)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (8,4,1)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (4,7,1) false
    exact h
  let tb21 := (Bracket.fact (4,7,1) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (5,7,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 5) (W 9) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 5) (p.vertex_edge_nonneg 1 6)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,2)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (9,7,2)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (5,7,2) true
    change 0 < sarea (W 5) (W 7) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (5,7,2) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (5,0,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 4) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.1
      rw [← sarea_cycle (V 5) (V 0) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,4,7)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (5,0,7) false
    exact h
  let tb23 := (Bracket.fact (5,0,7) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,6) false) :: tb23
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,6) false hp,ht23⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((669037835571/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb24 := (Bracket.fact (9,3,6) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (220813/500000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨134, false, (206418946893/250000000000)⟩, ⟨345, false, (220813/500000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨59, false, (158919857513/250000000000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨14, false, (74249/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨13, false, (63757542051/100000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨25, false, (319855130219/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (47371242827/200000000000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (72531755519/200000000000)⟩, ⟨249, true, (337836957729/1000000000000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (8201789249/31250000000)⟩, ⟨35, true, (279187/500000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (209717699/312500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((209717699/312500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (16275939983/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((16275939983/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (8111565743/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((8111565743/15625000000))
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,8,9) true (86465372121/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((86465372121/100000000000))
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
    cap_seed hs (2,5,8) false (160165850331/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((160165850331/200000000000))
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
    cap_seed hs (2,3,5) true (71333/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((71333/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (869731/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((869731/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (74249/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((74249/100000))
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
    cap_seed hs (0,5,1) true (63757542051/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((63757542051/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (415374549079/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((415374549079/500000000000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (811738197921/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((811738197921/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (63757542051/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((63757542051/100000000000))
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
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (72531755519/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-72531755519/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (337836957729/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-337836957729/1000000000000))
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,6) true (8201789249/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-8201789249/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,6,9⟩
def clause : Clause := [[(-1,[23, 69]), (1,[26, 39]), (-1,[29, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,7,9⟩
def clause : Clause := [[(-1,[45, 79]), (1,[47, 59]), (-1,[49, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(-1,[14, 469]), (1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(-1,[124, 469]), (1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (-1,[137, 158]), (1,[138, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(1,[47, 579]), (-1,[57, 479]), (-1,[79, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(-1,[137, 58]), (-1,[178, 35]), (1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 4 1 6 9
def clause : Clause := [[(-1,[146, 59]), (1,[169, 45]), (-1,[469, 15]), (-1,[149, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 9 4 1 7 8
def clause : Clause := [[(1,[147, 89]), (-1,[178, 49]), (-1,[478, 19]), (-1,[148, 79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 4 1 6 8
def clause : Clause := [[(-1,[146, 258]), (1,[168, 245]), (-1,[468, 125]), (-1,[148, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (-1,[168, 35]), (1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 7 8
def clause : Clause := [[(-1,[57, 138]), (-1,[578, 13]), (1,[78, 135]), (-1,[58, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 2 4 1
def clause : Clause := [[(-1,[24, 167]), (-1,[124, 67]), (1,[14, 267]), (-1,[12, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (-1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(-1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (9,4,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,4)]), (-1,[(0,6,7)]), (-1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,9) 6
def clause : Clause := [[(1,[149]), (-1,[146]), (-1,[169]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,7,9) 6
def clause : Clause := [[(1,[479]), (-1,[467]), (-1,[679]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (-1,[356, 157]), (1,[357, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(1,[134, 179]), (-1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(1,[46, 169]), (-1,[16, 469]), (-1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 5 0 2 4 9
def clause : Clause := [[(-1,[24, 359]), (1,[249, 35]), (-1,[49, 235]), (-1,[29, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 1 2 4 7 8
def clause : Clause := [[(-1,[247, 138]), (-1,[478, 123]), (1,[278, 134]), (-1,[248, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (1,[579, 14]), (-1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 6 3 5 1 8
def clause : Clause := [[(-1,[135, 468]), (1,[158, 346]), (-1,[138, 456]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 6 7 3 4 5 8
def clause : Clause := [[(1,[345, 678]), (-1,[458, 367]), (-1,[358, 467]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (-1,[135, 279]), (1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(1,[134, 789]), (-1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.supportPent (3,8,4,6,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 0 9 3 4 1 8
def clause : Clause := [[(1,[134, 89]), (-1,[148, 39]), (-1,[138, 49]), (-1,[348, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 3 1 0 2 7 9
def clause : Clause := [[(1,[27, 139]), (-1,[279, 13]), (-1,[79, 123]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 1 2 5 7 8
def clause : Clause := [[(-1,[257, 138]), (-1,[578, 123]), (1,[278, 135]), (-1,[258, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 3 7 0 4 8 9
def clause : Clause := [[(-1,[48, 379]), (-1,[489, 37]), (1,[89, 347]), (-1,[49, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(1,[345, 168]), (-1,[458, 136]), (-1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (1,[89, 147]), (-1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(-1,[235, 168]), (1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (1,[35, 269]), (-1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [[(1,[134, 189]), (-1,[138, 149]), (-1,[139, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,0,4,7,9⟩
def clause : Clause := [[(1,[46, 679]), (-1,[67, 469]), (-1,[69, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [[(1,[134, 289]), (-1,[148, 239]), (-1,[138, 249]), (-1,[348, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 3 1 2 4 7 9
def clause : Clause := [[(1,[247, 139]), (-1,[479, 123]), (-1,[279, 134]), (-1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 4 1 2 3 6 8
def clause : Clause := [[(-1,[236, 148]), (-1,[368, 124]), (1,[268, 134]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 4 6 2 1 8 9
def clause : Clause := [[(-1,[128, 469]), (1,[189, 246]), (-1,[289, 146]), (-1,[129, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 1 8 0 5 7 9
def clause : Clause := [[(-1,[57, 189]), (1,[579, 18]), (-1,[79, 158]), (-1,[59, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (1,[479]), (-1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨5,3,4,6,7⟩
def clause : Clause := [[(-1,[345, 567]), (-1,[356, 457]), (1,[357, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨1,0,6,7,8⟩
def clause : Clause := [[(-1,[16, 178]), (-1,[17, 168]), (1,[18, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,3,5,7,8⟩
def clause : Clause := [[(-1,[356, 678]), (1,[367, 568]), (-1,[368, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 4 6 3 1 8 9
def clause : Clause := [[(-1,[138, 469]), (1,[189, 346]), (-1,[389, 146]), (-1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 5 6 0 2 8 9
def clause : Clause := [[(-1,[28, 569]), (1,[289, 56]), (-1,[89, 256]), (-1,[29, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [[(-1,[134, 567]), (-1,[147, 356]), (-1,[137, 456]), (1,[347, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 5 7 0 2 8 9
def clause : Clause := [[(-1,[28, 579]), (-1,[289, 57]), (1,[89, 257]), (-1,[29, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(-1,[456]), (-1,[467]), (1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.supportPent (3,2,0,7,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C147

namespace C148
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(-1,[158]), (1,[156]), (1,[168]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [[(1,[135, 378]), (-1,[357, 138]), (-1,[358, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (-1,[17, 148]), (1,[18, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨1,3,4,6,8⟩
def clause : Clause := [[(1,[134, 168]), (-1,[136, 148]), (-1,[138, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨1,3,6,7,8⟩
def clause : Clause := [[(-1,[136, 178]), (-1,[137, 168]), (1,[138, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨6,3,4,5,7⟩
def clause : Clause := [[(-1,[346, 567]), (-1,[356, 467]), (1,[367, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(1,[346, 168]), (-1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(-1,[356, 167]), (-1,[136, 567]), (1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(-1,[356, 168]), (1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨6,4,5,7,8⟩
def clause : Clause := [[(1,[456, 678]), (-1,[467, 568]), (-1,[468, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (-1,[67, 378]), (1,[78, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (-1,[57, 467]), (1,[67, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [[(-1,[17, 678]), (-1,[67, 178]), (1,[78, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨7,0,1,6,9⟩
def clause : Clause := [[(1,[17, 679]), (-1,[67, 179]), (-1,[79, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨7,2,3,5,8⟩
def clause : Clause := [[(-1,[237, 578]), (-1,[257, 378]), (1,[278, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨7,2,3,1,8⟩
def clause : Clause := [[(-1,[237, 178]), (1,[127, 378]), (-1,[278, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.plucker ⟨7,2,3,6,8⟩
def clause : Clause := [[(-1,[237, 678]), (-1,[267, 378]), (1,[278, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.plucker ⟨7,2,3,6,9⟩
def clause : Clause := [[(-1,[237, 679]), (1,[267, 379]), (-1,[279, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨7,2,4,5,6⟩
def clause : Clause := [[(-1,[247, 567]), (-1,[257, 467]), (1,[267, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (-1,[127, 478]), (1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.1
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.2
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 4 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,4,3) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 0) (W 4) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,6,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,7,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 71, 38], ⟨47, false, (367/800)⟩⟩, ⟨.polynomial 1, [92, 83, 89, 88, 25], ⟨24, true, (182821/1000000)⟩⟩, ⟨.polynomial 2, [93, 83, 92, 88, 30], ⟨13, true, (15217/125000)⟩⟩, ⟨.polynomial 3, [94, 81, 91, 89, 27], ⟨25, true, (223881/1000000)⟩⟩, ⟨.polynomial 4, [95, 76, 92, 89, 28], ⟨26, true, (122173/1000000)⟩⟩, ⟨.polynomial 5, [89, 76, 87, 85, 24], ⟨47, true, (2847/20000)⟩⟩, ⟨.polynomial 6, [66, 57, 63, 62, 14], ⟨358, true, (25183/200000)⟩⟩, ⟨.polynomial 7, [94, 52, 91, 64, 16], ⟨48, true, (2441/20000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (2441/20000)⟩, ⟨358, true, (25183/200000)⟩, ⟨47, true, (2847/20000)⟩, ⟨26, true, (122173/1000000)⟩, ⟨25, true, (223881/1000000)⟩, ⟨13, true, (15217/125000)⟩, ⟨24, true, (182821/1000000)⟩, ⟨47, false, (367/800)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [91, 47, 90, 51, 10], ⟨46, true, (34861/200000)⟩⟩, ⟨.polynomial 9, [77, 48, 76, 52, 11], ⟨246, true, (73687/500000)⟩⟩, ⟨.polynomial 10, [69, 55, 67, 58, 19], ⟨148, true, (153119/1000000)⟩⟩, ⟨.polynomial 11, [69, 56, 68, 57, 20], ⟨478, true, (108631/1000000)⟩⟩, ⟨.polynomial 12, [8, 67, 98, 77, 28], ⟨56, true, (50993/500000)⟩⟩, ⟨.polynomial 13, [79, 68, 78, 69, 29], ⟨156, true, (137761/1000000)⟩⟩, ⟨.polynomial 14, [70, 44, 66, 51, 19], ⟨157, true, (131143/1000000)⟩⟩, ⟨.polynomial 15, [95, 53, 86, 61, 14], ⟨579, true, (707/6250)⟩⟩]
def state1 : List Endpoint := [⟨579, true, (707/6250)⟩, ⟨157, true, (131143/1000000)⟩, ⟨156, true, (137761/1000000)⟩, ⟨56, true, (50993/500000)⟩, ⟨478, true, (108631/1000000)⟩, ⟨148, true, (153119/1000000)⟩, ⟨246, true, (73687/500000)⟩, ⟨46, true, (34861/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 95, 46, 102, 67, 96, 36], ⟨378, true, (4071/25000)⟩⟩, ⟨.polynomial 17, [60, 95, 56, 98, 59, 4, 40], ⟨169, true, (58223/500000)⟩⟩, ⟨.polynomial 18, [48, 100, 6, 92, 7, 89, 35], ⟨147, true, (102197/1000000)⟩⟩, ⟨.polynomial 19, [62, 83, 59, 85, 8, 84, 34], ⟨168, true, (4381/40000)⟩⟩, ⟨.polynomial 20, [64, 15, 98, 10, 102, 85, 43], ⟨269, true, (42399/250000)⟩⟩, ⟨.polynomial 21, [98, 14, 1, 107, 96, 76, 28], ⟨68, true, (71173/500000)⟩⟩, ⟨.polynomial 22, [102, 73, 54, 19, 101, 74, 29], ⟨78, true, (49993/500000)⟩⟩, ⟨.polynomial 23, [93, 66, 78, 91, 88, 82, 26], ⟨236, true, (102113/500000)⟩⟩]
def state2 : List Endpoint := [⟨236, true, (102113/500000)⟩, ⟨78, true, (49993/500000)⟩, ⟨68, true, (71173/500000)⟩, ⟨269, true, (42399/250000)⟩, ⟨168, true, (4381/40000)⟩, ⟨147, true, (102197/1000000)⟩, ⟨169, true, (58223/500000)⟩, ⟨378, true, (4071/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [79, 5, 59, 83, 78, 67, 27], ⟨367, true, (34937/250000)⟩⟩, ⟨.polynomial 25, [23, 58, 107, 90, 113, 72, 39], ⟨56, true, (123769/1000000)⟩⟩, ⟨.polynomial 26, [24, 10, 93, 106, 114, 72, 47], ⟨257, true, (156413/1000000)⟩⟩, ⟨.polynomial 27, [25, 58, 95, 100, 117, 68, 49], ⟨267, true, (47637/500000)⟩⟩, ⟨.polynomial 28, [64, 11, 78, 60, 81, 58, 35], ⟨789, true, (69251/500000)⟩⟩, ⟨.polynomial 29, [120, 13, 99, 100, 115, 90, 57], ⟨379, true, (138181/1000000)⟩⟩, ⟨.polynomial 30, [21, 4, 77], ⟨45, true, (195537/500000)⟩⟩, ⟨.polynomial 31, [25, 107, 12], ⟨14, true, (337547/1000000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (337547/1000000)⟩, ⟨45, true, (195537/500000)⟩, ⟨379, true, (138181/1000000)⟩, ⟨789, true, (69251/500000)⟩, ⟨267, true, (47637/500000)⟩, ⟨257, true, (156413/1000000)⟩, ⟨56, true, (123769/1000000)⟩, ⟨367, true, (34937/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨14, true, (337547/1000000)⟩, ⟨45, true, (195537/500000)⟩, ⟨379, true, (138181/1000000)⟩, ⟨789, true, (69251/500000)⟩, ⟨267, true, (47637/500000)⟩, ⟨257, true, (156413/1000000)⟩, ⟨56, true, (123769/1000000)⟩, ⟨367, true, (34937/250000)⟩, ⟨236, true, (102113/500000)⟩, ⟨78, true, (49993/500000)⟩, ⟨68, true, (71173/500000)⟩, ⟨269, true, (42399/250000)⟩, ⟨147, true, (102197/1000000)⟩, ⟨169, true, (58223/500000)⟩, ⟨378, true, (4071/25000)⟩, ⟨579, true, (707/6250)⟩, ⟨157, true, (131143/1000000)⟩, ⟨156, true, (137761/1000000)⟩, ⟨148, true, (153119/1000000)⟩, ⟨246, true, (73687/500000)⟩, ⟨46, true, (34861/200000)⟩, ⟨48, true, (2441/20000)⟩, ⟨358, true, (25183/200000)⟩, ⟨47, true, (2847/20000)⟩, ⟨24, true, (182821/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨59, false, (158919857513/250000000000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨14, false, (74249/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨13, false, (63757542051/100000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (47371242827/200000000000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨36, true, (8201789249/31250000000)⟩, ⟨35, true, (279187/500000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 30, 32, 33, 34, 35, 36, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 68, 70, 71, 75, 76, 77, 79, 81, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 100, 101, 103, 104, 105, 106, 108, 109, 112, 114, 117, 118, 119, 120, 121, 122, 123] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [20, 43, 57], ⟨69, false, (112689/200000)⟩⟩, ⟨.polynomial 33, [84, 82, 17], ⟨15, true, (317143/1000000)⟩⟩, ⟨.polynomial 34, [8, 12, 56], ⟨58, true, (71823/200000)⟩⟩, ⟨.polynomial 35, [86, 80, 18], ⟨59, true, (3739/12500)⟩⟩, ⟨.polynomial 36, [13, 81, 7], ⟨89, true, (10359/31250)⟩⟩, ⟨.polynomial 37, [13, 79, 70], ⟨235, true, (195113/500000)⟩⟩, ⟨.polynomial 38, [25, 80, 67], ⟨245, true, (166687/500000)⟩⟩, ⟨.polynomial 39, [26, 18, 64], ⟨249, true, (40997/100000)⟩⟩]
def state4 : List Endpoint := [⟨249, true, (40997/100000)⟩, ⟨245, true, (166687/500000)⟩, ⟨235, true, (195113/500000)⟩, ⟨89, true, (10359/31250)⟩, ⟨59, true, (3739/12500)⟩, ⟨58, true, (71823/200000)⟩, ⟨15, true, (317143/1000000)⟩, ⟨69, false, (112689/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [13, 81, 24], ⟨125, true, (95139/250000)⟩⟩, ⟨.polynomial 41, [82, 13, 61], ⟨126, true, (140637/500000)⟩⟩, ⟨.polynomial 42, [73, 17, 62], ⟨136, true, (81437/250000)⟩⟩, ⟨.polynomial 43, [74, 25, 62], ⟨138, true, (8721/25000)⟩⟩, ⟨.polynomial 44, [75, 14, 62], ⟨139, true, (324181/1000000)⟩⟩, ⟨.polynomial 45, [74, 71, 30], ⟨145, true, (323761/1000000)⟩⟩, ⟨.polynomial 46, [72, 71, 27], ⟨149, true, (151223/500000)⟩⟩, ⟨.polynomial 47, [103, 14], ⟨26, true, (125333/1000000)⟩⟩]
def state5 : List Endpoint := [⟨26, true, (125333/1000000)⟩, ⟨149, true, (151223/500000)⟩, ⟨145, true, (323761/1000000)⟩, ⟨139, true, (324181/1000000)⟩, ⟨138, true, (8721/25000)⟩, ⟨136, true, (81437/250000)⟩, ⟨126, true, (140637/500000)⟩, ⟨125, true, (95139/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [10, 53], ⟨234, true, (66399/500000)⟩⟩, ⟨.polynomial 49, [15], ⟨13, true, (317143/1000000)⟩⟩, ⟨.polynomial 50, [4], ⟨134, false, (676239/1000000)⟩⟩, ⟨.polynomial 51, [85], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [68, 85, 26, 105, 67, 62], ⟨16, false, (142131/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 86, 27, 106, 42, 88, 81], ⟨468, true, (48073/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [66, 34, 103, 45, 18, 81, 77], ⟨579, true, (12137/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [66, 80, 101, 43, 5, 4, 52], ⟨136, false, (281761/500000)⟩⟩]
def state6 : List Endpoint := [⟨136, false, (281761/500000)⟩, ⟨579, true, (12137/100000)⟩, ⟨468, true, (48073/500000)⟩, ⟨16, false, (142131/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (676239/1000000)⟩, ⟨13, true, (317143/1000000)⟩, ⟨234, true, (66399/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 40, 105, 107, 48, 17, 99], ⟨247, true, (248833/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 41, 106, 108, 9, 99, 15], ⟨267, true, (127113/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,4, false⟩, [67, 3, 103, 109, 27, 110], ⟨47, true, (79373/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,8, false⟩, [68, 4, 104, 110, 24, 22], ⟨78, true, (20207/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [7, 80, 107, 109, 24, 83, 81], ⟨579, true, (126717/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,6, false⟩, [69, 80, 1, 110, 49, 87, 7], ⟨467, true, (103577/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [68, 95, 104, 38, 21, 96], ⟨156, true, (70047/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [68, 92, 105, 50, 120, 4, 114], ⟨67, true, (5103/50000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (5103/50000)⟩, ⟨156, true, (70047/500000)⟩, ⟨467, true, (103577/1000000)⟩, ⟨579, true, (126717/1000000)⟩, ⟨78, true, (20207/200000)⟩, ⟨47, true, (79373/500000)⟩, ⟨267, true, (127113/1000000)⟩, ⟨247, true, (248833/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨67, true, (5103/50000)⟩, ⟨156, true, (70047/500000)⟩, ⟨467, true, (103577/1000000)⟩, ⟨579, true, (126717/1000000)⟩, ⟨47, true, (79373/500000)⟩, ⟨267, true, (127113/1000000)⟩, ⟨247, true, (248833/1000000)⟩, ⟨136, false, (281761/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (676239/1000000)⟩, ⟨13, true, (317143/1000000)⟩, ⟨234, true, (66399/500000)⟩, ⟨149, true, (151223/500000)⟩, ⟨145, true, (323761/1000000)⟩, ⟨139, true, (324181/1000000)⟩, ⟨138, true, (8721/25000)⟩, ⟨136, true, (81437/250000)⟩, ⟨249, true, (40997/100000)⟩, ⟨235, true, (195113/500000)⟩, ⟨59, true, (3739/12500)⟩, ⟨14, true, (337547/1000000)⟩, ⟨379, true, (138181/1000000)⟩, ⟨56, true, (123769/1000000)⟩, ⟨236, true, (102113/500000)⟩, ⟨147, true, (102197/1000000)⟩, ⟨148, true, (153119/1000000)⟩, ⟨246, true, (73687/500000)⟩, ⟨358, true, (25183/200000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨14, false, (74249/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (47371242827/200000000000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨35, true, (279187/500000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 7, 8, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 26, 28, 32, 34, 38, 40, 44, 50, 51, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 114, 115, 116, 118, 119, 120, 122, 123] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [40, 61, 74, 26, 84, 81, 19], ⟨69, true, (340583/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 1,9, true⟩, [41, 62, 75, 27, 73, 13, 56], ⟨169, true, (73747/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [42, 63, 76, 28, 73, 58, 5], ⟨679, true, (62997/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [39, 54, 74, 76, 21, 69, 67], ⟨357, true, (189169/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [40, 55, 75, 77, 27, 20, 66], ⟨367, true, (157933/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [41, 56, 76, 78, 79, 6, 59], ⟨567, true, (10189/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [15, 30, 69, 74, 76, 40], ⟨357, false, (591403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [16, 31, 70, 75, 73, 20], ⟨157, true, (74703/500000)⟩⟩]
def state8 : List Endpoint := [⟨157, true, (74703/500000)⟩, ⟨357, false, (591403/1000000)⟩, ⟨567, true, (10189/100000)⟩, ⟨367, true, (157933/1000000)⟩, ⟨357, true, (189169/500000)⟩, ⟨679, true, (62997/500000)⟩, ⟨169, true, (73747/500000)⟩, ⟨69, true, (340583/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [42, 9, 24, 73, 75, 68, 33], ⟨468, true, (99511/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, false⟩, [43, 1, 72, 5, 36, 24], ⟨378, true, (167333/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [3, 4, 5, 75, 76, 2], ⟨156, true, (7153/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [18, 64, 6, 74, 21, 90], ⟨17, true, (98383/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [44, 63, 33, 75, 98, 97, 96], ⟨27, true, (23771/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [44, 2, 71, 74, 96, 95, 23], ⟨36, true, (34681/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [44, 12, 71, 72, 34, 95], ⟨46, true, (184793/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [45, 13, 72, 73, 90, 32], ⟨246, true, (20037/125000)⟩⟩]
def state9 : List Endpoint := [⟨246, true, (20037/125000)⟩, ⟨46, true, (184793/1000000)⟩, ⟨36, true, (34681/100000)⟩, ⟨27, true, (23771/200000)⟩, ⟨17, true, (98383/1000000)⟩, ⟨156, true, (7153/50000)⟩, ⟨378, true, (167333/1000000)⟩, ⟨468, true, (99511/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [46, 14, 73, 74, 25, 48], ⟨136, false, (276903/500000)⟩⟩, ⟨.polynomial 52, [98, 67], ⟨249, true, (219401/500000)⟩⟩, ⟨.polynomial 53, [18, 20], ⟨49, true, (712487/1000000)⟩⟩, ⟨.polynomial 54, [13, 72], ⟨135, true, (35087/50000)⟩⟩, ⟨.polynomial 55, [7, 97, 91], ⟨29, true, (60971/200000)⟩⟩, ⟨.polynomial 56, [7, 43, 86], ⟨35, true, (563579/1000000)⟩⟩, ⟨.polynomial 57, [7, 44, 83], ⟨45, true, (200781/500000)⟩⟩, ⟨.polynomial 58, [27, 11, 47], ⟨14, true, (179663/500000)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (179663/500000)⟩, ⟨45, true, (200781/500000)⟩, ⟨35, true, (563579/1000000)⟩, ⟨29, true, (60971/200000)⟩, ⟨135, true, (35087/50000)⟩, ⟨49, true, (712487/1000000)⟩, ⟨249, true, (219401/500000)⟩, ⟨136, false, (276903/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [69, 23, 81], ⟨46, false, (397167/1000000)⟩⟩, ⟨.polynomial 60, [105, 13, 17], ⟨15, true, (340789/1000000)⟩⟩, ⟨.polynomial 61, [106, 103, 29], ⟨59, true, (312717/1000000)⟩⟩, ⟨.polynomial 62, [15, 27, 80], ⟨16, true, (293443/1000000)⟩⟩, ⟨.polynomial 63, [12, 102, 89], ⟨245, true, (43287/125000)⟩⟩, ⟨.polynomial 64, [102, 34, 82], ⟨126, true, (313113/1000000)⟩⟩, ⟨.polynomial 65, [93, 20, 82], ⟨138, true, (353333/1000000)⟩⟩, ⟨.polynomial 66, [92, 89, 20], ⟨145, true, (16453/50000)⟩⟩]
def state11 : List Endpoint := [⟨145, true, (16453/50000)⟩, ⟨138, true, (353333/1000000)⟩, ⟨126, true, (313113/1000000)⟩, ⟨245, true, (43287/125000)⟩, ⟨16, true, (293443/1000000)⟩, ⟨59, true, (312717/1000000)⟩, ⟨15, true, (340789/1000000)⟩, ⟨46, false, (397167/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨145, true, (16453/50000)⟩, ⟨138, true, (353333/1000000)⟩, ⟨126, true, (313113/1000000)⟩, ⟨245, true, (43287/125000)⟩, ⟨16, true, (293443/1000000)⟩, ⟨59, true, (312717/1000000)⟩, ⟨15, true, (340789/1000000)⟩, ⟨46, false, (397167/1000000)⟩, ⟨14, true, (179663/500000)⟩, ⟨45, true, (200781/500000)⟩, ⟨35, true, (563579/1000000)⟩, ⟨29, true, (60971/200000)⟩, ⟨135, true, (35087/50000)⟩, ⟨49, true, (712487/1000000)⟩, ⟨249, true, (219401/500000)⟩, ⟨136, false, (276903/500000)⟩, ⟨36, true, (34681/100000)⟩, ⟨27, true, (23771/200000)⟩, ⟨468, true, (99511/1000000)⟩, ⟨157, true, (74703/500000)⟩, ⟨357, false, (591403/1000000)⟩, ⟨567, true, (10189/100000)⟩, ⟨357, true, (189169/500000)⟩, ⟨679, true, (62997/500000)⟩, ⟨169, true, (73747/500000)⟩, ⟨69, true, (340583/1000000)⟩, ⟨467, true, (103577/1000000)⟩, ⟨247, true, (248833/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (676239/1000000)⟩, ⟨13, true, (317143/1000000)⟩, ⟨234, true, (66399/500000)⟩, ⟨139, true, (324181/1000000)⟩, ⟨235, true, (195113/500000)⟩, ⟨236, true, (102113/500000)⟩, ⟨147, true, (102197/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨14, false, (74249/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (47371242827/200000000000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 23, 24, 25, 26, 28, 29, 30, 31, 34, 38, 40, 41, 42, 43, 46, 50, 55, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 106, 107, 108, 109, 110, 112, 115, 117, 118] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [67, 26, 21], ⟨457, true, (298467/1000000)⟩⟩, ⟨.polynomial 68, [65, 64, 25], ⟨149, true, (166747/500000)⟩⟩, ⟨.polynomial 69, [28, 65, 25], ⟨479, true, (322571/1000000)⟩⟩, ⟨.polynomial 1, [88, 16, 14, 86, 59], ⟨24, true, (12157/62500)⟩⟩, ⟨.polynomial 4, [89, 29, 15, 20, 60], ⟨26, true, (169267/1000000)⟩⟩, ⟨.polynomial 70, [90, 17, 35, 38, 62], ⟨123, true, (110061/500000)⟩⟩, ⟨.polynomial 6, [81, 7, 78, 18, 35], ⟨358, true, (5323/31250)⟩⟩, ⟨.polynomial 7, [90, 73, 16, 79, 35], ⟨48, true, (42679/200000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (42679/200000)⟩, ⟨358, true, (5323/31250)⟩, ⟨123, true, (110061/500000)⟩, ⟨26, true, (169267/1000000)⟩, ⟨24, true, (12157/62500)⟩, ⟨479, true, (322571/1000000)⟩, ⟨149, true, (166747/500000)⟩, ⟨457, true, (298467/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [16, 71, 21, 72, 46], ⟨46, true, (192007/1000000)⟩⟩, ⟨.polynomial 71, [40, 75, 12, 81, 37], ⟨248, true, (145607/1000000)⟩⟩, ⟨.polynomial 9, [88, 73, 24, 74, 48], ⟨246, true, (165461/1000000)⟩⟩, ⟨.polynomial 10, [85, 77, 83, 11, 39], ⟨148, true, (236199/1000000)⟩⟩, ⟨.polynomial 11, [85, 78, 84, 11, 40], ⟨478, true, (20337/125000)⟩⟩, ⟨.polynomial 72, [25, 79, 6, 13, 50], ⟨345, true, (149069/1000000)⟩⟩, ⟨.polynomial 73, [26, 35, 85, 33, 34], ⟨156, true, (72197/500000)⟩⟩, ⟨.polynomial 74, [45, 75, 19, 84, 30], ⟨17, true, (51267/500000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (51267/500000)⟩, ⟨156, true, (72197/500000)⟩, ⟨345, true, (149069/1000000)⟩, ⟨478, true, (20337/125000)⟩, ⟨148, true, (236199/1000000)⟩, ⟨246, true, (165461/1000000)⟩, ⟨248, true, (145607/1000000)⟩, ⟨46, true, (192007/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [10, 51, 94, 85, 45], ⟨127, true, (49971/500000)⟩⟩, ⟨.polynomial 76, [29, 52, 86, 17, 46], ⟨157, true, (18913/125000)⟩⟩, ⟨.polynomial 77, [87, 16, 50, 53, 47], ⟨179, true, (18971/200000)⟩⟩, ⟨.polynomial 78, [23, 82, 44, 83, 26], ⟨169, true, (74231/500000)⟩⟩, ⟨.polynomial 79, [8, 30, 21, 29, 92, 26, 49], ⟨58, true, (45353/100000)⟩⟩, ⟨.polynomial 16, [90, 0, 80, 31, 22, 103, 73], ⟨378, true, (199899/1000000)⟩⟩, ⟨.polynomial 18, [81, 35, 9, 103, 10, 102, 72], ⟨147, true, (118839/1000000)⟩⟩, ⟨.polynomial 20, [88, 18, 28, 12, 36, 100, 78], ⟨269, true, (96917/500000)⟩⟩]
def state14 : List Endpoint := [⟨269, true, (96917/500000)⟩, ⟨147, true, (118839/1000000)⟩, ⟨378, true, (199899/1000000)⟩, ⟨58, true, (45353/100000)⟩, ⟨169, true, (74231/500000)⟩, ⟨179, true, (18971/200000)⟩, ⟨157, true, (18913/125000)⟩, ⟨127, true, (49971/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [12, 58, 25, 13, 96, 26, 53], ⟨268, true, (100423/500000)⟩⟩, ⟨.polynomial 81, [21, 95, 38, 58, 36, 11, 82], ⟨249, true, (219951/500000)⟩⟩, ⟨.polynomial 82, [35, 95, 25, 56, 108, 100, 68], ⟨47, true, (40451/200000)⟩⟩, ⟨.polynomial 83, [0, 28, 14, 57, 19, 96, 56], ⟨78, true, (105663/500000)⟩⟩, ⟨.polynomial 84, [55, 29, 15, 22, 18, 97, 57], ⟨278, true, (101499/500000)⟩⟩, ⟨.polynomial 85, [111, 27, 109, 29, 34, 6, 83], ⟨579, true, (133039/1000000)⟩⟩, ⟨.polynomial 23, [63, 94, 101, 108, 107, 104, 69], ⟨236, true, (222969/1000000)⟩⟩, ⟨.polynomial 24, [102, 8, 52, 105, 53, 95, 70], ⟨367, true, (16651/100000)⟩⟩]
def state15 : List Endpoint := [⟨367, true, (16651/100000)⟩, ⟨236, true, (222969/1000000)⟩, ⟨579, true, (133039/1000000)⟩, ⟨278, true, (101499/500000)⟩, ⟨78, true, (105663/500000)⟩, ⟨47, true, (40451/200000)⟩, ⟨249, true, (219951/500000)⟩, ⟨268, true, (100423/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨367, true, (16651/100000)⟩, ⟨236, true, (222969/1000000)⟩, ⟨579, true, (133039/1000000)⟩, ⟨278, true, (101499/500000)⟩, ⟨78, true, (105663/500000)⟩, ⟨47, true, (40451/200000)⟩, ⟨249, true, (219951/500000)⟩, ⟨268, true, (100423/500000)⟩, ⟨269, true, (96917/500000)⟩, ⟨147, true, (118839/1000000)⟩, ⟨378, true, (199899/1000000)⟩, ⟨169, true, (74231/500000)⟩, ⟨179, true, (18971/200000)⟩, ⟨157, true, (18913/125000)⟩, ⟨127, true, (49971/500000)⟩, ⟨17, true, (51267/500000)⟩, ⟨156, true, (72197/500000)⟩, ⟨345, true, (149069/1000000)⟩, ⟨478, true, (20337/125000)⟩, ⟨148, true, (236199/1000000)⟩, ⟨246, true, (165461/1000000)⟩, ⟨248, true, (145607/1000000)⟩, ⟨46, true, (192007/1000000)⟩, ⟨48, true, (42679/200000)⟩, ⟨358, true, (5323/31250)⟩, ⟨123, true, (110061/500000)⟩, ⟨24, true, (12157/62500)⟩, ⟨479, true, (322571/1000000)⟩, ⟨457, true, (298467/1000000)⟩, ⟨138, true, (353333/1000000)⟩, ⟨29, true, (60971/200000)⟩, ⟨135, true, (35087/50000)⟩, ⟨49, true, (712487/1000000)⟩, ⟨136, false, (276903/500000)⟩, ⟨36, true, (34681/100000)⟩, ⟨27, true, (23771/200000)⟩, ⟨468, true, (99511/1000000)⟩, ⟨567, true, (10189/100000)⟩, ⟨467, true, (103577/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (676239/1000000)⟩, ⟨235, true, (195113/500000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (47371242827/200000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 33, 43, 44, 45, 47, 48, 49, 50, 53, 58, 60, 61, 65, 68, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 86, [31, 36, 29, 69, 24, 66, 43], ⟨346, true, (145653/1000000)⟩⟩, ⟨.polynomial 25, [27, 64, 33, 78, 31, 70, 52], ⟨56, true, (12977/100000)⟩⟩, ⟨.polynomial 87, [21, 75, 31, 71, 76, 18, 42], ⟨568, true, (100933/1000000)⟩⟩, ⟨.polynomial 26, [29, 5, 9, 85, 33, 31, 60], ⟨257, true, (94961/500000)⟩⟩, ⟨.polynomial 88, [72, 4, 28, 42, 78, 41, 43], ⟨678, true, (139229/1000000)⟩⟩, ⟨.polynomial 89, [46, 17, 36, 81, 30, 7, 55], ⟨379, true, (16297/100000)⟩⟩, ⟨.polynomial 90, [25, 0, 35, 33, 80, 18, 46], ⟨789, true, (23851/100000)⟩⟩, ⟨.polynomial 91, [41, 5, 80], ⟨35, true, (28479/50000)⟩⟩]
def state16 : List Endpoint := [⟨35, true, (28479/50000)⟩, ⟨789, true, (23851/100000)⟩, ⟨379, true, (16297/100000)⟩, ⟨678, true, (139229/1000000)⟩, ⟨257, true, (94961/500000)⟩, ⟨568, true, (100933/1000000)⟩, ⟨56, true, (12977/100000)⟩, ⟨346, true, (145653/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 31, [13, 23, 17], ⟨14, true, (105907/250000)⟩⟩, ⟨.polynomial 92, [66, 89, 36], ⟨47, false, (415179/1000000)⟩⟩, ⟨.polynomial 33, [92, 25, 23], ⟨15, true, (173419/500000)⟩⟩, ⟨.polynomial 35, [93, 91, 13], ⟨59, true, (319039/1000000)⟩⟩, ⟨.polynomial 93, [27, 16, 73], ⟨18, true, (20343/50000)⟩⟩, ⟨.polynomial 36, [17, 93, 6], ⟨89, true, (135709/250000)⟩⟩, ⟨.polynomial 37, [15, 91, 87], ⟨235, true, (408969/1000000)⟩⟩, ⟨.polynomial 38, [35, 92, 84], ⟨245, true, (351461/1000000)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (351461/1000000)⟩, ⟨235, true, (408969/1000000)⟩, ⟨89, true, (135709/250000)⟩, ⟨18, true, (20343/50000)⟩, ⟨59, true, (319039/1000000)⟩, ⟨15, true, (173419/500000)⟩, ⟨47, false, (415179/1000000)⟩, ⟨14, true, (105907/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 39, [36, 24, 81], ⟨249, true, (90459/200000)⟩⟩, ⟨.polynomial 40, [13, 31, 30], ⟨125, true, (27573/62500)⟩⟩, ⟨.polynomial 94, [95, 25, 15], ⟨258, true, (394779/1000000)⟩⟩, ⟨.polynomial 95, [33, 22, 80], ⟨128, true, (19797/50000)⟩⟩, ⟨.polynomial 96, [95, 91, 29], ⟨134, true, (89739/200000)⟩⟩, ⟨.polynomial 97, [20, 91, 86], ⟨349, true, (331653/1000000)⟩⟩, ⟨.polynomial 42, [93, 22, 84], ⟨136, true, (35251/100000)⟩⟩, ⟨.polynomial 43, [94, 33, 84], ⟨138, true, (385899/1000000)⟩⟩]
def state18 : List Endpoint := [⟨138, true, (385899/1000000)⟩, ⟨136, true, (35251/100000)⟩, ⟨349, true, (331653/1000000)⟩, ⟨134, true, (89739/200000)⟩, ⟨128, true, (19797/50000)⟩, ⟨258, true, (394779/1000000)⟩, ⟨125, true, (27573/62500)⟩, ⟨249, true, (90459/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [95, 18, 36], ⟨139, true, (14033/40000)⟩⟩, ⟨.polynomial 45, [94, 91, 41], ⟨145, true, (165197/500000)⟩⟩, ⟨.polynomial 46, [92, 91, 37], ⟨149, true, (167231/500000)⟩⟩, ⟨.polynomial 98, [64, 24, 22], ⟨578, true, (85513/250000)⟩⟩, ⟨.polynomial 99, [4, 61], ⟨368, true, (17699/100000)⟩⟩, ⟨.polynomial 49, [18], ⟨13, true, (173419/500000)⟩⟩, ⟨.polynomial 50, [4], ⟨134, false, (334803/500000)⟩⟩, ⟨.polynomial 50, [10], ⟨145, false, (110261/200000)⟩⟩]
def state19 : List Endpoint := [⟨145, false, (110261/200000)⟩, ⟨134, false, (334803/500000)⟩, ⟨13, true, (173419/500000)⟩, ⟨368, true, (17699/100000)⟩, ⟨578, true, (85513/250000)⟩, ⟨149, true, (167231/500000)⟩, ⟨145, true, (165197/500000)⟩, ⟨139, true, (14033/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 51, [49], ⟨135, false, (850931/1000000)⟩⟩, ⟨.polynomial 51, [64], ⟨345, false, (14913/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [94, 110, 114, 69, 68, 35, 104], ⟨367, true, (42053/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [94, 108, 33, 69, 58, 109, 103], ⟨468, true, (106039/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 5,9, false⟩, [93, 63, 116, 41, 24, 103], ⟨579, true, (13429/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [93, 50, 52, 119, 63, 21, 115], ⟨247, true, (262099/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,6, false⟩, [93, 99, 42, 53, 60, 104, 2], ⟨467, true, (107201/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [92, 112, 116, 40, 21, 70], ⟨156, true, (29801/200000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (29801/200000)⟩, ⟨467, true, (107201/1000000)⟩, ⟨247, true, (262099/1000000)⟩, ⟨579, true, (13429/100000)⟩, ⟨468, true, (106039/1000000)⟩, ⟨367, true, (42053/250000)⟩, ⟨345, false, (14913/50000)⟩, ⟨135, false, (850931/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨156, true, (29801/200000)⟩, ⟨467, true, (107201/1000000)⟩, ⟨247, true, (262099/1000000)⟩, ⟨579, true, (13429/100000)⟩, ⟨367, true, (42053/250000)⟩, ⟨345, false, (14913/50000)⟩, ⟨135, false, (850931/1000000)⟩, ⟨145, false, (110261/200000)⟩, ⟨134, false, (334803/500000)⟩, ⟨13, true, (173419/500000)⟩, ⟨368, true, (17699/100000)⟩, ⟨578, true, (85513/250000)⟩, ⟨149, true, (167231/500000)⟩, ⟨145, true, (165197/500000)⟩, ⟨139, true, (14033/40000)⟩, ⟨138, true, (385899/1000000)⟩, ⟨136, true, (35251/100000)⟩, ⟨349, true, (331653/1000000)⟩, ⟨134, true, (89739/200000)⟩, ⟨128, true, (19797/50000)⟩, ⟨258, true, (394779/1000000)⟩, ⟨249, true, (90459/200000)⟩, ⟨235, true, (408969/1000000)⟩, ⟨89, true, (135709/250000)⟩, ⟨18, true, (20343/50000)⟩, ⟨59, true, (319039/1000000)⟩, ⟨47, false, (415179/1000000)⟩, ⟨14, true, (105907/250000)⟩, ⟨35, true, (28479/50000)⟩, ⟨379, true, (16297/100000)⟩, ⟨257, true, (94961/500000)⟩, ⟨568, true, (100933/1000000)⟩, ⟨56, true, (12977/100000)⟩, ⟨47, true, (40451/200000)⟩, ⟨269, true, (96917/500000)⟩, ⟨147, true, (118839/1000000)⟩, ⟨179, true, (18971/200000)⟩, ⟨127, true, (49971/500000)⟩, ⟨345, true, (149069/1000000)⟩, ⟨478, true, (20337/125000)⟩, ⟨148, true, (236199/1000000)⟩, ⟨246, true, (165461/1000000)⟩, ⟨248, true, (145607/1000000)⟩, ⟨48, true, (42679/200000)⟩, ⟨123, true, (110061/500000)⟩, ⟨479, true, (322571/1000000)⟩, ⟨29, true, (60971/200000)⟩, ⟨135, true, (35087/50000)⟩, ⟨49, true, (712487/1000000)⟩, ⟨27, true, (23771/200000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (47371242827/200000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 30, 31, 32, 34, 36, 37, 38, 45, 48, 49, 52, 54, 57, 58, 59, 60, 61, 63, 65, 67, 70, 71, 72, 75, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [60, 75, 83, 41, 49, 33, 88], ⟨67, true, (111619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [61, 76, 84, 42, 47, 49, 26], ⟨69, true, (182253/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [62, 77, 85, 43, 84, 47, 5], ⟨679, true, (134759/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [59, 39, 85, 40, 25, 50, 81], ⟨357, true, (191913/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [60, 40, 86, 41, 87, 4, 73], ⟨567, true, (25893/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [13, 40, 82, 86, 14, 32], ⟨17, true, (15049/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [14, 41, 83, 87, 50, 90], ⟨127, true, (53201/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [15, 42, 84, 88, 45, 13], ⟨357, false, (8766/15625)⟩⟩]
def state21 : List Endpoint := [⟨357, false, (8766/15625)⟩, ⟨127, true, (53201/500000)⟩, ⟨17, true, (15049/125000)⟩, ⟨567, true, (25893/250000)⟩, ⟨357, true, (191913/500000)⟩, ⟨679, true, (134759/1000000)⟩, ⟨69, true, (182253/500000)⟩, ⟨67, true, (111619/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [16, 43, 85, 89, 13, 15], ⟨457, false, (429827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [17, 44, 86, 90, 56, 22], ⟨157, true, (170429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [18, 45, 87, 91, 24, 22], ⟨179, true, (21743/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [17, 11, 27, 90, 91, 85, 51], ⟨468, true, (2173/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [18, 2, 89, 8, 40, 21], ⟨37, true, (218697/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [5, 8, 17, 92, 60, 3], ⟨156, true, (157801/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [67, 3, 43, 91, 105, 104, 60], ⟨27, true, (122449/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [22, 1, 87, 90, 104, 43, 24], ⟨36, true, (176879/500000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (176879/500000)⟩, ⟨27, true, (122449/1000000)⟩, ⟨156, true, (157801/1000000)⟩, ⟨37, true, (218697/1000000)⟩, ⟨468, true, (2173/20000)⟩, ⟨179, true, (21743/200000)⟩, ⟨157, true, (170429/1000000)⟩, ⟨457, false, (429827/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,1), 6, 2,8, false⟩, [23, 2, 88, 91, 58, 36, 35], ⟨268, true, (57467/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 7,8, false⟩, [24, 3, 89, 92, 56, 28, 84], ⟨678, true, (154961/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [9, 13, 19, 93, 30, 88, 7], ⟨169, true, (154583/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [71, 0, 90, 91, 46, 67], ⟨46, true, (101763/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,8, false⟩, [72, 1, 91, 92, 63, 44, 43], ⟨68, true, (307069/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [73, 2, 92, 93, 105, 42], ⟨246, true, (83939/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [74, 3, 93, 94, 30, 75], ⟨136, false, (10991/20000)⟩⟩, ⟨.polynomial 53, [22, 24], ⟨49, true, (72567/100000)⟩⟩]
def state23 : List Endpoint := [⟨49, true, (72567/100000)⟩, ⟨136, false, (10991/20000)⟩, ⟨246, true, (83939/500000)⟩, ⟨68, true, (307069/1000000)⟩, ⟨46, true, (101763/500000)⟩, ⟨169, true, (154583/1000000)⟩, ⟨678, true, (154961/1000000)⟩, ⟨268, true, (57467/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 54, [19, 92], ⟨135, true, (351711/500000)⟩⟩, ⟨.polynomial 55, [10, 111, 107], ⟨29, true, (308449/1000000)⟩⟩, ⟨.polynomial 56, [10, 58, 105], ⟨35, true, (36033/62500)⟩⟩, ⟨.polynomial 100, [14, 113, 56], ⟨39, true, (474667/1000000)⟩⟩, ⟨.polynomial 57, [8, 60, 103], ⟨45, true, (53287/125000)⟩⟩, ⟨.polynomial 58, [62, 23, 64], ⟨14, true, (220743/500000)⟩⟩, ⟨.polynomial 59, [94, 28, 101], ⟨46, false, (93311/250000)⟩⟩, ⟨.polynomial 101, [63, 10, 62], ⟨58, true, (134443/250000)⟩⟩]
def state24 : List Endpoint := [⟨58, true, (134443/250000)⟩, ⟨46, false, (93311/250000)⟩, ⟨14, true, (220743/500000)⟩, ⟨45, true, (53287/125000)⟩, ⟨39, true, (474667/1000000)⟩, ⟨35, true, (36033/62500)⟩, ⟨29, true, (308449/1000000)⟩, ⟨135, true, (351711/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨58, true, (134443/250000)⟩, ⟨46, false, (93311/250000)⟩, ⟨14, true, (220743/500000)⟩, ⟨45, true, (53287/125000)⟩, ⟨39, true, (474667/1000000)⟩, ⟨35, true, (36033/62500)⟩, ⟨29, true, (308449/1000000)⟩, ⟨135, true, (351711/500000)⟩, ⟨49, true, (72567/100000)⟩, ⟨136, false, (10991/20000)⟩, ⟨246, true, (83939/500000)⟩, ⟨169, true, (154583/1000000)⟩, ⟨678, true, (154961/1000000)⟩, ⟨268, true, (57467/250000)⟩, ⟨36, true, (176879/500000)⟩, ⟨156, true, (157801/1000000)⟩, ⟨468, true, (2173/20000)⟩, ⟨179, true, (21743/200000)⟩, ⟨157, true, (170429/1000000)⟩, ⟨357, false, (8766/15625)⟩, ⟨127, true, (53201/500000)⟩, ⟨17, true, (15049/125000)⟩, ⟨567, true, (25893/250000)⟩, ⟨357, true, (191913/500000)⟩, ⟨679, true, (134759/1000000)⟩, ⟨69, true, (182253/500000)⟩, ⟨67, true, (111619/1000000)⟩, ⟨467, true, (107201/1000000)⟩, ⟨247, true, (262099/1000000)⟩, ⟨579, true, (13429/100000)⟩, ⟨367, true, (42053/250000)⟩, ⟨345, false, (14913/50000)⟩, ⟨135, false, (850931/1000000)⟩, ⟨145, false, (110261/200000)⟩, ⟨134, false, (334803/500000)⟩, ⟨13, true, (173419/500000)⟩, ⟨368, true, (17699/100000)⟩, ⟨138, true, (385899/1000000)⟩, ⟨349, true, (331653/1000000)⟩, ⟨134, true, (89739/200000)⟩, ⟨235, true, (408969/1000000)⟩, ⟨47, false, (415179/1000000)⟩, ⟨379, true, (16297/100000)⟩, ⟨257, true, (94961/500000)⟩, ⟨568, true, (100933/1000000)⟩, ⟨269, true, (96917/500000)⟩, ⟨147, true, (118839/1000000)⟩, ⟨345, true, (149069/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (47371242827/200000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 47, 49, 50, 54, 58, 61, 62, 63, 66, 67, 70, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 123] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 61, [85, 83, 29], ⟨59, true, (32029/100000)⟩⟩, ⟨.polynomial 62, [22, 27, 67], ⟨16, true, (325011/1000000)⟩⟩, ⟨.polynomial 102, [30, 22, 48], ⟨124, true, (24367/50000)⟩⟩, ⟨.polynomial 103, [13, 48, 72], ⟨249, true, (56839/125000)⟩⟩, ⟨.polynomial 104, [47, 24, 22], ⟨125, true, (466753/1000000)⟩⟩, ⟨.polynomial 105, [86, 18, 49], ⟨258, true, (423801/1000000)⟩⟩, ⟨.polynomial 106, [81, 36, 72], ⟨136, true, (88553/250000)⟩⟩, ⟨.polynomial 107, [82, 49, 24], ⟨139, true, (72937/200000)⟩⟩]
def state25 : List Endpoint := [⟨139, true, (72937/200000)⟩, ⟨136, true, (88553/250000)⟩, ⟨258, true, (423801/1000000)⟩, ⟨125, true, (466753/1000000)⟩, ⟨249, true, (56839/125000)⟩, ⟨124, true, (24367/50000)⟩, ⟨16, true, (325011/1000000)⟩, ⟨59, true, (32029/100000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [81, 78, 23], ⟨145, true, (343801/1000000)⟩⟩, ⟨.polynomial 67, [82, 36, 31], ⟨457, true, (303773/1000000)⟩⟩, ⟨.polynomial 68, [80, 79, 21], ⟨149, true, (340583/1000000)⟩⟩, ⟨.polynomial 69, [38, 80, 35], ⟨479, true, (4187/12500)⟩⟩, ⟨.polynomial 108, [34, 56, 24], ⟨578, true, (179733/500000)⟩⟩, ⟨.polynomial 1, [100, 21, 19, 99, 76], ⟨24, true, (98677/500000)⟩⟩, ⟨.polynomial 3, [101, 13, 20, 19, 77], ⟨25, true, (255767/1000000)⟩⟩, ⟨.polynomial 70, [102, 22, 50, 55, 79], ⟨123, true, (24137/100000)⟩⟩]
def state26 : List Endpoint := [⟨123, true, (24137/100000)⟩, ⟨25, true, (255767/1000000)⟩, ⟨24, true, (98677/500000)⟩, ⟨578, true, (179733/500000)⟩, ⟨479, true, (4187/12500)⟩, ⟨149, true, (340583/1000000)⟩, ⟨457, true, (303773/1000000)⟩, ⟨145, true, (343801/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 109, [21, 91, 51, 39, 48], ⟨37, true, (3429/15625)⟩⟩, ⟨.polynomial 6, [64, 54, 95, 24, 51], ⟨358, true, (91803/500000)⟩⟩, ⟨.polynomial 7, [104, 90, 21, 96, 49], ⟨48, true, (56661/250000)⟩⟩, ⟨.polynomial 8, [21, 88, 27, 89, 69], ⟨46, true, (209087/1000000)⟩⟩, ⟨.polynomial 9, [17, 89, 16, 90, 70], ⟨246, true, (168761/1000000)⟩⟩, ⟨.polynomial 10, [60, 93, 99, 12, 52], ⟨148, true, (123553/500000)⟩⟩, ⟨.polynomial 11, [101, 94, 100, 12, 53], ⟨478, true, (42143/250000)⟩⟩, ⟨.polynomial 110, [101, 94, 61, 95, 54], ⟨489, true, (13241/100000)⟩⟩]
def state27 : List Endpoint := [⟨489, true, (13241/100000)⟩, ⟨478, true, (42143/250000)⟩, ⟨148, true, (123553/500000)⟩, ⟨246, true, (168761/1000000)⟩, ⟨46, true, (209087/1000000)⟩, ⟨48, true, (56661/250000)⟩, ⟨358, true, (91803/500000)⟩, ⟨37, true, (3429/15625)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 72, [31, 96, 6, 15, 73], ⟨345, true, (157953/1000000)⟩⟩, ⟨.polynomial 73, [32, 47, 102, 43, 44], ⟨156, true, (4941/31250)⟩⟩, ⟨.polynomial 111, [61, 72, 28, 101, 60], ⟨17, true, (15359/125000)⟩⟩, ⟨.polynomial 75, [11, 73, 24, 102, 61], ⟨127, true, (55261/500000)⟩⟩, ⟨.polynomial 76, [35, 74, 103, 19, 62], ⟨157, true, (17259/100000)⟩⟩, ⟨.polynomial 77, [104, 18, 21, 75, 63], ⟨179, true, (4481/40000)⟩⟩, ⟨.polynomial 78, [28, 99, 55, 100, 31], ⟨169, true, (42951/250000)⟩⟩, ⟨.polynomial 15, [116, 19, 114, 21, 72], ⟨579, true, (35769/250000)⟩⟩]
def state28 : List Endpoint := [⟨579, true, (35769/250000)⟩, ⟨169, true, (42951/250000)⟩, ⟨179, true, (4481/40000)⟩, ⟨157, true, (17259/100000)⟩, ⟨127, true, (55261/500000)⟩, ⟨17, true, (15359/125000)⟩, ⟨156, true, (4941/31250)⟩, ⟨345, true, (157953/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 16, [107, 32, 97, 37, 69, 117, 93], ⟨378, true, (109413/500000)⟩⟩, ⟨.polynomial 112, [11, 37, 70, 41, 111, 117, 92], ⟨134, true, (93357/200000)⟩⟩, ⟨.polynomial 18, [99, 42, 11, 118, 12, 117, 93], ⟨147, true, (122043/1000000)⟩⟩, ⟨.polynomial 113, [115, 70, 118, 19, 41, 110, 86], ⟨27, true, (779/6250)⟩⟩, ⟨.polynomial 82, [39, 111, 26, 71, 121, 2, 68], ⟨47, true, (13839/62500)⟩⟩, ⟨.polynomial 114, [18, 29, 13, 72, 45, 74, 96], ⟨134, true, (58727/125000)⟩⟩, ⟨.polynomial 22, [123, 75, 25, 73, 38, 113, 70], ⟨78, true, (247467/1000000)⟩⟩, ⟨.polynomial 115, [82, 76, 26, 23, 33, 114, 71], ⟨278, true, (58603/250000)⟩⟩]
def state29 : List Endpoint := [⟨278, true, (58603/250000)⟩, ⟨78, true, (247467/1000000)⟩, ⟨134, true, (58727/125000)⟩, ⟨47, true, (13839/62500)⟩, ⟨27, true, (779/6250)⟩, ⟨147, true, (122043/1000000)⟩, ⟨134, true, (93357/200000)⟩, ⟨378, true, (109413/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨278, true, (58603/250000)⟩, ⟨78, true, (247467/1000000)⟩, ⟨134, true, (58727/125000)⟩, ⟨47, true, (13839/62500)⟩, ⟨27, true, (779/6250)⟩, ⟨147, true, (122043/1000000)⟩, ⟨378, true, (109413/500000)⟩, ⟨579, true, (35769/250000)⟩, ⟨169, true, (42951/250000)⟩, ⟨179, true, (4481/40000)⟩, ⟨157, true, (17259/100000)⟩, ⟨127, true, (55261/500000)⟩, ⟨17, true, (15359/125000)⟩, ⟨156, true, (4941/31250)⟩, ⟨345, true, (157953/1000000)⟩, ⟨489, true, (13241/100000)⟩, ⟨148, true, (123553/500000)⟩, ⟨246, true, (168761/1000000)⟩, ⟨46, true, (209087/1000000)⟩, ⟨48, true, (56661/250000)⟩, ⟨358, true, (91803/500000)⟩, ⟨37, true, (3429/15625)⟩, ⟨123, true, (24137/100000)⟩, ⟨25, true, (255767/1000000)⟩, ⟨24, true, (98677/500000)⟩, ⟨479, true, (4187/12500)⟩, ⟨136, true, (88553/250000)⟩, ⟨125, true, (466753/1000000)⟩, ⟨124, true, (24367/50000)⟩, ⟨29, true, (308449/1000000)⟩, ⟨135, true, (351711/500000)⟩, ⟨49, true, (72567/100000)⟩, ⟨136, false, (10991/20000)⟩, ⟨36, true, (176879/500000)⟩, ⟨468, true, (2173/20000)⟩, ⟨567, true, (25893/250000)⟩, ⟨357, true, (191913/500000)⟩, ⟨69, true, (182253/500000)⟩, ⟨247, true, (262099/1000000)⟩, ⟨345, false, (14913/50000)⟩, ⟨135, false, (850931/1000000)⟩, ⟨145, false, (110261/200000)⟩, ⟨134, false, (334803/500000)⟩, ⟨368, true, (17699/100000)⟩, ⟨138, true, (385899/1000000)⟩, ⟨235, true, (408969/1000000)⟩, ⟨379, true, (16297/100000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 33, 35, 37, 46, 47, 48, 49, 54, 56, 62, 63, 65, 68, 71, 72, 73, 74, 76, 77, 80, 82, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 116, [19, 46, 15, 21, 31, 6, 58], ⟨347, true, (258459/1000000)⟩⟩, ⟨.polynomial 23, [46, 70, 77, 29, 80, 3, 42], ⟨236, true, (57613/250000)⟩⟩, ⟨.polynomial 24, [78, 7, 37, 4, 38, 71, 43], ⟨367, true, (86799/500000)⟩⟩, ⟨.polynomial 86, [33, 37, 47, 75, 23, 72, 51], ⟨346, true, (39749/250000)⟩⟩, ⟨.polynomial 25, [28, 70, 35, 83, 33, 76, 60], ⟨56, true, (13187/100000)⟩⟩, ⟨.polynomial 87, [21, 81, 49, 77, 82, 18, 47], ⟨568, true, (27469/250000)⟩⟩, ⟨.polynomial 117, [77, 32, 26, 75, 83, 19, 45], ⟨168, true, (54249/250000)⟩⟩, ⟨.polynomial 118, [26, 16, 22, 19, 38, 71, 65], ⟨147, true, (62747/500000)⟩⟩]
def state30 : List Endpoint := [⟨147, true, (62747/500000)⟩, ⟨168, true, (54249/250000)⟩, ⟨568, true, (27469/250000)⟩, ⟨56, true, (13187/100000)⟩, ⟨346, true, (39749/250000)⟩, ⟨367, true, (86799/500000)⟩, ⟨236, true, (57613/250000)⟩, ⟨347, true, (258459/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 119, [53, 1, 35, 51, 30, 2, 48], ⟨268, true, (11627/50000)⟩⟩, ⟨.polynomial 120, [94, 75, 54, 46, 32, 82, 72], ⟨269, true, (105687/500000)⟩⟩, ⟨.polynomial 89, [55, 19, 40, 88, 32, 17, 65], ⟨379, true, (180567/1000000)⟩⟩, ⟨.polynomial 90, [27, 0, 55, 36, 88, 20, 53], ⟨789, true, (275233/1000000)⟩⟩, ⟨.polynomial 121, [16, 93, 90], ⟨29, true, (3883/12500)⟩⟩, ⟨.polynomial 91, [46, 8, 89], ⟨35, true, (144657/250000)⟩⟩, ⟨.polynomial 31, [17, 26, 6], ⟨14, true, (46979/100000)⟩⟩, ⟨.polynomial 33, [98, 27, 25], ⟨15, true, (194231/500000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (194231/500000)⟩, ⟨14, true, (46979/100000)⟩, ⟨35, true, (144657/250000)⟩, ⟨29, true, (3883/12500)⟩, ⟨789, true, (275233/1000000)⟩, ⟨379, true, (180567/1000000)⟩, ⟨269, true, (105687/500000)⟩, ⟨268, true, (11627/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 35, [99, 97, 23], ⟨59, true, (82269/250000)⟩⟩, ⟨.polynomial 93, [29, 18, 81], ⟨18, true, (463339/1000000)⟩⟩, ⟨.polynomial 36, [19, 99, 6], ⟨89, true, (6157/10000)⟩⟩, ⟨.polynomial 37, [17, 98, 95], ⟨235, true, (104113/250000)⟩⟩, ⟨.polynomial 38, [37, 99, 92], ⟨245, true, (354761/1000000)⟩⟩, ⟨.polynomial 122, [59, 32, 13], ⟨124, true, (99623/200000)⟩⟩, ⟨.polynomial 39, [39, 12, 90], ⟨249, true, (94627/200000)⟩⟩, ⟨.polynomial 96, [22, 97, 15], ⟨134, true, (476953/1000000)⟩⟩]
def state32 : List Endpoint := [⟨134, true, (476953/1000000)⟩, ⟨249, true, (94627/200000)⟩, ⟨124, true, (99623/200000)⟩, ⟨245, true, (354761/1000000)⟩, ⟨235, true, (104113/250000)⟩, ⟨89, true, (6157/10000)⟩, ⟨18, true, (463339/1000000)⟩, ⟨59, true, (82269/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 97, [20, 97, 92], ⟨349, true, (86249/250000)⟩⟩, ⟨.polynomial 42, [99, 22, 90], ⟨136, true, (179799/500000)⟩⟩, ⟨.polynomial 43, [100, 32, 90], ⟨138, true, (202413/500000)⟩⟩, ⟨.polynomial 44, [101, 16, 36], ⟨139, true, (48199/125000)⟩⟩, ⟨.polynomial 45, [100, 97, 41], ⟨145, true, (21507/62500)⟩⟩, ⟨.polynomial 46, [98, 97, 37], ⟨149, true, (89451/250000)⟩⟩, ⟨.polynomial 99, [3, 62], ⟨368, true, (37471/200000)⟩⟩, ⟨.polynomial 49, [15], ⟨13, true, (194231/500000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (194231/500000)⟩, ⟨368, true, (37471/200000)⟩, ⟨149, true, (89451/250000)⟩, ⟨145, true, (21507/62500)⟩, ⟨139, true, (48199/125000)⟩, ⟨138, true, (202413/500000)⟩, ⟨136, true, (179799/500000)⟩, ⟨349, true, (86249/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 50, [3], ⟨134, false, (40993/62500)⟩⟩, ⟨.polynomial 50, [9], ⟨145, false, (523047/1000000)⟩⟩, ⟨.polynomial 51, [48], ⟨135, false, (842047/1000000)⟩⟩, ⟨.polynomial 51, [65], ⟨345, false, (148289/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 5,9, false⟩, [97, 61, 117, 39, 19, 106], ⟨579, true, (28619/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [97, 47, 49, 120, 61, 16, 15], ⟨247, true, (271559/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,6, false⟩, [97, 102, 39, 50, 56, 107, 72], ⟨467, true, (11013/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [96, 111, 118, 56, 26, 70, 22], ⟨69, true, (93111/250000)⟩⟩]
def state34 : List Endpoint := [⟨69, true, (93111/250000)⟩, ⟨467, true, (11013/100000)⟩, ⟨247, true, (271559/1000000)⟩, ⟨579, true, (28619/200000)⟩, ⟨345, false, (148289/500000)⟩, ⟨135, false, (842047/1000000)⟩, ⟨145, false, (523047/1000000)⟩, ⟨134, false, (40993/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨69, true, (93111/250000)⟩, ⟨467, true, (11013/100000)⟩, ⟨247, true, (271559/1000000)⟩, ⟨579, true, (28619/200000)⟩, ⟨345, false, (148289/500000)⟩, ⟨135, false, (842047/1000000)⟩, ⟨145, false, (523047/1000000)⟩, ⟨134, false, (40993/62500)⟩, ⟨13, true, (194231/500000)⟩, ⟨368, true, (37471/200000)⟩, ⟨149, true, (89451/250000)⟩, ⟨145, true, (21507/62500)⟩, ⟨139, true, (48199/125000)⟩, ⟨138, true, (202413/500000)⟩, ⟨136, true, (179799/500000)⟩, ⟨349, true, (86249/250000)⟩, ⟨134, true, (476953/1000000)⟩, ⟨249, true, (94627/200000)⟩, ⟨124, true, (99623/200000)⟩, ⟨235, true, (104113/250000)⟩, ⟨89, true, (6157/10000)⟩, ⟨18, true, (463339/1000000)⟩, ⟨14, true, (46979/100000)⟩, ⟨35, true, (144657/250000)⟩, ⟨29, true, (3883/12500)⟩, ⟨379, true, (180567/1000000)⟩, ⟨269, true, (105687/500000)⟩, ⟨268, true, (11627/50000)⟩, ⟨147, true, (62747/500000)⟩, ⟨568, true, (27469/250000)⟩, ⟨56, true, (13187/100000)⟩, ⟨236, true, (57613/250000)⟩, ⟨347, true, (258459/1000000)⟩, ⟨278, true, (58603/250000)⟩, ⟨78, true, (247467/1000000)⟩, ⟨47, true, (13839/62500)⟩, ⟨27, true, (779/6250)⟩, ⟨169, true, (42951/250000)⟩, ⟨179, true, (4481/40000)⟩, ⟨127, true, (55261/500000)⟩, ⟨156, true, (4941/31250)⟩, ⟨345, true, (157953/1000000)⟩, ⟨148, true, (123553/500000)⟩, ⟨246, true, (168761/1000000)⟩, ⟨48, true, (56661/250000)⟩, ⟨123, true, (24137/100000)⟩, ⟨479, true, (4187/12500)⟩, ⟨135, true, (351711/500000)⟩, ⟨49, true, (72567/100000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 27, 29, 30, 31, 32, 34, 35, 38, 39, 40, 41, 43, 44, 48, 49, 51, 53, 54, 56, 57, 59, 62, 65, 70, 71, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [59, 74, 81, 43, 80, 46, 3], ⟨679, true, (13887/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [57, 30, 28, 82, 37, 86, 35], ⟨67, true, (115279/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [57, 40, 82, 41, 21, 49, 79], ⟨357, true, (3123/8000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [58, 41, 83, 42, 34, 17, 78], ⟨367, true, (87291/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [59, 42, 84, 43, 85, 44, 72], ⟨567, true, (105291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [12, 33, 81, 37, 13, 27], ⟨17, true, (70469/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [13, 34, 82, 38, 51, 24], ⟨127, true, (116811/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [14, 35, 83, 39, 48, 12], ⟨357, false, (269571/500000)⟩⟩]
def state35 : List Endpoint := [⟨357, false, (269571/500000)⟩, ⟨127, true, (116811/1000000)⟩, ⟨17, true, (70469/500000)⟩, ⟨567, true, (105291/1000000)⟩, ⟨367, true, (87291/500000)⟩, ⟨357, true, (3123/8000)⟩, ⟨67, true, (115279/1000000)⟩, ⟨679, true, (13887/100000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [15, 36, 84, 40, 55, 19], ⟨157, true, (183381/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [16, 37, 85, 41, 21, 19], ⟨179, true, (12451/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [15, 50, 24, 88, 89, 83, 52], ⟨468, true, (5501/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [16, 2, 87, 8, 34, 19], ⟨37, true, (121999/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [4, 7, 8, 90, 59, 3], ⟨156, true, (84503/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [19, 0, 84, 87, 99, 36, 21], ⟨36, true, (365641/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [65, 51, 84, 85, 36, 62], ⟨46, true, (214157/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,8, false⟩, [66, 52, 85, 86, 59, 36, 35], ⟨68, true, (169371/500000)⟩⟩]
def state36 : List Endpoint := [⟨68, true, (169371/500000)⟩, ⟨46, true, (214157/1000000)⟩, ⟨36, true, (365641/1000000)⟩, ⟨156, true, (84503/500000)⟩, ⟨37, true, (121999/500000)⟩, ⟨468, true, (5501/50000)⟩, ⟨179, true, (12451/100000)⟩, ⟨157, true, (183381/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [67, 53, 86, 87, 34, 33], ⟨246, true, (21749/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [68, 54, 87, 88, 24, 69], ⟨136, false, (272417/500000)⟩⟩, ⟨.polynomial 53, [16, 19], ⟨49, true, (732259/1000000)⟩⟩, ⟨.polynomial 54, [14, 86], ⟨135, true, (705141/1000000)⟩⟩, ⟨.polynomial 56, [6, 50, 98], ⟨35, true, (590511/1000000)⟩⟩, ⟨.polynomial 100, [9, 104, 46], ⟨39, true, (103513/200000)⟩⟩, ⟨.polynomial 57, [7, 52, 96], ⟨45, true, (439027/1000000)⟩⟩, ⟨.polynomial 58, [58, 17, 51], ⟨14, true, (30491/62500)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (30491/62500)⟩, ⟨45, true, (439027/1000000)⟩, ⟨39, true, (103513/200000)⟩, ⟨35, true, (590511/1000000)⟩, ⟨135, true, (705141/1000000)⟩, ⟨49, true, (732259/1000000)⟩, ⟨136, false, (272417/500000)⟩, ⟨246, true, (21749/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 59, [87, 24, 94], ⟨46, false, (182653/500000)⟩⟩, ⟨.polynomial 101, [55, 9, 54], ⟨58, true, (72561/125000)⟩⟩, ⟨.polynomial 61, [111, 109, 29], ⟨59, true, (65819/200000)⟩⟩, ⟨.polynomial 62, [21, 25, 94], ⟨16, true, (349217/1000000)⟩⟩, ⟨.polynomial 102, [30, 21, 56], ⟨124, true, (64233/125000)⟩⟩, ⟨.polynomial 103, [12, 55, 99], ⟨249, true, (239183/500000)⟩⟩, ⟨.polynomial 123, [23, 63, 96], ⟨128, true, (444223/1000000)⟩⟩, ⟨.polynomial 124, [24, 111, 21], ⟨129, true, (334321/1000000)⟩⟩]
def state38 : List Endpoint := [⟨129, true, (334321/1000000)⟩, ⟨128, true, (444223/1000000)⟩, ⟨249, true, (239183/500000)⟩, ⟨124, true, (64233/125000)⟩, ⟨16, true, (349217/1000000)⟩, ⟨59, true, (65819/200000)⟩, ⟨58, true, (72561/125000)⟩, ⟨46, false, (182653/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨129, true, (334321/1000000)⟩, ⟨128, true, (444223/1000000)⟩, ⟨249, true, (239183/500000)⟩, ⟨124, true, (64233/125000)⟩, ⟨16, true, (349217/1000000)⟩, ⟨59, true, (65819/200000)⟩, ⟨58, true, (72561/125000)⟩, ⟨46, false, (182653/500000)⟩, ⟨14, true, (30491/62500)⟩, ⟨45, true, (439027/1000000)⟩, ⟨39, true, (103513/200000)⟩, ⟨35, true, (590511/1000000)⟩, ⟨135, true, (705141/1000000)⟩, ⟨49, true, (732259/1000000)⟩, ⟨136, false, (272417/500000)⟩, ⟨36, true, (365641/1000000)⟩, ⟨156, true, (84503/500000)⟩, ⟨468, true, (5501/50000)⟩, ⟨179, true, (12451/100000)⟩, ⟨157, true, (183381/1000000)⟩, ⟨357, false, (269571/500000)⟩, ⟨567, true, (105291/1000000)⟩, ⟨367, true, (87291/500000)⟩, ⟨357, true, (3123/8000)⟩, ⟨67, true, (115279/1000000)⟩, ⟨679, true, (13887/100000)⟩, ⟨69, true, (93111/250000)⟩, ⟨467, true, (11013/100000)⟩, ⟨345, false, (148289/500000)⟩, ⟨135, false, (842047/1000000)⟩, ⟨145, false, (523047/1000000)⟩, ⟨134, false, (40993/62500)⟩, ⟨13, true, (194231/500000)⟩, ⟨368, true, (37471/200000)⟩, ⟨149, true, (89451/250000)⟩, ⟨138, true, (202413/500000)⟩, ⟨349, true, (86249/250000)⟩, ⟨134, true, (476953/1000000)⟩, ⟨235, true, (104113/250000)⟩, ⟨29, true, (3883/12500)⟩, ⟨379, true, (180567/1000000)⟩, ⟨147, true, (62747/500000)⟩, ⟨347, true, (258459/1000000)⟩, ⟨345, true, (157953/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 41, 42, 45, 47, 48, 51, 56, 57, 60, 64, 73, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 106, [71, 22, 62], ⟨136, true, (180291/500000)⟩⟩, ⟨.polynomial 107, [72, 41, 19], ⟨139, true, (398077/1000000)⟩⟩, ⟨.polynomial 66, [71, 68, 18], ⟨145, true, (177503/500000)⟩⟩, ⟨.polynomial 67, [72, 30, 24], ⟨457, true, (308421/1000000)⟩⟩, ⟨.polynomial 69, [31, 69, 29], ⟨479, true, (171/500)⟩⟩, ⟨.polynomial 1, [87, 18, 44, 86, 64], ⟨24, true, (4973/25000)⟩⟩, ⟨.polynomial 3, [88, 11, 45, 17, 65], ⟨25, true, (263683/1000000)⟩⟩, ⟨.polynomial 70, [89, 19, 39, 45, 67], ⟨123, true, (52953/200000)⟩⟩]
def state39 : List Endpoint := [⟨123, true, (52953/200000)⟩, ⟨25, true, (263683/1000000)⟩, ⟨24, true, (4973/25000)⟩, ⟨479, true, (171/500)⟩, ⟨457, true, (308421/1000000)⟩, ⟨145, true, (177503/500000)⟩, ⟨139, true, (398077/1000000)⟩, ⟨136, true, (180291/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 109, [19, 79, 40, 31, 37], ⟨37, true, (24531/100000)⟩⟩, ⟨.polynomial 125, [47, 7, 1, 81, 38], ⟨239, true, (284603/1000000)⟩⟩, ⟨.polynomial 6, [53, 45, 84, 22, 41], ⟨358, true, (7899/40000)⟩⟩, ⟨.polynomial 7, [92, 79, 20, 85, 39], ⟨48, true, (115961/500000)⟩⟩, ⟨.polynomial 8, [20, 77, 25, 78, 58], ⟨46, true, (109287/500000)⟩⟩, ⟨.polynomial 10, [50, 81, 87, 10, 41], ⟨148, true, (260883/1000000)⟩⟩, ⟨.polynomial 11, [56, 82, 88, 10, 42], ⟨478, true, (1111/6250)⟩⟩, ⟨.polynomial 110, [89, 82, 51, 83, 43], ⟨489, true, (27469/200000)⟩⟩]
def state40 : List Endpoint := [⟨489, true, (27469/200000)⟩, ⟨478, true, (1111/6250)⟩, ⟨148, true, (260883/1000000)⟩, ⟨46, true, (109287/500000)⟩, ⟨48, true, (115961/500000)⟩, ⟨358, true, (7899/40000)⟩, ⟨239, true, (284603/1000000)⟩, ⟨37, true, (24531/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 72, [28, 84, 5, 13, 61], ⟨345, true, (20841/125000)⟩⟩, ⟨.polynomial 73, [29, 38, 90, 36, 37], ⟨156, true, (84671/500000)⟩⟩, ⟨.polynomial 111, [50, 59, 26, 89, 49], ⟨17, true, (287/2000)⟩⟩, ⟨.polynomial 75, [11, 60, 22, 90, 50], ⟨127, true, (386/3125)⟩⟩, ⟨.polynomial 76, [32, 61, 91, 17, 51], ⟨157, true, (92627/500000)⟩⟩, ⟨.polynomial 126, [33, 7, 56, 18, 52], ⟨158, true, (499589/1000000)⟩⟩, ⟨.polynomial 77, [93, 56, 20, 63, 53], ⟨179, true, (126899/1000000)⟩⟩, ⟨.polynomial 127, [58, 57, 21, 9, 54], ⟨189, true, (18959/50000)⟩⟩]
def state41 : List Endpoint := [⟨189, true, (18959/50000)⟩, ⟨179, true, (126899/1000000)⟩, ⟨158, true, (499589/1000000)⟩, ⟨157, true, (92627/500000)⟩, ⟨127, true, (386/3125)⟩, ⟨17, true, (287/2000)⟩, ⟨156, true, (84671/500000)⟩, ⟨345, true, (20841/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 78, [28, 89, 50, 90, 31], ⟨169, true, (183721/1000000)⟩⟩, ⟨.polynomial 128, [49, 90, 51, 52, 32], ⟨679, true, (141629/1000000)⟩⟩, ⟨.polynomial 16, [97, 32, 87, 37, 61, 106, 83], ⟨378, true, (229857/1000000)⟩⟩, ⟨.polynomial 112, [13, 37, 62, 40, 101, 106, 82], ⟨134, true, (50603/100000)⟩⟩, ⟨.polynomial 129, [14, 18, 63, 30, 102, 28, 59], ⟨289, true, (227931/500000)⟩⟩, ⟨.polynomial 81, [23, 101, 42, 67, 68, 12, 89], ⟨249, true, (480077/1000000)⟩⟩, ⟨.polynomial 113, [105, 62, 108, 22, 69, 101, 77], ⟨27, true, (66991/500000)⟩⟩, ⟨.polynomial 82, [40, 102, 27, 63, 111, 3, 60], ⟨47, true, (12333/50000)⟩⟩]
def state42 : List Endpoint := [⟨47, true, (12333/50000)⟩, ⟨27, true, (66991/500000)⟩, ⟨249, true, (480077/1000000)⟩, ⟨289, true, (227931/500000)⟩, ⟨134, true, (50603/100000)⟩, ⟨378, true, (229857/1000000)⟩, ⟨679, true, (141629/1000000)⟩, ⟨169, true, (183721/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 83, [0, 67, 17, 64, 20, 103, 63], ⟨78, true, (290409/1000000)⟩⟩, ⟨.polynomial 114, [21, 31, 17, 65, 46, 68, 88], ⟨134, true, (508333/1000000)⟩⟩, ⟨.polynomial 114, [89, 65, 22, 32, 18, 66, 47], ⟨138, false, (290041/500000)⟩⟩, ⟨.polynomial 130, [30, 27, 110, 1, 5, 106, 82], ⟨247, true, (272737/1000000)⟩⟩, ⟨.polynomial 116, [24, 76, 20, 27, 49, 9, 91], ⟨347, true, (280413/1000000)⟩⟩, ⟨.polynomial 23, [75, 103, 110, 40, 113, 3, 67], ⟨236, true, (255797/1000000)⟩⟩, ⟨.polynomial 131, [0, 24, 71, 41, 115, 104, 69], ⟨268, true, (261717/1000000)⟩⟩, ⟨.polynomial 24, [112, 80, 60, 5, 62, 105, 69], ⟨367, true, (48513/250000)⟩⟩]
def state43 : List Endpoint := [⟨367, true, (48513/250000)⟩, ⟨268, true, (261717/1000000)⟩, ⟨236, true, (255797/1000000)⟩, ⟨347, true, (280413/1000000)⟩, ⟨247, true, (272737/1000000)⟩, ⟨138, false, (290041/500000)⟩, ⟨134, true, (508333/1000000)⟩, ⟨78, true, (290409/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨367, true, (48513/250000)⟩, ⟨268, true, (261717/1000000)⟩, ⟨236, true, (255797/1000000)⟩, ⟨347, true, (280413/1000000)⟩, ⟨247, true, (272737/1000000)⟩, ⟨138, false, (290041/500000)⟩, ⟨134, true, (508333/1000000)⟩, ⟨78, true, (290409/1000000)⟩, ⟨47, true, (12333/50000)⟩, ⟨27, true, (66991/500000)⟩, ⟨289, true, (227931/500000)⟩, ⟨378, true, (229857/1000000)⟩, ⟨679, true, (141629/1000000)⟩, ⟨169, true, (183721/1000000)⟩, ⟨189, true, (18959/50000)⟩, ⟨179, true, (126899/1000000)⟩, ⟨158, true, (499589/1000000)⟩, ⟨157, true, (92627/500000)⟩, ⟨127, true, (386/3125)⟩, ⟨17, true, (287/2000)⟩, ⟨156, true, (84671/500000)⟩, ⟨345, true, (20841/125000)⟩, ⟨489, true, (27469/200000)⟩, ⟨478, true, (1111/6250)⟩, ⟨148, true, (260883/1000000)⟩, ⟨46, true, (109287/500000)⟩, ⟨48, true, (115961/500000)⟩, ⟨358, true, (7899/40000)⟩, ⟨123, true, (52953/200000)⟩, ⟨25, true, (263683/1000000)⟩, ⟨24, true, (4973/25000)⟩, ⟨479, true, (171/500)⟩, ⟨136, true, (180291/500000)⟩, ⟨129, true, (334321/1000000)⟩, ⟨128, true, (444223/1000000)⟩, ⟨59, true, (65819/200000)⟩, ⟨135, true, (705141/1000000)⟩, ⟨49, true, (732259/1000000)⟩, ⟨136, false, (272417/500000)⟩, ⟨36, true, (365641/1000000)⟩, ⟨468, true, (5501/50000)⟩, ⟨567, true, (105291/1000000)⟩, ⟨69, true, (93111/250000)⟩, ⟨467, true, (11013/100000)⟩, ⟨345, false, (148289/500000)⟩, ⟨134, false, (40993/62500)⟩, ⟨138, true, (202413/500000)⟩, ⟨235, true, (104113/250000)⟩, ⟨29, true, (3883/12500)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 39, 40, 41, 45, 52, 53, 54, 55, 57, 61, 66, 67, 68, 71, 75, 78, 79, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 132, [34, 70, 10, 71, 33, 40, 49], ⟨246, true, (179541/1000000)⟩⟩, ⟨.polynomial 86, [37, 41, 47, 75, 28, 72, 51], ⟨346, true, (513/3125)⟩⟩, ⟨.polynomial 25, [32, 70, 39, 83, 50, 76, 60], ⟨56, true, (66489/500000)⟩⟩, ⟨.polynomial 87, [27, 81, 49, 77, 82, 23, 48], ⟨568, true, (118403/1000000)⟩⟩, ⟨.polynomial 117, [77, 36, 31, 75, 83, 24, 48], ⟨168, true, (45619/200000)⟩⟩, ⟨.polynomial 118, [31, 20, 27, 24, 42, 71, 65], ⟨147, true, (337/2500)⟩⟩, ⟨.polynomial 133, [91, 20, 89, 22, 41, 72, 67], ⟨579, true, (15129/100000)⟩⟩, ⟨.polynomial 88, [80, 7, 34, 50, 86, 48, 51], ⟨678, true, (41799/250000)⟩⟩]
def state44 : List Endpoint := [⟨678, true, (41799/250000)⟩, ⟨579, true, (15129/100000)⟩, ⟨147, true, (337/2500)⟩, ⟨168, true, (45619/200000)⟩, ⟨568, true, (118403/1000000)⟩, ⟨56, true, (66489/500000)⟩, ⟨346, true, (513/3125)⟩, ⟨246, true, (179541/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 120, [95, 76, 55, 50, 37, 83, 73], ⟨269, true, (219257/1000000)⟩⟩, ⟨.polynomial 89, [56, 24, 45, 89, 37, 2, 66], ⟨379, true, (196317/1000000)⟩⟩, ⟨.polynomial 90, [34, 0, 56, 41, 89, 25, 55], ⟨789, true, (9599/31250)⟩⟩, ⟨.polynomial 121, [20, 94, 91], ⟨29, true, (159991/500000)⟩⟩, ⟨.polynomial 91, [51, 9, 90], ⟨35, true, (591619/1000000)⟩⟩, ⟨.polynomial 31, [21, 32, 7], ⟨14, true, (3281/6250)⟩⟩, ⟨.polynomial 33, [99, 33, 31], ⟨15, true, (210877/500000)⟩⟩, ⟨.polynomial 35, [100, 98, 8], ⟨59, true, (33729/100000)⟩⟩]
def state45 : List Endpoint := [⟨59, true, (33729/100000)⟩, ⟨15, true, (210877/500000)⟩, ⟨14, true, (3281/6250)⟩, ⟨35, true, (591619/1000000)⟩, ⟨29, true, (159991/500000)⟩, ⟨789, true, (9599/31250)⟩, ⟨379, true, (196317/1000000)⟩, ⟨269, true, (219257/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 93, [35, 23, 82], ⟨18, true, (526909/1000000)⟩⟩, ⟨.polynomial 36, [100, 77, 6], ⟨78, false, (469563/1000000)⟩⟩, ⟨.polynomial 36, [25, 101, 7], ⟨89, true, (690577/1000000)⟩⟩, ⟨.polynomial 37, [21, 100, 97], ⟨235, true, (441797/1000000)⟩⟩, ⟨.polynomial 38, [19, 101, 94], ⟨245, true, (365541/1000000)⟩⟩, ⟨.polynomial 122, [25, 39, 15], ⟨124, true, (531057/1000000)⟩⟩, ⟨.polynomial 39, [21, 13, 92], ⟨249, true, (245899/500000)⟩⟩, ⟨.polynomial 97, [21, 98, 93], ⟨349, true, (4377/12500)⟩⟩]
def state46 : List Endpoint := [⟨349, true, (4377/12500)⟩, ⟨249, true, (245899/500000)⟩, ⟨124, true, (531057/1000000)⟩, ⟨245, true, (365541/1000000)⟩, ⟨235, true, (441797/1000000)⟩, ⟨89, true, (690577/1000000)⟩, ⟨78, false, (469563/1000000)⟩, ⟨18, true, (526909/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 42, [100, 24, 91], ⟨136, true, (95013/250000)⟩⟩, ⟨.polynomial 43, [101, 36, 91], ⟨138, true, (415857/1000000)⟩⟩, ⟨.polynomial 44, [102, 16, 41], ⟨139, true, (52027/125000)⟩⟩, ⟨.polynomial 45, [101, 98, 47], ⟨145, true, (177671/500000)⟩⟩, ⟨.polynomial 46, [99, 98, 41], ⟨149, true, (369721/1000000)⟩⟩, ⟨.polynomial 134, [72, 99, 41], ⟨479, true, (344759/1000000)⟩⟩, ⟨.polynomial 98, [71, 26, 22], ⟨578, true, (39089/100000)⟩⟩, ⟨.polynomial 135, [42, 13], ⟨38, true, (124351/1000000)⟩⟩]
def state47 : List Endpoint := [⟨38, true, (124351/1000000)⟩, ⟨578, true, (39089/100000)⟩, ⟨479, true, (344759/1000000)⟩, ⟨149, true, (369721/1000000)⟩, ⟨145, true, (177671/500000)⟩, ⟨139, true, (52027/125000)⟩, ⟨138, true, (415857/1000000)⟩, ⟨136, true, (95013/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 99, [6, 70], ⟨368, true, (194377/1000000)⟩⟩, ⟨.polynomial 49, [18], ⟨13, true, (210877/500000)⟩⟩, ⟨.polynomial 50, [6], ⟨134, false, (322329/500000)⟩⟩, ⟨.polynomial 50, [41], ⟨145, false, (491667/1000000)⟩⟩, ⟨.polynomial 51, [57], ⟨135, false, (104159/125000)⟩⟩, ⟨.polynomial 51, [73], ⟨345, false, (294859/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [101, 108, 80, 63, 4, 3, 90], ⟨136, false, (535997/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 0,4, true⟩, [102, 9, 122, 47, 102], ⟨47, false, (392991/1000000)⟩⟩]
def state48 : List Endpoint := [⟨47, false, (392991/1000000)⟩, ⟨136, false, (535997/1000000)⟩, ⟨345, false, (294859/1000000)⟩, ⟨135, false, (104159/125000)⟩, ⟨145, false, (491667/1000000)⟩, ⟨134, false, (322329/500000)⟩, ⟨13, true, (210877/500000)⟩, ⟨368, true, (194377/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨47, false, (392991/1000000)⟩, ⟨136, false, (535997/1000000)⟩, ⟨345, false, (294859/1000000)⟩, ⟨135, false, (104159/125000)⟩, ⟨145, false, (491667/1000000)⟩, ⟨134, false, (322329/500000)⟩, ⟨13, true, (210877/500000)⟩, ⟨368, true, (194377/1000000)⟩, ⟨38, true, (124351/1000000)⟩, ⟨578, true, (39089/100000)⟩, ⟨479, true, (344759/1000000)⟩, ⟨149, true, (369721/1000000)⟩, ⟨145, true, (177671/500000)⟩, ⟨139, true, (52027/125000)⟩, ⟨138, true, (415857/1000000)⟩, ⟨136, true, (95013/250000)⟩, ⟨349, true, (4377/12500)⟩, ⟨249, true, (245899/500000)⟩, ⟨124, true, (531057/1000000)⟩, ⟨245, true, (365541/1000000)⟩, ⟨235, true, (441797/1000000)⟩, ⟨89, true, (690577/1000000)⟩, ⟨18, true, (526909/1000000)⟩, ⟨59, true, (33729/100000)⟩, ⟨14, true, (3281/6250)⟩, ⟨35, true, (591619/1000000)⟩, ⟨29, true, (159991/500000)⟩, ⟨379, true, (196317/1000000)⟩, ⟨269, true, (219257/1000000)⟩, ⟨579, true, (15129/100000)⟩, ⟨147, true, (337/2500)⟩, ⟨168, true, (45619/200000)⟩, ⟨568, true, (118403/1000000)⟩, ⟨56, true, (66489/500000)⟩, ⟨246, true, (179541/1000000)⟩, ⟨367, true, (48513/250000)⟩, ⟨268, true, (261717/1000000)⟩, ⟨347, true, (280413/1000000)⟩, ⟨138, false, (290041/500000)⟩, ⟨134, true, (508333/1000000)⟩, ⟨78, true, (290409/1000000)⟩, ⟨47, true, (12333/50000)⟩, ⟨27, true, (66991/500000)⟩, ⟨378, true, (229857/1000000)⟩, ⟨169, true, (183721/1000000)⟩, ⟨179, true, (126899/1000000)⟩, ⟨157, true, (92627/500000)⟩, ⟨127, true, (386/3125)⟩, ⟨17, true, (287/2000)⟩, ⟨156, true, (84671/500000)⟩, ⟨345, true, (20841/125000)⟩, ⟨478, true, (1111/6250)⟩, ⟨148, true, (260883/1000000)⟩, ⟨46, true, (109287/500000)⟩, ⟨48, true, (115961/500000)⟩, ⟨123, true, (52953/200000)⟩, ⟨24, true, (4973/25000)⟩, ⟨135, true, (705141/1000000)⟩, ⟨49, true, (732259/1000000)⟩, ⟨468, true, (5501/50000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 39, 40, 41, 43, 45, 46, 47, 48, 49, 51, 53, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 70, 76, 77, 80, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [71, 46, 48, 92, 56, 19, 18], ⟨247, true, (71217/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,6, false⟩, [71, 76, 41, 49, 54, 80, 60], ⟨467, true, (56009/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [70, 84, 90, 36, 28, 60, 25], ⟨69, true, (381401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [71, 85, 91, 37, 90, 13, 32], ⟨679, true, (143201/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [70, 36, 40, 92, 46, 96, 44], ⟨67, true, (1906/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [70, 50, 92, 52, 25, 62, 89], ⟨357, true, (200689/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [71, 51, 93, 53, 94, 55, 82], ⟨567, true, (107411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [12, 37, 90, 44, 13, 31], ⟨17, true, (81961/500000)⟩⟩]
def state49 : List Endpoint := [⟨17, true, (81961/500000)⟩, ⟨567, true, (107411/1000000)⟩, ⟨357, true, (200689/500000)⟩, ⟨67, true, (1906/15625)⟩, ⟨679, true, (143201/1000000)⟩, ⟨69, true, (381401/1000000)⟩, ⟨467, true, (56009/500000)⟩, ⟨247, true, (71217/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [13, 38, 91, 45, 63, 26], ⟨127, true, (65987/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [14, 39, 92, 46, 14], ⟨347, false, (208429/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [15, 40, 93, 47, 60, 13], ⟨357, false, (51477/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [16, 41, 94, 48, 13, 15], ⟨457, false, (75917/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [17, 42, 95, 49, 69, 24], ⟨157, true, (198709/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [18, 43, 96, 50, 26, 24], ⟨179, true, (8773/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [17, 63, 29, 99, 100, 95, 66], ⟨468, true, (111737/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [18, 2, 98, 9, 40, 21], ⟨37, true, (269183/1000000)⟩⟩]
def state50 : List Endpoint := [⟨37, true, (269183/1000000)⟩, ⟨468, true, (111737/1000000)⟩, ⟨179, true, (8773/62500)⟩, ⟨157, true, (198709/1000000)⟩, ⟨457, false, (75917/200000)⟩, ⟨357, false, (51477/100000)⟩, ⟨347, false, (208429/500000)⟩, ⟨127, true, (65987/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 3,7, false⟩, [5, 9, 51, 101, 5], ⟨367, false, (314359/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [6, 10, 52, 102, 74, 4], ⟨156, true, (22879/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,8, true⟩, [7, 11, 53, 103, 32, 78, 93], ⟨168, false, (78679/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 1,6, true⟩, [57, 94, 62, 102, 34, 50], ⟨167, true, (97499/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [24, 2, 99, 102, 113, 45, 26], ⟨36, true, (94637/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 7,8, false⟩, [25, 3, 100, 103, 72, 30, 96], ⟨678, true, (1809/10000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 3,4, true⟩, [10, 15, 20, 104, 24, 12], ⟨346, false, (131449/500000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 3,1, true⟩, [11, 16, 21, 105, 62, 80, 106], ⟨136, true, (391173/1000000)⟩⟩]
def state51 : List Endpoint := [⟨136, true, (391173/1000000)⟩, ⟨346, false, (131449/500000)⟩, ⟨678, true, (1809/10000)⟩, ⟨36, true, (94637/250000)⟩, ⟨167, true, (97499/1000000)⟩, ⟨168, false, (78679/200000)⟩, ⟨156, true, (22879/125000)⟩, ⟨367, false, (314359/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [85, 68, 102, 103, 48, 82], ⟨46, true, (225221/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,8, false⟩, [86, 69, 103, 104, 79, 47, 46], ⟨68, true, (366931/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [87, 70, 104, 105, 44, 43], ⟨246, true, (45809/250000)⟩⟩, ⟨.polynomial 53, [22, 25], ⟨49, true, (185213/250000)⟩⟩, ⟨.polynomial 54, [21, 8], ⟨135, true, (8897/12500)⟩⟩, ⟨.polynomial 56, [8, 62, 114], ⟨35, true, (302263/500000)⟩⟩, ⟨.polynomial 100, [14, 120, 57], ⟨39, true, (1117/2000)⟩⟩, ⟨.polynomial 57, [6, 64, 113], ⟨45, true, (451199/1000000)⟩⟩]
def state52 : List Endpoint := [⟨45, true, (451199/1000000)⟩, ⟨39, true, (1117/2000)⟩, ⟨35, true, (302263/500000)⟩, ⟨135, true, (8897/12500)⟩, ⟨49, true, (185213/250000)⟩, ⟨246, true, (45809/250000)⟩, ⟨68, true, (366931/1000000)⟩, ⟨46, true, (225221/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨45, true, (451199/1000000)⟩, ⟨39, true, (1117/2000)⟩, ⟨35, true, (302263/500000)⟩, ⟨135, true, (8897/12500)⟩, ⟨49, true, (185213/250000)⟩, ⟨246, true, (45809/250000)⟩, ⟨68, true, (366931/1000000)⟩, ⟨136, true, (391173/1000000)⟩, ⟨346, false, (131449/500000)⟩, ⟨678, true, (1809/10000)⟩, ⟨36, true, (94637/250000)⟩, ⟨167, true, (97499/1000000)⟩, ⟨168, false, (78679/200000)⟩, ⟨156, true, (22879/125000)⟩, ⟨367, false, (314359/1000000)⟩, ⟨468, true, (111737/1000000)⟩, ⟨179, true, (8773/62500)⟩, ⟨357, false, (51477/100000)⟩, ⟨347, false, (208429/500000)⟩, ⟨127, true, (65987/500000)⟩, ⟨17, true, (81961/500000)⟩, ⟨567, true, (107411/1000000)⟩, ⟨357, true, (200689/500000)⟩, ⟨67, true, (1906/15625)⟩, ⟨679, true, (143201/1000000)⟩, ⟨69, true, (381401/1000000)⟩, ⟨467, true, (56009/500000)⟩, ⟨247, true, (71217/250000)⟩, ⟨47, false, (392991/1000000)⟩, ⟨136, false, (535997/1000000)⟩, ⟨345, false, (294859/1000000)⟩, ⟨135, false, (104159/125000)⟩, ⟨145, false, (491667/1000000)⟩, ⟨134, false, (322329/500000)⟩, ⟨13, true, (210877/500000)⟩, ⟨368, true, (194377/1000000)⟩, ⟨38, true, (124351/1000000)⟩, ⟨149, true, (369721/1000000)⟩, ⟨138, true, (415857/1000000)⟩, ⟨349, true, (4377/12500)⟩, ⟨235, true, (441797/1000000)⟩, ⟨89, true, (690577/1000000)⟩, ⟨59, true, (33729/100000)⟩, ⟨29, true, (159991/500000)⟩, ⟨379, true, (196317/1000000)⟩, ⟨269, true, (219257/1000000)⟩, ⟨147, true, (337/2500)⟩, ⟨168, true, (45619/200000)⟩, ⟨568, true, (118403/1000000)⟩, ⟨56, true, (66489/500000)⟩, ⟨347, true, (280413/1000000)⟩, ⟨134, true, (508333/1000000)⟩, ⟨47, true, (12333/50000)⟩, ⟨345, true, (20841/125000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 46, 48, 52, 53, 55, 58, 59, 60, 62, 63, 64, 65, 69, 71, 73, 82, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 58, [52, 20, 46], ⟨14, true, (272691/500000)⟩⟩, ⟨.polynomial 59, [66, 26, 72], ⟨46, false, (356349/1000000)⟩⟩, ⟨.polynomial 101, [51, 8, 50], ⟨58, true, (77289/125000)⟩⟩, ⟨.polynomial 62, [23, 26, 14], ⟨16, true, (76681/200000)⟩⟩, ⟨.polynomial 102, [31, 23, 50], ⟨124, true, (275821/500000)⟩⟩, ⟨.polynomial 103, [10, 50, 76], ⟨249, true, (495493/1000000)⟩⟩, ⟨.polynomial 124, [25, 86, 22], ⟨129, true, (182671/500000)⟩⟩, ⟨.polynomial 107, [83, 51, 23], ⟨139, true, (85937/200000)⟩⟩]
def state53 : List Endpoint := [⟨139, true, (85937/200000)⟩, ⟨129, true, (182671/500000)⟩, ⟨249, true, (495493/1000000)⟩, ⟨124, true, (275821/500000)⟩, ⟨16, true, (76681/200000)⟩, ⟨58, true, (77289/125000)⟩, ⟨46, false, (356349/1000000)⟩, ⟨14, true, (272691/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 66, [83, 80, 21], ⟨145, true, (46129/125000)⟩⟩, ⟨.polynomial 67, [84, 35, 30], ⟨457, true, (312429/1000000)⟩⟩, ⟨.polynomial 69, [36, 81, 34], ⟨479, true, (348219/1000000)⟩⟩, ⟨.polynomial 108, [32, 59, 20], ⟨578, true, (203357/500000)⟩⟩, ⟨.polynomial 136, [99, 53, 55, 48, 78], ⟨28, true, (128137/1000000)⟩⟩, ⟨.polynomial 70, [100, 16, 47, 53, 80], ⟨123, true, (73519/250000)⟩⟩, ⟨.polynomial 109, [16, 90, 48, 36, 45], ⟨37, true, (8457/31250)⟩⟩, ⟨.polynomial 125, [55, 7, 1, 92, 46], ⟨239, true, (8157/25000)⟩⟩]
def state54 : List Endpoint := [⟨239, true, (8157/25000)⟩, ⟨37, true, (8457/31250)⟩, ⟨123, true, (73519/250000)⟩, ⟨28, true, (128137/1000000)⟩, ⟨578, true, (203357/500000)⟩, ⟨479, true, (348219/1000000)⟩, ⟨457, true, (312429/1000000)⟩, ⟨145, true, (46129/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 6, [69, 54, 95, 19, 49], ⟨358, true, (210233/1000000)⟩⟩, ⟨.polynomial 137, [96, 9, 56, 55, 50], ⟨389, true, (287869/1000000)⟩⟩, ⟨.polynomial 7, [104, 92, 18, 97, 48], ⟨48, true, (237113/1000000)⟩⟩, ⟨.polynomial 8, [18, 90, 23, 91, 74], ⟨46, true, (115209/500000)⟩⟩, ⟨.polynomial 10, [71, 94, 99, 11, 50], ⟨148, true, (11069/40000)⟩⟩, ⟨.polynomial 11, [71, 95, 100, 11, 51], ⟨478, true, (37397/200000)⟩⟩, ⟨.polynomial 110, [101, 95, 61, 96, 52], ⟨489, true, (69887/500000)⟩⟩, ⟨.polynomial 72, [26, 97, 6, 14, 77], ⟨345, true, (176673/1000000)⟩⟩]
def state55 : List Endpoint := [⟨345, true, (176673/1000000)⟩, ⟨489, true, (69887/500000)⟩, ⟨478, true, (37397/200000)⟩, ⟨148, true, (11069/40000)⟩, ⟨46, true, (115209/500000)⟩, ⟨48, true, (237113/1000000)⟩, ⟨389, true, (287869/1000000)⟩, ⟨358, true, (210233/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 138, [0, 45, 102, 14, 41], ⟨456, true, (23327/250000)⟩⟩, ⟨.polynomial 111, [59, 71, 24, 101, 58], ⟨17, true, (41717/250000)⟩⟩, ⟨.polynomial 139, [22, 94, 0, 73, 89], ⟨167, true, (19857/200000)⟩⟩, ⟨.polynomial 75, [13, 73, 22, 103, 60], ⟨127, true, (141073/1000000)⟩⟩, ⟨.polynomial 76, [31, 74, 104, 19, 61], ⟨157, true, (50517/250000)⟩⟩, ⟨.polynomial 126, [32, 8, 67, 20, 62], ⟨158, true, (16987/31250)⟩⟩, ⟨.polynomial 77, [106, 67, 22, 76, 63], ⟨179, true, (28637/200000)⟩⟩, ⟨.polynomial 78, [27, 102, 56, 103, 29], ⟨169, true, (199599/1000000)⟩⟩]
def state56 : List Endpoint := [⟨169, true, (199599/1000000)⟩, ⟨179, true, (28637/200000)⟩, ⟨158, true, (16987/31250)⟩, ⟨157, true, (50517/250000)⟩, ⟨127, true, (141073/1000000)⟩, ⟨167, true, (19857/200000)⟩, ⟨17, true, (41717/250000)⟩, ⟨456, true, (23327/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨169, true, (199599/1000000)⟩, ⟨179, true, (28637/200000)⟩, ⟨158, true, (16987/31250)⟩, ⟨157, true, (50517/250000)⟩, ⟨127, true, (141073/1000000)⟩, ⟨167, true, (19857/200000)⟩, ⟨17, true, (41717/250000)⟩, ⟨456, true, (23327/250000)⟩, ⟨489, true, (69887/500000)⟩, ⟨478, true, (37397/200000)⟩, ⟨148, true, (11069/40000)⟩, ⟨46, true, (115209/500000)⟩, ⟨48, true, (237113/1000000)⟩, ⟨389, true, (287869/1000000)⟩, ⟨358, true, (210233/1000000)⟩, ⟨239, true, (8157/25000)⟩, ⟨37, true, (8457/31250)⟩, ⟨123, true, (73519/250000)⟩, ⟨28, true, (128137/1000000)⟩, ⟨578, true, (203357/500000)⟩, ⟨479, true, (348219/1000000)⟩, ⟨457, true, (312429/1000000)⟩, ⟨139, true, (85937/200000)⟩, ⟨129, true, (182671/500000)⟩, ⟨249, true, (495493/1000000)⟩, ⟨124, true, (275821/500000)⟩, ⟨58, true, (77289/125000)⟩, ⟨46, false, (356349/1000000)⟩, ⟨45, true, (451199/1000000)⟩, ⟨39, true, (1117/2000)⟩, ⟨35, true, (302263/500000)⟩, ⟨135, true, (8897/12500)⟩, ⟨49, true, (185213/250000)⟩, ⟨136, true, (391173/1000000)⟩, ⟨346, false, (131449/500000)⟩, ⟨678, true, (1809/10000)⟩, ⟨36, true, (94637/250000)⟩, ⟨168, false, (78679/200000)⟩, ⟨367, false, (314359/1000000)⟩, ⟨468, true, (111737/1000000)⟩, ⟨357, false, (51477/100000)⟩, ⟨347, false, (208429/500000)⟩, ⟨567, true, (107411/1000000)⟩, ⟨357, true, (200689/500000)⟩, ⟨67, true, (1906/15625)⟩, ⟨69, true, (381401/1000000)⟩, ⟨467, true, (56009/500000)⟩, ⟨47, false, (392991/1000000)⟩, ⟨136, false, (535997/1000000)⟩, ⟨135, false, (104159/125000)⟩, ⟨145, false, (491667/1000000)⟩, ⟨134, false, (322329/500000)⟩, ⟨13, true, (210877/500000)⟩, ⟨368, true, (194377/1000000)⟩, ⟨138, true, (415857/1000000)⟩, ⟨235, true, (441797/1000000)⟩, ⟨59, true, (33729/100000)⟩, ⟨29, true, (159991/500000)⟩, ⟨379, true, (196317/1000000)⟩, ⟨147, true, (337/2500)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨289, false, (86465372121/100000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 39, 40, 41, 42, 44, 46, 47, 49, 50, 53, 54, 55, 57, 58, 60, 61, 63, 64, 65, 66, 67, 70, 72, 74, 75, 76, 78, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 100, 101, 102, 103, 104, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 128, [44, 73, 45, 46, 27], ⟨679, true, (9483/62500)⟩⟩, ⟨.polynomial 140, [78, 36, 54, 43, 39], ⟨568, true, (29983/250000)⟩⟩, ⟨.polynomial 15, [86, 22, 84, 23, 49], ⟨579, true, (7817/50000)⟩⟩, ⟨.polynomial 16, [79, 29, 73, 33, 57, 87, 72], ⟨378, true, (59757/250000)⟩⟩, ⟨.polynomial 112, [14, 33, 58, 36, 82, 87, 71], ⟨134, true, (270939/500000)⟩⟩, ⟨.polynomial 112, [15, 34, 59, 37, 83, 88, 56], ⟨89, true, (731067/1000000)⟩⟩, ⟨.polynomial 129, [16, 21, 60, 30, 84, 29, 57], ⟨289, true, (512397/1000000)⟩⟩, ⟨.polynomial 113, [86, 59, 89, 24, 64, 83, 68], ⟨27, true, (143983/1000000)⟩⟩]
def state57 : List Endpoint := [⟨27, true, (143983/1000000)⟩, ⟨289, true, (512397/1000000)⟩, ⟨89, true, (731067/1000000)⟩, ⟨134, true, (270939/500000)⟩, ⟨378, true, (59757/250000)⟩, ⟨579, true, (7817/50000)⟩, ⟨568, true, (29983/250000)⟩, ⟨679, true, (9483/62500)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 82, [36, 84, 29, 60, 92, 3, 57], ⟨47, true, (268969/1000000)⟩⟩, ⟨.polynomial 83, [0, 63, 18, 61, 21, 85, 60], ⟨78, true, (82511/250000)⟩⟩, ⟨.polynomial 116, [22, 68, 18, 26, 42, 6, 77], ⟨347, true, (300621/1000000)⟩⟩, ⟨.polynomial 23, [66, 85, 88, 36, 91, 6, 61], ⟨236, true, (36301/125000)⟩⟩, ⟨.polynomial 131, [0, 22, 65, 37, 93, 86, 63], ⟨268, true, (304407/1000000)⟩⟩, ⟨.polynomial 24, [90, 72, 55, 8, 56, 87, 63], ⟨367, true, (219799/1000000)⟩⟩, ⟨.polynomial 141, [68, 87, 27, 88, 36, 53, 48], ⟨189, true, (431567/1000000)⟩⟩, ⟨.polynomial 142, [33, 86, 9, 95, 72, 13, 78], ⟨56, true, (136797/1000000)⟩⟩]
def state58 : List Endpoint := [⟨56, true, (136797/1000000)⟩, ⟨189, true, (431567/1000000)⟩, ⟨367, true, (219799/1000000)⟩, ⟨268, true, (304407/1000000)⟩, ⟨236, true, (36301/125000)⟩, ⟨347, true, (300621/1000000)⟩, ⟨78, true, (82511/250000)⟩, ⟨47, true, (268969/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨56, true, (136797/1000000)⟩, ⟨189, true, (431567/1000000)⟩, ⟨367, true, (219799/1000000)⟩, ⟨268, true, (304407/1000000)⟩, ⟨236, true, (36301/125000)⟩, ⟨347, true, (300621/1000000)⟩, ⟨78, true, (82511/250000)⟩, ⟨47, true, (268969/1000000)⟩, ⟨27, true, (143983/1000000)⟩, ⟨289, true, (512397/1000000)⟩, ⟨134, true, (270939/500000)⟩, ⟨378, true, (59757/250000)⟩, ⟨579, true, (7817/50000)⟩, ⟨679, true, (9483/62500)⟩, ⟨169, true, (199599/1000000)⟩, ⟨179, true, (28637/200000)⟩, ⟨158, true, (16987/31250)⟩, ⟨157, true, (50517/250000)⟩, ⟨127, true, (141073/1000000)⟩, ⟨167, true, (19857/200000)⟩, ⟨17, true, (41717/250000)⟩, ⟨456, true, (23327/250000)⟩, ⟨489, true, (69887/500000)⟩, ⟨148, true, (11069/40000)⟩, ⟨46, true, (115209/500000)⟩, ⟨48, true, (237113/1000000)⟩, ⟨358, true, (210233/1000000)⟩, ⟨123, true, (73519/250000)⟩, ⟨28, true, (128137/1000000)⟩, ⟨578, true, (203357/500000)⟩, ⟨479, true, (348219/1000000)⟩, ⟨135, true, (8897/12500)⟩, ⟨49, true, (185213/250000)⟩, ⟨136, true, (391173/1000000)⟩, ⟨36, true, (94637/250000)⟩, ⟨168, false, (78679/200000)⟩, ⟨468, true, (111737/1000000)⟩, ⟨357, false, (51477/100000)⟩, ⟨347, false, (208429/500000)⟩, ⟨567, true, (107411/1000000)⟩, ⟨467, true, (56009/500000)⟩, ⟨136, false, (535997/1000000)⟩, ⟨134, false, (322329/500000)⟩, ⟨138, true, (415857/1000000)⟩, ⟨235, true, (441797/1000000)⟩, ⟨59, true, (33729/100000)⟩, ⟨29, true, (159991/500000)⟩, ⟨147, true, (337/2500)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 33, 34, 35, 36, 47, 48, 49, 52, 53, 55, 56, 57, 58, 62, 64, 67, 70, 71, 72, 73, 75, 76, 78, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 100, 101] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 143, [10, 39, 47, 62, 61, 21, 38], ⟨156, true, (95257/500000)⟩⟩, ⟨.polynomial 87, [24, 63, 44, 22, 64, 0, 43], ⟨568, true, (31899/250000)⟩⟩, ⟨.polynomial 144, [30, 14, 11, 69, 48, 31, 55], ⟨257, true, (227457/1000000)⟩⟩, ⟨.polynomial 117, [63, 36, 29, 62, 66, 2, 38], ⟨345, true, (46803/250000)⟩⟩, ⟨.polynomial 118, [29, 19, 26, 24, 36, 59, 57], ⟨147, true, (9067/62500)⟩⟩, ⟨.polynomial 133, [72, 6, 71, 21, 50, 60, 59], ⟨579, true, (41097/250000)⟩⟩, ⟨.polynomial 89, [50, 21, 37, 70, 33, 0, 58], ⟨379, true, (220241/1000000)⟩⟩, ⟨.polynomial 90, [30, 0, 50, 37, 70, 22, 49], ⟨789, true, (169913/500000)⟩⟩]
def state59 : List Endpoint := [⟨789, true, (169913/500000)⟩, ⟨379, true, (220241/1000000)⟩, ⟨579, true, (41097/250000)⟩, ⟨147, true, (9067/62500)⟩, ⟨345, true, (46803/250000)⟩, ⟨257, true, (227457/1000000)⟩, ⟨568, true, (31899/250000)⟩, ⟨156, true, (95257/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 91, [42, 8, 70], ⟨35, true, (121669/200000)⟩⟩, ⟨.polynomial 31, [16, 29, 4], ⟨14, true, (580909/1000000)⟩⟩, ⟨.polynomial 33, [77, 30, 27], ⟨15, true, (28871/62500)⟩⟩, ⟨.polynomial 36, [77, 64, 3], ⟨78, false, (87381/200000)⟩⟩, ⟨.polynomial 36, [18, 78, 65], ⟨789, false, (446687/1000000)⟩⟩, ⟨.polynomial 37, [17, 78, 75], ⟨235, true, (59551/125000)⟩⟩, ⟨.polynomial 145, [76, 16, 53], ⟨357, true, (42021/100000)⟩⟩, ⟨.polynomial 42, [76, 17, 34], ⟨136, true, (103021/250000)⟩⟩]
def state60 : List Endpoint := [⟨136, true, (103021/250000)⟩, ⟨357, true, (42021/100000)⟩, ⟨235, true, (59551/125000)⟩, ⟨789, false, (446687/1000000)⟩, ⟨78, false, (87381/200000)⟩, ⟨15, true, (28871/62500)⟩, ⟨14, true, (580909/1000000)⟩, ⟨35, true, (121669/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 43, [77, 27, 71], ⟨138, true, (106257/250000)⟩⟩, ⟨.polynomial 44, [78, 10, 32], ⟨139, true, (228213/500000)⟩⟩, ⟨.polynomial 45, [39, 77, 17], ⟨145, true, (188411/500000)⟩⟩, ⟨.polynomial 146, [40, 59, 58], ⟨457, true, (312737/1000000)⟩⟩, ⟨.polynomial 46, [79, 78, 34], ⟨149, true, (385599/1000000)⟩⟩, ⟨.polynomial 134, [61, 79, 34], ⟨479, true, (178373/500000)⟩⟩, ⟨.polynomial 147, [8, 59], ⟨237, true, (236681/1000000)⟩⟩, ⟨.polynomial 99, [6, 64], ⟨368, true, (6323/31250)⟩⟩]
def state61 : List Endpoint := [⟨368, true, (6323/31250)⟩, ⟨237, true, (236681/1000000)⟩, ⟨479, true, (178373/500000)⟩, ⟨149, true, (385599/1000000)⟩, ⟨457, true, (312737/1000000)⟩, ⟨145, true, (188411/500000)⟩, ⟨139, true, (228213/500000)⟩, ⟨138, true, (106257/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨368, true, (6323/31250)⟩, ⟨237, true, (236681/1000000)⟩, ⟨479, true, (178373/500000)⟩, ⟨149, true, (385599/1000000)⟩, ⟨457, true, (312737/1000000)⟩, ⟨145, true, (188411/500000)⟩, ⟨139, true, (228213/500000)⟩, ⟨138, true, (106257/250000)⟩, ⟨136, true, (103021/250000)⟩, ⟨357, true, (42021/100000)⟩, ⟨789, false, (446687/1000000)⟩, ⟨78, false, (87381/200000)⟩, ⟨15, true, (28871/62500)⟩, ⟨14, true, (580909/1000000)⟩, ⟨35, true, (121669/200000)⟩, ⟨379, true, (220241/1000000)⟩, ⟨579, true, (41097/250000)⟩, ⟨147, true, (9067/62500)⟩, ⟨345, true, (46803/250000)⟩, ⟨257, true, (227457/1000000)⟩, ⟨568, true, (31899/250000)⟩, ⟨156, true, (95257/500000)⟩, ⟨56, true, (136797/1000000)⟩, ⟨367, true, (219799/1000000)⟩, ⟨268, true, (304407/1000000)⟩, ⟨347, true, (300621/1000000)⟩, ⟨78, true, (82511/250000)⟩, ⟨47, true, (268969/1000000)⟩, ⟨27, true, (143983/1000000)⟩, ⟨134, true, (270939/500000)⟩, ⟨179, true, (28637/200000)⟩, ⟨127, true, (141073/1000000)⟩, ⟨17, true, (41717/250000)⟩, ⟨148, true, (11069/40000)⟩, ⟨46, true, (115209/500000)⟩, ⟨358, true, (210233/1000000)⟩, ⟨135, true, (8897/12500)⟩, ⟨468, true, (111737/1000000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨358, false, (220813/500000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 32, 34, 39, 42, 44, 47, 48, 50, 55, 60, 72, 73, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 49, [12], ⟨13, true, (28871/62500)⟩⟩, ⟨.polynomial 50, [6], ⟨134, false, (311589/500000)⟩⟩, ⟨.polynomial 50, [31], ⟨145, false, (229061/500000)⟩⟩, ⟨.polynomial 51, [21], ⟨135, false, (203197/250000)⟩⟩, ⟨.polynomial 51, [40], ⟨345, false, (3603/12500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,6, false⟩, [47, 48, 31, 37, 39, 52, 42], ⟨467, true, (114423/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [47, 26, 30, 59, 34, 61, 32], ⟨67, true, (2573/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [47, 37, 59, 38, 60, 28, 51], ⟨567, true, (6963/62500)⟩⟩]
def state62 : List Endpoint := [⟨567, true, (6963/62500)⟩, ⟨67, true, (2573/20000)⟩, ⟨467, true, (114423/1000000)⟩, ⟨345, false, (3603/12500)⟩, ⟨135, false, (203197/250000)⟩, ⟨145, false, (229061/500000)⟩, ⟨134, false, (311589/500000)⟩, ⟨13, true, (28871/62500)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [6, 25, 57, 33, 7, 21], ⟨17, true, (194227/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [7, 26, 58, 34, 7], ⟨347, false, (192553/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [8, 27, 59, 35, 28, 6], ⟨357, false, (474341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [9, 28, 60, 36, 6, 8], ⟨457, false, (350207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [10, 29, 61, 37, 48, 17], ⟨157, true, (27741/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,8, false⟩, [11, 30, 62, 38, 52, 61, 51], ⟨578, false, (73979/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [12, 31, 63, 39, 20, 17], ⟨179, true, (81899/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [11, 36, 23, 65, 66, 63, 48], ⟨468, true, (114021/1000000)⟩⟩]
def state63 : List Endpoint := [⟨468, true, (114021/1000000)⟩, ⟨179, true, (81899/500000)⟩, ⟨578, false, (73979/125000)⟩, ⟨157, true, (27741/125000)⟩, ⟨457, false, (350207/1000000)⟩, ⟨357, false, (474341/1000000)⟩, ⟨347, false, (192553/500000)⟩, ⟨17, true, (194227/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,3, false⟩, [12, 3, 65, 25, 30, 15], ⟨37, true, (308427/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, false⟩, [13, 4, 66, 26, 35, 46], ⟨347, true, (30157/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, false⟩, [14, 5, 67, 27, 53, 25], ⟨378, true, (243793/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [15, 6, 68, 28, 15], ⟨157, false, (149789/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,7, false⟩, [9, 12, 43, 70, 9], ⟨367, false, (269933/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,5, false⟩, [10, 13, 44, 71, 39, 25], ⟨456, true, (21057/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, false⟩, [11, 14, 45, 72, 58, 9], ⟨156, true, (210681/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,7, true⟩, [12, 15, 46, 73, 72, 3], ⟨167, false, (74319/500000)⟩⟩]
def state64 : List Endpoint := [⟨167, false, (74319/500000)⟩, ⟨156, true, (210681/1000000)⟩, ⟨456, true, (21057/200000)⟩, ⟨367, false, (269933/1000000)⟩, ⟨157, false, (149789/500000)⟩, ⟨378, true, (243793/1000000)⟩, ⟨347, true, (30157/100000)⟩, ⟨37, true, (308427/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 1,8, true⟩, [13, 16, 47, 74, 31, 62, 67], ⟨168, false, (43131/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 5,1, true⟩, [22, 2, 72, 3, 22], ⟨156, false, (259837/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 0,3, false⟩, [14, 18, 20, 4, 82, 40, 9], ⟨36, true, (403493/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 3,1, true⟩, [15, 19, 21, 5, 56, 63, 76], ⟨136, true, (109491/250000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 3,7, true⟩, [16, 20, 22, 6, 10, 37], ⟨367, true, (23323/100000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 4,5, true⟩, [17, 21, 23, 7, 17], ⟨456, false, (15547/125000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 5,8, false⟩, [18, 22, 24, 8, 78, 16], ⟨568, false, (45151/250000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 1,7, false⟩, [19, 23, 25, 9, 48, 18], ⟨167, true, (5933/50000)⟩⟩]
def state65 : List Endpoint := [⟨167, true, (5933/50000)⟩, ⟨568, false, (45151/250000)⟩, ⟨456, false, (15547/125000)⟩, ⟨367, true, (23323/100000)⟩, ⟨136, true, (109491/250000)⟩, ⟨36, true, (403493/1000000)⟩, ⟨156, false, (259837/1000000)⟩, ⟨168, false, (43131/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨167, true, (5933/50000)⟩, ⟨568, false, (45151/250000)⟩, ⟨456, false, (15547/125000)⟩, ⟨367, true, (23323/100000)⟩, ⟨136, true, (109491/250000)⟩, ⟨36, true, (403493/1000000)⟩, ⟨156, false, (259837/1000000)⟩, ⟨168, false, (43131/125000)⟩, ⟨167, false, (74319/500000)⟩, ⟨156, true, (210681/1000000)⟩, ⟨456, true, (21057/200000)⟩, ⟨367, false, (269933/1000000)⟩, ⟨378, true, (243793/1000000)⟩, ⟨468, true, (114021/1000000)⟩, ⟨179, true, (81899/500000)⟩, ⟨457, false, (350207/1000000)⟩, ⟨357, false, (474341/1000000)⟩, ⟨347, false, (192553/500000)⟩, ⟨17, true, (194227/1000000)⟩, ⟨567, true, (6963/62500)⟩, ⟨67, true, (2573/20000)⟩, ⟨467, true, (114423/1000000)⟩, ⟨345, false, (3603/12500)⟩, ⟨135, false, (203197/250000)⟩, ⟨134, false, (311589/500000)⟩, ⟨13, true, (28871/62500)⟩, ⟨368, true, (6323/31250)⟩, ⟨237, true, (236681/1000000)⟩, ⟨479, true, (178373/500000)⟩, ⟨149, true, (385599/1000000)⟩, ⟨789, false, (446687/1000000)⟩, ⟨78, false, (87381/200000)⟩, ⟨379, true, (220241/1000000)⟩, ⟨579, true, (41097/250000)⟩, ⟨147, true, (9067/62500)⟩, ⟨345, true, (46803/250000)⟩, ⟨257, true, (227457/1000000)⟩, ⟨56, true, (136797/1000000)⟩, ⟨47, true, (268969/1000000)⟩, ⟨134, true, (270939/500000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 42, 43, 47, 48, 49, 50, 51, 54, 59, 61, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,5,7), 6, 1,9, true⟩, [15, 19, 21, 10, 29, 43, 14], ⟨169, true, (103683/500000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 7,9, true⟩, [16, 20, 22, 11, 29, 34], ⟨679, true, (83599/500000)⟩⟩, ⟨.polynomial 56, [7, 39, 50], ⟨35, true, (63329/100000)⟩⟩, ⟨.polynomial 58, [41, 21, 37], ⟨14, true, (152067/250000)⟩⟩, ⟨.polynomial 124, [44, 54, 18], ⟨127, false, (235853/1000000)⟩⟩, ⟨.polynomial 148, [53, 9, 14], ⟨135, true, (148329/200000)⟩⟩, ⟨.polynomial 149, [54, 9, 25], ⟨357, true, (218819/500000)⟩⟩, ⟨.polynomial 106, [54, 10, 7], ⟨136, true, (44489/100000)⟩⟩]
def state66 : List Endpoint := [⟨136, true, (44489/100000)⟩, ⟨357, true, (218819/500000)⟩, ⟨135, true, (148329/200000)⟩, ⟨127, false, (235853/1000000)⟩, ⟨14, true, (152067/250000)⟩, ⟨35, true, (63329/100000)⟩, ⟨679, true, (83599/500000)⟩, ⟨169, true, (103683/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 65, [55, 20, 50], ⟨138, true, (429793/1000000)⟩⟩, ⟨.polynomial 107, [56, 41, 23], ⟨139, true, (477039/1000000)⟩⟩, ⟨.polynomial 66, [20, 55, 19], ⟨145, true, (204483/500000)⟩⟩, ⟨.polynomial 67, [21, 32, 30], ⟨457, true, (82779/250000)⟩⟩, ⟨.polynomial 68, [57, 56, 11], ⟨149, true, (196683/500000)⟩⟩, ⟨.polynomial 69, [34, 57, 11], ⟨479, true, (374621/1000000)⟩⟩, ⟨.polynomial 150, [20, 15, 21], ⟨158, false, (785489/1000000)⟩⟩, ⟨.polynomial 109, [12, 62, 40, 8, 38], ⟨37, true, (160593/500000)⟩⟩]
def state67 : List Endpoint := [⟨37, true, (160593/500000)⟩, ⟨158, false, (785489/1000000)⟩, ⟨479, true, (374621/1000000)⟩, ⟨149, true, (196683/500000)⟩, ⟨457, true, (82779/250000)⟩, ⟨145, true, (204483/500000)⟩, ⟨139, true, (477039/1000000)⟩, ⟨138, true, (429793/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 151, [51, 63, 55, 9, 39], ⟨347, true, (31319/100000)⟩⟩, ⟨.polynomial 6, [52, 8, 66, 11, 41], ⟨358, true, (47959/200000)⟩⟩, ⟨.polynomial 152, [11, 9, 0, 65, 41], ⟨378, true, (51771/200000)⟩⟩, ⟨.polynomial 10, [58, 65, 68, 8, 41], ⟨148, true, (306787/1000000)⟩⟩, ⟨.polynomial 11, [3, 66, 69, 8, 42], ⟨478, true, (207883/1000000)⟩⟩, ⟨.polynomial 72, [15, 67, 3, 10, 6], ⟨345, true, (106329/500000)⟩⟩, ⟨.polynomial 138, [0, 41, 70, 10, 24], ⟨357, true, (438071/1000000)⟩⟩, ⟨.polynomial 111, [48, 57, 19, 70, 47], ⟨17, true, (19831/100000)⟩⟩]
def state68 : List Endpoint := [⟨17, true, (19831/100000)⟩, ⟨357, true, (438071/1000000)⟩, ⟨345, true, (106329/500000)⟩, ⟨478, true, (207883/1000000)⟩, ⟨148, true, (306787/1000000)⟩, ⟨378, true, (51771/200000)⟩, ⟨358, true, (47959/200000)⟩, ⟨347, true, (31319/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨17, true, (19831/100000)⟩, ⟨357, true, (438071/1000000)⟩, ⟨478, true, (207883/1000000)⟩, ⟨148, true, (306787/1000000)⟩, ⟨378, true, (51771/200000)⟩, ⟨347, true, (31319/100000)⟩, ⟨37, true, (160593/500000)⟩, ⟨479, true, (374621/1000000)⟩, ⟨149, true, (196683/500000)⟩, ⟨457, true, (82779/250000)⟩, ⟨139, true, (477039/1000000)⟩, ⟨138, true, (429793/1000000)⟩, ⟨136, true, (44489/100000)⟩, ⟨127, false, (235853/1000000)⟩, ⟨14, true, (152067/250000)⟩, ⟨456, false, (15547/125000)⟩, ⟨168, false, (43131/125000)⟩, ⟨167, false, (74319/500000)⟩, ⟨367, false, (269933/1000000)⟩, ⟨468, true, (114021/1000000)⟩, ⟨457, false, (350207/1000000)⟩, ⟨357, false, (474341/1000000)⟩, ⟨347, false, (192553/500000)⟩, ⟨567, true, (6963/62500)⟩, ⟨67, true, (2573/20000)⟩, ⟨467, true, (114423/1000000)⟩, ⟨134, false, (311589/500000)⟩, ⟨13, true, (28871/62500)⟩, ⟨368, true, (6323/31250)⟩, ⟨237, true, (236681/1000000)⟩, ⟨789, false, (446687/1000000)⟩, ⟨78, false, (87381/200000)⟩, ⟨257, true, (227457/1000000)⟩, ⟨18, false, (74249/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 16, 19, 20, 26, 31, 32, 35, 37, 39, 40, 41, 43, 44, 45, 48, 49, 50, 51, 54, 55, 60, 65, 66, 69, 71, 72, 74, 75, 76] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 153, [33, 26, 27, 3, 14], ⟨138, false, (131927/250000)⟩⟩, ⟨.polynomial 154, [15, 35, 1, 4, 34], ⟨147, true, (158127/1000000)⟩⟩, ⟨.polynomial 155, [14, 5, 13, 37, 28], ⟨168, true, (283157/1000000)⟩⟩, ⟨.polynomial 77, [39, 11, 13, 1, 29], ⟨179, true, (179749/1000000)⟩⟩, ⟨.polynomial 156, [16, 38, 40, 1, 3], ⟨167, true, (64153/500000)⟩⟩, ⟨.polynomial 157, [23, 20, 42, 30, 28], ⟨346, false, (205837/1000000)⟩⟩, ⟨.polynomial 158, [18, 25, 34, 41, 0], ⟨168, true, (337859/1000000)⟩⟩, ⟨.polynomial 158, [1, 23, 35, 42, 26], ⟨136, false, (457867/1000000)⟩⟩]
def state69 : List Endpoint := [⟨136, false, (457867/1000000)⟩, ⟨168, true, (337859/1000000)⟩, ⟨346, false, (205837/1000000)⟩, ⟨167, true, (64153/500000)⟩, ⟨179, true, (179749/1000000)⟩, ⟨168, true, (283157/1000000)⟩, ⟨147, true, (158127/1000000)⟩, ⟨138, false, (131927/250000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 159, [45, 3, 20, 31, 26], ⟨156, true, (113911/500000)⟩⟩, ⟨.polynomial 160, [46, 2, 37, 0, 1], ⟨568, true, (169301/1000000)⟩⟩, ⟨.polynomial 161, [35, 0, 29, 33, 25], ⟨678, true, (51577/200000)⟩⟩, ⟨.polynomial 162, [17, 20, 51, 16, 32], ⟨47, true, (285609/1000000)⟩⟩, ⟨.polynomial 163, [18, 10, 0, 48, 34], ⟨17, true, (200853/1000000)⟩⟩, ⟨.polynomial 164, [19, 15, 1, 17, 44], ⟨347, true, (161019/500000)⟩⟩, ⟨.polynomial 165, [20, 3, 38, 18, 32], ⟨78, true, (21511/50000)⟩⟩, ⟨.polynomial 165, [21, 4, 39, 19, 46], ⟨367, true, (265803/1000000)⟩⟩]
def state70 : List Endpoint := [⟨367, true, (265803/1000000)⟩, ⟨78, true, (21511/50000)⟩, ⟨347, true, (161019/500000)⟩, ⟨17, true, (200853/1000000)⟩, ⟨47, true, (285609/1000000)⟩, ⟨678, true, (51577/200000)⟩, ⟨568, true, (169301/1000000)⟩, ⟨156, true, (113911/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 165, [47, 34, 40, 20, 5], ⟨37, false, (328183/1000000)⟩⟩, ⟨.polynomial 165, [48, 35, 23, 6, 21], ⟨67, false, (135621/1000000)⟩⟩, ⟨.polynomial 165, [49, 36, 24, 7, 42], ⟨378, false, (272881/1000000)⟩⟩, ⟨.polynomial 166, [2, 49, 58, 23, 4], ⟨379, false, (284789/1000000)⟩⟩, ⟨.polynomial 167, [2, 40, 60, 45, 43], ⟨47, false, (330803/1000000)⟩⟩, ⟨.polynomial 15, [61, 28, 60, 30, 0], ⟨579, true, (99203/500000)⟩⟩, ⟨.polynomial 168, [62, 11, 7, 45, 4], ⟨578, true, (530251/1000000)⟩⟩, ⟨.polynomial 169, [10, 12, 47, 57, 54], ⟨167, true, (72969/500000)⟩⟩]
def state71 : List Endpoint := [⟨167, true, (72969/500000)⟩, ⟨578, true, (530251/1000000)⟩, ⟨579, true, (99203/500000)⟩, ⟨47, false, (330803/1000000)⟩, ⟨379, false, (284789/1000000)⟩, ⟨378, false, (272881/1000000)⟩, ⟨67, false, (135621/1000000)⟩, ⟨37, false, (328183/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨167, true, (72969/500000)⟩, ⟨578, true, (530251/1000000)⟩, ⟨579, true, (99203/500000)⟩, ⟨379, false, (284789/1000000)⟩, ⟨378, false, (272881/1000000)⟩, ⟨367, true, (265803/1000000)⟩, ⟨347, true, (161019/500000)⟩, ⟨678, true, (51577/200000)⟩, ⟨179, true, (179749/1000000)⟩, ⟨357, true, (438071/1000000)⟩, ⟨478, true, (207883/1000000)⟩, ⟨378, true, (51771/200000)⟩, ⟨479, true, (374621/1000000)⟩, ⟨127, false, (235853/1000000)⟩, ⟨167, false, (74319/500000)⟩, ⟨367, false, (269933/1000000)⟩, ⟨457, false, (350207/1000000)⟩, ⟨357, false, (474341/1000000)⟩, ⟨567, true, (6963/62500)⟩, ⟨67, true, (2573/20000)⟩, ⟨467, true, (114423/1000000)⟩, ⟨237, true, (236681/1000000)⟩, ⟨78, false, (87381/200000)⟩, ⟨257, true, (227457/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 4, 5, 8, 10, 13, 20, 25, 26, 28, 31, 37, 41, 42, 44, 45, 47, 48, 49, 53, 55, 56, 58, 60, 62, 63] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 169, [22, 14, 19, 24, 7], ⟨17, false, (102713/500000)⟩⟩, ⟨.polynomial 170, [20, 9, 28, 1, 0], ⟨679, true, (89319/500000)⟩⟩, ⟨.polynomial 171, [23, 14, 28, 8, 5], ⟨247, true, (208251/500000)⟩⟩, ⟨.polynomial 172, [24, 4, 26, 14, 20], ⟨278, true, (77741/200000)⟩⟩, ⟨.polynomial 173, [25, 6, 30, 13, 7], ⟨257, true, (61589/200000)⟩⟩, ⟨.polynomial 174, [26, 29, 1, 30, 9], ⟨127, true, (13321/62500)⟩⟩, ⟨.polynomial 174, [19, 10, 27, 30, 31], ⟨278, false, (1423/3125)⟩⟩, ⟨.polynomial 175, [0, 22, 28, 14, 18], ⟨267, false, (119527/500000)⟩⟩]
def state72 : List Endpoint := [⟨267, false, (119527/500000)⟩, ⟨278, false, (1423/3125)⟩, ⟨127, true, (13321/62500)⟩, ⟨257, true, (61589/200000)⟩, ⟨278, true, (77741/200000)⟩, ⟨247, true, (208251/500000)⟩, ⟨679, true, (89319/500000)⟩, ⟨17, false, (102713/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 176, [29, 6, 34, 13, 11], ⟨267, true, (235261/1000000)⟩⟩, ⟨.polynomial 177, [1, 25, 4, 29, 27], ⟨247, false, (435179/1000000)⟩⟩, ⟨.polynomial 178, [0, 24, 4, 30, 1], ⟨147, false, (34257/200000)⟩⟩, ⟨.polynomial 179, [8, 35, 5, 21, 0], ⟨278, true, (484817/1000000)⟩⟩]
def state73 : List Endpoint := [⟨278, true, (484817/1000000)⟩, ⟨147, false, (34257/200000)⟩, ⟨247, false, (435179/1000000)⟩, ⟨267, true, (235261/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP hEPS hHQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  exact false_of_endpoints (index := areaIndex (2,7,8))
    (l := 0) (u := 5) (low := (484817/1000000)) (high := (1423/3125))
    hstate73 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRmpmmp.bounds_hold p hc  hEHP hAQS hBFP hBQS hCFP
  exact Stage0.excluded p hc hbox hEHP hAQS hBFP hBQS hCFP hEPS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmmpmp
