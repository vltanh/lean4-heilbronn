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

/-! The scalar contradiction of the EF/HA route Rmpmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmmpmm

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

def facts : List SFact := [Bracket.fact (8,9,6) false, Bracket.fact (9,3,6) true, Bracket.fact (5,0,7) false, Bracket.fact (4,1,7) true, Bracket.fact (5,7,2) true, Bracket.fact (6,8,1) false, Bracket.fact (6,8,5) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (7,0,8) true, Bracket.fact (6,0,9) false, Bracket.fact (6,0,5) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,6,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,9) false, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: Bracket.fact (4,6,9) false :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) false hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,6,9) false hEPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  have hf13 : SFact.Holds W (Bracket.fact (7,0,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,8)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,0,8)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,0,8) true
    change 0 < sarea (W 7) (W 0) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,0,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (3,7,9) false
    exact h
  let tb15 := (Bracket.fact (3,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb16 := (Bracket.fact (7,2,1) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,9)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,8,9) true) :: tb17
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
  have hf19 : SFact.Holds W (Bracket.fact (6,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,6,1)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,8,1) false
    exact h
  let tb20 := (Bracket.fact (6,8,1) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,7,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 5) (W 9) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 5) (p.vertex_edge_nonneg 1 6)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 5 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,2)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (9,7,2)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (5,7,2) true
    change 0 < sarea (W 5) (W 7) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (5,7,2) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 7) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 5 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (5,1,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (4,1,7) true
    change 0 < sarea (W 4) (W 1) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (4,1,7) true) :: tb21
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
  have hf24 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    apply Bracket.fact_intro (8,9,6) false
    change sarea (W 8) (W 9) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,6) true) :: tb24
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,6) true hp,ht24⟩
    have hl := p.domain.triangle_checked (t := (1,8,9)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 1 8 9 true
          [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((209717699/312500000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb25 := (Bracket.fact (8,9,6) false) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  exact ht25

def seeds : List Endpoint := [⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨489, false, (627663606321/1000000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨148, false, (339768398459/500000000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨134, false, (206418946893/250000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨258, false, (160165850331/200000000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨19, false, (1155982681/3125000000)⟩, ⟨59, false, (158919857513/250000000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨14, false, (74249/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨13, false, (63757542051/100000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨25, false, (319855130219/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨156, true, (93/1000)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (47371242827/200000000000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (212865540339/1000000000000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (72531755519/200000000000)⟩, ⟨249, true, (337836957729/1000000000000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (8201789249/31250000000)⟩, ⟨35, true, (279187/500000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (97256360289/1000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,8,9) false (627663606321/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((627663606321/1000000000000))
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
    cap_seed hs (4,1,8) true (339768398459/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((339768398459/500000000000))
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
    cap_seed hs (0,8,9) true (869731/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((869731/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (1155982681/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((1155982681/3125000000))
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
    cap_seed hs (0,5,8) false (869731/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((869731/1000000))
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
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,1,8) false (212865540339/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-212865540339/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,2,8) true (97256360289/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-97256360289/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [[(-1,[23, 49]), (1,[24, 39]), (-1,[29, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,7,9⟩
def clause : Clause := [[(-1,[45, 79]), (1,[47, 59]), (-1,[49, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(-1,[14, 469]), (1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(-1,[124, 469]), (1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(-1,[134, 469]), (1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [[(-1,[35, 158]), (-1,[15, 358]), (1,[58, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (1,[137, 158]), (-1,[138, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(-1,[145, 178]), (-1,[147, 158]), (1,[148, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(1,[47, 579]), (-1,[57, 479]), (-1,[79, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [[(-1,[238, 158]), (1,[258, 138]), (-1,[128, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 4 1 6 9
def clause : Clause := [[(-1,[146, 59]), (1,[169, 45]), (-1,[469, 15]), (-1,[149, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 1 6 7 8
def clause : Clause := [[(-1,[167, 58]), (1,[678, 15]), (-1,[178, 56]), (-1,[168, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (-1,[256, 134]), (1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 5 6 8
def clause : Clause := [[(-1,[256, 148]), (-1,[568, 124]), (1,[268, 145]), (-1,[258, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 2 4 1
def clause : Clause := [[(-1,[24, 167]), (-1,[124, 67]), (1,[14, 267]), (-1,[12, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(-1,[135, 689]), (1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(1,[125, 789]), (-1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (-1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (9,4,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,4)]), (-1,[(0,6,7)]), (-1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,1)]), (1,[(5,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,5,1) 6
def clause : Clause := [[(1,[145]), (-1,[456]), (-1,[156]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,5,7) 6
def clause : Clause := [[(1,[457]), (-1,[456]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,7,9) 6
def clause : Clause := [[(1,[479]), (-1,[467]), (-1,[679]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨0,2,3,6,9⟩
def clause : Clause := [[(-1,[23, 69]), (1,[26, 39]), (-1,[29, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [[(-1,[23, 359]), (1,[35, 239]), (-1,[39, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,1,6,8,9⟩
def clause : Clause := [[(-1,[146, 489]), (-1,[148, 469]), (1,[149, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,2,3,1,8⟩
def clause : Clause := [[(-1,[235, 158]), (-1,[125, 358]), (1,[258, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(1,[135, 568]), (-1,[356, 158]), (-1,[358, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,1,6,7,8⟩
def clause : Clause := [[(1,[156, 578]), (-1,[157, 568]), (-1,[158, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(1,[46, 169]), (-1,[16, 469]), (-1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨9,0,4,5,7⟩
def clause : Clause := [[(1,[49, 579]), (-1,[59, 479]), (-1,[79, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 9 3 5 1 8
def clause : Clause := [[(1,[135, 289]), (-1,[158, 239]), (-1,[138, 259]), (-1,[358, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (-1,[178, 249]), (1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 9 1 6 7 8
def clause : Clause := [[(-1,[167, 289]), (1,[678, 129]), (-1,[178, 269]), (-1,[168, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 5 2 1 6 8
def clause : Clause := [[(-1,[126, 358]), (-1,[168, 235]), (1,[268, 135]), (-1,[128, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 1 0 2 7 9
def clause : Clause := [[(1,[27, 139]), (-1,[279, 13]), (-1,[79, 123]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 5 1 3 6 8 9
def clause : Clause := [[(-1,[368, 159]), (-1,[689, 135]), (-1,[389, 156]), (1,[369, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 5 7 0 2 3 9
def clause : Clause := [[(-1,[23, 579]), (-1,[239, 57]), (1,[39, 257]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 1 8 3 4 5 7
def clause : Clause := [[(-1,[345, 178]), (-1,[457, 138]), (-1,[357, 148]), (1,[347, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (1,[35, 269]), (-1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(-1,[35, 689]), (-1,[358, 69]), (1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (-1,[135, 279]), (1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(-1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (4,1,9) 6
def clause : Clause := [[(1,[149]), (-1,[146]), (-1,[169]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(1,[134, 179]), (-1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 8 0 3 5 9
def clause : Clause := [[(1,[35, 289]), (-1,[359, 28]), (-1,[59, 238]), (-1,[39, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (-1,[457, 18]), (-1,[57, 148]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(1,[134, 789]), (-1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 7 0 3 6 9
def clause : Clause := [[(-1,[36, 279]), (-1,[369, 27]), (-1,[69, 237]), (1,[39, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 3 5 0 2 4 9
def clause : Clause := [[(-1,[24, 359]), (1,[249, 35]), (-1,[49, 235]), (-1,[29, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 1 7 0 2 3 5
def clause : Clause := [[(-1,[23, 157]), (-1,[235, 17]), (1,[35, 127]), (-1,[25, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(1,[247, 189]), (-1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(-1,[235, 168]), (1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 0 9 3 4 1 8
def clause : Clause := [[(1,[134, 89]), (-1,[148, 39]), (-1,[138, 49]), (-1,[348, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 4 9 0 2 3 5
def clause : Clause := [[(-1,[23, 459]), (-1,[235, 49]), (1,[35, 249]), (-1,[25, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 2 7 0 3 4 9
def clause : Clause := [[(-1,[34, 279]), (-1,[349, 27]), (-1,[49, 237]), (1,[39, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [[(1,[134, 289]), (-1,[148, 239]), (-1,[138, 249]), (-1,[348, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 1 7 0 2 5 8
def clause : Clause := [[(-1,[25, 178]), (-1,[258, 17]), (1,[58, 127]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨5,3,4,7,8⟩
def clause : Clause := [[(1,[345, 578]), (-1,[357, 458]), (-1,[358, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 4 6 2 5 1 8
def clause : Clause := [[(-1,[125, 468]), (1,[158, 246]), (-1,[128, 456]), (-1,[258, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 4 9 0 2 5 8
def clause : Clause := [[(-1,[25, 489]), (-1,[258, 49]), (1,[58, 249]), (-1,[28, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [[(-1,[134, 567]), (-1,[147, 356]), (-1,[137, 456]), (1,[347, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(-1,[25, 689]), (-1,[258, 69]), (1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C160

namespace C161
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(1,[346, 169]), (-1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [[(1,[35, 128]), (-1,[135, 28]), (-1,[15, 238]), (-1,[13, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 4 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,4,3) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 0) (W 4) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 8) (W 5) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    signed_clause hs C160.terms (by
      have h := p.upper_area.2
      norm_num [C160.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 72, 41], ⟨47, false, (367/800)⟩⟩, ⟨.polynomial 1, [8, 57, 41], ⟨136, false, (672699/1000000)⟩⟩, ⟨.polynomial 2, [94, 83, 90, 89, 26], ⟨24, true, (182821/1000000)⟩⟩, ⟨.polynomial 3, [95, 83, 94, 89, 31], ⟨13, true, (15217/125000)⟩⟩, ⟨.polynomial 4, [96, 82, 92, 90, 28], ⟨25, true, (223881/1000000)⟩⟩, ⟨.polynomial 5, [88, 77, 86, 84, 23], ⟨47, true, (2847/20000)⟩⟩, ⟨.polynomial 6, [98, 63, 2, 77, 32], ⟨123, true, (22943/200000)⟩⟩, ⟨.polynomial 7, [0, 61, 77, 64, 22], ⟨138, true, (21087/200000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (21087/200000)⟩, ⟨123, true, (22943/200000)⟩, ⟨47, true, (2847/20000)⟩, ⟨25, true, (223881/1000000)⟩, ⟨13, true, (15217/125000)⟩, ⟨24, true, (182821/1000000)⟩, ⟨136, false, (672699/1000000)⟩, ⟨47, false, (367/800)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 0, 67, 65, 16], ⟨358, true, (24053/250000)⟩⟩, ⟨.polynomial 9, [91, 51, 90, 56, 12], ⟨46, true, (34861/200000)⟩⟩, ⟨.polynomial 10, [79, 52, 78, 57, 13], ⟨246, true, (73687/500000)⟩⟩, ⟨.polynomial 11, [72, 53, 69, 58, 14], ⟨346, true, (8141/62500)⟩⟩, ⟨.polynomial 12, [7, 68, 98, 78, 27], ⟨56, true, (50993/500000)⟩⟩, ⟨.polynomial 13, [99, 52, 93, 4, 20], ⟨58, true, (482537/1000000)⟩⟩, ⟨.polynomial 14, [81, 70, 80, 71, 29], ⟨156, true, (137761/1000000)⟩⟩, ⟨.polynomial 15, [84, 46, 79, 61, 19], ⟨127, true, (23871/250000)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (23871/250000)⟩, ⟨156, true, (137761/1000000)⟩, ⟨58, true, (482537/1000000)⟩, ⟨56, true, (50993/500000)⟩, ⟨346, true, (8141/62500)⟩, ⟨246, true, (73687/500000)⟩, ⟨46, true, (34861/200000)⟩, ⟨358, true, (24053/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 49, 69, 1, 14], ⟨157, true, (11499/100000)⟩⟩, ⟨.polynomial 17, [74, 48, 9, 0, 18], ⟨137, true, (94207/1000000)⟩⟩, ⟨.polynomial 18, [70, 49, 64, 57, 22], ⟨157, true, (66581/500000)⟩⟩, ⟨.polynomial 19, [98, 60, 91, 69, 18], ⟨579, true, (707/6250)⟩⟩, ⟨.polynomial 20, [90, 59, 84, 11, 30], ⟨138, true, (106167/1000000)⟩⟩, ⟨.polynomial 21, [80, 60, 0, 70, 25], ⟨358, true, (109509/1000000)⟩⟩, ⟨.polynomial 22, [69, 100, 64, 102, 66, 9, 45], ⟨169, true, (58223/500000)⟩⟩, ⟨.polynomial 23, [69, 9, 54, 106, 68, 102, 43], ⟨478, true, (75889/500000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (75889/500000)⟩, ⟨169, true, (58223/500000)⟩, ⟨358, true, (109509/1000000)⟩, ⟨138, true, (106167/1000000)⟩, ⟨579, true, (707/6250)⟩, ⟨157, true, (66581/500000)⟩, ⟨137, true, (94207/1000000)⟩, ⟨157, true, (11499/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [57, 10, 55, 11, 56, 103, 44], ⟨678, true, (125957/1000000)⟩⟩, ⟨.polynomial 25, [96, 72, 81, 94, 91, 86, 30], ⟨236, true, (102113/500000)⟩⟩, ⟨.polynomial 26, [92, 71, 62, 95, 91, 73, 31], ⟨268, true, (175729/1000000)⟩⟩, ⟨.polynomial 27, [83, 73, 64, 88, 82, 74, 32], ⟨367, true, (69099/500000)⟩⟩, ⟨.polynomial 28, [25, 63, 109, 94, 116, 79, 40], ⟨56, true, (123769/1000000)⟩⟩, ⟨.polynomial 29, [26, 9, 97, 108, 117, 79, 50], ⟨257, true, (156413/1000000)⟩⟩, ⟨.polynomial 30, [27, 63, 99, 104, 121, 73, 52], ⟨267, true, (47637/500000)⟩⟩, ⟨.polynomial 31, [88, 60, 10, 66, 9, 8, 32], ⟨369, true, (107111/1000000)⟩⟩]
def state3 : List Endpoint := [⟨369, true, (107111/1000000)⟩, ⟨267, true, (47637/500000)⟩, ⟨257, true, (156413/1000000)⟩, ⟨56, true, (123769/1000000)⟩, ⟨367, true, (69099/500000)⟩, ⟨268, true, (175729/1000000)⟩, ⟨236, true, (102113/500000)⟩, ⟨678, true, (125957/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [124, 12, 103, 104, 118, 95, 60], ⟨379, true, (138181/1000000)⟩⟩, ⟨.polynomial 33, [72, 96, 97, 13, 98, 63, 44], ⟨789, true, (887/6250)⟩⟩, ⟨.polynomial 34, [24, 5, 85], ⟨45, true, (195537/500000)⟩⟩, ⟨.polynomial 35, [29, 111, 81], ⟨14, true, (6567/20000)⟩⟩, ⟨.polynomial 36, [26, 57, 78], ⟨69, false, (112689/200000)⟩⟩, ⟨.polynomial 37, [116, 113, 18], ⟨15, true, (159581/500000)⟩⟩, ⟨.polynomial 38, [117, 110, 18], ⟨59, true, (3739/12500)⟩⟩, ⟨.polynomial 39, [13, 105, 95], ⟨235, true, (195113/500000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (195113/500000)⟩, ⟨59, true, (3739/12500)⟩, ⟨15, true, (159581/500000)⟩, ⟨69, false, (112689/200000)⟩, ⟨14, true, (6567/20000)⟩, ⟨45, true, (195537/500000)⟩, ⟨789, true, (887/6250)⟩, ⟨379, true, (138181/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨235, true, (195113/500000)⟩, ⟨59, true, (3739/12500)⟩, ⟨15, true, (159581/500000)⟩, ⟨69, false, (112689/200000)⟩, ⟨14, true, (6567/20000)⟩, ⟨45, true, (195537/500000)⟩, ⟨789, true, (887/6250)⟩, ⟨379, true, (138181/1000000)⟩, ⟨369, true, (107111/1000000)⟩, ⟨267, true, (47637/500000)⟩, ⟨257, true, (156413/1000000)⟩, ⟨56, true, (123769/1000000)⟩, ⟨367, true, (69099/500000)⟩, ⟨268, true, (175729/1000000)⟩, ⟨236, true, (102113/500000)⟩, ⟨678, true, (125957/1000000)⟩, ⟨478, true, (75889/500000)⟩, ⟨358, true, (109509/1000000)⟩, ⟨138, true, (106167/1000000)⟩, ⟨157, true, (66581/500000)⟩, ⟨137, true, (94207/1000000)⟩, ⟨127, true, (23871/250000)⟩, ⟨156, true, (137761/1000000)⟩, ⟨346, true, (8141/62500)⟩, ⟨246, true, (73687/500000)⟩, ⟨46, true, (34861/200000)⟩, ⟨47, true, (2847/20000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨489, false, (627663606321/1000000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨148, false, (339768398459/500000000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨19, false, (1155982681/3125000000)⟩, ⟨59, false, (158919857513/250000000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨14, false, (74249/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨13, false, (63757542051/100000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (47371242827/200000000000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (8201789249/31250000000)⟩, ⟨35, true, (279187/500000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (97256360289/1000000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 28, 29, 30, 34, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 78, 79, 81, 82, 83, 86, 87, 88, 89, 91, 96, 97, 99, 100, 101, 102, 103, 106, 109, 110, 112, 113, 114, 115, 116, 117, 119, 121, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [10, 21, 19], ⟨125, true, (385059/1000000)⟩⟩, ⟨.polynomial 41, [78, 14, 60], ⟨258, true, (361729/1000000)⟩⟩, ⟨.polynomial 42, [23, 11, 58], ⟨126, true, (141879/500000)⟩⟩, ⟨.polynomial 43, [24, 79, 57], ⟨129, true, (70371/250000)⟩⟩, ⟨.polynomial 44, [27, 12, 67], ⟨349, true, (330367/1000000)⟩⟩, ⟨.polynomial 45, [75, 13, 63], ⟨359, true, (293111/1000000)⟩⟩, ⟨.polynomial 46, [26, 18, 62], ⟨136, true, (65081/200000)⟩⟩, ⟨.polynomial 47, [27, 14, 61], ⟨139, true, (81347/250000)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (81347/250000)⟩, ⟨136, true, (65081/200000)⟩, ⟨359, true, (293111/1000000)⟩, ⟨349, true, (330367/1000000)⟩, ⟨129, true, (70371/250000)⟩, ⟨126, true, (141879/500000)⟩, ⟨258, true, (361729/1000000)⟩, ⟨125, true, (385059/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [77, 74, 30], ⟨145, true, (323761/1000000)⟩⟩, ⟨.polynomial 49, [74, 25, 64], ⟨148, true, (168889/500000)⟩⟩, ⟨.polynomial 50, [66, 65, 25], ⟨168, true, (311957/1000000)⟩⟩, ⟨.polynomial 51, [103, 14], ⟨26, true, (125333/1000000)⟩⟩, ⟨.polynomial 52, [12, 50], ⟨234, true, (66399/500000)⟩⟩, ⟨.polynomial 53, [0], ⟨123, true, (66399/500000)⟩⟩, ⟨.polynomial 54, [16], ⟨13, true, (159581/500000)⟩⟩, ⟨.polynomial 55, [6], ⟨134, false, (676239/1000000)⟩⟩]
def state6 : List Endpoint := [⟨134, false, (676239/1000000)⟩, ⟨13, true, (159581/500000)⟩, ⟨123, true, (66399/500000)⟩, ⟨234, true, (66399/500000)⟩, ⟨26, true, (125333/1000000)⟩, ⟨168, true, (311957/1000000)⟩, ⟨148, true, (168889/500000)⟩, ⟨145, true, (323761/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [67, 86, 27, 105, 66, 61], ⟨16, false, (142131/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [64, 82, 101, 43, 18, 84, 77], ⟨579, true, (118817/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [64, 81, 99, 43, 3, 2, 51], ⟨136, false, (17603/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 38, 103, 105, 7, 96, 16], ⟨267, true, (127577/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 0,4, false⟩, [63, 2, 100, 106, 25, 107], ⟨47, true, (79373/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [4, 77, 103, 105, 22, 81, 79], ⟨579, true, (126717/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [62, 92, 99, 36, 21, 93], ⟨156, true, (140681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 1,9, true⟩, [63, 93, 100, 37, 19, 15, 83], ⟨169, true, (14787/100000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (14787/100000)⟩, ⟨156, true, (140681/1000000)⟩, ⟨579, true, (126717/1000000)⟩, ⟨47, true, (79373/500000)⟩, ⟨267, true, (127577/1000000)⟩, ⟨136, false, (17603/31250)⟩, ⟨579, true, (118817/1000000)⟩, ⟨16, false, (142131/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [62, 93, 101, 48, 118, 3, 110], ⟨67, true, (5103/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [63, 94, 102, 49, 117, 112, 26], ⟨69, true, (340583/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [64, 95, 103, 50, 102, 88, 4], ⟨679, true, (62997/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [62, 81, 103, 48, 27, 98, 21], ⟨357, true, (387121/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [63, 82, 104, 49, 42, 21, 36], ⟨367, true, (41663/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [64, 83, 105, 50, 106, 6, 87], ⟨567, true, (51/500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [65, 84, 106, 51, 28, 91, 87], ⟨578, true, (186479/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [66, 85, 107, 52, 44, 20, 84], ⟨678, true, (2999/20000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (2999/20000)⟩, ⟨578, true, (186479/500000)⟩, ⟨567, true, (51/500)⟩, ⟨367, true, (41663/250000)⟩, ⟨357, true, (387121/1000000)⟩, ⟨679, true, (62997/500000)⟩, ⟨69, true, (340583/1000000)⟩, ⟨67, true, (5103/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨678, true, (2999/20000)⟩, ⟨578, true, (186479/500000)⟩, ⟨567, true, (51/500)⟩, ⟨367, true, (41663/250000)⟩, ⟨357, true, (387121/1000000)⟩, ⟨679, true, (62997/500000)⟩, ⟨69, true, (340583/1000000)⟩, ⟨67, true, (5103/50000)⟩, ⟨169, true, (14787/100000)⟩, ⟨156, true, (140681/1000000)⟩, ⟨579, true, (126717/1000000)⟩, ⟨267, true, (127577/1000000)⟩, ⟨136, false, (17603/31250)⟩, ⟨134, false, (676239/1000000)⟩, ⟨13, true, (159581/500000)⟩, ⟨123, true, (66399/500000)⟩, ⟨168, true, (311957/1000000)⟩, ⟨148, true, (168889/500000)⟩, ⟨145, true, (323761/1000000)⟩, ⟨136, true, (65081/200000)⟩, ⟨359, true, (293111/1000000)⟩, ⟨349, true, (330367/1000000)⟩, ⟨129, true, (70371/250000)⟩, ⟨235, true, (195113/500000)⟩, ⟨14, true, (6567/20000)⟩, ⟨789, true, (887/6250)⟩, ⟨379, true, (138181/1000000)⟩, ⟨369, true, (107111/1000000)⟩, ⟨257, true, (156413/1000000)⟩, ⟨56, true, (123769/1000000)⟩, ⟨358, true, (109509/1000000)⟩, ⟨138, true, (106167/1000000)⟩, ⟨137, true, (94207/1000000)⟩, ⟨127, true, (23871/250000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨489, false, (627663606321/1000000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨148, false, (339768398459/500000000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨19, false, (1155982681/3125000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨14, false, (74249/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨29, false, (1482941297/3125000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (47371242827/200000000000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (279187/500000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (97256360289/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 21, 22, 23, 25, 26, 27, 28, 32, 36, 38, 39, 40, 42, 43, 49, 50, 52, 53, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 117, 118, 119, 120, 122, 123, 124, 125, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 67, 32, 75, 73, 18], ⟨157, true, (28109/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [42, 10, 20, 73, 75, 71, 18], ⟨468, true, (11951/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [43, 11, 21, 74, 32, 66], ⟨568, true, (93103/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 2, 35, 7, 77, 73, 20], ⟨478, true, (203351/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [16, 65, 7, 36, 18, 88], ⟨17, true, (49677/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [44, 14, 73, 76, 94, 93, 19], ⟨36, true, (6943/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,8, false⟩, [45, 15, 74, 77, 80, 36, 37], ⟨368, true, (49/500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [45, 67, 3, 74, 20, 81], ⟨347, false, (239207/500000)⟩⟩]
def state9 : List Endpoint := [⟨347, false, (239207/500000)⟩, ⟨368, true, (49/500)⟩, ⟨36, true, (6943/20000)⟩, ⟨17, true, (49677/500000)⟩, ⟨478, true, (203351/1000000)⟩, ⟨568, true, (93103/1000000)⟩, ⟨468, true, (11951/100000)⟩, ⟨157, true, (28109/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 5,8, false⟩, [46, 68, 4, 75, 78, 43], ⟨578, false, (578321/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [46, 17, 74, 77, 33, 95], ⟨46, true, (91573/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,1, false⟩, [47, 18, 75, 78, 63, 59], ⟨16, false, (108547/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [48, 19, 76, 79, 87, 32], ⟨346, true, (69729/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [49, 20, 77, 80, 25, 52], ⟨136, false, (276903/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [48, 29, 10, 22, 36, 28, 94], ⟨236, true, (21149/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [49, 74, 15, 13, 102, 28, 101], ⟨37, true, (249831/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,1, true⟩, [50, 75, 16, 14, 88, 46], ⟨137, true, (19529/200000)⟩⟩]
def state10 : List Endpoint := [⟨137, true, (19529/200000)⟩, ⟨37, true, (249831/1000000)⟩, ⟨236, true, (21149/100000)⟩, ⟨136, false, (276903/500000)⟩, ⟨346, true, (69729/500000)⟩, ⟨16, false, (108547/200000)⟩, ⟨46, true, (91573/500000)⟩, ⟨578, false, (578321/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 4,9, true⟩, [51, 76, 17, 15, 85, 53, 52], ⟨479, false, (123893/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 5,1, false⟩, [8, 17, 14, 19, 16, 81], ⟨156, true, (36257/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [52, 43, 77, 78, 110, 109, 108], ⟨27, true, (23873/200000)⟩⟩, ⟨.polynomial 56, [105, 76], ⟨249, true, (219401/500000)⟩⟩, ⟨.polynomial 57, [27, 86], ⟨49, true, (70191/100000)⟩⟩, ⟨.polynomial 58, [23, 82], ⟨135, true, (14037/20000)⟩⟩, ⟨.polynomial 59, [24, 83], ⟨158, true, (14037/20000)⟩⟩, ⟨.polynomial 60, [4, 105, 101], ⟨29, true, (61073/200000)⟩⟩]
def state11 : List Endpoint := [⟨29, true, (61073/200000)⟩, ⟨158, true, (14037/20000)⟩, ⟨135, true, (14037/20000)⟩, ⟨49, true, (70191/100000)⟩, ⟨249, true, (219401/500000)⟩, ⟨27, true, (23873/200000)⟩, ⟨156, true, (36257/250000)⟩, ⟨479, false, (123893/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [18, 53, 96], ⟨35, true, (563919/1000000)⟩⟩, ⟨.polynomial 62, [10, 107, 51], ⟨39, true, (120253/250000)⟩⟩, ⟨.polynomial 63, [16, 55, 97], ⟨45, true, (79983/200000)⟩⟩, ⟨.polynomial 64, [79, 33, 92], ⟨46, false, (397167/1000000)⟩⟩, ⟨.polynomial 65, [113, 110, 38], ⟨59, true, (312717/1000000)⟩⟩, ⟨.polynomial 66, [24, 36, 90], ⟨16, true, (147207/500000)⟩⟩, ⟨.polynomial 67, [16, 109, 102], ⟨235, true, (39749/100000)⟩⟩, ⟨.polynomial 68, [59, 64, 30], ⟨125, true, (196221/500000)⟩⟩]
def state12 : List Endpoint := [⟨125, true, (196221/500000)⟩, ⟨235, true, (39749/100000)⟩, ⟨16, true, (147207/500000)⟩, ⟨59, true, (312717/1000000)⟩, ⟨46, false, (397167/1000000)⟩, ⟨45, true, (79983/200000)⟩, ⟨39, true, (120253/250000)⟩, ⟨35, true, (563919/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨125, true, (196221/500000)⟩, ⟨235, true, (39749/100000)⟩, ⟨16, true, (147207/500000)⟩, ⟨59, true, (312717/1000000)⟩, ⟨46, false, (397167/1000000)⟩, ⟨45, true, (79983/200000)⟩, ⟨39, true, (120253/250000)⟩, ⟨35, true, (563919/1000000)⟩, ⟨29, true, (61073/200000)⟩, ⟨158, true, (14037/20000)⟩, ⟨135, true, (14037/20000)⟩, ⟨49, true, (70191/100000)⟩, ⟨249, true, (219401/500000)⟩, ⟨156, true, (36257/250000)⟩, ⟨479, false, (123893/250000)⟩, ⟨137, true, (19529/200000)⟩, ⟨37, true, (249831/1000000)⟩, ⟨136, false, (276903/500000)⟩, ⟨346, true, (69729/500000)⟩, ⟨16, false, (108547/200000)⟩, ⟨578, false, (578321/1000000)⟩, ⟨347, false, (239207/500000)⟩, ⟨368, true, (49/500)⟩, ⟨36, true, (6943/20000)⟩, ⟨478, true, (203351/1000000)⟩, ⟨468, true, (11951/100000)⟩, ⟨157, true, (28109/200000)⟩, ⟨678, true, (2999/20000)⟩, ⟨567, true, (51/500)⟩, ⟨367, true, (41663/250000)⟩, ⟨357, true, (387121/1000000)⟩, ⟨679, true, (62997/500000)⟩, ⟨69, true, (340583/1000000)⟩, ⟨67, true, (5103/50000)⟩, ⟨267, true, (127577/1000000)⟩, ⟨134, false, (676239/1000000)⟩, ⟨13, true, (159581/500000)⟩, ⟨359, true, (293111/1000000)⟩, ⟨129, true, (70371/250000)⟩, ⟨379, true, (138181/1000000)⟩, ⟨369, true, (107111/1000000)⟩, ⟨358, true, (109509/1000000)⟩, ⟨127, true, (23871/250000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨28, true, (97256360289/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39, 43, 45, 46, 52, 54, 58, 59, 62, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 109, 110, 111, 112, 113, 114, 115, 117, 119, 121, 123, 124, 125] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [42, 34, 65], ⟨126, true, (316061/1000000)⟩⟩, ⟨.polynomial 70, [19, 41, 69], ⟨349, true, (339569/1000000)⟩⟩, ⟨.polynomial 71, [17, 41, 65], ⟨139, true, (164413/500000)⟩⟩, ⟨.polynomial 72, [77, 74, 16], ⟨145, true, (82757/250000)⟩⟩, ⟨.polynomial 73, [78, 73, 32], ⟨457, true, (36/125)⟩⟩, ⟨.polynomial 74, [75, 29, 69], ⟨148, true, (389351/1000000)⟩⟩, ⟨.polynomial 75, [75, 74, 37], ⟨479, true, (155997/500000)⟩⟩, ⟨.polynomial 76, [32, 75, 69], ⟨489, true, (30551/100000)⟩⟩]
def state13 : List Endpoint := [⟨489, true, (30551/100000)⟩, ⟨479, true, (155997/500000)⟩, ⟨148, true, (389351/1000000)⟩, ⟨457, true, (36/125)⟩, ⟨145, true, (82757/250000)⟩, ⟨139, true, (164413/500000)⟩, ⟨349, true, (339569/1000000)⟩, ⟨126, true, (316061/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 77, [73, 72, 35], ⟨168, true, (6719/20000)⟩⟩, ⟨.polynomial 2, [99, 20, 17, 96, 69], ⟨24, true, (193489/1000000)⟩⟩, ⟨.polynomial 4, [100, 13, 18, 17, 70], ⟨25, true, (123983/500000)⟩⟩, ⟨.polynomial 78, [101, 43, 19, 34, 71], ⟨26, true, (169613/1000000)⟩⟩, ⟨.polynomial 6, [102, 22, 48, 13, 73], ⟨123, true, (27969/125000)⟩⟩, ⟨.polynomial 79, [103, 50, 19, 14, 74], ⟨239, true, (63601/250000)⟩⟩, ⟨.polynomial 7, [1, 55, 96, 24, 68], ⟨138, true, (125853/1000000)⟩⟩, ⟨.polynomial 8, [93, 0, 91, 25, 50], ⟨358, true, (122819/1000000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (122819/1000000)⟩, ⟨138, true, (125853/1000000)⟩, ⟨239, true, (63601/250000)⟩, ⟨123, true, (27969/125000)⟩, ⟨26, true, (169613/1000000)⟩, ⟨25, true, (123983/500000)⟩, ⟨24, true, (193489/1000000)⟩, ⟨168, true, (6719/20000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [92, 13, 14, 1, 51], ⟨389, true, (54209/500000)⟩⟩, ⟨.polynomial 10, [98, 85, 29, 88, 62], ⟨246, true, (165461/1000000)⟩⟩, ⟨.polynomial 11, [95, 86, 16, 89, 63], ⟨346, true, (70553/500000)⟩⟩, ⟨.polynomial 81, [90, 11, 13, 87, 64], ⟨468, true, (124479/1000000)⟩⟩, ⟨.polynomial 82, [9, 57, 23, 21, 81], ⟨259, true, (229397/1000000)⟩⟩, ⟨.polynomial 83, [22, 30, 21, 5, 69], ⟨258, true, (76203/200000)⟩⟩, ⟨.polynomial 84, [97, 31, 6, 35, 70], ⟨568, true, (19351/200000)⟩⟩, ⟨.polynomial 85, [49, 0, 32, 51, 43], ⟨156, true, (1473/10000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (1473/10000)⟩, ⟨568, true, (19351/200000)⟩, ⟨258, true, (76203/200000)⟩, ⟨259, true, (229397/1000000)⟩, ⟨468, true, (124479/1000000)⟩, ⟨346, true, (70553/500000)⟩, ⟨246, true, (165461/1000000)⟩, ⟨389, true, (54209/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 86, [60, 89, 26, 39, 41], ⟨17, true, (52753/500000)⟩⟩, ⟨.polynomial 87, [12, 95, 106, 40, 60], ⟨127, true, (100777/1000000)⟩⟩, ⟨.polynomial 88, [36, 96, 41, 22, 61], ⟨157, true, (451/3125)⟩⟩, ⟨.polynomial 17, [37, 91, 12, 0, 71], ⟨137, true, (4101/40000)⟩⟩, ⟨.polynomial 89, [30, 96, 60, 99, 32], ⟨169, true, (148689/1000000)⟩⟩, ⟨.polynomial 90, [1, 22, 68, 99, 50], ⟨179, true, (46861/500000)⟩⟩, ⟨.polynomial 91, [33, 23, 113, 102, 88], ⟨579, true, (63927/500000)⟩⟩, ⟨.polynomial 92, [31, 117, 40, 121, 9, 67, 92], ⟨128, true, (260131/1000000)⟩⟩]
def state16 : List Endpoint := [⟨128, true, (260131/1000000)⟩, ⟨579, true, (63927/500000)⟩, ⟨179, true, (46861/500000)⟩, ⟨169, true, (148689/1000000)⟩, ⟨137, true, (4101/40000)⟩, ⟨157, true, (451/3125)⟩, ⟨127, true, (100777/1000000)⟩, ⟨17, true, (52753/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 93, [104, 20, 35, 14, 43, 112, 91], ⟨269, true, (38491/200000)⟩⟩, ⟨.polynomial 94, [42, 19, 18, 12, 17, 71, 81], ⟨289, true, (35227/125000)⟩⟩, ⟨.polynomial 95, [104, 0, 98, 46, 28, 113, 83], ⟨478, true, (104767/500000)⟩⟩, ⟨.polynomial 96, [100, 1, 99, 2, 26, 114, 84], ⟨678, true, (152949/1000000)⟩⟩, ⟨.polynomial 97, [35, 20, 27, 37, 4, 111, 84], ⟨268, true, (228889/1000000)⟩⟩, ⟨.polynomial 98, [116, 73, 120, 24, 45, 9, 84], ⟨27, true, (61131/500000)⟩⟩, ⟨.polynomial 99, [43, 10, 33, 74, 123, 115, 86], ⟨47, true, (50831/250000)⟩⟩, ⟨.polynomial 25, [40, 110, 114, 120, 119, 116, 85], ⟨236, true, (224193/1000000)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (224193/1000000)⟩, ⟨47, true, (50831/250000)⟩, ⟨27, true, (61131/500000)⟩, ⟨268, true, (228889/1000000)⟩, ⟨678, true, (152949/1000000)⟩, ⟨478, true, (104767/500000)⟩, ⟨289, true, (35227/125000)⟩, ⟨269, true, (38491/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨236, true, (224193/1000000)⟩, ⟨47, true, (50831/250000)⟩, ⟨27, true, (61131/500000)⟩, ⟨268, true, (228889/1000000)⟩, ⟨678, true, (152949/1000000)⟩, ⟨478, true, (104767/500000)⟩, ⟨579, true, (63927/500000)⟩, ⟨179, true, (46861/500000)⟩, ⟨169, true, (148689/1000000)⟩, ⟨137, true, (4101/40000)⟩, ⟨157, true, (451/3125)⟩, ⟨127, true, (100777/1000000)⟩, ⟨17, true, (52753/500000)⟩, ⟨156, true, (1473/10000)⟩, ⟨568, true, (19351/200000)⟩, ⟨468, true, (124479/1000000)⟩, ⟨346, true, (70553/500000)⟩, ⟨246, true, (165461/1000000)⟩, ⟨389, true, (54209/500000)⟩, ⟨358, true, (122819/1000000)⟩, ⟨138, true, (125853/1000000)⟩, ⟨239, true, (63601/250000)⟩, ⟨123, true, (27969/125000)⟩, ⟨26, true, (169613/1000000)⟩, ⟨25, true, (123983/500000)⟩, ⟨24, true, (193489/1000000)⟩, ⟨479, true, (155997/500000)⟩, ⟨148, true, (389351/1000000)⟩, ⟨457, true, (36/125)⟩, ⟨235, true, (39749/100000)⟩, ⟨35, true, (563919/1000000)⟩, ⟨29, true, (61073/200000)⟩, ⟨158, true, (14037/20000)⟩, ⟨135, true, (14037/20000)⟩, ⟨49, true, (70191/100000)⟩, ⟨479, false, (123893/250000)⟩, ⟨37, true, (249831/1000000)⟩, ⟨136, false, (276903/500000)⟩, ⟨16, false, (108547/200000)⟩, ⟨368, true, (49/500)⟩, ⟨36, true, (6943/20000)⟩, ⟨367, true, (41663/250000)⟩, ⟨357, true, (387121/1000000)⟩, ⟨69, true, (340583/1000000)⟩, ⟨67, true, (5103/50000)⟩, ⟨267, true, (127577/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨15, false, (63757542051/100000000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨28, true, (97256360289/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 41, 47, 48, 49, 50, 51, 54, 56, 57, 59, 62, 63, 69, 70, 72, 73, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 100, [39, 68, 64, 33, 18, 13, 47], ⟨369, true, (11103/100000)⟩⟩, ⟨.polynomial 28, [26, 68, 35, 82, 32, 76, 55], ⟨56, true, (64291/500000)⟩⟩, ⟨.polynomial 101, [93, 8, 23, 88, 33, 44, 64], ⟨257, true, (11839/62500)⟩⟩, ⟨.polynomial 102, [82, 68, 31, 23, 45, 30, 50], ⟨347, true, (245899/1000000)⟩⟩, ⟨.polynomial 103, [95, 71, 33, 47, 28, 3, 67], ⟨269, true, (199789/1000000)⟩⟩, ⟨.polynomial 104, [35, 69, 24, 48, 92, 72, 64], ⟨369, true, (118339/1000000)⟩⟩, ⟨.polynomial 105, [35, 13, 39, 86, 28, 12, 59], ⟨379, true, (162439/1000000)⟩⟩, ⟨.polynomial 106, [9, 91, 87], ⟨29, true, (154131/500000)⟩⟩]
def state18 : List Endpoint := [⟨29, true, (154131/500000)⟩, ⟨379, true, (162439/1000000)⟩, ⟨369, true, (118339/1000000)⟩, ⟨269, true, (199789/1000000)⟩, ⟨347, true, (245899/1000000)⟩, ⟨257, true, (11839/62500)⟩, ⟨56, true, (64291/500000)⟩, ⟨369, true, (11103/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 107, [48, 6, 84], ⟨35, true, (142183/250000)⟩⟩, ⟨.polynomial 35, [10, 21, 80], ⟨14, true, (40183/100000)⟩⟩, ⟨.polynomial 108, [71, 94, 36], ⟨47, false, (106439/250000)⟩⟩, ⟨.polynomial 37, [97, 23, 21], ⟨15, true, (171413/500000)⟩⟩, ⟨.polynomial 38, [98, 96, 18], ⟨59, true, (156927/500000)⟩⟩, ⟨.polynomial 109, [25, 57, 79], ⟨16, true, (150283/500000)⟩⟩, ⟨.polynomial 39, [14, 95, 90], ⟨235, true, (410193/1000000)⟩⟩, ⟨.polynomial 110, [32, 10, 84], ⟨249, true, (1833/4000)⟩⟩]
def state19 : List Endpoint := [⟨249, true, (1833/4000)⟩, ⟨235, true, (410193/1000000)⟩, ⟨16, true, (150283/500000)⟩, ⟨59, true, (156927/500000)⟩, ⟨15, true, (171413/500000)⟩, ⟨47, false, (106439/250000)⟩, ⟨14, true, (40183/100000)⟩, ⟨35, true, (142183/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 40, [13, 27, 26], ⟨125, true, (434521/1000000)⟩⟩, ⟨.polynomial 41, [98, 20, 31], ⟨258, true, (104661/250000)⟩⟩, ⟨.polynomial 42, [29, 63, 84], ⟨126, true, (160677/500000)⟩⟩, ⟨.polynomial 43, [30, 99, 26], ⟨129, true, (287499/1000000)⟩⟩, ⟨.polynomial 44, [36, 14, 89], ⟨349, true, (70489/200000)⟩⟩, ⟨.polynomial 45, [97, 15, 88], ⟨359, true, (304339/1000000)⟩⟩, ⟨.polynomial 46, [31, 63, 88], ⟨136, true, (362177/1000000)⟩⟩, ⟨.polynomial 47, [32, 16, 30], ⟨139, true, (179343/500000)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (179343/500000)⟩, ⟨136, true, (362177/1000000)⟩, ⟨359, true, (304339/1000000)⟩, ⟨349, true, (70489/200000)⟩, ⟨129, true, (287499/1000000)⟩, ⟨126, true, (160677/500000)⟩, ⟨258, true, (104661/250000)⟩, ⟨125, true, (434521/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 48, [99, 96, 37], ⟨145, true, (3333/10000)⟩⟩, ⟨.polynomial 111, [97, 94, 33], ⟨149, true, (334689/1000000)⟩⟩, ⟨.polynomial 49, [97, 31, 91], ⟨148, true, (197767/500000)⟩⟩, ⟨.polynomial 112, [42, 96, 91], ⟨489, true, (310479/1000000)⟩⟩, ⟨.polynomial 113, [42, 95, 92], ⟨589, true, (56551/200000)⟩⟩, ⟨.polynomial 50, [95, 94, 33], ⟨168, true, (338949/1000000)⟩⟩, ⟨.polynomial 54, [18], ⟨13, true, (171413/500000)⟩⟩, ⟨.polynomial 55, [6], ⟨134, false, (6667/10000)⟩⟩]
def state21 : List Endpoint := [⟨134, false, (6667/10000)⟩, ⟨13, true, (171413/500000)⟩, ⟨168, true, (338949/1000000)⟩, ⟨589, true, (56551/200000)⟩, ⟨489, true, (310479/1000000)⟩, ⟨148, true, (197767/500000)⟩, ⟨149, true, (334689/1000000)⟩, ⟨145, true, (3333/10000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [92, 42, 44, 118, 55, 113, 13], ⟨267, true, (2873/20000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 5,9, false⟩, [71, 99, 77, 45, 20, 101, 100], ⟨579, true, (32711/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [91, 110, 115, 34, 36, 70, 120], ⟨67, true, (117261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [92, 111, 116, 35, 18, 68], ⟨156, true, (148153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [91, 111, 117, 53, 28, 70, 23], ⟨69, true, (9097/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 1,9, true⟩, [92, 112, 118, 54, 17, 11, 105], ⟨169, true, (153109/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [93, 113, 119, 55, 118, 64, 4], ⟨679, true, (132457/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [92, 49, 50, 36, 122, 58, 59], ⟨378, true, (104431/1000000)⟩⟩]
def state22 : List Endpoint := [⟨378, true, (104431/1000000)⟩, ⟨679, true, (132457/1000000)⟩, ⟨169, true, (153109/1000000)⟩, ⟨69, true, (9097/25000)⟩, ⟨156, true, (148153/1000000)⟩, ⟨67, true, (117261/1000000)⟩, ⟨579, true, (32711/250000)⟩, ⟨267, true, (2873/20000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨378, true, (104431/1000000)⟩, ⟨679, true, (132457/1000000)⟩, ⟨169, true, (153109/1000000)⟩, ⟨69, true, (9097/25000)⟩, ⟨156, true, (148153/1000000)⟩, ⟨67, true, (117261/1000000)⟩, ⟨579, true, (32711/250000)⟩, ⟨267, true, (2873/20000)⟩, ⟨134, false, (6667/10000)⟩, ⟨13, true, (171413/500000)⟩, ⟨168, true, (338949/1000000)⟩, ⟨589, true, (56551/200000)⟩, ⟨489, true, (310479/1000000)⟩, ⟨148, true, (197767/500000)⟩, ⟨149, true, (334689/1000000)⟩, ⟨145, true, (3333/10000)⟩, ⟨139, true, (179343/500000)⟩, ⟨136, true, (362177/1000000)⟩, ⟨359, true, (304339/1000000)⟩, ⟨349, true, (70489/200000)⟩, ⟨258, true, (104661/250000)⟩, ⟨249, true, (1833/4000)⟩, ⟨235, true, (410193/1000000)⟩, ⟨16, true, (150283/500000)⟩, ⟨47, false, (106439/250000)⟩, ⟨14, true, (40183/100000)⟩, ⟨35, true, (142183/250000)⟩, ⟨29, true, (154131/500000)⟩, ⟨379, true, (162439/1000000)⟩, ⟨369, true, (118339/1000000)⟩, ⟨269, true, (199789/1000000)⟩, ⟨347, true, (245899/1000000)⟩, ⟨257, true, (11839/62500)⟩, ⟨56, true, (64291/500000)⟩, ⟨236, true, (224193/1000000)⟩, ⟨268, true, (228889/1000000)⟩, ⟨179, true, (46861/500000)⟩, ⟨137, true, (4101/40000)⟩, ⟨127, true, (100777/1000000)⟩, ⟨358, true, (122819/1000000)⟩, ⟨138, true, (125853/1000000)⟩, ⟨123, true, (27969/125000)⟩, ⟨24, true, (193489/1000000)⟩, ⟨158, true, (14037/20000)⟩, ⟨135, true, (14037/20000)⟩, ⟨49, true, (70191/100000)⟩, ⟨479, false, (123893/250000)⟩, ⟨136, false, (276903/500000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨145, false, (137972162989/250000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨28, true, (97256360289/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 43, 47, 49, 51, 59, 60, 62, 65, 72, 73, 74, 75, 77, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [54, 36, 80, 38, 22, 44, 18], ⟨357, true, (99879/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [55, 37, 81, 39, 35, 18, 30], ⟨367, true, (184507/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [56, 38, 82, 40, 83, 6, 70], ⟨567, true, (103411/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [57, 39, 83, 41, 23, 46, 14], ⟨578, true, (387721/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [58, 40, 84, 42, 39, 14, 69], ⟨678, true, (1033/6250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [13, 76, 42, 36, 46, 87], ⟨127, true, (13221/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [14, 77, 43, 37, 50, 21], ⟨157, true, (149157/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [15, 78, 44, 38, 23, 21], ⟨179, true, (50751/500000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (50751/500000)⟩, ⟨157, true, (149157/1000000)⟩, ⟨127, true, (13221/125000)⟩, ⟨678, true, (1033/6250)⟩, ⟨578, true, (387721/1000000)⟩, ⟨567, true, (103411/1000000)⟩, ⟨367, true, (184507/1000000)⟩, ⟨357, true, (99879/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [61, 12, 25, 84, 47, 51], ⟨568, true, (48601/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 2, 46, 8, 86, 83, 22], ⟨478, true, (58439/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [57, 77, 8, 47, 19, 33], ⟨17, true, (113213/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [63, 3, 39, 48, 102, 101, 38], ⟨27, true, (125987/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [63, 16, 84, 87, 100, 38, 21], ⟨36, true, (352883/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [63, 15, 82, 85, 38, 58], ⟨46, true, (98863/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [64, 16, 83, 86, 96, 35], ⟨246, true, (33789/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [65, 17, 84, 87, 93, 34], ⟨346, true, (143413/1000000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (143413/1000000)⟩, ⟨246, true, (33789/200000)⟩, ⟨46, true, (98863/500000)⟩, ⟨36, true, (352883/1000000)⟩, ⟨27, true, (125987/1000000)⟩, ⟨17, true, (113213/1000000)⟩, ⟨478, true, (58439/250000)⟩, ⟨568, true, (48601/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [66, 18, 85, 88, 24, 68], ⟨136, false, (34281/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 4,8, true⟩, [67, 19, 86, 89, 30, 29], ⟨468, true, (31619/250000)⟩⟩, ⟨.barycentric ⟨(4,9,7), 6, 0,2, false⟩, [64, 19, 87, 88, 60, 6, 45], ⟨26, true, (35647/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [68, 29, 10, 23, 41, 60, 102], ⟨236, true, (240729/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [69, 86, 16, 13, 46, 29, 107], ⟨37, true, (266391/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,1, true⟩, [70, 87, 17, 14, 65, 61], ⟨137, true, (103273/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [71, 88, 18, 15, 71], ⟨578, false, (14291/25000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 5,1, false⟩, [0, 18, 14, 20, 16, 66], ⟨156, true, (152329/1000000)⟩⟩]
def state25 : List Endpoint := [⟨156, true, (152329/1000000)⟩, ⟨578, false, (14291/25000)⟩, ⟨137, true, (103273/1000000)⟩, ⟨37, true, (266391/1000000)⟩, ⟨236, true, (240729/1000000)⟩, ⟨26, true, (35647/200000)⟩, ⟨468, true, (31619/250000)⟩, ⟨136, false, (34281/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨156, true, (152329/1000000)⟩, ⟨578, false, (14291/25000)⟩, ⟨137, true, (103273/1000000)⟩, ⟨37, true, (266391/1000000)⟩, ⟨236, true, (240729/1000000)⟩, ⟨26, true, (35647/200000)⟩, ⟨468, true, (31619/250000)⟩, ⟨136, false, (34281/62500)⟩, ⟨346, true, (143413/1000000)⟩, ⟨246, true, (33789/200000)⟩, ⟨46, true, (98863/500000)⟩, ⟨36, true, (352883/1000000)⟩, ⟨27, true, (125987/1000000)⟩, ⟨17, true, (113213/1000000)⟩, ⟨478, true, (58439/250000)⟩, ⟨568, true, (48601/500000)⟩, ⟨179, true, (50751/500000)⟩, ⟨157, true, (149157/1000000)⟩, ⟨127, true, (13221/125000)⟩, ⟨678, true, (1033/6250)⟩, ⟨578, true, (387721/1000000)⟩, ⟨567, true, (103411/1000000)⟩, ⟨367, true, (184507/1000000)⟩, ⟨357, true, (99879/250000)⟩, ⟨378, true, (104431/1000000)⟩, ⟨679, true, (132457/1000000)⟩, ⟨169, true, (153109/1000000)⟩, ⟨69, true, (9097/25000)⟩, ⟨67, true, (117261/1000000)⟩, ⟨579, true, (32711/250000)⟩, ⟨267, true, (2873/20000)⟩, ⟨134, false, (6667/10000)⟩, ⟨13, true, (171413/500000)⟩, ⟨359, true, (304339/1000000)⟩, ⟨47, false, (106439/250000)⟩, ⟨379, true, (162439/1000000)⟩, ⟨369, true, (118339/1000000)⟩, ⟨269, true, (199789/1000000)⟩, ⟨257, true, (11839/62500)⟩, ⟨56, true, (64291/500000)⟩, ⟨268, true, (228889/1000000)⟩, ⟨358, true, (122819/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (112027837011/250000000000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨28, true, (97256360289/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 42, 48, 52, 53, 54, 56, 57, 59, 63, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 57, [28, 63], ⟨49, true, (717111/1000000)⟩⟩, ⟨.polynomial 58, [22, 61], ⟨135, true, (703261/1000000)⟩⟩, ⟨.polynomial 59, [23, 62], ⟨158, true, (703261/1000000)⟩⟩, ⟨.polynomial 60, [15, 80, 76], ⟨29, true, (311987/1000000)⟩⟩, ⟨.polynomial 61, [15, 43, 73], ⟨35, true, (114893/200000)⟩⟩, ⟨.polynomial 62, [8, 82, 40], ⟨39, true, (52183/100000)⟩⟩, ⟨.polynomial 63, [16, 45, 74], ⟨45, true, (104827/250000)⟩⟩, ⟨.polynomial 64, [62, 34, 69], ⟨46, false, (37387/100000)⟩⟩]
def state26 : List Endpoint := [⟨46, false, (37387/100000)⟩, ⟨45, true, (104827/250000)⟩, ⟨39, true, (52183/100000)⟩, ⟨35, true, (114893/200000)⟩, ⟨29, true, (311987/1000000)⟩, ⟨158, true, (703261/1000000)⟩, ⟨135, true, (703261/1000000)⟩, ⟨49, true, (717111/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 114, [87, 21, 25], ⟨15, true, (35537/100000)⟩⟩, ⟨.polynomial 65, [88, 86, 38], ⟨59, true, (79211/250000)⟩⟩, ⟨.polynomial 66, [23, 38, 70], ⟨16, true, (161737/500000)⟩⟩, ⟨.polynomial 67, [15, 85, 80], ⟨235, true, (426729/1000000)⟩⟩, ⟨.polynomial 115, [21, 49, 74], ⟨249, true, (230867/500000)⟩⟩, ⟨.polynomial 68, [51, 31, 30], ⟨125, true, (444349/1000000)⟩⟩, ⟨.polynomial 116, [88, 54, 29], ⟨258, true, (419091/1000000)⟩⟩, ⟨.polynomial 69, [33, 45, 75], ⟨126, true, (171209/500000)⟩⟩]
def state27 : List Endpoint := [⟨126, true, (171209/500000)⟩, ⟨258, true, (419091/1000000)⟩, ⟨125, true, (444349/1000000)⟩, ⟨249, true, (230867/500000)⟩, ⟨235, true, (426729/1000000)⟩, ⟨16, true, (161737/500000)⟩, ⟨59, true, (79211/250000)⟩, ⟨15, true, (35537/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 70, [24, 52, 78], ⟨349, true, (5543/15625)⟩⟩, ⟨.polynomial 71, [19, 52, 33], ⟨139, true, (183607/500000)⟩⟩, ⟨.polynomial 72, [86, 83, 18], ⟨145, true, (338329/1000000)⟩⟩, ⟨.polynomial 73, [87, 82, 40], ⟨457, true, (289411/1000000)⟩⟩, ⟨.polynomial 74, [84, 34, 79], ⟨148, true, (104939/250000)⟩⟩, ⟨.polynomial 117, [86, 83, 47], ⟨149, true, (339109/1000000)⟩⟩, ⟨.polynomial 75, [85, 84, 47], ⟨479, true, (318457/1000000)⟩⟩, ⟨.polynomial 76, [29, 85, 81], ⟨489, true, (78119/250000)⟩⟩]
def state28 : List Endpoint := [⟨489, true, (78119/250000)⟩, ⟨479, true, (318457/1000000)⟩, ⟨149, true, (339109/1000000)⟩, ⟨148, true, (104939/250000)⟩, ⟨457, true, (289411/1000000)⟩, ⟨145, true, (338329/1000000)⟩, ⟨139, true, (183607/500000)⟩, ⟨349, true, (5543/15625)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 77, [84, 83, 43], ⟨168, true, (4391/12500)⟩⟩, ⟨.polynomial 2, [108, 24, 21, 106, 81], ⟨24, true, (197683/1000000)⟩⟩, ⟨.polynomial 4, [109, 16, 22, 21, 82], ⟨25, true, (64273/250000)⟩⟩, ⟨.polynomial 6, [110, 25, 59, 15, 84], ⟨123, true, (61633/250000)⟩⟩, ⟨.polynomial 79, [111, 61, 22, 16, 85], ⟨239, true, (292283/1000000)⟩⟩, ⟨.polynomial 7, [1, 70, 105, 27, 81], ⟨138, true, (67067/500000)⟩⟩, ⟨.polynomial 8, [102, 0, 100, 28, 61], ⟨358, true, (1977/15625)⟩⟩, ⟨.polynomial 10, [106, 93, 18, 96, 75], ⟨246, true, (169569/1000000)⟩⟩]
def state29 : List Endpoint := [⟨246, true, (169569/1000000)⟩, ⟨358, true, (1977/15625)⟩, ⟨138, true, (67067/500000)⟩, ⟨239, true, (292283/1000000)⟩, ⟨123, true, (61633/250000)⟩, ⟨25, true, (64273/250000)⟩, ⟨24, true, (197683/1000000)⟩, ⟨168, true, (4391/12500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 11, [103, 94, 15, 97, 76], ⟨346, true, (71913/500000)⟩⟩, ⟨.polynomial 81, [98, 9, 12, 95, 77], ⟨468, true, (131173/1000000)⟩⟩, ⟨.polynomial 84, [103, 31, 3, 34, 80], ⟨568, true, (9861/100000)⟩⟩, ⟨.polynomial 85, [52, 0, 32, 56, 36], ⟨156, true, (152951/1000000)⟩⟩, ⟨.polynomial 118, [68, 33, 27, 6, 82], ⟨18, true, (8407/25000)⟩⟩, ⟨.polynomial 86, [69, 97, 26, 39, 44], ⟨17, true, (14879/125000)⟩⟩, ⟨.polynomial 87, [10, 102, 113, 40, 69], ⟨127, true, (10949/100000)⟩⟩, ⟨.polynomial 88, [37, 103, 41, 20, 70], ⟨157, true, (150507/1000000)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (150507/1000000)⟩, ⟨127, true, (10949/100000)⟩, ⟨17, true, (14879/125000)⟩, ⟨18, true, (8407/25000)⟩, ⟨156, true, (152951/1000000)⟩, ⟨568, true, (9861/100000)⟩, ⟨468, true, (131173/1000000)⟩, ⟨346, true, (71913/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 119, [42, 18, 22, 104, 71], ⟨179, true, (12969/125000)⟩⟩, ⟨.polynomial 17, [39, 100, 11, 1, 84], ⟨137, true, (4207/40000)⟩⟩, ⟨.polynomial 89, [31, 104, 69, 107, 34], ⟨169, true, (170979/1000000)⟩⟩, ⟨.polynomial 19, [122, 20, 120, 23, 77], ⟨579, true, (132779/1000000)⟩⟩, ⟨.polynomial 92, [30, 124, 41, 127, 29, 76, 101], ⟨128, true, (291607/1000000)⟩⟩, ⟨.polynomial 120, [78, 50, 35, 49, 39, 119, 102], ⟨269, true, (20851/100000)⟩⟩, ⟨.polynomial 121, [79, 128, 36, 122, 40, 31, 103], ⟨289, true, (64693/200000)⟩⟩, ⟨.polynomial 96, [107, 0, 106, 1, 22, 120, 94], ⟨678, true, (10421/62500)⟩⟩]
def state31 : List Endpoint := [⟨678, true, (10421/62500)⟩, ⟨289, true, (64693/200000)⟩, ⟨269, true, (20851/100000)⟩, ⟨128, true, (291607/1000000)⟩, ⟨579, true, (132779/1000000)⟩, ⟨169, true, (170979/1000000)⟩, ⟨137, true, (4207/40000)⟩, ⟨179, true, (12969/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨678, true, (10421/62500)⟩, ⟨128, true, (291607/1000000)⟩, ⟨579, true, (132779/1000000)⟩, ⟨169, true, (170979/1000000)⟩, ⟨137, true, (4207/40000)⟩, ⟨179, true, (12969/125000)⟩, ⟨157, true, (150507/1000000)⟩, ⟨127, true, (10949/100000)⟩, ⟨17, true, (14879/125000)⟩, ⟨18, true, (8407/25000)⟩, ⟨156, true, (152951/1000000)⟩, ⟨568, true, (9861/100000)⟩, ⟨468, true, (131173/1000000)⟩, ⟨346, true, (71913/500000)⟩, ⟨246, true, (169569/1000000)⟩, ⟨358, true, (1977/15625)⟩, ⟨138, true, (67067/500000)⟩, ⟨239, true, (292283/1000000)⟩, ⟨123, true, (61633/250000)⟩, ⟨25, true, (64273/250000)⟩, ⟨24, true, (197683/1000000)⟩, ⟨168, true, (4391/12500)⟩, ⟨479, true, (318457/1000000)⟩, ⟨148, true, (104939/250000)⟩, ⟨457, true, (289411/1000000)⟩, ⟨126, true, (171209/500000)⟩, ⟨235, true, (426729/1000000)⟩, ⟨15, true, (35537/100000)⟩, ⟨45, true, (104827/250000)⟩, ⟨35, true, (114893/200000)⟩, ⟨29, true, (311987/1000000)⟩, ⟨158, true, (703261/1000000)⟩, ⟨135, true, (703261/1000000)⟩, ⟨49, true, (717111/1000000)⟩, ⟨37, true, (266391/1000000)⟩, ⟨236, true, (240729/1000000)⟩, ⟨136, false, (34281/62500)⟩, ⟨36, true, (352883/1000000)⟩, ⟨578, true, (387721/1000000)⟩, ⟨367, true, (184507/1000000)⟩, ⟨357, true, (99879/250000)⟩, ⟨378, true, (104431/1000000)⟩, ⟨69, true, (9097/25000)⟩, ⟨67, true, (117261/1000000)⟩, ⟨134, false, (6667/10000)⟩, ⟨13, true, (171413/500000)⟩, ⟨369, true, (118339/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 32, 36, 39, 41, 43, 44, 45, 46, 47, 51, 52, 55, 59, 68, 70, 71, 72, 75, 76, 79, 80, 84, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 97, [25, 15, 21, 26, 1, 74, 51], ⟨268, true, (64151/250000)⟩⟩, ⟨.polynomial 98, [78, 46, 82, 19, 31, 5, 51], ⟨27, true, (130969/1000000)⟩⟩, ⟨.polynomial 28, [22, 68, 35, 80, 32, 75, 56], ⟨56, true, (16421/125000)⟩⟩, ⟨.polynomial 101, [89, 5, 20, 86, 33, 43, 64], ⟨257, true, (809/4000)⟩⟩, ⟨.polynomial 122, [32, 68, 28, 13, 87, 27, 52], ⟨47, true, (107739/500000)⟩⟩, ⟨.polynomial 102, [81, 69, 29, 21, 45, 28, 53], ⟨347, true, (1687/6250)⟩⟩, ⟨.polynomial 103, [92, 72, 32, 48, 25, 52, 68], ⟨269, true, (56583/250000)⟩⟩, ⟨.polynomial 104, [36, 70, 22, 49, 91, 73, 66], ⟨369, true, (31077/250000)⟩⟩]
def state32 : List Endpoint := [⟨369, true, (31077/250000)⟩, ⟨269, true, (56583/250000)⟩, ⟨347, true, (1687/6250)⟩, ⟨47, true, (107739/500000)⟩, ⟨257, true, (809/4000)⟩, ⟨56, true, (16421/125000)⟩, ⟨27, true, (130969/1000000)⟩, ⟨268, true, (64151/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 123, [37, 72, 35, 49, 53, 46, 59], ⟨78, true, (65057/250000)⟩⟩, ⟨.polynomial 105, [35, 14, 41, 86, 27, 11, 62], ⟨379, true, (17641/100000)⟩⟩, ⟨.polynomial 124, [33, 0, 26, 32, 85, 15, 54], ⟨789, true, (189611/1000000)⟩⟩, ⟨.polynomial 106, [9, 92, 88], ⟨29, true, (316969/1000000)⟩⟩, ⟨.polynomial 107, [49, 9, 86], ⟨35, true, (577251/1000000)⟩⟩, ⟨.polynomial 35, [8, 21, 82], ⟨14, true, (42751/100000)⟩⟩, ⟨.polynomial 108, [74, 95, 36], ⟨47, false, (419293/1000000)⟩⟩, ⟨.polynomial 37, [98, 23, 21], ⟨15, true, (362539/1000000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (362539/1000000)⟩, ⟨47, false, (419293/1000000)⟩, ⟨14, true, (42751/100000)⟩, ⟨35, true, (577251/1000000)⟩, ⟨29, true, (316969/1000000)⟩, ⟨789, true, (189611/1000000)⟩, ⟨379, true, (17641/100000)⟩, ⟨78, true, (65057/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 38, [99, 97, 18], ⟨59, true, (318779/1000000)⟩⟩, ⟨.polynomial 109, [25, 60, 82], ⟨16, true, (329293/1000000)⟩⟩, ⟨.polynomial 125, [9, 99, 7], ⟨89, true, (542839/1000000)⟩⟩, ⟨.polynomial 110, [33, 12, 86], ⟨249, true, (488901/1000000)⟩⟩, ⟨.polynomial 41, [98, 19, 31], ⟨258, true, (224107/500000)⟩⟩, ⟨.polynomial 126, [15, 25, 90], ⟨134, true, (93619/200000)⟩⟩, ⟨.polynomial 44, [35, 14, 89], ⟨349, true, (180567/500000)⟩⟩, ⟨.polynomial 45, [97, 15, 89], ⟨359, true, (77577/250000)⟩⟩]
def state34 : List Endpoint := [⟨359, true, (77577/250000)⟩, ⟨349, true, (180567/500000)⟩, ⟨134, true, (93619/200000)⟩, ⟨258, true, (224107/500000)⟩, ⟨249, true, (488901/1000000)⟩, ⟨89, true, (542839/1000000)⟩, ⟨16, true, (329293/1000000)⟩, ⟨59, true, (318779/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 46, [28, 63, 89], ⟨136, true, (191341/500000)⟩⟩, ⟨.polynomial 47, [29, 15, 30], ⟨139, true, (385337/1000000)⟩⟩, ⟨.polynomial 48, [99, 96, 36], ⟨145, true, (338951/1000000)⟩⟩, ⟨.polynomial 111, [97, 94, 30], ⟨149, true, (356979/1000000)⟩⟩, ⟨.polynomial 112, [40, 95, 91], ⟨489, true, (317173/1000000)⟩⟩, ⟨.polynomial 113, [40, 95, 92], ⟨589, true, (28461/100000)⟩⟩, ⟨.polynomial 50, [95, 94, 30], ⟨168, true, (11023/31250)⟩⟩, ⟨.polynomial 54, [15], ⟨13, true, (362539/1000000)⟩⟩]
def state35 : List Endpoint := [⟨13, true, (362539/1000000)⟩, ⟨168, true, (11023/31250)⟩, ⟨589, true, (28461/100000)⟩, ⟨489, true, (317173/1000000)⟩, ⟨149, true, (356979/1000000)⟩, ⟨145, true, (338951/1000000)⟩, ⟨139, true, (385337/1000000)⟩, ⟨136, true, (191341/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 55, [5], ⟨134, false, (661049/1000000)⟩⟩, ⟨.polynomial 55, [11], ⟨145, false, (106381/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [91, 108, 112, 69, 32, 68, 117], ⟨67, true, (24111/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [90, 108, 113, 49, 23, 68, 18], ⟨69, true, (74513/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [91, 109, 114, 50, 113, 58, 38], ⟨679, true, (8379/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [90, 43, 44, 33, 117, 52, 53], ⟨378, true, (26963/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [90, 43, 115, 45, 64, 70, 14], ⟨357, true, (81801/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [91, 44, 116, 46, 74, 14, 31], ⟨367, true, (247/1250)⟩⟩]
def state36 : List Endpoint := [⟨367, true, (247/1250)⟩, ⟨357, true, (81801/200000)⟩, ⟨378, true, (26963/250000)⟩, ⟨679, true, (8379/62500)⟩, ⟨69, true, (74513/200000)⟩, ⟨67, true, (24111/200000)⟩, ⟨145, false, (106381/200000)⟩, ⟨134, false, (661049/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨367, true, (247/1250)⟩, ⟨357, true, (81801/200000)⟩, ⟨378, true, (26963/250000)⟩, ⟨679, true, (8379/62500)⟩, ⟨69, true, (74513/200000)⟩, ⟨67, true, (24111/200000)⟩, ⟨145, false, (106381/200000)⟩, ⟨134, false, (661049/1000000)⟩, ⟨13, true, (362539/1000000)⟩, ⟨168, true, (11023/31250)⟩, ⟨589, true, (28461/100000)⟩, ⟨489, true, (317173/1000000)⟩, ⟨149, true, (356979/1000000)⟩, ⟨145, true, (338951/1000000)⟩, ⟨139, true, (385337/1000000)⟩, ⟨136, true, (191341/500000)⟩, ⟨359, true, (77577/250000)⟩, ⟨349, true, (180567/500000)⟩, ⟨134, true, (93619/200000)⟩, ⟨258, true, (224107/500000)⟩, ⟨249, true, (488901/1000000)⟩, ⟨89, true, (542839/1000000)⟩, ⟨16, true, (329293/1000000)⟩, ⟨59, true, (318779/1000000)⟩, ⟨47, false, (419293/1000000)⟩, ⟨14, true, (42751/100000)⟩, ⟨35, true, (577251/1000000)⟩, ⟨29, true, (316969/1000000)⟩, ⟨379, true, (17641/100000)⟩, ⟨369, true, (31077/250000)⟩, ⟨269, true, (56583/250000)⟩, ⟨347, true, (1687/6250)⟩, ⟨257, true, (809/4000)⟩, ⟨56, true, (16421/125000)⟩, ⟨27, true, (130969/1000000)⟩, ⟨268, true, (64151/250000)⟩, ⟨169, true, (170979/1000000)⟩, ⟨137, true, (4207/40000)⟩, ⟨179, true, (12969/125000)⟩, ⟨127, true, (10949/100000)⟩, ⟨156, true, (152951/1000000)⟩, ⟨358, true, (1977/15625)⟩, ⟨138, true, (67067/500000)⟩, ⟨123, true, (61633/250000)⟩, ⟨148, true, (104939/250000)⟩, ⟨235, true, (426729/1000000)⟩, ⟨158, true, (703261/1000000)⟩, ⟨135, true, (703261/1000000)⟩, ⟨49, true, (717111/1000000)⟩, ⟨136, false, (34281/62500)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 32, 33, 34, 36, 37, 38, 39, 43, 44, 45, 47, 50, 55, 56, 58, 63, 66, 71, 72, 73, 76, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [55, 38, 80, 39, 81, 40, 69], ⟨567, true, (104317/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [56, 39, 81, 40, 20, 47, 11], ⟨578, true, (79619/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [57, 40, 82, 41, 37, 11, 68], ⟨678, true, (88243/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [10, 75, 40, 34, 46, 85], ⟨127, true, (111821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [11, 76, 41, 35, 51, 17], ⟨157, true, (76433/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [12, 77, 42, 36, 19, 17], ⟨179, true, (111007/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,8, true⟩, [60, 46, 21, 83, 47, 52], ⟨568, true, (49351/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [61, 2, 44, 8, 85, 82, 51], ⟨478, true, (62159/250000)⟩⟩]
def state37 : List Endpoint := [⟨478, true, (62159/250000)⟩, ⟨568, true, (49351/500000)⟩, ⟨179, true, (111007/1000000)⟩, ⟨157, true, (76433/500000)⟩, ⟨127, true, (111821/1000000)⟩, ⟨678, true, (88243/500000)⟩, ⟨578, true, (79619/200000)⟩, ⟨567, true, (104317/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [57, 76, 8, 45, 16, 30], ⟨17, true, (31153/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [15, 49, 82, 85, 97, 35, 17], ⟨36, true, (44973/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 3,8, false⟩, [16, 50, 83, 86, 88, 51, 52], ⟨368, true, (53027/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [63, 47, 81, 84, 36, 59], ⟨46, true, (4101/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [64, 48, 82, 85, 94, 32], ⟨246, true, (43609/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [65, 49, 83, 86, 31, 30], ⟨346, true, (2971/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [66, 50, 84, 87, 21, 67], ⟨136, false, (273277/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 4,8, true⟩, [67, 51, 85, 88, 59, 26], ⟨468, true, (26403/200000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (26403/200000)⟩, ⟨136, false, (273277/500000)⟩, ⟨346, true, (2971/20000)⟩, ⟨246, true, (43609/250000)⟩, ⟨46, true, (4101/20000)⟩, ⟨368, true, (53027/500000)⟩, ⟨36, true, (44973/125000)⟩, ⟨17, true, (31153/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [67, 25, 9, 56, 61, 59, 99], ⟨236, true, (128137/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [68, 84, 15, 12, 43, 25, 104], ⟨37, true, (280193/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [69, 85, 16, 13, 63, 61, 101], ⟨237, true, (206243/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,1, true⟩, [70, 86, 17, 14, 66, 61], ⟨137, true, (26391/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [71, 87, 18, 15, 71], ⟨578, false, (567931/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 5,1, false⟩, [0, 18, 14, 20, 16, 67], ⟨156, true, (155741/1000000)⟩⟩, ⟨.polynomial 57, [27, 93], ⟨49, true, (144081/200000)⟩⟩, ⟨.polynomial 58, [22, 91], ⟨135, true, (704167/1000000)⟩⟩]
def state39 : List Endpoint := [⟨135, true, (704167/1000000)⟩, ⟨49, true, (144081/200000)⟩, ⟨156, true, (155741/1000000)⟩, ⟨578, false, (567931/1000000)⟩, ⟨137, true, (26391/250000)⟩, ⟨237, true, (206243/1000000)⟩, ⟨37, true, (280193/1000000)⟩, ⟨236, true, (128137/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 59, [23, 92], ⟨158, true, (704167/1000000)⟩⟩, ⟨.polynomial 61, [15, 58, 102], ⟨35, true, (73019/125000)⟩⟩, ⟨.polynomial 62, [8, 110, 54], ⟨39, true, (549603/1000000)⟩⟩, ⟨.polynomial 63, [15, 60, 103], ⟨45, true, (214709/500000)⟩⟩, ⟨.polynomial 64, [91, 32, 98], ⟨46, false, (73037/200000)⟩⟩, ⟨.polynomial 114, [115, 20, 24], ⟨15, true, (185239/500000)⟩⟩, ⟨.polynomial 66, [21, 35, 98], ⟨16, true, (338167/1000000)⟩⟩, ⟨.polynomial 67, [14, 112, 108], ⟨235, true, (221137/500000)⟩⟩]
def state40 : List Endpoint := [⟨235, true, (221137/500000)⟩, ⟨16, true, (338167/1000000)⟩, ⟨15, true, (185239/500000)⟩, ⟨46, false, (73037/200000)⟩, ⟨45, true, (214709/500000)⟩, ⟨39, true, (549603/1000000)⟩, ⟨35, true, (73019/125000)⟩, ⟨158, true, (704167/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 115, [19, 62, 102], ⟨249, true, (61721/125000)⟩⟩, ⟨.polynomial 68, [65, 29, 28], ⟨125, true, (466937/1000000)⟩⟩, ⟨.polynomial 116, [115, 69, 27], ⟨258, true, (224153/500000)⟩⟩, ⟨.polynomial 127, [66, 15, 107], ⟨134, true, (117121/250000)⟩⟩, ⟨.polynomial 70, [22, 65, 106], ⟨349, true, (182929/500000)⟩⟩, ⟨.polynomial 71, [17, 65, 31], ⟨139, true, (392981/1000000)⟩⟩, ⟨.polynomial 72, [114, 111, 16], ⟨145, true, (341741/1000000)⟩⟩, ⟨.polynomial 73, [115, 110, 38], ⟨457, true, (290317/1000000)⟩⟩]
def state41 : List Endpoint := [⟨457, true, (290317/1000000)⟩, ⟨145, true, (341741/1000000)⟩, ⟨139, true, (392981/1000000)⟩, ⟨349, true, (182929/500000)⟩, ⟨134, true, (117121/250000)⟩, ⟨258, true, (224153/500000)⟩, ⟨125, true, (466937/1000000)⟩, ⟨249, true, (61721/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨457, true, (290317/1000000)⟩, ⟨145, true, (341741/1000000)⟩, ⟨139, true, (392981/1000000)⟩, ⟨349, true, (182929/500000)⟩, ⟨134, true, (117121/250000)⟩, ⟨258, true, (224153/500000)⟩, ⟨125, true, (466937/1000000)⟩, ⟨249, true, (61721/125000)⟩, ⟨235, true, (221137/500000)⟩, ⟨16, true, (338167/1000000)⟩, ⟨15, true, (185239/500000)⟩, ⟨46, false, (73037/200000)⟩, ⟨45, true, (214709/500000)⟩, ⟨39, true, (549603/1000000)⟩, ⟨35, true, (73019/125000)⟩, ⟨158, true, (704167/1000000)⟩, ⟨135, true, (704167/1000000)⟩, ⟨49, true, (144081/200000)⟩, ⟨156, true, (155741/1000000)⟩, ⟨578, false, (567931/1000000)⟩, ⟨137, true, (26391/250000)⟩, ⟨237, true, (206243/1000000)⟩, ⟨37, true, (280193/1000000)⟩, ⟨236, true, (128137/500000)⟩, ⟨468, true, (26403/200000)⟩, ⟨136, false, (273277/500000)⟩, ⟨368, true, (53027/500000)⟩, ⟨36, true, (44973/125000)⟩, ⟨478, true, (62159/250000)⟩, ⟨157, true, (76433/500000)⟩, ⟨678, true, (88243/500000)⟩, ⟨578, true, (79619/200000)⟩, ⟨567, true, (104317/1000000)⟩, ⟨367, true, (247/1250)⟩, ⟨357, true, (81801/200000)⟩, ⟨378, true, (26963/250000)⟩, ⟨679, true, (8379/62500)⟩, ⟨69, true, (74513/200000)⟩, ⟨67, true, (24111/200000)⟩, ⟨134, false, (661049/1000000)⟩, ⟨13, true, (362539/1000000)⟩, ⟨149, true, (356979/1000000)⟩, ⟨359, true, (77577/250000)⟩, ⟨89, true, (542839/1000000)⟩, ⟨59, true, (318779/1000000)⟩, ⟨47, false, (419293/1000000)⟩, ⟨29, true, (316969/1000000)⟩, ⟨369, true, (31077/250000)⟩, ⟨269, true, (56583/250000)⟩, ⟨27, true, (130969/1000000)⟩, ⟨358, true, (1977/15625)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (7575435287/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 32, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 52, 56, 61, 63, 64, 67, 69, 70, 74, 81, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 74, [73, 28, 68], ⟨148, true, (108659/250000)⟩⟩, ⟨.polynomial 75, [73, 72, 37], ⟨479, true, (5001/15625)⟩⟩, ⟨.polynomial 76, [26, 73, 69], ⟨489, true, (63603/200000)⟩⟩, ⟨.polynomial 77, [72, 71, 33], ⟨168, true, (181243/500000)⟩⟩, ⟨.polynomial 2, [94, 21, 50, 93, 69], ⟨24, true, (39981/200000)⟩⟩, ⟨.polynomial 4, [95, 49, 51, 19, 70], ⟨25, true, (132311/500000)⟩⟩, ⟨.polynomial 128, [96, 49, 52, 94, 71], ⟨28, true, (98507/1000000)⟩⟩, ⟨.polynomial 6, [97, 23, 47, 15, 73], ⟨123, true, (262989/1000000)⟩⟩]
def state42 : List Endpoint := [⟨123, true, (262989/1000000)⟩, ⟨28, true, (98507/1000000)⟩, ⟨25, true, (132311/500000)⟩, ⟨24, true, (39981/200000)⟩, ⟨168, true, (181243/500000)⟩, ⟨489, true, (63603/200000)⟩, ⟨479, true, (5001/15625)⟩, ⟨148, true, (108659/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 79, [98, 50, 21, 16, 74], ⟨239, true, (316681/1000000)⟩⟩, ⟨.polynomial 7, [1, 59, 93, 25, 70], ⟨138, true, (138453/1000000)⟩⟩, ⟨.polynomial 8, [90, 0, 89, 26, 49], ⟨358, true, (6433/50000)⟩⟩, ⟨.polynomial 80, [90, 13, 14, 1, 50], ⟨389, true, (131913/1000000)⟩⟩, ⟨.polynomial 10, [95, 83, 19, 86, 65], ⟨246, true, (175307/1000000)⟩⟩, ⟨.polynomial 11, [17, 84, 16, 87, 66], ⟨346, true, (29893/200000)⟩⟩, ⟨.polynomial 81, [88, 11, 13, 85, 67], ⟨468, true, (134831/1000000)⟩⟩, ⟨.polynomial 84, [93, 30, 4, 33, 70], ⟨568, true, (49799/500000)⟩⟩]
def state43 : List Endpoint := [⟨568, true, (49799/500000)⟩, ⟨468, true, (134831/1000000)⟩, ⟨346, true, (29893/200000)⟩, ⟨246, true, (175307/1000000)⟩, ⟨389, true, (131913/1000000)⟩, ⟨358, true, (6433/50000)⟩, ⟨138, true, (138453/1000000)⟩, ⟨239, true, (316681/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 85, [45, 0, 31, 48, 35], ⟨156, true, (39037/250000)⟩⟩, ⟨.polynomial 118, [57, 32, 27, 7, 72], ⟨18, true, (35703/100000)⟩⟩, ⟨.polynomial 86, [58, 87, 27, 38, 43], ⟨17, true, (127003/1000000)⟩⟩, ⟨.polynomial 88, [35, 92, 39, 20, 58], ⟨157, true, (153639/1000000)⟩⟩, ⟨.polynomial 119, [40, 61, 22, 93, 59], ⟨179, true, (112293/1000000)⟩⟩, ⟨.polynomial 17, [37, 89, 11, 1, 73], ⟨137, true, (10661/100000)⟩⟩, ⟨.polynomial 89, [31, 93, 59, 96, 33], ⟨169, true, (90499/500000)⟩⟩, ⟨.polynomial 19, [110, 21, 108, 23, 68], ⟨579, true, (135383/1000000)⟩⟩]
def state44 : List Endpoint := [⟨579, true, (135383/1000000)⟩, ⟨169, true, (90499/500000)⟩, ⟨137, true, (10661/100000)⟩, ⟨179, true, (112293/1000000)⟩, ⟨157, true, (153639/1000000)⟩, ⟨17, true, (127003/1000000)⟩, ⟨18, true, (35703/100000)⟩, ⟨156, true, (39037/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 92, [30, 112, 39, 114, 29, 64, 90], ⟨128, true, (316107/1000000)⟩⟩, ⟨.polynomial 129, [52, 106, 72, 74, 62, 46, 90], ⟨267, true, (4873/31250)⟩⟩, ⟨.polynomial 121, [68, 19, 70, 110, 39, 31, 92], ⟨289, true, (5579/15625)⟩⟩, ⟨.polynomial 96, [96, 0, 95, 75, 23, 108, 83], ⟨678, true, (178557/1000000)⟩⟩, ⟨.polynomial 130, [23, 70, 45, 36, 74, 108, 94], ⟨249, true, (495443/1000000)⟩⟩, ⟨.polynomial 98, [110, 69, 114, 21, 75, 7, 83], ⟨27, true, (6873/50000)⟩⟩, ⟨.polynomial 99, [42, 8, 30, 70, 117, 34, 85], ⟨47, true, (113311/500000)⟩⟩, ⟨.polynomial 28, [26, 101, 48, 113, 77, 108, 89], ⟨56, true, (33123/250000)⟩⟩]
def state45 : List Endpoint := [⟨56, true, (33123/250000)⟩, ⟨47, true, (113311/500000)⟩, ⟨27, true, (6873/50000)⟩, ⟨249, true, (495443/1000000)⟩, ⟨678, true, (178557/1000000)⟩, ⟨289, true, (5579/15625)⟩, ⟨267, true, (4873/31250)⟩, ⟨128, true, (316107/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨56, true, (33123/250000)⟩, ⟨47, true, (113311/500000)⟩, ⟨27, true, (6873/50000)⟩, ⟨249, true, (495443/1000000)⟩, ⟨678, true, (178557/1000000)⟩, ⟨267, true, (4873/31250)⟩, ⟨128, true, (316107/1000000)⟩, ⟨579, true, (135383/1000000)⟩, ⟨169, true, (90499/500000)⟩, ⟨137, true, (10661/100000)⟩, ⟨179, true, (112293/1000000)⟩, ⟨157, true, (153639/1000000)⟩, ⟨17, true, (127003/1000000)⟩, ⟨18, true, (35703/100000)⟩, ⟨156, true, (39037/250000)⟩, ⟨468, true, (134831/1000000)⟩, ⟨346, true, (29893/200000)⟩, ⟨246, true, (175307/1000000)⟩, ⟨389, true, (131913/1000000)⟩, ⟨358, true, (6433/50000)⟩, ⟨138, true, (138453/1000000)⟩, ⟨239, true, (316681/1000000)⟩, ⟨123, true, (262989/1000000)⟩, ⟨25, true, (132311/500000)⟩, ⟨168, true, (181243/500000)⟩, ⟨479, true, (5001/15625)⟩, ⟨148, true, (108659/250000)⟩, ⟨457, true, (290317/1000000)⟩, ⟨125, true, (466937/1000000)⟩, ⟨235, true, (221137/500000)⟩, ⟨15, true, (185239/500000)⟩, ⟨35, true, (73019/125000)⟩, ⟨158, true, (704167/1000000)⟩, ⟨135, true, (704167/1000000)⟩, ⟨49, true, (144081/200000)⟩, ⟨37, true, (280193/1000000)⟩, ⟨236, true, (128137/500000)⟩, ⟨136, false, (273277/500000)⟩, ⟨368, true, (53027/500000)⟩, ⟨36, true, (44973/125000)⟩, ⟨578, true, (79619/200000)⟩, ⟨367, true, (247/1250)⟩, ⟨357, true, (81801/200000)⟩, ⟨378, true, (26963/250000)⟩, ⟨69, true, (74513/200000)⟩, ⟨67, true, (24111/200000)⟩, ⟨134, false, (661049/1000000)⟩, ⟨13, true, (362539/1000000)⟩, ⟨29, true, (316969/1000000)⟩, ⟨369, true, (31077/250000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 31, 32, 38, 40, 42, 46, 47, 48, 49, 54, 55, 57, 58, 59, 63, 65, 66, 67, 69, 70, 71, 72, 78, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 131, [26, 77, 20, 76, 78, 14, 46], ⟨568, true, (102593/1000000)⟩⟩, ⟨.polynomial 101, [89, 8, 22, 86, 49, 43, 65], ⟨257, true, (211501/1000000)⟩⟩, ⟨.polynomial 132, [90, 13, 31, 14, 25, 11, 67], ⟨127, true, (57453/500000)⟩⟩, ⟨.polynomial 133, [28, 9, 83, 29, 6, 70, 53], ⟨247, true, (279649/1000000)⟩⟩, ⟨.polynomial 102, [83, 71, 31, 24, 46, 30, 55], ⟨347, true, (283983/1000000)⟩⟩, ⟨.polynomial 134, [34, 29, 33, 43, 27, 4, 59], ⟨268, true, (68947/250000)⟩⟩, ⟨.polynomial 103, [94, 75, 35, 50, 29, 55, 71], ⟨269, true, (240269/1000000)⟩⟩, ⟨.polynomial 104, [38, 73, 26, 51, 93, 76, 69], ⟨369, true, (127521/1000000)⟩⟩]
def state46 : List Endpoint := [⟨369, true, (127521/1000000)⟩, ⟨269, true, (240269/1000000)⟩, ⟨268, true, (68947/250000)⟩, ⟨347, true, (283983/1000000)⟩, ⟨247, true, (279649/1000000)⟩, ⟨127, true, (57453/500000)⟩, ⟨257, true, (211501/1000000)⟩, ⟨568, true, (102593/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 123, [39, 75, 38, 51, 55, 48, 62], ⟨78, true, (277871/1000000)⟩⟩, ⟨.polynomial 105, [38, 19, 42, 89, 31, 16, 65], ⟨379, true, (186747/1000000)⟩⟩, ⟨.polynomial 124, [36, 0, 30, 35, 88, 20, 56], ⟨789, true, (102809/500000)⟩⟩, ⟨.polynomial 106, [13, 94, 91], ⟨29, true, (16173/50000)⟩⟩, ⟨.polynomial 107, [51, 12, 89], ⟨35, true, (146319/250000)⟩⟩, ⟨.polynomial 35, [14, 25, 85], ⟨14, true, (3573/8000)⟩⟩, ⟨.polynomial 108, [77, 97, 39], ⟨47, false, (208843/500000)⟩⟩, ⟨.polynomial 37, [100, 27, 26], ⟨15, true, (186821/500000)⟩⟩]
def state47 : List Endpoint := [⟨15, true, (186821/500000)⟩, ⟨47, false, (208843/500000)⟩, ⟨14, true, (3573/8000)⟩, ⟨35, true, (146319/250000)⟩, ⟨29, true, (16173/50000)⟩, ⟨789, true, (102809/500000)⟩, ⟨379, true, (186747/1000000)⟩, ⟨78, true, (277871/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 38, [101, 99, 23], ⟨59, true, (321383/1000000)⟩⟩, ⟨.polynomial 109, [29, 62, 85], ⟨16, true, (170279/500000)⟩⟩, ⟨.polynomial 125, [9, 101, 7], ⟨89, true, (576489/1000000)⟩⟩, ⟨.polynomial 135, [15, 16, 91], ⟨124, true, (97511/200000)⟩⟩, ⟨.polynomial 110, [37, 13, 90], ⟨249, true, (15893/31250)⟩⟩, ⟨.polynomial 41, [102, 15, 20], ⟨258, true, (471381/1000000)⟩⟩, ⟨.polynomial 42, [19, 27, 90], ⟨126, true, (181921/500000)⟩⟩, ⟨.polynomial 126, [18, 32, 95], ⟨134, true, (483593/1000000)⟩⟩]
def state48 : List Endpoint := [⟨134, true, (483593/1000000)⟩, ⟨126, true, (181921/500000)⟩, ⟨258, true, (471381/1000000)⟩, ⟨249, true, (15893/31250)⟩, ⟨124, true, (97511/200000)⟩, ⟨89, true, (576489/1000000)⟩, ⟨16, true, (170279/500000)⟩, ⟨59, true, (321383/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 44, [40, 16, 94], ⟨349, true, (184993/500000)⟩⟩, ⟨.polynomial 45, [102, 17, 94], ⟨359, true, (313521/1000000)⟩⟩, ⟨.polynomial 46, [35, 67, 94], ⟨136, true, (39721/100000)⟩⟩, ⟨.polynomial 47, [36, 17, 37], ⟨139, true, (8113/20000)⟩⟩, ⟨.polynomial 48, [104, 101, 42], ⟨145, true, (85537/250000)⟩⟩, ⟨.polynomial 111, [102, 99, 37], ⟨149, true, (183499/500000)⟩⟩, ⟨.polynomial 112, [45, 100, 96], ⟨489, true, (320831/1000000)⟩⟩, ⟨.polynomial 113, [30, 100, 97], ⟨589, true, (288593/1000000)⟩⟩]
def state49 : List Endpoint := [⟨589, true, (288593/1000000)⟩, ⟨489, true, (320831/1000000)⟩, ⟨149, true, (183499/500000)⟩, ⟨145, true, (85537/250000)⟩, ⟨139, true, (8113/20000)⟩, ⟨136, true, (39721/100000)⟩, ⟨359, true, (313521/1000000)⟩, ⟨349, true, (184993/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 50, [100, 99, 36], ⟨168, true, (364557/1000000)⟩⟩, ⟨.polynomial 54, [17], ⟨13, true, (186821/500000)⟩⟩, ⟨.polynomial 55, [5], ⟨134, false, (164463/250000)⟩⟩, ⟨.polynomial 55, [11], ⟨145, false, (516407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,8, true⟩, [101, 113, 36, 75, 49, 56, 87], ⟨168, false, (540067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [97, 114, 118, 73, 39, 72, 122], ⟨67, true, (123201/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [96, 114, 119, 55, 26, 72, 21], ⟨69, true, (23541/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [97, 115, 120, 56, 119, 64, 46], ⟨679, true, (1353/10000)⟩⟩]
def state50 : List Endpoint := [⟨679, true, (1353/10000)⟩, ⟨69, true, (23541/62500)⟩, ⟨67, true, (123201/1000000)⟩, ⟨168, false, (540067/1000000)⟩, ⟨145, false, (516407/1000000)⟩, ⟨134, false, (164463/250000)⟩, ⟨13, true, (186821/500000)⟩, ⟨168, true, (364557/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨679, true, (1353/10000)⟩, ⟨69, true, (23541/62500)⟩, ⟨67, true, (123201/1000000)⟩, ⟨168, false, (540067/1000000)⟩, ⟨145, false, (516407/1000000)⟩, ⟨134, false, (164463/250000)⟩, ⟨13, true, (186821/500000)⟩, ⟨168, true, (364557/1000000)⟩, ⟨589, true, (288593/1000000)⟩, ⟨489, true, (320831/1000000)⟩, ⟨149, true, (183499/500000)⟩, ⟨145, true, (85537/250000)⟩, ⟨139, true, (8113/20000)⟩, ⟨136, true, (39721/100000)⟩, ⟨359, true, (313521/1000000)⟩, ⟨349, true, (184993/500000)⟩, ⟨134, true, (483593/1000000)⟩, ⟨126, true, (181921/500000)⟩, ⟨258, true, (471381/1000000)⟩, ⟨249, true, (15893/31250)⟩, ⟨124, true, (97511/200000)⟩, ⟨89, true, (576489/1000000)⟩, ⟨16, true, (170279/500000)⟩, ⟨59, true, (321383/1000000)⟩, ⟨47, false, (208843/500000)⟩, ⟨14, true, (3573/8000)⟩, ⟨35, true, (146319/250000)⟩, ⟨29, true, (16173/50000)⟩, ⟨379, true, (186747/1000000)⟩, ⟨369, true, (127521/1000000)⟩, ⟨269, true, (240269/1000000)⟩, ⟨268, true, (68947/250000)⟩, ⟨347, true, (283983/1000000)⟩, ⟨247, true, (279649/1000000)⟩, ⟨127, true, (57453/500000)⟩, ⟨257, true, (211501/1000000)⟩, ⟨568, true, (102593/1000000)⟩, ⟨56, true, (33123/250000)⟩, ⟨27, true, (6873/50000)⟩, ⟨128, true, (316107/1000000)⟩, ⟨169, true, (90499/500000)⟩, ⟨137, true, (10661/100000)⟩, ⟨179, true, (112293/1000000)⟩, ⟨156, true, (39037/250000)⟩, ⟨389, true, (131913/1000000)⟩, ⟨358, true, (6433/50000)⟩, ⟨138, true, (138453/1000000)⟩, ⟨123, true, (262989/1000000)⟩, ⟨148, true, (108659/250000)⟩, ⟨235, true, (221137/500000)⟩, ⟨158, true, (704167/1000000)⟩, ⟨135, true, (704167/1000000)⟩, ⟨49, true, (144081/200000)⟩, ⟨236, true, (128137/500000)⟩, ⟨136, false, (273277/500000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 46, 48, 49, 50, 54, 58, 59, 60, 62, 66, 69, 72, 73, 74, 76, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [60, 42, 85, 34, 49, 51, 14], ⟨357, true, (104153/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [61, 43, 86, 35, 54, 14, 30], ⟨367, true, (207779/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,8, false⟩, [62, 44, 87, 36, 89, 48, 46], ⟨378, true, (1729/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [63, 45, 88, 37, 89, 46, 77], ⟨567, true, (2623/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [64, 46, 89, 38, 22, 54, 12], ⟨578, true, (408707/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [65, 47, 90, 39, 36, 12, 76], ⟨678, true, (185927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [11, 83, 47, 38, 57, 17], ⟨157, true, (30999/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [12, 84, 48, 39, 19, 17], ⟨179, true, (116821/1000000)⟩⟩]
def state51 : List Endpoint := [⟨179, true, (116821/1000000)⟩, ⟨157, true, (30999/200000)⟩, ⟨678, true, (185927/1000000)⟩, ⟨578, true, (408707/1000000)⟩, ⟨567, true, (2623/25000)⟩, ⟨378, true, (1729/15625)⟩, ⟨367, true, (207779/1000000)⟩, ⟨357, true, (104153/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [67, 1, 49, 7, 91, 88, 56], ⟨478, true, (207/800)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [63, 82, 7, 50, 15, 31], ⟨17, true, (65003/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [14, 53, 88, 91, 102, 36, 16], ⟨36, true, (182503/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [68, 51, 86, 89, 36, 63], ⟨46, true, (26133/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [69, 52, 87, 90, 32, 31], ⟨246, true, (178449/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [70, 53, 88, 91, 29, 28], ⟨346, true, (9557/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [71, 54, 89, 92, 19, 72], ⟨136, false, (109057/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,8, false⟩, [72, 55, 90, 93, 98, 61, 59], ⟨368, true, (108113/1000000)⟩⟩]
def state52 : List Endpoint := [⟨368, true, (108113/1000000)⟩, ⟨136, false, (109057/200000)⟩, ⟨346, true, (9557/62500)⟩, ⟨246, true, (178449/1000000)⟩, ⟨46, true, (26133/125000)⟩, ⟨36, true, (182503/500000)⟩, ⟨17, true, (65003/500000)⟩, ⟨478, true, (207/800)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 4,8, true⟩, [73, 56, 91, 94, 64, 25], ⟨468, true, (16917/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [73, 24, 53, 60, 66, 64, 104], ⟨236, true, (135447/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [74, 90, 13, 11, 44, 24, 109], ⟨37, true, (290201/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [75, 91, 14, 12, 68, 66, 106], ⟨237, true, (109143/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,1, true⟩, [76, 92, 15, 13, 71, 66], ⟨137, true, (106841/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [77, 93, 16, 14, 77], ⟨578, false, (282901/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 5,1, false⟩, [0, 16, 58, 18, 15, 72], ⟨156, true, (79341/500000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 2,1, true⟩, [26, 17, 95, 96, 40, 62], ⟨127, true, (117087/1000000)⟩⟩]
def state53 : List Endpoint := [⟨127, true, (117087/1000000)⟩, ⟨156, true, (79341/500000)⟩, ⟨578, false, (282901/500000)⟩, ⟨137, true, (106841/1000000)⟩, ⟨237, true, (109143/500000)⟩, ⟨37, true, (290201/1000000)⟩, ⟨236, true, (135447/500000)⟩, ⟨468, true, (16917/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(1,8,6), 7, 3,9, true⟩, [27, 18, 96, 97, 82, 53, 68], ⟨379, false, (196973/500000)⟩⟩, ⟨.polynomial 57, [27, 101], ⟨49, true, (723051/1000000)⟩⟩, ⟨.polynomial 58, [22, 99], ⟨135, true, (70477/100000)⟩⟩, ⟨.polynomial 59, [23, 100], ⟨158, true, (70477/100000)⟩⟩, ⟨.polynomial 61, [17, 65, 110], ⟨35, true, (295249/500000)⟩⟩, ⟨.polynomial 62, [10, 117, 57], ⟨39, true, (142487/250000)⟩⟩, ⟨.polynomial 63, [18, 67, 111], ⟨45, true, (108639/250000)⟩⟩, ⟨.polynomial 64, [99, 32, 106], ⟨46, false, (180547/500000)⟩⟩]
def state54 : List Endpoint := [⟨46, false, (180547/500000)⟩, ⟨45, true, (108639/250000)⟩, ⟨39, true, (142487/250000)⟩, ⟨35, true, (295249/500000)⟩, ⟨158, true, (70477/100000)⟩, ⟨135, true, (70477/100000)⟩, ⟨49, true, (723051/1000000)⟩, ⟨379, false, (196973/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨46, false, (180547/500000)⟩, ⟨45, true, (108639/250000)⟩, ⟨39, true, (142487/250000)⟩, ⟨35, true, (295249/500000)⟩, ⟨158, true, (70477/100000)⟩, ⟨135, true, (70477/100000)⟩, ⟨49, true, (723051/1000000)⟩, ⟨379, false, (196973/500000)⟩, ⟨127, true, (117087/1000000)⟩, ⟨156, true, (79341/500000)⟩, ⟨578, false, (282901/500000)⟩, ⟨137, true, (106841/1000000)⟩, ⟨237, true, (109143/500000)⟩, ⟨37, true, (290201/1000000)⟩, ⟨236, true, (135447/500000)⟩, ⟨468, true, (16917/125000)⟩, ⟨368, true, (108113/1000000)⟩, ⟨136, false, (109057/200000)⟩, ⟨346, true, (9557/62500)⟩, ⟨246, true, (178449/1000000)⟩, ⟨36, true, (182503/500000)⟩, ⟨17, true, (65003/500000)⟩, ⟨478, true, (207/800)⟩, ⟨179, true, (116821/1000000)⟩, ⟨157, true, (30999/200000)⟩, ⟨678, true, (185927/1000000)⟩, ⟨578, true, (408707/1000000)⟩, ⟨567, true, (2623/25000)⟩, ⟨378, true, (1729/15625)⟩, ⟨367, true, (207779/1000000)⟩, ⟨357, true, (104153/250000)⟩, ⟨679, true, (1353/10000)⟩, ⟨69, true, (23541/62500)⟩, ⟨67, true, (123201/1000000)⟩, ⟨134, false, (164463/250000)⟩, ⟨13, true, (186821/500000)⟩, ⟨149, true, (183499/500000)⟩, ⟨359, true, (313521/1000000)⟩, ⟨258, true, (471381/1000000)⟩, ⟨89, true, (576489/1000000)⟩, ⟨59, true, (321383/1000000)⟩, ⟨47, false, (208843/500000)⟩, ⟨29, true, (16173/50000)⟩, ⟨379, true, (186747/1000000)⟩, ⟨369, true, (127521/1000000)⟩, ⟨269, true, (240269/1000000)⟩, ⟨347, true, (283983/1000000)⟩, ⟨247, true, (279649/1000000)⟩, ⟨257, true, (211501/1000000)⟩, ⟨568, true, (102593/1000000)⟩, ⟨27, true, (6873/50000)⟩, ⟨358, true, (6433/50000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 42, 46, 50, 53, 55, 56, 59, 60, 61, 62, 64, 65, 67, 68, 70, 77, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 114, [87, 21, 24], ⟨15, true, (378001/1000000)⟩⟩, ⟨.polynomial 66, [22, 34, 71], ⟨16, true, (346207/1000000)⟩⟩, ⟨.polynomial 67, [16, 85, 81], ⟨235, true, (228447/500000)⟩⟩, ⟨.polynomial 136, [50, 11, 77], ⟨124, true, (61217/125000)⟩⟩, ⟨.polynomial 115, [23, 49, 76], ⟨249, true, (255859/500000)⟩⟩, ⟨.polynomial 68, [53, 13, 29], ⟨125, true, (483583/1000000)⟩⟩, ⟨.polynomial 127, [52, 17, 80], ⟨134, true, (30239/62500)⟩⟩, ⟨.polynomial 70, [25, 51, 79], ⟨349, true, (373433/1000000)⟩⟩]
def state55 : List Endpoint := [⟨349, true, (373433/1000000)⟩, ⟨134, true, (30239/62500)⟩, ⟨125, true, (483583/1000000)⟩, ⟨249, true, (255859/500000)⟩, ⟨124, true, (61217/125000)⟩, ⟨235, true, (228447/500000)⟩, ⟨16, true, (346207/1000000)⟩, ⟨15, true, (378001/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 71, [19, 51, 31], ⟨139, true, (410409/1000000)⟩⟩, ⟨.polynomial 72, [87, 84, 18], ⟨145, true, (172341/500000)⟩⟩, ⟨.polynomial 73, [88, 83, 37], ⟨457, true, (7273/25000)⟩⟩, ⟨.polynomial 74, [85, 33, 80], ⟨148, true, (1779/4000)⟩⟩, ⟨.polynomial 75, [85, 84, 43], ⟨479, true, (3213/10000)⟩⟩, ⟨.polynomial 76, [28, 85, 81], ⟨489, true, (40167/125000)⟩⟩, ⟨.polynomial 77, [84, 83, 39], ⟨168, true, (371927/1000000)⟩⟩, ⟨.polynomial 2, [105, 21, 57, 104, 81], ⟨24, true, (50653/250000)⟩⟩]
def state56 : List Endpoint := [⟨24, true, (50653/250000)⟩, ⟨168, true, (371927/1000000)⟩, ⟨489, true, (40167/125000)⟩, ⟨479, true, (3213/10000)⟩, ⟨148, true, (1779/4000)⟩, ⟨457, true, (7273/25000)⟩, ⟨145, true, (172341/500000)⟩, ⟨139, true, (410409/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 4, [106, 56, 58, 19, 82], ⟨25, true, (272121/1000000)⟩⟩, ⟨.polynomial 128, [107, 56, 59, 105, 83], ⟨28, true, (51553/500000)⟩⟩, ⟨.polynomial 6, [108, 23, 53, 15, 85], ⟨123, true, (55027/200000)⟩⟩, ⟨.polynomial 137, [109, 70, 22, 103, 81], ⟨38, true, (93759/1000000)⟩⟩, ⟨.polynomial 79, [110, 57, 22, 17, 87], ⟨239, true, (337211/1000000)⟩⟩, ⟨.polynomial 7, [2, 72, 105, 26, 83], ⟨138, true, (35377/250000)⟩⟩, ⟨.polynomial 8, [103, 0, 102, 27, 56], ⟨358, true, (130027/1000000)⟩⟩, ⟨.polynomial 80, [103, 14, 15, 1, 57], ⟨389, true, (69173/500000)⟩⟩]
def state57 : List Endpoint := [⟨389, true, (69173/500000)⟩, ⟨358, true, (130027/1000000)⟩, ⟨138, true, (35377/250000)⟩, ⟨239, true, (337211/1000000)⟩, ⟨38, true, (93759/1000000)⟩, ⟨123, true, (55027/200000)⟩, ⟨28, true, (51553/500000)⟩, ⟨25, true, (272121/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 10, [20, 96, 19, 99, 78], ⟨246, true, (89701/500000)⟩⟩, ⟨.polynomial 11, [18, 97, 17, 100, 79], ⟨346, true, (153571/1000000)⟩⟩, ⟨.polynomial 81, [101, 12, 14, 98, 80], ⟨468, true, (68619/500000)⟩⟩, ⟨.polynomial 85, [51, 76, 31, 54, 37], ⟨156, true, (158793/1000000)⟩⟩, ⟨.polynomial 118, [63, 32, 27, 6, 84], ⟨18, true, (73791/200000)⟩⟩, ⟨.polynomial 86, [64, 99, 27, 40, 46], ⟨17, true, (3289/25000)⟩⟩, ⟨.polynomial 88, [35, 104, 41, 20, 64], ⟨157, true, (38903/250000)⟩⟩, ⟨.polynomial 119, [42, 67, 22, 105, 65], ⟨179, true, (58811/500000)⟩⟩]
def state58 : List Endpoint := [⟨179, true, (58811/500000)⟩, ⟨157, true, (38903/250000)⟩, ⟨17, true, (3289/25000)⟩, ⟨18, true, (73791/200000)⟩, ⟨156, true, (158793/1000000)⟩, ⟨468, true, (68619/500000)⟩, ⟨346, true, (153571/1000000)⟩, ⟨246, true, (89701/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 17, [37, 101, 10, 1, 85], ⟨137, true, (107599/1000000)⟩⟩, ⟨.polynomial 89, [31, 105, 65, 108, 33], ⟨169, true, (186173/1000000)⟩⟩, ⟨.polynomial 19, [121, 21, 119, 23, 75], ⟨579, true, (68157/500000)⟩⟩, ⟨.polynomial 92, [29, 15, 39, 125, 73, 70, 102], ⟨128, true, (2089/6250)⟩⟩, ⟨.polynomial 138, [70, 99, 24, 38, 116, 122, 42], ⟨138, false, (13399/31250)⟩⟩, ⟨.polynomial 129, [57, 119, 81, 87, 69, 49, 103], ⟨267, true, (1647/10000)⟩⟩, ⟨.polynomial 121, [75, 20, 78, 122, 40, 76, 105], ⟨289, true, (385323/1000000)⟩⟩, ⟨.polynomial 96, [109, 0, 108, 84, 24, 121, 96], ⟨678, true, (94153/500000)⟩⟩]
def state59 : List Endpoint := [⟨678, true, (94153/500000)⟩, ⟨289, true, (385323/1000000)⟩, ⟨267, true, (1647/10000)⟩, ⟨138, false, (13399/31250)⟩, ⟨128, true, (2089/6250)⟩, ⟨579, true, (68157/500000)⟩, ⟨169, true, (186173/1000000)⟩, ⟨137, true, (107599/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨678, true, (94153/500000)⟩, ⟨267, true, (1647/10000)⟩, ⟨138, false, (13399/31250)⟩, ⟨128, true, (2089/6250)⟩, ⟨579, true, (68157/500000)⟩, ⟨169, true, (186173/1000000)⟩, ⟨137, true, (107599/1000000)⟩, ⟨179, true, (58811/500000)⟩, ⟨157, true, (38903/250000)⟩, ⟨17, true, (3289/25000)⟩, ⟨18, true, (73791/200000)⟩, ⟨156, true, (158793/1000000)⟩, ⟨468, true, (68619/500000)⟩, ⟨346, true, (153571/1000000)⟩, ⟨246, true, (89701/500000)⟩, ⟨389, true, (69173/500000)⟩, ⟨358, true, (130027/1000000)⟩, ⟨138, true, (35377/250000)⟩, ⟨239, true, (337211/1000000)⟩, ⟨38, true, (93759/1000000)⟩, ⟨123, true, (55027/200000)⟩, ⟨25, true, (272121/1000000)⟩, ⟨24, true, (50653/250000)⟩, ⟨168, true, (371927/1000000)⟩, ⟨479, true, (3213/10000)⟩, ⟨148, true, (1779/4000)⟩, ⟨457, true, (7273/25000)⟩, ⟨349, true, (373433/1000000)⟩, ⟨134, true, (30239/62500)⟩, ⟨125, true, (483583/1000000)⟩, ⟨235, true, (228447/500000)⟩, ⟨15, true, (378001/1000000)⟩, ⟨45, true, (108639/250000)⟩, ⟨35, true, (295249/500000)⟩, ⟨158, true, (70477/100000)⟩, ⟨135, true, (70477/100000)⟩, ⟨49, true, (723051/1000000)⟩, ⟨379, false, (196973/500000)⟩, ⟨37, true, (290201/1000000)⟩, ⟨236, true, (135447/500000)⟩, ⟨368, true, (108113/1000000)⟩, ⟨136, false, (109057/200000)⟩, ⟨36, true, (182503/500000)⟩, ⟨578, true, (408707/1000000)⟩, ⟨378, true, (1729/15625)⟩, ⟨367, true, (207779/1000000)⟩, ⟨357, true, (104153/250000)⟩, ⟨69, true, (23541/62500)⟩, ⟨67, true, (123201/1000000)⟩, ⟨134, false, (164463/250000)⟩, ⟨13, true, (186821/500000)⟩, ⟨29, true, (16173/50000)⟩, ⟨369, true, (127521/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 32, 33, 34, 37, 39, 41, 43, 44, 45, 46, 47, 53, 54, 56, 57, 60, 66, 68, 69, 70, 72, 73, 74, 75, 82, 84, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 99, [32, 6, 26, 50, 88, 28, 57], ⟨47, true, (116719/500000)⟩⟩, ⟨.polynomial 139, [91, 78, 31, 37, 22, 28, 69], ⟨249, true, (513131/1000000)⟩⟩, ⟨.polynomial 28, [24, 74, 38, 86, 53, 81, 62], ⟨56, true, (133761/1000000)⟩⟩, ⟨.polynomial 131, [28, 83, 20, 82, 84, 14, 52], ⟨568, true, (105327/1000000)⟩⟩, ⟨.polynomial 101, [94, 8, 22, 92, 55, 50, 71], ⟨257, true, (110131/500000)⟩⟩, ⟨.polynomial 132, [95, 13, 35, 14, 26, 11, 73], ⟨127, true, (120951/1000000)⟩⟩, ⟨.polynomial 140, [89, 16, 92, 9, 57, 76, 59], ⟨27, true, (2223/15625)⟩⟩, ⟨.polynomial 133, [31, 10, 90, 32, 5, 77, 60], ⟨247, true, (58553/200000)⟩⟩]
def state60 : List Endpoint := [⟨247, true, (58553/200000)⟩, ⟨27, true, (2223/15625)⟩, ⟨127, true, (120951/1000000)⟩, ⟨257, true, (110131/500000)⟩, ⟨568, true, (105327/1000000)⟩, ⟨56, true, (133761/1000000)⟩, ⟨249, true, (513131/1000000)⟩, ⟨47, true, (116719/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 102, [90, 78, 34, 25, 54, 33, 62], ⟨347, true, (147209/500000)⟩⟩, ⟨.polynomial 134, [39, 32, 38, 49, 29, 5, 66], ⟨268, true, (146263/500000)⟩⟩, ⟨.polynomial 103, [100, 82, 40, 57, 31, 62, 78], ⟨269, true, (250893/1000000)⟩⟩, ⟨.polynomial 104, [44, 80, 27, 58, 30, 83, 76], ⟨369, true, (64739/500000)⟩⟩, ⟨.polynomial 123, [45, 82, 43, 56, 62, 55, 69], ⟨78, true, (145251/500000)⟩⟩, ⟨.polynomial 32, [103, 17, 43, 99, 46, 96, 50], ⟨25, true, (3493/12500)⟩⟩, ⟨.polynomial 105, [44, 21, 49, 97, 34, 18, 73], ⟨379, true, (9711/50000)⟩⟩, ⟨.polynomial 124, [40, 0, 32, 39, 96, 22, 64], ⟨789, true, (108523/500000)⟩⟩]
def state61 : List Endpoint := [⟨789, true, (108523/500000)⟩, ⟨379, true, (9711/50000)⟩, ⟨25, true, (3493/12500)⟩, ⟨78, true, (145251/500000)⟩, ⟨369, true, (64739/500000)⟩, ⟨269, true, (250893/1000000)⟩, ⟨268, true, (146263/500000)⟩, ⟨347, true, (147209/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 106, [9, 102, 99], ⟨29, true, (20517/62500)⟩⟩, ⟨.polynomial 107, [59, 14, 97], ⟨35, true, (591767/1000000)⟩⟩, ⟨.polynomial 35, [17, 27, 93], ⟨14, true, (228999/500000)⟩⟩, ⟨.polynomial 108, [85, 105, 43], ⟨47, false, (8329/20000)⟩⟩, ⟨.polynomial 37, [108, 29, 28], ⟨15, true, (95043/250000)⟩⟩, ⟨.polynomial 38, [109, 107, 25], ⟨59, true, (161157/500000)⟩⟩, ⟨.polynomial 109, [31, 70, 93], ⟨16, true, (347761/1000000)⟩⟩, ⟨.polynomial 125, [10, 109, 7], ⟨89, true, (150137/250000)⟩⟩]
def state62 : List Endpoint := [⟨89, true, (150137/250000)⟩, ⟨16, true, (347761/1000000)⟩, ⟨59, true, (161157/500000)⟩, ⟨15, true, (95043/250000)⟩, ⟨47, false, (8329/20000)⟩, ⟨14, true, (228999/500000)⟩, ⟨35, true, (591767/1000000)⟩, ⟨29, true, (20517/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 135, [16, 18, 99], ⟨124, true, (126679/250000)⟩⟩, ⟨.polynomial 110, [39, 14, 98], ⟨249, true, (104659/200000)⟩⟩, ⟨.polynomial 41, [110, 16, 22], ⟨258, true, (490853/1000000)⟩⟩, ⟨.polynomial 42, [21, 28, 98], ⟨126, true, (378651/1000000)⟩⟩, ⟨.polynomial 126, [19, 34, 103], ⟨134, true, (495017/1000000)⟩⟩, ⟨.polynomial 44, [42, 17, 102], ⟨349, true, (376049/1000000)⟩⟩, ⟨.polynomial 45, [110, 18, 102], ⟨359, true, (157739/500000)⟩⟩, ⟨.polynomial 46, [37, 76, 102], ⟨136, true, (204189/500000)⟩⟩]
def state63 : List Endpoint := [⟨136, true, (204189/500000)⟩, ⟨359, true, (157739/500000)⟩, ⟨349, true, (376049/1000000)⟩, ⟨134, true, (495017/1000000)⟩, ⟨126, true, (378651/1000000)⟩, ⟨258, true, (490853/1000000)⟩, ⟨249, true, (104659/200000)⟩, ⟨124, true, (126679/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 47, [38, 17, 39], ⟨139, true, (419441/1000000)⟩⟩, ⟨.polynomial 48, [112, 109, 44], ⟨145, true, (344793/1000000)⟩⟩, ⟨.polynomial 111, [110, 107, 39], ⟨149, true, (372173/1000000)⟩⟩, ⟨.polynomial 112, [47, 108, 104], ⟨489, true, (161619/500000)⟩⟩, ⟨.polynomial 113, [32, 108, 105], ⟨589, true, (291327/1000000)⟩⟩, ⟨.polynomial 50, [108, 107, 37], ⟨168, true, (187153/500000)⟩⟩, ⟨.polynomial 54, [17], ⟨13, true, (95043/250000)⟩⟩, ⟨.polynomial 55, [5], ⟨134, false, (655207/1000000)⟩⟩]
def state64 : List Endpoint := [⟨134, false, (655207/1000000)⟩, ⟨13, true, (95043/250000)⟩, ⟨168, true, (187153/500000)⟩, ⟨589, true, (291327/1000000)⟩, ⟨489, true, (161619/500000)⟩, ⟨149, true, (372173/1000000)⟩, ⟨145, true, (344793/1000000)⟩, ⟨139, true, (419441/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨134, false, (655207/1000000)⟩, ⟨13, true, (95043/250000)⟩, ⟨168, true, (187153/500000)⟩, ⟨589, true, (291327/1000000)⟩, ⟨489, true, (161619/500000)⟩, ⟨149, true, (372173/1000000)⟩, ⟨145, true, (344793/1000000)⟩, ⟨139, true, (419441/1000000)⟩, ⟨136, true, (204189/500000)⟩, ⟨359, true, (157739/500000)⟩, ⟨349, true, (376049/1000000)⟩, ⟨134, true, (495017/1000000)⟩, ⟨126, true, (378651/1000000)⟩, ⟨258, true, (490853/1000000)⟩, ⟨249, true, (104659/200000)⟩, ⟨124, true, (126679/250000)⟩, ⟨89, true, (150137/250000)⟩, ⟨16, true, (347761/1000000)⟩, ⟨59, true, (161157/500000)⟩, ⟨47, false, (8329/20000)⟩, ⟨14, true, (228999/500000)⟩, ⟨35, true, (591767/1000000)⟩, ⟨29, true, (20517/62500)⟩, ⟨379, true, (9711/50000)⟩, ⟨25, true, (3493/12500)⟩, ⟨369, true, (64739/500000)⟩, ⟨269, true, (250893/1000000)⟩, ⟨268, true, (146263/500000)⟩, ⟨347, true, (147209/500000)⟩, ⟨247, true, (58553/200000)⟩, ⟨27, true, (2223/15625)⟩, ⟨127, true, (120951/1000000)⟩, ⟨257, true, (110131/500000)⟩, ⟨568, true, (105327/1000000)⟩, ⟨56, true, (133761/1000000)⟩, ⟨47, true, (116719/500000)⟩, ⟨138, false, (13399/31250)⟩, ⟨128, true, (2089/6250)⟩, ⟨579, true, (68157/500000)⟩, ⟨169, true, (186173/1000000)⟩, ⟨137, true, (107599/1000000)⟩, ⟨179, true, (58811/500000)⟩, ⟨18, true, (73791/200000)⟩, ⟨156, true, (158793/1000000)⟩, ⟨246, true, (89701/500000)⟩, ⟨389, true, (69173/500000)⟩, ⟨358, true, (130027/1000000)⟩, ⟨138, true, (35377/250000)⟩, ⟨38, true, (93759/1000000)⟩, ⟨123, true, (55027/200000)⟩, ⟨479, true, (3213/10000)⟩, ⟨148, true, (1779/4000)⟩, ⟨235, true, (228447/500000)⟩, ⟨158, true, (70477/100000)⟩, ⟨135, true, (70477/100000)⟩, ⟨49, true, (723051/1000000)⟩, ⟨37, true, (290201/1000000)⟩, ⟨236, true, (135447/500000)⟩, ⟨136, false, (109057/200000)⟩, ⟨36, true, (182503/500000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 42, 43, 44, 45, 46, 47, 50, 51, 54, 55, 56, 57, 59, 60, 64, 65, 70, 74, 75, 76, 78, 79, 81, 82, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 55, [11], ⟨145, false, (504983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,8, true⟩, [76, 88, 35, 60, 43, 48, 62], ⟨168, false, (134223/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [72, 89, 93, 59, 32, 58, 97], ⟨67, true, (125133/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [71, 89, 94, 47, 25, 58, 21], ⟨69, true, (378359/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [72, 90, 95, 48, 94, 54, 42], ⟨679, true, (5439/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [70, 46, 95, 36, 57, 59, 14], ⟨357, true, (42273/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [71, 47, 96, 37, 63, 14, 31], ⟨367, true, (21589/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,8, false⟩, [72, 48, 97, 38, 99, 54, 52], ⟨378, true, (11329/100000)⟩⟩]
def state65 : List Endpoint := [⟨378, true, (11329/100000)⟩, ⟨367, true, (21589/100000)⟩, ⟨357, true, (42273/100000)⟩, ⟨679, true, (5439/40000)⟩, ⟨69, true, (378359/1000000)⟩, ⟨67, true, (125133/1000000)⟩, ⟨168, false, (134223/250000)⟩, ⟨145, false, (504983/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [73, 49, 98, 39, 99, 51, 87], ⟨567, true, (5271/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [74, 50, 99, 40, 22, 62, 12], ⟨578, true, (104253/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [75, 51, 100, 41, 37, 12, 86], ⟨678, true, (193741/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [11, 93, 51, 39, 65, 17], ⟨157, true, (156657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [12, 94, 52, 40, 19, 17], ⟨179, true, (60327/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [77, 1, 53, 7, 101, 98, 64], ⟨478, true, (266163/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [72, 92, 7, 54, 15, 31], ⟨17, true, (133461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [14, 58, 98, 101, 111, 36, 16], ⟨36, true, (184431/500000)⟩⟩]
def state66 : List Endpoint := [⟨36, true, (184431/500000)⟩, ⟨17, true, (133461/1000000)⟩, ⟨478, true, (266163/1000000)⟩, ⟨179, true, (60327/500000)⟩, ⟨157, true, (156657/1000000)⟩, ⟨678, true, (193741/1000000)⟩, ⟨578, true, (104253/250000)⟩, ⟨567, true, (5271/50000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [78, 55, 96, 99, 36, 71], ⟨46, true, (8463/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [79, 56, 97, 100, 32, 31], ⟨246, true, (92259/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [80, 57, 98, 101, 29, 28], ⟨346, true, (39011/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [81, 58, 99, 102, 19, 82], ⟨136, false, (21769/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,8, false⟩, [82, 59, 100, 103, 108, 67, 65], ⟨368, true, (109813/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 4,8, true⟩, [83, 60, 101, 104, 72, 25], ⟨468, true, (137579/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [83, 24, 55, 65, 74, 71, 114], ⟨236, true, (141973/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [84, 100, 13, 11, 44, 24, 71], ⟨37, true, (74359/250000)⟩⟩]
def state67 : List Endpoint := [⟨37, true, (74359/250000)⟩, ⟨236, true, (141973/500000)⟩, ⟨468, true, (137579/1000000)⟩, ⟨368, true, (109813/1000000)⟩, ⟨136, false, (21769/40000)⟩, ⟨346, true, (39011/250000)⟩, ⟨246, true, (92259/500000)⟩, ⟨46, true, (8463/40000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [85, 101, 14, 12, 76, 73, 116], ⟨237, true, (56979/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,1, true⟩, [86, 102, 15, 13, 79, 72], ⟨137, true, (5389/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [87, 103, 16, 14, 87], ⟨578, false, (28207/50000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 5,1, false⟩, [0, 16, 60, 18, 15, 80], ⟨156, true, (160947/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 2,1, true⟩, [26, 17, 105, 106, 40, 65], ⟨127, true, (61743/500000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 3,9, true⟩, [27, 18, 106, 107, 92, 54, 74], ⟨379, false, (195433/500000)⟩⟩, ⟨.polynomial 57, [27, 111], ⟨49, true, (724983/1000000)⟩⟩, ⟨.polynomial 58, [22, 109], ⟨135, true, (70527/100000)⟩⟩]
def state68 : List Endpoint := [⟨135, true, (70527/100000)⟩, ⟨49, true, (724983/1000000)⟩, ⟨379, false, (195433/500000)⟩, ⟨127, true, (61743/500000)⟩, ⟨156, true, (160947/1000000)⟩, ⟨578, false, (28207/50000)⟩, ⟨137, true, (5389/50000)⟩, ⟨237, true, (56979/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨135, true, (70527/100000)⟩, ⟨49, true, (724983/1000000)⟩, ⟨379, false, (195433/500000)⟩, ⟨127, true, (61743/500000)⟩, ⟨156, true, (160947/1000000)⟩, ⟨578, false, (28207/50000)⟩, ⟨137, true, (5389/50000)⟩, ⟨237, true, (56979/250000)⟩, ⟨37, true, (74359/250000)⟩, ⟨236, true, (141973/500000)⟩, ⟨468, true, (137579/1000000)⟩, ⟨368, true, (109813/1000000)⟩, ⟨136, false, (21769/40000)⟩, ⟨346, true, (39011/250000)⟩, ⟨246, true, (92259/500000)⟩, ⟨46, true, (8463/40000)⟩, ⟨36, true, (184431/500000)⟩, ⟨17, true, (133461/1000000)⟩, ⟨478, true, (266163/1000000)⟩, ⟨179, true, (60327/500000)⟩, ⟨157, true, (156657/1000000)⟩, ⟨678, true, (193741/1000000)⟩, ⟨578, true, (104253/250000)⟩, ⟨567, true, (5271/50000)⟩, ⟨378, true, (11329/100000)⟩, ⟨367, true, (21589/100000)⟩, ⟨357, true, (42273/100000)⟩, ⟨679, true, (5439/40000)⟩, ⟨69, true, (378359/1000000)⟩, ⟨67, true, (125133/1000000)⟩, ⟨134, false, (655207/1000000)⟩, ⟨13, true, (95043/250000)⟩, ⟨149, true, (372173/1000000)⟩, ⟨359, true, (157739/500000)⟩, ⟨258, true, (490853/1000000)⟩, ⟨89, true, (150137/250000)⟩, ⟨59, true, (161157/500000)⟩, ⟨47, false, (8329/20000)⟩, ⟨29, true, (20517/62500)⟩, ⟨379, true, (9711/50000)⟩, ⟨25, true, (3493/12500)⟩, ⟨369, true, (64739/500000)⟩, ⟨269, true, (250893/1000000)⟩, ⟨347, true, (147209/500000)⟩, ⟨247, true, (58553/200000)⟩, ⟨27, true, (2223/15625)⟩, ⟨257, true, (110131/500000)⟩, ⟨568, true, (105327/1000000)⟩, ⟨56, true, (133761/1000000)⟩, ⟨47, true, (116719/500000)⟩, ⟨138, false, (13399/31250)⟩, ⟨358, true, (130027/1000000)⟩, ⟨38, true, (93759/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 37, 41, 45, 48, 50, 51, 54, 55, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 78, 80, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 59, [23, 71], ⟨158, true, (70527/100000)⟩⟩, ⟨.polynomial 61, [17, 49, 81], ⟨35, true, (595623/1000000)⟩⟩, ⟨.polynomial 62, [10, 88, 41], ⟨39, true, (36541/62500)⟩⟩, ⟨.polynomial 63, [18, 51, 82], ⟨45, true, (6849/15625)⟩⟩, ⟨.polynomial 141, [53, 21, 79], ⟨14, true, (459899/1000000)⟩⟩, ⟨.polynomial 64, [71, 33, 78], ⟨46, false, (359391/1000000)⟩⟩, ⟨.polynomial 114, [94, 23, 26], ⟨15, true, (191559/500000)⟩⟩, ⟨.polynomial 66, [24, 36, 78], ⟨16, true, (175797/500000)⟩⟩]
def state69 : List Endpoint := [⟨16, true, (175797/500000)⟩, ⟨15, true, (191559/500000)⟩, ⟨46, false, (359391/1000000)⟩, ⟨14, true, (459899/1000000)⟩, ⟨45, true, (6849/15625)⟩, ⟨39, true, (36541/62500)⟩, ⟨35, true, (595623/1000000)⟩, ⟨158, true, (70527/100000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 67, [17, 92, 88], ⟨235, true, (234973/500000)⟩⟩, ⟨.polynomial 136, [53, 12, 84], ⟨124, true, (509251/1000000)⟩⟩, ⟨.polynomial 115, [24, 52, 83], ⟨249, true, (528411/1000000)⟩⟩, ⟨.polynomial 68, [57, 14, 31], ⟨125, true, (100081/200000)⟩⟩, ⟨.polynomial 127, [55, 18, 87], ⟨134, true, (247599/500000)⟩⟩, ⟨.polynomial 70, [26, 54, 86], ⟨349, true, (189261/500000)⟩⟩, ⟨.polynomial 71, [20, 53, 33], ⟨139, true, (211327/500000)⟩⟩, ⟨.polynomial 72, [94, 91, 19], ⟨145, true, (346947/1000000)⟩⟩]
def state70 : List Endpoint := [⟨145, true, (346947/1000000)⟩, ⟨139, true, (211327/500000)⟩, ⟨349, true, (189261/500000)⟩, ⟨134, true, (247599/500000)⟩, ⟨125, true, (100081/200000)⟩, ⟨249, true, (528411/1000000)⟩, ⟨124, true, (509251/1000000)⟩, ⟨235, true, (234973/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 73, [95, 90, 39], ⟨457, true, (14571/50000)⟩⟩, ⟨.polynomial 74, [92, 35, 87], ⟨148, true, (452163/1000000)⟩⟩, ⟨.polynomial 75, [92, 91, 45], ⟨479, true, (12879/40000)⟩⟩, ⟨.polynomial 76, [29, 92, 88], ⟨489, true, (323579/1000000)⟩⟩, ⟨.polynomial 77, [91, 90, 41], ⟨168, true, (379741/1000000)⟩⟩, ⟨.polynomial 2, [111, 22, 59, 110, 88], ⟨24, true, (40923/200000)⟩⟩, ⟨.polynomial 128, [112, 57, 60, 74, 89], ⟨28, true, (667/6250)⟩⟩, ⟨.polynomial 6, [113, 23, 54, 14, 91], ⟨123, true, (142221/500000)⟩⟩]
def state71 : List Endpoint := [⟨123, true, (142221/500000)⟩, ⟨28, true, (667/6250)⟩, ⟨24, true, (40923/200000)⟩, ⟨168, true, (379741/1000000)⟩, ⟨489, true, (323579/1000000)⟩, ⟨479, true, (12879/40000)⟩, ⟨148, true, (452163/1000000)⟩, ⟨457, true, (14571/50000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 137, [114, 75, 22, 109, 87], ⟨38, true, (47303/500000)⟩⟩, ⟨.polynomial 79, [115, 58, 22, 16, 93], ⟨239, true, (70827/200000)⟩⟩, ⟨.polynomial 142, [2, 107, 111, 13, 76], ⟨234, true, (10569/62500)⟩⟩, ⟨.polynomial 7, [3, 78, 112, 27, 90], ⟨138, true, (143797/1000000)⟩⟩, ⟨.polynomial 8, [110, 0, 109, 28, 58], ⟨358, true, (32779/250000)⟩⟩, ⟨.polynomial 80, [110, 14, 15, 1, 59], ⟨389, true, (17883/125000)⟩⟩, ⟨.polynomial 9, [25, 103, 31, 106, 85], ⟨46, true, (106131/500000)⟩⟩, ⟨.polynomial 143, [4, 13, 21, 112, 61], ⟨248, true, (94491/500000)⟩⟩]
def state72 : List Endpoint := [⟨248, true, (94491/500000)⟩, ⟨46, true, (106131/500000)⟩, ⟨389, true, (17883/125000)⟩, ⟨358, true, (32779/250000)⟩, ⟨138, true, (143797/1000000)⟩, ⟨234, true, (10569/62500)⟩, ⟨239, true, (70827/200000)⟩, ⟨38, true, (47303/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 10, [22, 105, 21, 108, 87], ⟨246, true, (185889/1000000)⟩⟩, ⟨.polynomial 11, [20, 106, 19, 109, 88], ⟨346, true, (3913/25000)⟩⟩, ⟨.polynomial 81, [110, 14, 16, 107, 89], ⟨468, true, (17371/125000)⟩⟩, ⟨.polynomial 85, [55, 82, 34, 58, 40], ⟨156, true, (161041/1000000)⟩⟩, ⟨.polynomial 118, [67, 35, 29, 8, 93], ⟨18, true, (941/2500)⟩⟩, ⟨.polynomial 86, [68, 108, 29, 43, 49], ⟨17, true, (33649/250000)⟩⟩, ⟨.polynomial 88, [38, 113, 44, 22, 68], ⟨157, true, (157177/1000000)⟩⟩, ⟨.polynomial 119, [45, 71, 24, 114, 69], ⟨179, true, (121213/1000000)⟩⟩]
def state73 : List Endpoint := [⟨179, true, (121213/1000000)⟩, ⟨157, true, (157177/1000000)⟩, ⟨17, true, (33649/250000)⟩, ⟨18, true, (941/2500)⟩, ⟨156, true, (161041/1000000)⟩, ⟨468, true, (17371/125000)⟩, ⟨346, true, (3913/25000)⟩, ⟨246, true, (185889/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨179, true, (121213/1000000)⟩, ⟨157, true, (157177/1000000)⟩, ⟨17, true, (33649/250000)⟩, ⟨18, true, (941/2500)⟩, ⟨156, true, (161041/1000000)⟩, ⟨468, true, (17371/125000)⟩, ⟨346, true, (3913/25000)⟩, ⟨246, true, (185889/1000000)⟩, ⟨248, true, (94491/500000)⟩, ⟨46, true, (106131/500000)⟩, ⟨389, true, (17883/125000)⟩, ⟨358, true, (32779/250000)⟩, ⟨138, true, (143797/1000000)⟩, ⟨239, true, (70827/200000)⟩, ⟨38, true, (47303/500000)⟩, ⟨123, true, (142221/500000)⟩, ⟨28, true, (667/6250)⟩, ⟨24, true, (40923/200000)⟩, ⟨168, true, (379741/1000000)⟩, ⟨479, true, (12879/40000)⟩, ⟨148, true, (452163/1000000)⟩, ⟨457, true, (14571/50000)⟩, ⟨349, true, (189261/500000)⟩, ⟨134, true, (247599/500000)⟩, ⟨125, true, (100081/200000)⟩, ⟨235, true, (234973/500000)⟩, ⟨16, true, (175797/500000)⟩, ⟨15, true, (191559/500000)⟩, ⟨46, false, (359391/1000000)⟩, ⟨45, true, (6849/15625)⟩, ⟨39, true, (36541/62500)⟩, ⟨35, true, (595623/1000000)⟩, ⟨158, true, (70527/100000)⟩, ⟨135, true, (70527/100000)⟩, ⟨49, true, (724983/1000000)⟩, ⟨379, false, (195433/500000)⟩, ⟨237, true, (56979/250000)⟩, ⟨37, true, (74359/250000)⟩, ⟨236, true, (141973/500000)⟩, ⟨368, true, (109813/1000000)⟩, ⟨36, true, (184431/500000)⟩, ⟨578, true, (104253/250000)⟩, ⟨378, true, (11329/100000)⟩, ⟨367, true, (21589/100000)⟩, ⟨357, true, (42273/100000)⟩, ⟨69, true, (378359/1000000)⟩, ⟨67, true, (125133/1000000)⟩, ⟨134, false, (655207/1000000)⟩, ⟨13, true, (95043/250000)⟩, ⟨359, true, (157739/500000)⟩, ⟨258, true, (490853/1000000)⟩, ⟨59, true, (161157/500000)⟩, ⟨47, false, (8329/20000)⟩, ⟨29, true, (20517/62500)⟩, ⟨25, true, (3493/12500)⟩, ⟨369, true, (64739/500000)⟩, ⟨269, true, (250893/1000000)⟩, ⟨27, true, (2223/15625)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 27, 28, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 47, 48, 49, 51, 56, 62, 64, 65, 66, 68, 69, 70, 71, 73, 74, 76, 77, 78, 80, 81, 82, 85, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 17, [33, 75, 12, 1, 59], ⟨137, true, (10837/100000)⟩⟩, ⟨.polynomial 89, [27, 79, 46, 82, 29], ⟨169, true, (18889/100000)⟩⟩, ⟨.polynomial 19, [95, 21, 93, 23, 54], ⟨579, true, (6849/50000)⟩⟩, ⟨.polynomial 92, [27, 17, 35, 98, 53, 51, 76], ⟨128, true, (34883/100000)⟩⟩, ⟨.polynomial 138, [51, 73, 24, 34, 90, 96, 38], ⟨138, false, (102363/250000)⟩⟩, ⟨.polynomial 144, [99, 93, 27, 62, 39, 41, 77], ⟨247, true, (19021/62500)⟩⟩, ⟨.polynomial 129, [46, 94, 61, 63, 51, 42, 78], ⟨267, true, (171187/1000000)⟩⟩, ⟨.polynomial 121, [56, 23, 58, 97, 37, 57, 80], ⟨289, true, (408319/1000000)⟩⟩]
def state74 : List Endpoint := [⟨289, true, (408319/1000000)⟩, ⟨267, true, (171187/1000000)⟩, ⟨247, true, (19021/62500)⟩, ⟨138, false, (102363/250000)⟩, ⟨128, true, (34883/100000)⟩, ⟨579, true, (6849/50000)⟩, ⟨169, true, (18889/100000)⟩, ⟨137, true, (10837/100000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 96, [84, 0, 83, 64, 26, 96, 71], ⟨678, true, (6129/31250)⟩⟩, ⟨.polynomial 99, [38, 8, 30, 57, 102, 32, 71], ⟨47, true, (237971/1000000)⟩⟩, ⟨.polynomial 28, [27, 87, 44, 99, 63, 94, 75], ⟨56, true, (134697/1000000)⟩⟩, ⟨.polynomial 131, [31, 96, 23, 95, 97, 15, 58], ⟨568, true, (13431/125000)⟩⟩, ⟨.polynomial 101, [107, 9, 25, 105, 65, 56, 84], ⟨257, true, (227221/1000000)⟩⟩, ⟨.polynomial 132, [108, 14, 38, 15, 67, 12, 86], ⟨127, true, (2519/20000)⟩⟩, ⟨.polynomial 140, [102, 17, 105, 10, 67, 89, 72], ⟨27, true, (145993/1000000)⟩⟩, ⟨.polynomial 102, [102, 90, 36, 27, 59, 35, 74], ⟨347, true, (302519/1000000)⟩⟩]
def state75 : List Endpoint := [⟨347, true, (302519/1000000)⟩, ⟨27, true, (145993/1000000)⟩, ⟨127, true, (2519/20000)⟩, ⟨257, true, (227221/1000000)⟩, ⟨568, true, (13431/125000)⟩, ⟨56, true, (134697/1000000)⟩, ⟨47, true, (237971/1000000)⟩, ⟨678, true, (6129/31250)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 134, [41, 34, 40, 55, 31, 4, 78], ⟨268, true, (19213/62500)⟩⟩, ⟨.polynomial 103, [112, 94, 42, 62, 71, 72, 90], ⟨269, true, (129637/500000)⟩⟩, ⟨.polynomial 104, [49, 92, 29, 63, 32, 95, 88], ⟨369, true, (26169/200000)⟩⟩, ⟨.polynomial 123, [50, 94, 46, 61, 67, 60, 81], ⟨78, true, (299677/1000000)⟩⟩, ⟨.polynomial 32, [115, 17, 45, 111, 51, 108, 55], ⟨25, true, (143063/500000)⟩⟩, ⟨.polynomial 105, [46, 21, 54, 109, 36, 18, 85], ⟨379, true, (200077/1000000)⟩⟩, ⟨.polynomial 124, [42, 0, 34, 41, 108, 22, 69], ⟨789, true, (112971/500000)⟩⟩, ⟨.polynomial 106, [8, 114, 111], ⟨29, true, (331993/1000000)⟩⟩]
def state76 : List Endpoint := [⟨29, true, (331993/1000000)⟩, ⟨789, true, (112971/500000)⟩, ⟨379, true, (200077/1000000)⟩, ⟨25, true, (143063/500000)⟩, ⟨78, true, (299677/1000000)⟩, ⟨369, true, (26169/200000)⟩, ⟨269, true, (129637/500000)⟩, ⟨268, true, (19213/62500)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨29, true, (331993/1000000)⟩, ⟨789, true, (112971/500000)⟩, ⟨379, true, (200077/1000000)⟩, ⟨25, true, (143063/500000)⟩, ⟨78, true, (299677/1000000)⟩, ⟨369, true, (26169/200000)⟩, ⟨269, true, (129637/500000)⟩, ⟨268, true, (19213/62500)⟩, ⟨347, true, (302519/1000000)⟩, ⟨27, true, (145993/1000000)⟩, ⟨127, true, (2519/20000)⟩, ⟨257, true, (227221/1000000)⟩, ⟨568, true, (13431/125000)⟩, ⟨56, true, (134697/1000000)⟩, ⟨47, true, (237971/1000000)⟩, ⟨678, true, (6129/31250)⟩, ⟨267, true, (171187/1000000)⟩, ⟨247, true, (19021/62500)⟩, ⟨138, false, (102363/250000)⟩, ⟨128, true, (34883/100000)⟩, ⟨579, true, (6849/50000)⟩, ⟨169, true, (18889/100000)⟩, ⟨137, true, (10837/100000)⟩, ⟨179, true, (121213/1000000)⟩, ⟨157, true, (157177/1000000)⟩, ⟨17, true, (33649/250000)⟩, ⟨18, true, (941/2500)⟩, ⟨156, true, (161041/1000000)⟩, ⟨468, true, (17371/125000)⟩, ⟨346, true, (3913/25000)⟩, ⟨246, true, (185889/1000000)⟩, ⟨248, true, (94491/500000)⟩, ⟨46, true, (106131/500000)⟩, ⟨389, true, (17883/125000)⟩, ⟨358, true, (32779/250000)⟩, ⟨138, true, (143797/1000000)⟩, ⟨38, true, (47303/500000)⟩, ⟨123, true, (142221/500000)⟩, ⟨479, true, (12879/40000)⟩, ⟨148, true, (452163/1000000)⟩, ⟨235, true, (234973/500000)⟩, ⟨158, true, (70527/100000)⟩, ⟨135, true, (70527/100000)⟩, ⟨49, true, (724983/1000000)⟩, ⟨37, true, (74359/250000)⟩, ⟨236, true, (141973/500000)⟩, ⟨36, true, (184431/500000)⟩, ⟨367, true, (21589/100000)⟩, ⟨69, true, (378359/1000000)⟩, ⟨67, true, (125133/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 43, 44, 49, 56, 57, 58, 61, 62, 64, 67, 69, 70, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 107, [46, 13, 77], ⟨35, true, (596559/1000000)⟩⟩, ⟨.polynomial 35, [15, 26, 73], ⟨14, true, (465567/1000000)⟩⟩, ⟨.polynomial 108, [65, 85, 40], ⟨47, false, (16631/40000)⟩⟩, ⟨.polynomial 37, [88, 28, 27], ⟨15, true, (384773/1000000)⟩⟩, ⟨.polynomial 38, [89, 87, 24], ⟨59, true, (16149/50000)⟩⟩, ⟨.polynomial 109, [30, 54, 73], ⟨16, true, (352729/1000000)⟩⟩, ⟨.polynomial 125, [10, 89, 7], ⟨89, true, (618619/1000000)⟩⟩, ⟨.polynomial 135, [24, 17, 79], ⟨124, true, (261643/500000)⟩⟩]
def state77 : List Endpoint := [⟨124, true, (261643/500000)⟩, ⟨89, true, (618619/1000000)⟩, ⟨16, true, (352729/1000000)⟩, ⟨59, true, (16149/50000)⟩, ⟨15, true, (384773/1000000)⟩, ⟨47, false, (16631/40000)⟩, ⟨14, true, (465567/1000000)⟩, ⟨35, true, (596559/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 110, [38, 14, 78], ⟨249, true, (538163/1000000)⟩⟩, ⟨.polynomial 41, [90, 16, 21], ⟨258, true, (31741/62500)⟩⟩, ⟨.polynomial 42, [20, 26, 78], ⟨126, true, (390137/1000000)⟩⟩, ⟨.polynomial 126, [19, 33, 83], ⟨134, true, (503889/1000000)⟩⟩, ⟨.polynomial 44, [41, 17, 82], ⟨349, true, (76073/200000)⟩⟩, ⟨.polynomial 45, [90, 18, 82], ⟨359, true, (63369/200000)⟩⟩, ⟨.polynomial 46, [36, 61, 82], ⟨136, true, (20863/50000)⟩⟩, ⟨.polynomial 47, [37, 17, 38], ⟨139, true, (21483/50000)⟩⟩]
def state78 : List Endpoint := [⟨139, true, (21483/50000)⟩, ⟨136, true, (20863/50000)⟩, ⟨359, true, (63369/200000)⟩, ⟨349, true, (76073/200000)⟩, ⟨134, true, (503889/1000000)⟩, ⟨126, true, (390137/1000000)⟩, ⟨258, true, (31741/62500)⟩, ⟨249, true, (538163/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 48, [92, 89, 43], ⟨145, true, (347041/1000000)⟩⟩, ⟨.polynomial 111, [90, 87, 38], ⟨149, true, (37489/100000)⟩⟩, ⟨.polynomial 112, [46, 88, 84], ⟨489, true, (40621/125000)⟩⟩, ⟨.polynomial 113, [31, 88, 85], ⟨589, true, (36681/125000)⟩⟩, ⟨.polynomial 50, [88, 87, 35], ⟨168, true, (23883/62500)⟩⟩, ⟨.polynomial 54, [17], ⟨13, true, (384773/1000000)⟩⟩, ⟨.polynomial 55, [5], ⟨134, false, (652959/1000000)⟩⟩, ⟨.polynomial 55, [11], ⟨145, false, (496111/1000000)⟩⟩]
def state79 : List Endpoint := [⟨145, false, (496111/1000000)⟩, ⟨134, false, (652959/1000000)⟩, ⟨13, true, (384773/1000000)⟩, ⟨168, true, (23883/62500)⟩, ⟨589, true, (36681/125000)⟩, ⟨489, true, (40621/125000)⟩, ⟨149, true, (37489/100000)⟩, ⟨145, true, (347041/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,8, true⟩, [89, 101, 37, 70, 50, 59, 75], ⟨168, false, (106937/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [88, 95, 73, 57, 3, 2, 78], ⟨136, false, (8496/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [86, 103, 107, 71, 35, 70, 111], ⟨67, true, (63281/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [85, 103, 108, 57, 27, 70, 22], ⟨69, true, (18981/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [86, 104, 109, 58, 108, 66, 48], ⟨679, true, (34167/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [84, 52, 109, 39, 69, 71, 15], ⟨357, true, (427839/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [85, 53, 110, 40, 75, 15, 35], ⟨367, true, (111291/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,8, false⟩, [86, 54, 111, 41, 113, 66, 64], ⟨378, true, (28847/250000)⟩⟩]
def state80 : List Endpoint := [⟨378, true, (28847/250000)⟩, ⟨367, true, (111291/500000)⟩, ⟨357, true, (427839/1000000)⟩, ⟨679, true, (34167/250000)⟩, ⟨69, true, (18981/50000)⟩, ⟨67, true, (63281/500000)⟩, ⟨136, false, (8496/15625)⟩, ⟨168, false, (106937/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [87, 55, 112, 42, 63, 71, 13], ⟨478, true, (273429/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [88, 56, 113, 43, 114, 60, 102], ⟨567, true, (26461/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [89, 57, 114, 44, 24, 75, 14], ⟨578, true, (423943/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [90, 58, 115, 45, 42, 14, 101], ⟨678, true, (200333/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [13, 108, 58, 44, 78, 19], ⟨157, true, (4939/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [14, 109, 59, 45, 21, 19], ⟨179, true, (24683/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 106, 7, 60, 16, 32], ⟨17, true, (13611/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 6, 0,3, false⟩, [15, 66, 112, 115, 125, 38, 17], ⟨36, true, (92961/250000)⟩⟩]
def state81 : List Endpoint := [⟨36, true, (92961/250000)⟩, ⟨17, true, (13611/100000)⟩, ⟨179, true, (24683/200000)⟩, ⟨157, true, (4939/31250)⟩, ⟨678, true, (200333/1000000)⟩, ⟨578, true, (423943/1000000)⟩, ⟨567, true, (26461/250000)⟩, ⟨478, true, (273429/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨36, true, (92961/250000)⟩, ⟨17, true, (13611/100000)⟩, ⟨179, true, (24683/200000)⟩, ⟨157, true, (4939/31250)⟩, ⟨678, true, (200333/1000000)⟩, ⟨578, true, (423943/1000000)⟩, ⟨567, true, (26461/250000)⟩, ⟨478, true, (273429/1000000)⟩, ⟨378, true, (28847/250000)⟩, ⟨367, true, (111291/500000)⟩, ⟨357, true, (427839/1000000)⟩, ⟨679, true, (34167/250000)⟩, ⟨69, true, (18981/50000)⟩, ⟨67, true, (63281/500000)⟩, ⟨168, false, (106937/200000)⟩, ⟨134, false, (652959/1000000)⟩, ⟨13, true, (384773/1000000)⟩, ⟨168, true, (23883/62500)⟩, ⟨489, true, (40621/125000)⟩, ⟨149, true, (37489/100000)⟩, ⟨359, true, (63369/200000)⟩, ⟨349, true, (76073/200000)⟩, ⟨134, true, (503889/1000000)⟩, ⟨126, true, (390137/1000000)⟩, ⟨258, true, (31741/62500)⟩, ⟨249, true, (538163/1000000)⟩, ⟨124, true, (261643/500000)⟩, ⟨89, true, (618619/1000000)⟩, ⟨47, false, (16631/40000)⟩, ⟨14, true, (465567/1000000)⟩, ⟨35, true, (596559/1000000)⟩, ⟨29, true, (331993/1000000)⟩, ⟨379, true, (200077/1000000)⟩, ⟨25, true, (143063/500000)⟩, ⟨369, true, (26169/200000)⟩, ⟨269, true, (129637/500000)⟩, ⟨347, true, (302519/1000000)⟩, ⟨27, true, (145993/1000000)⟩, ⟨257, true, (227221/1000000)⟩, ⟨568, true, (13431/125000)⟩, ⟨56, true, (134697/1000000)⟩, ⟨47, true, (237971/1000000)⟩, ⟨247, true, (19021/62500)⟩, ⟨138, false, (102363/250000)⟩, ⟨128, true, (34883/100000)⟩, ⟨169, true, (18889/100000)⟩, ⟨156, true, (161041/1000000)⟩, ⟨389, true, (17883/125000)⟩, ⟨358, true, (32779/250000)⟩, ⟨138, true, (143797/1000000)⟩, ⟨38, true, (47303/500000)⟩, ⟨123, true, (142221/500000)⟩, ⟨148, true, (452163/1000000)⟩, ⟨235, true, (234973/500000)⟩, ⟨158, true, (70527/100000)⟩, ⟨135, true, (70527/100000)⟩, ⟨49, true, (724983/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 39, 40, 42, 43, 45, 46, 48, 49, 51, 52, 53, 54, 57, 58, 59, 61, 67, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [59, 45, 77, 80, 29, 56], ⟨46, true, (213277/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [60, 46, 78, 81, 27, 26], ⟨246, true, (3803/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [61, 47, 79, 82, 24, 23], ⟨346, true, (158407/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,1, false⟩, [62, 48, 80, 83, 18, 63], ⟨136, false, (108667/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,8, false⟩, [63, 49, 81, 84, 89, 53, 51], ⟨368, true, (27767/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 4,8, true⟩, [64, 50, 82, 85, 57, 23], ⟨468, true, (139217/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [64, 23, 45, 52, 59, 57, 95], ⟨236, true, (73819/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [65, 81, 12, 10, 37, 23, 57], ⟨37, true, (303129/1000000)⟩⟩]
def state82 : List Endpoint := [⟨37, true, (303129/1000000)⟩, ⟨236, true, (73819/250000)⟩, ⟨468, true, (139217/1000000)⟩, ⟨368, true, (27767/250000)⟩, ⟨136, false, (108667/200000)⟩, ⟨346, true, (158407/1000000)⟩, ⟨246, true, (3803/20000)⟩, ⟨46, true, (213277/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [66, 82, 13, 11, 61, 59, 97], ⟨237, true, (235807/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,1, true⟩, [67, 83, 14, 12, 64, 58], ⟨137, true, (27131/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [68, 84, 15, 13, 68], ⟨578, false, (562749/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 5,1, false⟩, [0, 15, 50, 17, 14, 65], ⟨156, true, (81413/500000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 2,1, true⟩, [26, 16, 86, 87, 35, 56], ⟨127, true, (128531/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 3,9, true⟩, [27, 17, 87, 88, 73, 47, 60], ⟨379, false, (388659/1000000)⟩⟩, ⟨.polynomial 57, [27, 92], ⟨49, true, (181603/250000)⟩⟩, ⟨.polynomial 58, [21, 90], ⟨135, true, (352847/500000)⟩⟩]
def state83 : List Endpoint := [⟨135, true, (352847/500000)⟩, ⟨49, true, (181603/250000)⟩, ⟨379, false, (388659/1000000)⟩, ⟨127, true, (128531/1000000)⟩, ⟨156, true, (81413/500000)⟩, ⟨578, false, (562749/1000000)⟩, ⟨137, true, (27131/250000)⟩, ⟨237, true, (235807/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 59, [22, 91], ⟨158, true, (352847/500000)⟩⟩, ⟨.polynomial 61, [17, 57, 101], ⟨35, true, (599541/1000000)⟩⟩, ⟨.polynomial 62, [10, 108, 50], ⟨39, true, (298103/500000)⟩⟩, ⟨.polynomial 63, [18, 59, 102], ⟨45, true, (220487/500000)⟩⟩, ⟨.polynomial 141, [61, 21, 99], ⟨14, true, (467081/1000000)⟩⟩, ⟨.polynomial 64, [91, 33, 98], ⟨46, false, (35813/100000)⟩⟩, ⟨.polynomial 114, [114, 23, 25], ⟨15, true, (193579/500000)⟩⟩, ⟨.polynomial 66, [24, 36, 98], ⟨16, true, (44459/125000)⟩⟩]
def state84 : List Endpoint := [⟨16, true, (44459/125000)⟩, ⟨15, true, (193579/500000)⟩, ⟨46, false, (35813/100000)⟩, ⟨14, true, (467081/1000000)⟩, ⟨45, true, (220487/500000)⟩, ⟨39, true, (298103/500000)⟩, ⟨35, true, (599541/1000000)⟩, ⟨158, true, (352847/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 67, [17, 112, 108], ⟨235, true, (120319/250000)⟩⟩, ⟨.polynomial 136, [67, 12, 104], ⟨124, true, (525867/1000000)⟩⟩, ⟨.polynomial 115, [24, 61, 103], ⟨249, true, (67803/125000)⟩⟩, ⟨.polynomial 68, [65, 14, 30], ⟨125, true, (2569/5000)⟩⟩, ⟨.polynomial 145, [15, 115, 30], ⟨129, true, (172473/500000)⟩⟩, ⟨.polynomial 127, [65, 19, 108], ⟨134, true, (504043/1000000)⟩⟩, ⟨.polynomial 127, [45, 20, 109], ⟨347, false, (90287/200000)⟩⟩, ⟨.polynomial 70, [28, 65, 108], ⟨349, true, (95563/250000)⟩⟩]
def state85 : List Endpoint := [⟨349, true, (95563/250000)⟩, ⟨347, false, (90287/200000)⟩, ⟨134, true, (504043/1000000)⟩, ⟨129, true, (172473/500000)⟩, ⟨125, true, (2569/5000)⟩, ⟨249, true, (67803/125000)⟩, ⟨124, true, (525867/1000000)⟩, ⟨235, true, (120319/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 71, [22, 64, 34], ⟨139, true, (27001/62500)⟩⟩, ⟨.polynomial 72, [116, 113, 21], ⟨145, true, (174413/500000)⟩⟩, ⟨.polynomial 73, [117, 112, 40], ⟨457, true, (72961/250000)⟩⟩, ⟨.polynomial 74, [114, 42, 109], ⟨148, true, (459429/1000000)⟩⟩, ⟨.polynomial 75, [114, 113, 47], ⟨479, true, (80667/250000)⟩⟩, ⟨.polynomial 76, [31, 114, 110], ⟨489, true, (325217/1000000)⟩⟩, ⟨.polynomial 77, [113, 112, 42], ⟨168, true, (386333/1000000)⟩⟩, ⟨.polynomial 2, [133, 24, 70, 132, 110], ⟨24, true, (206157/1000000)⟩⟩]
def state86 : List Endpoint := [⟨24, true, (206157/1000000)⟩, ⟨168, true, (386333/1000000)⟩, ⟨489, true, (325217/1000000)⟩, ⟨479, true, (80667/250000)⟩, ⟨148, true, (459429/1000000)⟩, ⟨457, true, (72961/250000)⟩, ⟨145, true, (174413/500000)⟩, ⟨139, true, (27001/62500)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨24, true, (206157/1000000)⟩, ⟨168, true, (386333/1000000)⟩, ⟨489, true, (325217/1000000)⟩, ⟨479, true, (80667/250000)⟩, ⟨148, true, (459429/1000000)⟩, ⟨457, true, (72961/250000)⟩, ⟨145, true, (174413/500000)⟩, ⟨139, true, (27001/62500)⟩, ⟨349, true, (95563/250000)⟩, ⟨347, false, (90287/200000)⟩, ⟨134, true, (504043/1000000)⟩, ⟨129, true, (172473/500000)⟩, ⟨125, true, (2569/5000)⟩, ⟨249, true, (67803/125000)⟩, ⟨124, true, (525867/1000000)⟩, ⟨235, true, (120319/250000)⟩, ⟨16, true, (44459/125000)⟩, ⟨15, true, (193579/500000)⟩, ⟨46, false, (35813/100000)⟩, ⟨14, true, (467081/1000000)⟩, ⟨45, true, (220487/500000)⟩, ⟨39, true, (298103/500000)⟩, ⟨35, true, (599541/1000000)⟩, ⟨158, true, (352847/500000)⟩, ⟨135, true, (352847/500000)⟩, ⟨49, true, (181603/250000)⟩, ⟨379, false, (388659/1000000)⟩, ⟨578, false, (562749/1000000)⟩, ⟨137, true, (27131/250000)⟩, ⟨237, true, (235807/1000000)⟩, ⟨37, true, (303129/1000000)⟩, ⟨236, true, (73819/250000)⟩, ⟨368, true, (27767/250000)⟩, ⟨136, false, (108667/200000)⟩, ⟨36, true, (92961/250000)⟩, ⟨157, true, (4939/31250)⟩, ⟨578, true, (423943/1000000)⟩, ⟨567, true, (26461/250000)⟩, ⟨378, true, (28847/250000)⟩, ⟨367, true, (111291/500000)⟩, ⟨357, true, (427839/1000000)⟩, ⟨69, true, (18981/50000)⟩, ⟨67, true, (63281/500000)⟩, ⟨134, false, (652959/1000000)⟩, ⟨13, true, (384773/1000000)⟩, ⟨149, true, (37489/100000)⟩, ⟨359, true, (63369/200000)⟩, ⟨258, true, (31741/62500)⟩, ⟨89, true, (618619/1000000)⟩, ⟨47, false, (16631/40000)⟩, ⟨29, true, (331993/1000000)⟩, ⟨25, true, (143063/500000)⟩, ⟨369, true, (26169/200000)⟩, ⟨269, true, (129637/500000)⟩, ⟨27, true, (145993/1000000)⟩, ⟨568, true, (13431/125000)⟩, ⟨138, false, (102363/250000)⟩, ⟨389, true, (17883/125000)⟩, ⟨358, true, (32779/250000)⟩, ⟨38, true, (47303/500000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 35, 36, 40, 43, 45, 46, 48, 49, 50, 52, 53, 55, 56, 59, 60, 64, 67, 68, 71, 73, 74, 75, 77, 79, 83, 87, 88, 90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 128, [97, 48, 50, 59, 74], ⟨28, true, (109567/1000000)⟩⟩, ⟨.polynomial 6, [98, 25, 45, 16, 76], ⟨123, true, (292083/1000000)⟩⟩, ⟨.polynomial 79, [99, 48, 23, 17, 77], ⟨239, true, (368471/1000000)⟩⟩, ⟨.polynomial 146, [100, 60, 24, 95, 72], ⟨38, true, (96381/1000000)⟩⟩, ⟨.polynomial 142, [2, 92, 96, 14, 60], ⟨234, true, (90413/500000)⟩⟩, ⟨.polynomial 7, [3, 63, 97, 29, 75], ⟨138, true, (145691/1000000)⟩⟩, ⟨.polynomial 8, [95, 0, 94, 30, 49], ⟨358, true, (66019/500000)⟩⟩, ⟨.polynomial 80, [95, 14, 15, 1, 50], ⟨389, true, (146821/1000000)⟩⟩]
def state87 : List Endpoint := [⟨389, true, (146821/1000000)⟩, ⟨358, true, (66019/500000)⟩, ⟨138, true, (145691/1000000)⟩, ⟨234, true, (90413/500000)⟩, ⟨38, true, (96381/1000000)⟩, ⟨239, true, (368471/1000000)⟩, ⟨123, true, (292083/1000000)⟩, ⟨28, true, (109567/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 9, [27, 88, 33, 91, 70], ⟨46, true, (42761/200000)⟩⟩, ⟨.polynomial 143, [4, 13, 23, 97, 52], ⟨248, true, (202129/1000000)⟩⟩, ⟨.polynomial 10, [24, 90, 23, 93, 72], ⟨246, true, (11961/62500)⟩⟩, ⟨.polynomial 11, [21, 91, 19, 94, 73], ⟨346, true, (39693/250000)⟩⟩, ⟨.polynomial 81, [95, 14, 16, 92, 74], ⟨468, true, (140563/1000000)⟩⟩, ⟨.polynomial 85, [48, 68, 36, 50, 40], ⟨156, true, (81453/500000)⟩⟩, ⟨.polynomial 118, [58, 37, 31, 8, 78], ⟨18, true, (3819/10000)⟩⟩, ⟨.polynomial 86, [59, 93, 31, 43, 48], ⟨17, true, (1369/10000)⟩⟩]
def state88 : List Endpoint := [⟨17, true, (1369/10000)⟩, ⟨18, true, (3819/10000)⟩, ⟨156, true, (81453/500000)⟩, ⟨468, true, (140563/1000000)⟩, ⟨346, true, (39693/250000)⟩, ⟨246, true, (11961/62500)⟩, ⟨248, true, (202129/1000000)⟩, ⟨46, true, (42761/200000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 88, [40, 98, 44, 22, 59], ⟨157, true, (158487/1000000)⟩⟩, ⟨.polynomial 119, [45, 62, 24, 99, 60], ⟨179, true, (123839/1000000)⟩⟩, ⟨.polynomial 17, [42, 95, 12, 1, 79], ⟨137, true, (109019/1000000)⟩⟩, ⟨.polynomial 89, [35, 99, 60, 102, 37], ⟨169, true, (95471/500000)⟩⟩, ⟨.polynomial 19, [115, 23, 113, 25, 69], ⟨579, true, (137453/1000000)⟩⟩, ⟨.polynomial 147, [61, 103, 2, 26, 30], ⟨157, true, (158617/1000000)⟩⟩, ⟨.polynomial 92, [34, 18, 45, 119, 69, 66, 97], ⟨128, true, (180831/500000)⟩⟩, ⟨.polynomial 138, [66, 94, 27, 44, 111, 117, 48], ⟨138, false, (392801/1000000)⟩⟩]
def state89 : List Endpoint := [⟨138, false, (392801/1000000)⟩, ⟨128, true, (180831/500000)⟩, ⟨157, true, (158617/1000000)⟩, ⟨579, true, (137453/1000000)⟩, ⟨169, true, (95471/500000)⟩, ⟨137, true, (109019/1000000)⟩, ⟨179, true, (123839/1000000)⟩, ⟨157, true, (158487/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 144, [120, 114, 32, 78, 49, 53, 98], ⟨247, true, (62841/200000)⟩⟩, ⟨.polynomial 129, [59, 115, 77, 79, 66, 54, 99], ⟨267, true, (44103/250000)⟩⟩, ⟨.polynomial 148, [30, 23, 20, 39, 114, 37, 69], ⟨289, true, (214709/500000)⟩⟩, ⟨.polynomial 96, [105, 0, 104, 80, 28, 117, 92], ⟨678, true, (202937/1000000)⟩⟩, ⟨.polynomial 99, [48, 9, 33, 72, 123, 38, 92], ⟨47, true, (120673/500000)⟩⟩, ⟨.polynomial 28, [29, 108, 54, 120, 79, 115, 96], ⟨56, true, (67707/500000)⟩⟩, ⟨.polynomial 131, [34, 117, 24, 116, 118, 16, 73], ⟨568, true, (27347/250000)⟩⟩, ⟨.polynomial 101, [128, 10, 28, 126, 81, 71, 105], ⟨257, true, (46589/200000)⟩⟩]
def state90 : List Endpoint := [⟨257, true, (46589/200000)⟩, ⟨568, true, (27347/250000)⟩, ⟨56, true, (67707/500000)⟩, ⟨47, true, (120673/500000)⟩, ⟨678, true, (202937/1000000)⟩, ⟨289, true, (214709/500000)⟩, ⟨267, true, (44103/250000)⟩, ⟨247, true, (62841/200000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨257, true, (46589/200000)⟩, ⟨568, true, (27347/250000)⟩, ⟨56, true, (67707/500000)⟩, ⟨47, true, (120673/500000)⟩, ⟨678, true, (202937/1000000)⟩, ⟨267, true, (44103/250000)⟩, ⟨247, true, (62841/200000)⟩, ⟨138, false, (392801/1000000)⟩, ⟨128, true, (180831/500000)⟩, ⟨157, true, (158617/1000000)⟩, ⟨579, true, (137453/1000000)⟩, ⟨169, true, (95471/500000)⟩, ⟨137, true, (109019/1000000)⟩, ⟨179, true, (123839/1000000)⟩, ⟨17, true, (1369/10000)⟩, ⟨18, true, (3819/10000)⟩, ⟨156, true, (81453/500000)⟩, ⟨468, true, (140563/1000000)⟩, ⟨346, true, (39693/250000)⟩, ⟨246, true, (11961/62500)⟩, ⟨248, true, (202129/1000000)⟩, ⟨46, true, (42761/200000)⟩, ⟨389, true, (146821/1000000)⟩, ⟨358, true, (66019/500000)⟩, ⟨138, true, (145691/1000000)⟩, ⟨38, true, (96381/1000000)⟩, ⟨123, true, (292083/1000000)⟩, ⟨28, true, (109567/1000000)⟩, ⟨168, true, (386333/1000000)⟩, ⟨479, true, (80667/250000)⟩, ⟨148, true, (459429/1000000)⟩, ⟨457, true, (72961/250000)⟩, ⟨125, true, (2569/5000)⟩, ⟨235, true, (120319/250000)⟩, ⟨15, true, (193579/500000)⟩, ⟨35, true, (599541/1000000)⟩, ⟨158, true, (352847/500000)⟩, ⟨135, true, (352847/500000)⟩, ⟨49, true, (181603/250000)⟩, ⟨379, false, (388659/1000000)⟩, ⟨37, true, (303129/1000000)⟩, ⟨236, true, (73819/250000)⟩, ⟨368, true, (27767/250000)⟩, ⟨36, true, (92961/250000)⟩, ⟨578, true, (423943/1000000)⟩, ⟨378, true, (28847/250000)⟩, ⟨367, true, (111291/500000)⟩, ⟨357, true, (427839/1000000)⟩, ⟨69, true, (18981/50000)⟩, ⟨67, true, (63281/500000)⟩, ⟨134, false, (652959/1000000)⟩, ⟨13, true, (384773/1000000)⟩, ⟨258, true, (31741/62500)⟩, ⟨29, true, (331993/1000000)⟩, ⟨25, true, (143063/500000)⟩, ⟨369, true, (26169/200000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 33, 35, 36, 37, 44, 47, 49, 54, 55, 56, 57, 58, 62, 63, 64, 66, 68, 70, 71, 72, 73, 74, 75, 76, 79, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 149, [54, 73, 52, 14, 27, 9, 68], ⟨127, true, (32629/250000)⟩⟩, ⟨.polynomial 140, [87, 16, 90, 9, 54, 74, 57], ⟨27, true, (149049/1000000)⟩⟩, ⟨.polynomial 102, [87, 75, 33, 26, 49, 32, 59], ⟨347, true, (309931/1000000)⟩⟩, ⟨.polynomial 134, [36, 31, 35, 45, 29, 4, 63], ⟨268, true, (320193/1000000)⟩⟩, ⟨.polynomial 103, [97, 79, 37, 52, 58, 59, 75], ⟨269, true, (66609/250000)⟩⟩, ⟨.polynomial 104, [40, 77, 28, 53, 30, 80, 73], ⟨369, true, (66023/500000)⟩⟩, ⟨.polynomial 123, [41, 79, 40, 51, 57, 50, 66], ⟨78, true, (7673/25000)⟩⟩, ⟨.polynomial 32, [100, 17, 40, 96, 42, 93, 46], ⟨25, true, (36439/125000)⟩⟩]
def state91 : List Endpoint := [⟨25, true, (36439/125000)⟩, ⟨78, true, (7673/25000)⟩, ⟨369, true, (66023/500000)⟩, ⟨269, true, (66609/250000)⟩, ⟨268, true, (320193/1000000)⟩, ⟨347, true, (309931/1000000)⟩, ⟨27, true, (149049/1000000)⟩, ⟨127, true, (32629/250000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 105, [41, 21, 45, 94, 34, 18, 70], ⟨379, true, (10243/50000)⟩⟩, ⟨.polynomial 124, [39, 0, 33, 38, 93, 22, 59], ⟨789, true, (116887/500000)⟩⟩, ⟨.polynomial 106, [8, 99, 96], ⟨29, true, (335049/1000000)⟩⟩, ⟨.polynomial 107, [54, 13, 94], ⟨35, true, (300129/500000)⟩⟩, ⟨.polynomial 35, [15, 26, 90], ⟨14, true, (235623/500000)⟩⟩, ⟨.polynomial 108, [82, 102, 42], ⟨47, false, (207541/500000)⟩⟩, ⟨.polynomial 37, [105, 28, 23], ⟨15, true, (388517/1000000)⟩⟩, ⟨.polynomial 38, [106, 104, 25], ⟨59, true, (323453/1000000)⟩⟩]
def state92 : List Endpoint := [⟨59, true, (323453/1000000)⟩, ⟨15, true, (388517/1000000)⟩, ⟨47, false, (207541/500000)⟩, ⟨14, true, (235623/500000)⟩, ⟨35, true, (300129/500000)⟩, ⟨29, true, (335049/1000000)⟩, ⟨789, true, (116887/500000)⟩, ⟨379, true, (10243/50000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 109, [30, 65, 90], ⟨16, true, (178231/500000)⟩⟩, ⟨.polynomial 125, [10, 106, 7], ⟨89, true, (316847/500000)⟩⟩, ⟨.polynomial 135, [24, 17, 96], ⟨124, true, (537721/1000000)⟩⟩, ⟨.polynomial 110, [38, 14, 95], ⟨249, true, (137703/250000)⟩⟩, ⟨.polynomial 41, [107, 16, 21], ⟨258, true, (522581/1000000)⟩⟩, ⟨.polynomial 42, [20, 26, 95], ⟨126, true, (49991/125000)⟩⟩, ⟨.polynomial 126, [19, 34, 100], ⟨134, true, (10239/20000)⟩⟩, ⟨.polynomial 44, [41, 17, 99], ⟨349, true, (191909/500000)⟩⟩]
def state93 : List Endpoint := [⟨349, true, (191909/500000)⟩, ⟨134, true, (10239/20000)⟩, ⟨126, true, (49991/125000)⟩, ⟨258, true, (522581/1000000)⟩, ⟨249, true, (137703/250000)⟩, ⟨124, true, (537721/1000000)⟩, ⟨89, true, (316847/500000)⟩, ⟨16, true, (178231/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 45, [107, 18, 99], ⟨359, true, (159023/500000)⟩⟩, ⟨.polynomial 46, [37, 71, 99], ⟨136, true, (424601/1000000)⟩⟩, ⟨.polynomial 47, [38, 17, 39], ⟨139, true, (218859/500000)⟩⟩, ⟨.polynomial 48, [109, 106, 43], ⟨145, true, (174453/500000)⟩⟩, ⟨.polynomial 111, [107, 104, 39], ⟨149, true, (188471/500000)⟩⟩, ⟨.polynomial 112, [46, 105, 101], ⟨489, true, (326563/1000000)⟩⟩, ⟨.polynomial 113, [31, 105, 102], ⟨589, true, (73847/250000)⟩⟩, ⟨.polynomial 50, [105, 104, 35], ⟨168, true, (388937/1000000)⟩⟩]
def state94 : List Endpoint := [⟨168, true, (388937/1000000)⟩, ⟨589, true, (73847/250000)⟩, ⟨489, true, (326563/1000000)⟩, ⟨149, true, (188471/500000)⟩, ⟨145, true, (174453/500000)⟩, ⟨139, true, (218859/500000)⟩, ⟨136, true, (424601/1000000)⟩, ⟨359, true, (159023/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 54, [17], ⟨13, true, (388517/1000000)⟩⟩, ⟨.polynomial 55, [5], ⟨134, false, (325547/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,8, true⟩, [105, 117, 36, 77, 49, 58, 91], ⟨168, false, (532991/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [104, 111, 83, 56, 2, 1, 94], ⟨136, false, (33903/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [102, 119, 123, 77, 34, 76, 127], ⟨67, true, (63851/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [101, 119, 124, 56, 26, 75, 21], ⟨69, true, (380581/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [102, 120, 125, 57, 124, 67, 48], ⟨679, true, (27451/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [100, 52, 125, 38, 72, 76, 14], ⟨357, true, (86451/200000)⟩⟩]
def state95 : List Endpoint := [⟨357, true, (86451/200000)⟩, ⟨679, true, (27451/200000)⟩, ⟨69, true, (380581/1000000)⟩, ⟨67, true, (63851/500000)⟩, ⟨136, false, (33903/62500)⟩, ⟨168, false, (532991/1000000)⟩, ⟨134, false, (325547/500000)⟩, ⟨13, true, (388517/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨357, true, (86451/200000)⟩, ⟨679, true, (27451/200000)⟩, ⟨69, true, (380581/1000000)⟩, ⟨67, true, (63851/500000)⟩, ⟨136, false, (33903/62500)⟩, ⟨168, false, (532991/1000000)⟩, ⟨134, false, (325547/500000)⟩, ⟨13, true, (388517/1000000)⟩, ⟨168, true, (388937/1000000)⟩, ⟨589, true, (73847/250000)⟩, ⟨489, true, (326563/1000000)⟩, ⟨149, true, (188471/500000)⟩, ⟨145, true, (174453/500000)⟩, ⟨139, true, (218859/500000)⟩, ⟨136, true, (424601/1000000)⟩, ⟨359, true, (159023/500000)⟩, ⟨349, true, (191909/500000)⟩, ⟨134, true, (10239/20000)⟩, ⟨126, true, (49991/125000)⟩, ⟨258, true, (522581/1000000)⟩, ⟨249, true, (137703/250000)⟩, ⟨124, true, (537721/1000000)⟩, ⟨89, true, (316847/500000)⟩, ⟨16, true, (178231/500000)⟩, ⟨47, false, (207541/500000)⟩, ⟨14, true, (235623/500000)⟩, ⟨35, true, (300129/500000)⟩, ⟨29, true, (335049/1000000)⟩, ⟨379, true, (10243/50000)⟩, ⟨25, true, (36439/125000)⟩, ⟨369, true, (66023/500000)⟩, ⟨269, true, (66609/250000)⟩, ⟨268, true, (320193/1000000)⟩, ⟨347, true, (309931/1000000)⟩, ⟨27, true, (149049/1000000)⟩, ⟨127, true, (32629/250000)⟩, ⟨257, true, (46589/200000)⟩, ⟨568, true, (27347/250000)⟩, ⟨56, true, (67707/500000)⟩, ⟨47, true, (120673/500000)⟩, ⟨247, true, (62841/200000)⟩, ⟨138, false, (392801/1000000)⟩, ⟨128, true, (180831/500000)⟩, ⟨169, true, (95471/500000)⟩, ⟨137, true, (109019/1000000)⟩, ⟨179, true, (123839/1000000)⟩, ⟨156, true, (81453/500000)⟩, ⟨248, true, (202129/1000000)⟩, ⟨389, true, (146821/1000000)⟩, ⟨358, true, (66019/500000)⟩, ⟨138, true, (145691/1000000)⟩, ⟨38, true, (96381/1000000)⟩, ⟨123, true, (292083/1000000)⟩, ⟨148, true, (459429/1000000)⟩, ⟨235, true, (120319/250000)⟩, ⟨158, true, (352847/500000)⟩, ⟨135, true, (352847/500000)⟩, ⟨49, true, (181603/250000)⟩, ⟨236, true, (73819/250000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 48, 51, 52, 53, 56, 60, 62, 63, 64, 65, 66, 70, 73, 76, 77, 78, 81, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [64, 45, 89, 35, 58, 14, 30], ⟨367, true, (14269/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,8, false⟩, [65, 46, 90, 36, 92, 51, 49], ⟨378, true, (23441/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [66, 47, 91, 37, 49, 55, 12], ⟨478, true, (141833/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [67, 48, 92, 38, 93, 49, 81], ⟨567, true, (26549/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [68, 49, 93, 39, 23, 59, 13], ⟨578, true, (429953/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [69, 50, 94, 40, 37, 13, 80], ⟨678, true, (8239/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [12, 87, 50, 39, 62, 18], ⟨157, true, (159219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [13, 88, 51, 40, 20, 18], ⟨179, true, (125637/1000000)⟩⟩]
def state96 : List Endpoint := [⟨179, true, (125637/1000000)⟩, ⟨157, true, (159219/1000000)⟩, ⟨678, true, (8239/40000)⟩, ⟨578, true, (429953/1000000)⟩, ⟨567, true, (26549/250000)⟩, ⟨478, true, (141833/500000)⟩, ⟨378, true, (23441/200000)⟩, ⟨367, true, (14269/62500)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 85, 7, 52, 15, 31], ⟨17, true, (138249/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,8, true⟩, [13, 86, 8, 53, 59, 14], ⟨178, false, (192311/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [71, 53, 89, 92, 35, 67], ⟨46, true, (214551/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [72, 54, 90, 93, 32, 31], ⟨246, true, (97501/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [73, 55, 91, 94, 29, 28], ⟨346, true, (160469/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,8, false⟩, [74, 56, 92, 95, 100, 63, 61], ⟨368, true, (1401/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 4,8, true⟩, [75, 57, 93, 96, 67, 24], ⟨468, true, (35201/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [75, 23, 52, 61, 41, 22, 66], ⟨36, true, (188233/500000)⟩⟩]
def state97 : List Endpoint := [⟨36, true, (188233/500000)⟩, ⟨468, true, (35201/250000)⟩, ⟨368, true, (1401/12500)⟩, ⟨346, true, (160469/1000000)⟩, ⟨246, true, (97501/500000)⟩, ⟨46, true, (214551/1000000)⟩, ⟨178, false, (192311/1000000)⟩, ⟨17, true, (138249/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [76, 24, 53, 62, 70, 68, 107], ⟨236, true, (19083/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [77, 93, 12, 10, 43, 24, 68], ⟨37, true, (308307/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [78, 94, 13, 11, 72, 70, 109], ⟨237, true, (242553/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,5, true⟩, [79, 95, 14, 12, 82, 68], ⟨357, false, (566731/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,1, true⟩, [80, 96, 15, 13, 76, 70], ⟨137, true, (2183/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [81, 97, 16, 14, 81], ⟨578, false, (280789/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 5,1, false⟩, [0, 16, 59, 18, 15, 77], ⟨156, true, (82231/500000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 2,1, true⟩, [28, 17, 99, 100, 41, 65], ⟨127, true, (132887/1000000)⟩⟩]
def state98 : List Endpoint := [⟨127, true, (132887/1000000)⟩, ⟨156, true, (82231/500000)⟩, ⟨578, false, (280789/500000)⟩, ⟨137, true, (2183/20000)⟩, ⟨357, false, (566731/1000000)⟩, ⟨237, true, (242553/1000000)⟩, ⟨37, true, (308307/1000000)⟩, ⟨236, true, (19083/62500)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(1,8,6), 7, 3,9, true⟩, [29, 18, 100, 101, 86, 54, 72], ⟨379, false, (386903/1000000)⟩⟩, ⟨.polynomial 57, [28, 105], ⟨49, true, (11368/15625)⟩⟩, ⟨.polynomial 58, [22, 103], ⟨135, true, (353023/500000)⟩⟩, ⟨.polynomial 59, [23, 104], ⟨158, true, (353023/500000)⟩⟩, ⟨.polynomial 61, [12, 66, 114], ⟨35, true, (7561/12500)⟩⟩, ⟨.polynomial 62, [11, 121, 57], ⟨39, true, (606167/1000000)⟩⟩, ⟨.polynomial 63, [19, 68, 115], ⟨45, true, (88593/200000)⟩⟩, ⟨.polynomial 141, [70, 22, 112], ⟨14, true, (94519/200000)⟩⟩]
def state99 : List Endpoint := [⟨14, true, (94519/200000)⟩, ⟨45, true, (88593/200000)⟩, ⟨39, true, (606167/1000000)⟩, ⟨35, true, (7561/12500)⟩, ⟨158, true, (353023/500000)⟩, ⟨135, true, (353023/500000)⟩, ⟨49, true, (11368/15625)⟩, ⟨379, false, (386903/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨14, true, (94519/200000)⟩, ⟨45, true, (88593/200000)⟩, ⟨39, true, (606167/1000000)⟩, ⟨35, true, (7561/12500)⟩, ⟨158, true, (353023/500000)⟩, ⟨135, true, (353023/500000)⟩, ⟨49, true, (11368/15625)⟩, ⟨379, false, (386903/1000000)⟩, ⟨127, true, (132887/1000000)⟩, ⟨156, true, (82231/500000)⟩, ⟨578, false, (280789/500000)⟩, ⟨137, true, (2183/20000)⟩, ⟨357, false, (566731/1000000)⟩, ⟨237, true, (242553/1000000)⟩, ⟨37, true, (308307/1000000)⟩, ⟨236, true, (19083/62500)⟩, ⟨36, true, (188233/500000)⟩, ⟨468, true, (35201/250000)⟩, ⟨368, true, (1401/12500)⟩, ⟨346, true, (160469/1000000)⟩, ⟨246, true, (97501/500000)⟩, ⟨178, false, (192311/1000000)⟩, ⟨17, true, (138249/1000000)⟩, ⟨179, true, (125637/1000000)⟩, ⟨157, true, (159219/1000000)⟩, ⟨678, true, (8239/40000)⟩, ⟨578, true, (429953/1000000)⟩, ⟨567, true, (26549/250000)⟩, ⟨478, true, (141833/500000)⟩, ⟨378, true, (23441/200000)⟩, ⟨367, true, (14269/62500)⟩, ⟨357, true, (86451/200000)⟩, ⟨679, true, (27451/200000)⟩, ⟨69, true, (380581/1000000)⟩, ⟨67, true, (63851/500000)⟩, ⟨136, false, (33903/62500)⟩, ⟨134, false, (325547/500000)⟩, ⟨13, true, (388517/1000000)⟩, ⟨149, true, (188471/500000)⟩, ⟨359, true, (159023/500000)⟩, ⟨258, true, (522581/1000000)⟩, ⟨89, true, (316847/500000)⟩, ⟨47, false, (207541/500000)⟩, ⟨29, true, (335049/1000000)⟩, ⟨379, true, (10243/50000)⟩, ⟨25, true, (36439/125000)⟩, ⟨369, true, (66023/500000)⟩, ⟨269, true, (66609/250000)⟩, ⟨347, true, (309931/1000000)⟩, ⟨27, true, (149049/1000000)⟩, ⟨257, true, (46589/200000)⟩, ⟨568, true, (27347/250000)⟩, ⟨247, true, (62841/200000)⟩, ⟨138, false, (392801/1000000)⟩, ⟨389, true, (146821/1000000)⟩, ⟨358, true, (66019/500000)⟩, ⟨38, true, (96381/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 43, 47, 51, 54, 56, 59, 60, 61, 62, 63, 65, 66, 68, 69, 72, 73, 80, 81, 83, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 64, [70, 33, 77], ⟨46, false, (357169/1000000)⟩⟩, ⟨.polynomial 114, [93, 23, 25], ⟨15, true, (97617/250000)⟩⟩, ⟨.polynomial 66, [24, 36, 77], ⟨16, true, (358951/1000000)⟩⟩, ⟨.polynomial 67, [18, 91, 87], ⟨235, true, (7677/15625)⟩⟩, ⟨.polynomial 136, [56, 12, 83], ⟨124, true, (135023/250000)⟩⟩, ⟨.polynomial 115, [25, 52, 82], ⟨249, true, (277219/500000)⟩⟩, ⟨.polynomial 68, [56, 14, 30], ⟨125, true, (525051/1000000)⟩⟩, ⟨.polynomial 145, [15, 94, 30], ⟨129, true, (87881/250000)⟩⟩]
def state100 : List Endpoint := [⟨129, true, (87881/250000)⟩, ⟨125, true, (525051/1000000)⟩, ⟨249, true, (277219/500000)⟩, ⟨124, true, (135023/250000)⟩, ⟨235, true, (7677/15625)⟩, ⟨16, true, (358951/1000000)⟩, ⟨15, true, (97617/250000)⟩, ⟨46, false, (357169/1000000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 127, [56, 19, 87], ⟨134, true, (512081/1000000)⟩⟩, ⟨.polynomial 127, [45, 20, 88], ⟨347, false, (28059/62500)⟩⟩, ⟨.polynomial 70, [29, 56, 87], ⟨349, true, (77103/200000)⟩⟩, ⟨.polynomial 71, [22, 55, 34], ⟨139, true, (439647/1000000)⟩⟩, ⟨.polynomial 72, [95, 92, 21], ⟨145, true, (175231/500000)⟩⟩, ⟨.polynomial 73, [96, 91, 40], ⟨457, true, (73049/250000)⟩⟩, ⟨.polynomial 74, [93, 42, 88], ⟨148, true, (234833/500000)⟩⟩, ⟨.polynomial 75, [93, 92, 47], ⟨479, true, (64651/200000)⟩⟩]
def state101 : List Endpoint := [⟨479, true, (64651/200000)⟩, ⟨148, true, (234833/500000)⟩, ⟨457, true, (73049/250000)⟩, ⟨145, true, (175231/500000)⟩, ⟨139, true, (439647/1000000)⟩, ⟨349, true, (77103/200000)⟩, ⟨347, false, (28059/62500)⟩, ⟨134, true, (512081/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 76, [33, 93, 89], ⟨489, true, (81701/250000)⟩⟩, ⟨.polynomial 77, [92, 91, 42], ⟨168, true, (15679/40000)⟩⟩, ⟨.polynomial 2, [112, 24, 61, 111, 89], ⟨24, true, (207419/1000000)⟩⟩, ⟨.polynomial 128, [113, 60, 62, 75, 90], ⟨28, true, (112383/1000000)⟩⟩, ⟨.polynomial 6, [114, 25, 57, 16, 92], ⟨123, true, (298767/1000000)⟩⟩, ⟨.polynomial 79, [115, 60, 23, 17, 93], ⟨239, true, (2383/6250)⟩⟩, ⟨.polynomial 146, [116, 76, 24, 111, 88], ⟨38, true, (9817/100000)⟩⟩, ⟨.polynomial 142, [2, 108, 112, 14, 76], ⟨234, true, (191977/1000000)⟩⟩]
def state102 : List Endpoint := [⟨234, true, (191977/1000000)⟩, ⟨38, true, (9817/100000)⟩, ⟨239, true, (2383/6250)⟩, ⟨123, true, (298767/1000000)⟩, ⟨28, true, (112383/1000000)⟩, ⟨24, true, (207419/1000000)⟩, ⟨168, true, (15679/40000)⟩, ⟨489, true, (81701/250000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 7, [3, 79, 113, 29, 91], ⟨138, true, (18419/125000)⟩⟩, ⟨.polynomial 8, [111, 0, 110, 30, 61], ⟨358, true, (132827/1000000)⟩⟩, ⟨.polynomial 80, [111, 14, 15, 1, 62], ⟨389, true, (30009/200000)⟩⟩, ⟨.polynomial 9, [27, 104, 33, 107, 86], ⟨46, true, (214997/1000000)⟩⟩, ⟨.polynomial 143, [4, 13, 23, 113, 64], ⟨248, true, (215627/1000000)⟩⟩, ⟨.polynomial 10, [24, 106, 23, 109, 88], ⟨246, true, (49019/250000)⟩⟩, ⟨.polynomial 11, [21, 107, 19, 110, 89], ⟨346, true, (160797/1000000)⟩⟩, ⟨.polynomial 81, [111, 14, 16, 108, 90], ⟨468, true, (142681/1000000)⟩⟩]
def state103 : List Endpoint := [⟨468, true, (142681/1000000)⟩, ⟨346, true, (160797/1000000)⟩, ⟨246, true, (49019/250000)⟩, ⟨248, true, (215627/1000000)⟩, ⟨46, true, (214997/1000000)⟩, ⟨389, true, (30009/200000)⟩, ⟨358, true, (132827/1000000)⟩, ⟨138, true, (18419/125000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 85, [56, 83, 36, 59, 42], ⟨156, true, (164529/1000000)⟩⟩, ⟨.polynomial 150, [70, 18, 33, 8, 69], ⟨18, true, (387211/1000000)⟩⟩, ⟨.polynomial 86, [71, 109, 31, 45, 69], ⟨17, true, (34709/250000)⟩⟩, ⟨.polynomial 88, [40, 114, 46, 22, 71], ⟨157, true, (399/2500)⟩⟩, ⟨.polynomial 119, [47, 74, 24, 115, 72], ⟨179, true, (31497/250000)⟩⟩, ⟨.polynomial 17, [42, 111, 12, 1, 95], ⟨137, true, (6849/62500)⟩⟩, ⟨.polynomial 89, [35, 115, 71, 118, 37], ⟨169, true, (2407/12500)⟩⟩, ⟨.polynomial 19, [131, 23, 129, 25, 81], ⟨579, true, (137893/1000000)⟩⟩]
def state104 : List Endpoint := [⟨579, true, (137893/1000000)⟩, ⟨169, true, (2407/12500)⟩, ⟨137, true, (6849/62500)⟩, ⟨179, true, (31497/250000)⟩, ⟨157, true, (399/2500)⟩, ⟨17, true, (34709/250000)⟩, ⟨18, true, (387211/1000000)⟩, ⟨156, true, (164529/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨579, true, (137893/1000000)⟩, ⟨169, true, (2407/12500)⟩, ⟨137, true, (6849/62500)⟩, ⟨179, true, (31497/250000)⟩, ⟨17, true, (34709/250000)⟩, ⟨18, true, (387211/1000000)⟩, ⟨156, true, (164529/1000000)⟩, ⟨468, true, (142681/1000000)⟩, ⟨346, true, (160797/1000000)⟩, ⟨246, true, (49019/250000)⟩, ⟨248, true, (215627/1000000)⟩, ⟨46, true, (214997/1000000)⟩, ⟨389, true, (30009/200000)⟩, ⟨358, true, (132827/1000000)⟩, ⟨138, true, (18419/125000)⟩, ⟨38, true, (9817/100000)⟩, ⟨239, true, (2383/6250)⟩, ⟨123, true, (298767/1000000)⟩, ⟨28, true, (112383/1000000)⟩, ⟨24, true, (207419/1000000)⟩, ⟨168, true, (15679/40000)⟩, ⟨479, true, (64651/200000)⟩, ⟨148, true, (234833/500000)⟩, ⟨457, true, (73049/250000)⟩, ⟨349, true, (77103/200000)⟩, ⟨347, false, (28059/62500)⟩, ⟨134, true, (512081/1000000)⟩, ⟨129, true, (87881/250000)⟩, ⟨125, true, (525051/1000000)⟩, ⟨249, true, (277219/500000)⟩, ⟨235, true, (7677/15625)⟩, ⟨15, true, (97617/250000)⟩, ⟨45, true, (88593/200000)⟩, ⟨39, true, (606167/1000000)⟩, ⟨35, true, (7561/12500)⟩, ⟨158, true, (353023/500000)⟩, ⟨135, true, (353023/500000)⟩, ⟨49, true, (11368/15625)⟩, ⟨379, false, (386903/1000000)⟩, ⟨357, false, (566731/1000000)⟩, ⟨237, true, (242553/1000000)⟩, ⟨37, true, (308307/1000000)⟩, ⟨236, true, (19083/62500)⟩, ⟨36, true, (188233/500000)⟩, ⟨368, true, (1401/12500)⟩, ⟨178, false, (192311/1000000)⟩, ⟨578, true, (429953/1000000)⟩, ⟨378, true, (23441/200000)⟩, ⟨367, true, (14269/62500)⟩, ⟨357, true, (86451/200000)⟩, ⟨69, true, (380581/1000000)⟩, ⟨67, true, (63851/500000)⟩, ⟨134, false, (325547/500000)⟩, ⟨13, true, (388517/1000000)⟩, ⟨258, true, (522581/1000000)⟩, ⟨29, true, (335049/1000000)⟩, ⟨25, true, (36439/125000)⟩, ⟨369, true, (66023/500000)⟩, ⟨269, true, (66609/250000)⟩, ⟨27, true, (149049/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨89, false, (869731/1000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 31, 32, 33, 34, 36, 38, 41, 42, 43, 44, 45, 46, 47, 52, 53, 54, 55, 56, 58, 61, 66, 69, 70, 71, 73, 74, 76, 77, 80, 83, 85, 86, 87, 89, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 147, [49, 82, 2, 23, 25], ⟨157, true, (32173/200000)⟩⟩, ⟨.polynomial 92, [29, 16, 36, 98, 55, 54, 76], ⟨128, true, (186467/500000)⟩⟩, ⟨.polynomial 138, [54, 73, 24, 35, 90, 96, 39], ⟨138, false, (375137/1000000)⟩⟩, ⟨.polynomial 144, [99, 93, 27, 62, 40, 43, 77], ⟨247, true, (322621/1000000)⟩⟩, ⟨.polynomial 129, [47, 94, 61, 63, 54, 44, 78], ⟨267, true, (181097/1000000)⟩⟩, ⟨.polynomial 148, [27, 21, 19, 34, 93, 32, 57], ⟨289, true, (450723/1000000)⟩⟩, ⟨.polynomial 96, [84, 0, 83, 64, 26, 96, 71], ⟨678, true, (6543/31250)⟩⟩, ⟨.polynomial 99, [39, 9, 30, 60, 102, 33, 71], ⟨47, true, (244193/1000000)⟩⟩]
def state105 : List Endpoint := [⟨47, true, (244193/1000000)⟩, ⟨678, true, (6543/31250)⟩, ⟨289, true, (450723/1000000)⟩, ⟨267, true, (181097/1000000)⟩, ⟨247, true, (322621/1000000)⟩, ⟨138, false, (375137/1000000)⟩, ⟨128, true, (186467/500000)⟩, ⟨157, true, (32173/200000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 28, [27, 87, 45, 99, 63, 94, 75], ⟨56, true, (67999/500000)⟩⟩, ⟨.polynomial 131, [31, 96, 23, 95, 97, 15, 61], ⟨568, true, (111633/1000000)⟩⟩, ⟨.polynomial 101, [107, 10, 26, 105, 65, 59, 84], ⟨257, true, (29737/125000)⟩⟩, ⟨.polynomial 149, [67, 88, 65, 15, 29, 10, 83], ⟨127, true, (135377/1000000)⟩⟩, ⟨.polynomial 140, [102, 17, 105, 10, 67, 89, 72], ⟨27, true, (151771/1000000)⟩⟩, ⟨.polynomial 102, [102, 90, 36, 27, 62, 35, 74], ⟨347, true, (318521/1000000)⟩⟩, ⟨.polynomial 134, [44, 34, 42, 58, 31, 4, 78], ⟨268, true, (6633/20000)⟩⟩, ⟨.polynomial 103, [112, 94, 45, 65, 71, 72, 90], ⟨269, true, (272659/1000000)⟩⟩]
def state106 : List Endpoint := [⟨269, true, (272659/1000000)⟩, ⟨268, true, (6633/20000)⟩, ⟨347, true, (318521/1000000)⟩, ⟨27, true, (151771/1000000)⟩, ⟨127, true, (135377/1000000)⟩, ⟨257, true, (29737/125000)⟩, ⟨568, true, (111633/1000000)⟩, ⟨56, true, (67999/500000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 104, [50, 92, 29, 66, 31, 95, 88], ⟨369, true, (133299/1000000)⟩⟩, ⟨.polynomial 123, [51, 94, 48, 64, 70, 63, 81], ⟨78, true, (313337/1000000)⟩⟩, ⟨.polynomial 32, [115, 18, 48, 111, 52, 108, 56], ⟨25, true, (296641/1000000)⟩⟩, ⟨.polynomial 105, [49, 22, 55, 109, 36, 19, 85], ⟨379, true, (209051/1000000)⟩⟩, ⟨.polynomial 124, [42, 0, 34, 41, 108, 23, 72], ⟨789, true, (241951/1000000)⟩⟩, ⟨.polynomial 106, [8, 114, 111], ⟨29, true, (337771/1000000)⟩⟩, ⟨.polynomial 107, [65, 13, 109], ⟨35, true, (75683/125000)⟩⟩, ⟨.polynomial 35, [15, 27, 105], ⟨14, true, (476029/1000000)⟩⟩]
def state107 : List Endpoint := [⟨14, true, (476029/1000000)⟩, ⟨35, true, (75683/125000)⟩, ⟨29, true, (337771/1000000)⟩, ⟨789, true, (241951/1000000)⟩, ⟨379, true, (209051/1000000)⟩, ⟨25, true, (296641/1000000)⟩, ⟨78, true, (313337/1000000)⟩, ⟨369, true, (133299/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨14, true, (476029/1000000)⟩, ⟨35, true, (75683/125000)⟩, ⟨29, true, (337771/1000000)⟩, ⟨789, true, (241951/1000000)⟩, ⟨379, true, (209051/1000000)⟩, ⟨25, true, (296641/1000000)⟩, ⟨78, true, (313337/1000000)⟩, ⟨369, true, (133299/1000000)⟩, ⟨269, true, (272659/1000000)⟩, ⟨268, true, (6633/20000)⟩, ⟨347, true, (318521/1000000)⟩, ⟨27, true, (151771/1000000)⟩, ⟨127, true, (135377/1000000)⟩, ⟨257, true, (29737/125000)⟩, ⟨568, true, (111633/1000000)⟩, ⟨56, true, (67999/500000)⟩, ⟨47, true, (244193/1000000)⟩, ⟨678, true, (6543/31250)⟩, ⟨267, true, (181097/1000000)⟩, ⟨247, true, (322621/1000000)⟩, ⟨138, false, (375137/1000000)⟩, ⟨128, true, (186467/500000)⟩, ⟨157, true, (32173/200000)⟩, ⟨579, true, (137893/1000000)⟩, ⟨169, true, (2407/12500)⟩, ⟨137, true, (6849/62500)⟩, ⟨179, true, (31497/250000)⟩, ⟨17, true, (34709/250000)⟩, ⟨156, true, (164529/1000000)⟩, ⟨468, true, (142681/1000000)⟩, ⟨346, true, (160797/1000000)⟩, ⟨246, true, (49019/250000)⟩, ⟨248, true, (215627/1000000)⟩, ⟨46, true, (214997/1000000)⟩, ⟨389, true, (30009/200000)⟩, ⟨358, true, (132827/1000000)⟩, ⟨138, true, (18419/125000)⟩, ⟨38, true, (9817/100000)⟩, ⟨123, true, (298767/1000000)⟩, ⟨479, true, (64651/200000)⟩, ⟨148, true, (234833/500000)⟩, ⟨235, true, (7677/15625)⟩, ⟨158, true, (353023/500000)⟩, ⟨135, true, (353023/500000)⟩, ⟨49, true, (11368/15625)⟩, ⟨357, false, (566731/1000000)⟩, ⟨37, true, (308307/1000000)⟩, ⟨236, true, (19083/62500)⟩, ⟨178, false, (192311/1000000)⟩, ⟨367, true, (14269/62500)⟩, ⟨69, true, (380581/1000000)⟩, ⟨67, true, (63851/500000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 45, 46, 54, 59, 60, 61, 63, 65, 66, 69, 72, 74, 75, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 108, [64, 84, 39], ⟨47, false, (82899/200000)⟩⟩, ⟨.polynomial 37, [86, 28, 23], ⟨15, true, (392701/1000000)⟩⟩, ⟨.polynomial 38, [87, 86, 25], ⟨59, true, (323893/1000000)⟩⟩, ⟨.polynomial 109, [30, 54, 72], ⟨16, true, (179769/500000)⟩⟩, ⟨.polynomial 125, [10, 88, 7], ⟨89, true, (20259/31250)⟩⟩, ⟨.polynomial 135, [24, 17, 78], ⟨124, true, (275499/500000)⟩⟩, ⟨.polynomial 110, [37, 14, 77], ⟨249, true, (112347/200000)⟩⟩, ⟨.polynomial 41, [89, 16, 21], ⟨258, true, (536283/1000000)⟩⟩]
def state108 : List Endpoint := [⟨258, true, (536283/1000000)⟩, ⟨249, true, (112347/200000)⟩, ⟨124, true, (275499/500000)⟩, ⟨89, true, (20259/31250)⟩, ⟨16, true, (179769/500000)⟩, ⟨59, true, (323893/1000000)⟩, ⟨15, true, (392701/1000000)⟩, ⟨47, false, (82899/200000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 42, [20, 26, 77], ⟨126, true, (204737/500000)⟩⟩, ⟨.polynomial 126, [19, 34, 82], ⟨134, true, (104221/200000)⟩⟩, ⟨.polynomial 44, [40, 17, 81], ⟨349, true, (48387/125000)⟩⟩, ⟨.polynomial 45, [89, 18, 81], ⟨359, true, (319299/1000000)⟩⟩, ⟨.polynomial 46, [37, 61, 81], ⟨136, true, (53861/125000)⟩⟩, ⟨.polynomial 47, [38, 17, 39], ⟨139, true, (444623/1000000)⟩⟩, ⟨.polynomial 48, [91, 88, 42], ⟨145, true, (350529/1000000)⟩⟩, ⟨.polynomial 111, [89, 86, 39], ⟨149, true, (1183/3125)⟩⟩]
def state109 : List Endpoint := [⟨149, true, (1183/3125)⟩, ⟨145, true, (350529/1000000)⟩, ⟨139, true, (444623/1000000)⟩, ⟨136, true, (53861/125000)⟩, ⟨359, true, (319299/1000000)⟩, ⟨349, true, (48387/125000)⟩, ⟨134, true, (104221/200000)⟩, ⟨126, true, (204737/500000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 112, [45, 87, 83], ⟨489, true, (328681/1000000)⟩⟩, ⟨.polynomial 151, [39, 70, 85], ⟨578, false, (139983/250000)⟩⟩, ⟨.polynomial 113, [32, 88, 85], ⟨589, true, (297633/1000000)⟩⟩, ⟨.polynomial 50, [88, 87, 36], ⟨168, true, (24711/62500)⟩⟩, ⟨.polynomial 54, [18], ⟨13, true, (392701/1000000)⟩⟩, ⟨.polynomial 55, [6], ⟨134, false, (649471/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [86, 93, 72, 55, 1, 0, 77], ⟨136, false, (16913/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [85, 101, 105, 70, 34, 69, 108], ⟨67, true, (32183/250000)⟩⟩]
def state110 : List Endpoint := [⟨67, true, (32183/250000)⟩, ⟨136, false, (16913/31250)⟩, ⟨134, false, (649471/1000000)⟩, ⟨13, true, (392701/1000000)⟩, ⟨168, true, (24711/62500)⟩, ⟨589, true, (297633/1000000)⟩, ⟨578, false, (139983/250000)⟩, ⟨489, true, (328681/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [84, 101, 106, 55, 26, 68, 21], ⟨69, true, (47679/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [85, 102, 107, 56, 106, 64, 48], ⟨679, true, (137773/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [83, 52, 107, 38, 67, 69, 14], ⟨357, true, (436301/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [84, 53, 108, 39, 74, 14, 34], ⟨367, true, (23347/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,8, false⟩, [85, 54, 109, 40, 111, 64, 62], ⟨378, true, (23787/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [86, 55, 110, 41, 61, 69, 12], ⟨478, true, (294649/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [87, 56, 111, 42, 112, 58, 100], ⟨567, true, (53251/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [88, 57, 112, 43, 23, 73, 12], ⟨578, true, (217881/500000)⟩⟩]
def state111 : List Endpoint := [⟨578, true, (217881/500000)⟩, ⟨567, true, (53251/500000)⟩, ⟨478, true, (294649/1000000)⟩, ⟨378, true, (23787/200000)⟩, ⟨367, true, (23347/100000)⟩, ⟨357, true, (436301/1000000)⟩, ⟨679, true, (137773/1000000)⟩, ⟨69, true, (47679/125000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [89, 58, 113, 44, 41, 12, 99], ⟨678, true, (26389/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [11, 106, 58, 43, 19, 17], ⟨179, true, (6377/50000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,8, true⟩, [79, 3, 6, 112, 70, 87, 82], ⟨168, false, (53119/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [12, 104, 7, 60, 14, 31], ⟨17, true, (70139/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 0,4, false⟩, [90, 60, 107, 110, 36, 80], ⟨46, true, (53903/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [91, 61, 108, 111, 31, 30], ⟨246, true, (199337/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,4, false⟩, [92, 62, 109, 112, 28, 27], ⟨346, true, (162697/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 3,8, false⟩, [93, 63, 110, 113, 118, 75, 73], ⟨368, true, (22591/200000)⟩⟩]
def state112 : List Endpoint := [⟨368, true, (22591/200000)⟩, ⟨346, true, (162697/1000000)⟩, ⟨246, true, (199337/1000000)⟩, ⟨46, true, (53903/250000)⟩, ⟨17, true, (70139/500000)⟩, ⟨168, false, (53119/100000)⟩, ⟨179, true, (6377/50000)⟩, ⟨678, true, (26389/125000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨368, true, (22591/200000)⟩, ⟨346, true, (162697/1000000)⟩, ⟨246, true, (199337/1000000)⟩, ⟨46, true, (53903/250000)⟩, ⟨17, true, (70139/500000)⟩, ⟨168, false, (53119/100000)⟩, ⟨179, true, (6377/50000)⟩, ⟨678, true, (26389/125000)⟩, ⟨578, true, (217881/500000)⟩, ⟨567, true, (53251/500000)⟩, ⟨478, true, (294649/1000000)⟩, ⟨378, true, (23787/200000)⟩, ⟨367, true, (23347/100000)⟩, ⟨357, true, (436301/1000000)⟩, ⟨679, true, (137773/1000000)⟩, ⟨69, true, (47679/125000)⟩, ⟨67, true, (32183/250000)⟩, ⟨136, false, (16913/31250)⟩, ⟨134, false, (649471/1000000)⟩, ⟨13, true, (392701/1000000)⟩, ⟨168, true, (24711/62500)⟩, ⟨578, false, (139983/250000)⟩, ⟨489, true, (328681/1000000)⟩, ⟨149, true, (1183/3125)⟩, ⟨359, true, (319299/1000000)⟩, ⟨126, true, (204737/500000)⟩, ⟨258, true, (536283/1000000)⟩, ⟨89, true, (20259/31250)⟩, ⟨47, false, (82899/200000)⟩, ⟨35, true, (75683/125000)⟩, ⟨29, true, (337771/1000000)⟩, ⟨379, true, (209051/1000000)⟩, ⟨25, true, (296641/1000000)⟩, ⟨369, true, (133299/1000000)⟩, ⟨269, true, (272659/1000000)⟩, ⟨347, true, (318521/1000000)⟩, ⟨27, true, (151771/1000000)⟩, ⟨257, true, (29737/125000)⟩, ⟨568, true, (111633/1000000)⟩, ⟨56, true, (67999/500000)⟩, ⟨47, true, (244193/1000000)⟩, ⟨247, true, (322621/1000000)⟩, ⟨138, false, (375137/1000000)⟩, ⟨128, true, (186467/500000)⟩, ⟨157, true, (32173/200000)⟩, ⟨169, true, (2407/12500)⟩, ⟨156, true, (164529/1000000)⟩, ⟨389, true, (30009/200000)⟩, ⟨358, true, (132827/1000000)⟩, ⟨138, true, (18419/125000)⟩, ⟨38, true, (9817/100000)⟩, ⟨123, true, (298767/1000000)⟩, ⟨148, true, (234833/500000)⟩, ⟨235, true, (7677/15625)⟩, ⟨135, true, (353023/500000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (141301/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨34, true, (75144105061/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked113 : references state112 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 28, 31, 32, 35, 39, 41, 42, 44, 45, 47, 48, 50, 51, 53, 54, 55, 56, 59, 60, 61, 62, 64, 68, 74, 75, 76, 77, 78, 80, 81, 83, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(4,9,1), 6, 4,8, true⟩, [57, 45, 74, 77, 52, 22], ⟨468, true, (143017/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [57, 21, 39, 47, 30, 20, 51], ⟨36, true, (96259/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [58, 22, 40, 48, 55, 53, 88], ⟨236, true, (1259/4000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [59, 74, 11, 47, 32, 22, 53], ⟨37, true, (156927/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [60, 75, 12, 48, 57, 55, 90], ⟨237, true, (124351/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,1, true⟩, [61, 76, 13, 49, 59, 54], ⟨137, true, (109813/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 2,1, true⟩, [11, 13, 77, 78, 31, 49], ⟨127, true, (68491/500000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 3,9, true⟩, [12, 14, 78, 79, 65, 40, 54], ⟨379, false, (192581/500000)⟩⟩]
def state113 : List Endpoint := [⟨379, false, (192581/500000)⟩, ⟨127, true, (68491/500000)⟩, ⟨137, true, (109813/1000000)⟩, ⟨237, true, (124351/500000)⟩, ⟨37, true, (156927/500000)⟩, ⟨236, true, (1259/4000)⟩, ⟨36, true, (96259/250000)⟩, ⟨468, true, (143017/1000000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 57, [24, 83], ⟨49, true, (364291/500000)⟩⟩, ⟨.polynomial 59, [18, 81], ⟨158, true, (44147/62500)⟩⟩, ⟨.polynomial 61, [8, 49, 91], ⟨35, true, (307017/500000)⟩⟩, ⟨.polynomial 62, [7, 98, 42], ⟨39, true, (123181/200000)⟩⟩, ⟨.polynomial 63, [15, 51, 92], ⟨45, true, (44461/100000)⟩⟩, ⟨.polynomial 141, [53, 17, 89], ⟨14, true, (477471/1000000)⟩⟩, ⟨.polynomial 64, [81, 29, 88], ⟨46, false, (178159/500000)⟩⟩, ⟨.polynomial 114, [103, 19, 59], ⟨15, true, (394143/1000000)⟩⟩]
def state114 : List Endpoint := [⟨15, true, (394143/1000000)⟩, ⟨46, false, (178159/500000)⟩, ⟨14, true, (477471/1000000)⟩, ⟨45, true, (44461/100000)⟩, ⟨39, true, (123181/200000)⟩, ⟨35, true, (307017/500000)⟩, ⟨158, true, (44147/62500)⟩, ⟨49, true, (364291/500000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 66, [20, 32, 88], ⟨16, true, (36201/100000)⟩⟩, ⟨.polynomial 67, [14, 102, 98], ⟨235, true, (2003/4000)⟩⟩, ⟨.polynomial 136, [59, 11, 94], ⟨124, true, (552603/1000000)⟩⟩, ⟨.polynomial 115, [21, 53, 93], ⟨249, true, (141249/250000)⟩⟩, ⟨.polynomial 68, [57, 13, 64], ⟨125, true, (535743/1000000)⟩⟩, ⟨.polynomial 145, [14, 105, 27], ⟨129, true, (178761/500000)⟩⟩, ⟨.polynomial 127, [57, 16, 98], ⟨134, true, (260667/500000)⟩⟩, ⟨.polynomial 127, [41, 17, 99], ⟨347, false, (223329/500000)⟩⟩]
def state115 : List Endpoint := [⟨347, false, (223329/500000)⟩, ⟨134, true, (260667/500000)⟩, ⟨129, true, (178761/500000)⟩, ⟨125, true, (535743/1000000)⟩, ⟨249, true, (141249/250000)⟩, ⟨124, true, (552603/1000000)⟩, ⟨235, true, (2003/4000)⟩, ⟨16, true, (36201/100000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 70, [25, 57, 98], ⟨349, true, (97249/250000)⟩⟩, ⟨.polynomial 152, [38, 19, 69], ⟨135, true, (706979/1000000)⟩⟩, ⟨.polynomial 71, [20, 57, 32], ⟨139, true, (111601/250000)⟩⟩, ⟨.polynomial 73, [107, 102, 36], ⟨457, true, (146251/500000)⟩⟩, ⟨.polynomial 74, [104, 38, 99], ⟨148, true, (480649/1000000)⟩⟩, ⟨.polynomial 75, [104, 103, 43], ⟨479, true, (323773/1000000)⟩⟩, ⟨.polynomial 76, [29, 104, 100], ⟨489, true, (329017/1000000)⟩⟩, ⟨.polynomial 77, [103, 102, 38], ⟨168, true, (49639/125000)⟩⟩]
def state116 : List Endpoint := [⟨168, true, (49639/125000)⟩, ⟨489, true, (329017/1000000)⟩, ⟨479, true, (323773/1000000)⟩, ⟨148, true, (480649/1000000)⟩, ⟨457, true, (146251/500000)⟩, ⟨139, true, (111601/250000)⟩, ⟨135, true, (706979/1000000)⟩, ⟨349, true, (97249/250000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 2, [122, 23, 62, 121, 100], ⟨24, true, (41709/200000)⟩⟩, ⟨.polynomial 128, [123, 60, 63, 83, 101], ⟨28, true, (115123/1000000)⟩⟩, ⟨.polynomial 6, [124, 8, 53, 16, 103], ⟨123, true, (305571/1000000)⟩⟩, ⟨.polynomial 79, [125, 59, 23, 17, 104], ⟨239, true, (78749/200000)⟩⟩, ⟨.polynomial 146, [126, 83, 24, 122, 100], ⟨38, true, (4993/50000)⟩⟩, ⟨.polynomial 142, [2, 119, 123, 14, 79], ⟨234, true, (204997/1000000)⟩⟩, ⟨.polynomial 7, [3, 86, 124, 12, 103], ⟨138, true, (149071/1000000)⟩⟩, ⟨.polynomial 8, [122, 0, 121, 13, 57], ⟨358, true, (133667/1000000)⟩⟩]
def state117 : List Endpoint := [⟨358, true, (133667/1000000)⟩, ⟨138, true, (149071/1000000)⟩, ⟨234, true, (204997/1000000)⟩, ⟨38, true, (4993/50000)⟩, ⟨239, true, (78749/200000)⟩, ⟨123, true, (305571/1000000)⟩, ⟨28, true, (115123/1000000)⟩, ⟨24, true, (41709/200000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def kept118 : List Endpoint := [⟨358, true, (133667/1000000)⟩, ⟨138, true, (149071/1000000)⟩, ⟨234, true, (204997/1000000)⟩, ⟨38, true, (4993/50000)⟩, ⟨239, true, (78749/200000)⟩, ⟨123, true, (305571/1000000)⟩, ⟨28, true, (115123/1000000)⟩, ⟨24, true, (41709/200000)⟩, ⟨168, true, (49639/125000)⟩, ⟨489, true, (329017/1000000)⟩, ⟨479, true, (323773/1000000)⟩, ⟨148, true, (480649/1000000)⟩, ⟨457, true, (146251/500000)⟩, ⟨139, true, (111601/250000)⟩, ⟨135, true, (706979/1000000)⟩, ⟨349, true, (97249/250000)⟩, ⟨347, false, (223329/500000)⟩, ⟨134, true, (260667/500000)⟩, ⟨129, true, (178761/500000)⟩, ⟨125, true, (535743/1000000)⟩, ⟨249, true, (141249/250000)⟩, ⟨124, true, (552603/1000000)⟩, ⟨235, true, (2003/4000)⟩, ⟨16, true, (36201/100000)⟩, ⟨15, true, (394143/1000000)⟩, ⟨46, false, (178159/500000)⟩, ⟨14, true, (477471/1000000)⟩, ⟨45, true, (44461/100000)⟩, ⟨35, true, (307017/500000)⟩, ⟨158, true, (44147/62500)⟩, ⟨49, true, (364291/500000)⟩, ⟨379, false, (192581/500000)⟩, ⟨137, true, (109813/1000000)⟩, ⟨237, true, (124351/500000)⟩, ⟨37, true, (156927/500000)⟩, ⟨236, true, (1259/4000)⟩, ⟨36, true, (96259/250000)⟩, ⟨368, true, (22591/200000)⟩, ⟨578, true, (217881/500000)⟩, ⟨567, true, (53251/500000)⟩, ⟨378, true, (23787/200000)⟩, ⟨367, true, (23347/100000)⟩, ⟨357, true, (436301/1000000)⟩, ⟨69, true, (47679/125000)⟩, ⟨67, true, (32183/250000)⟩, ⟨136, false, (16913/31250)⟩, ⟨134, false, (649471/1000000)⟩, ⟨13, true, (392701/1000000)⟩, ⟨578, false, (139983/250000)⟩, ⟨149, true, (1183/3125)⟩, ⟨258, true, (536283/1000000)⟩, ⟨47, false, (82899/200000)⟩, ⟨29, true, (337771/1000000)⟩, ⟨25, true, (296641/1000000)⟩, ⟨369, true, (133299/1000000)⟩, ⟨269, true, (272659/1000000)⟩, ⟨27, true, (151771/1000000)⟩, ⟨157, true, (32173/200000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨135, false, (858699/1000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨249, false, (434238765297/500000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked118 : references state117 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 61, 63, 66, 68, 70, 72, 73, 74, 76, 84, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 130] = some kept118 := by decide +kernel

def steps118 : List Step := [⟨.polynomial 80, [85, 13, 15, 1, 46], ⟨389, true, (153207/1000000)⟩⟩, ⟨.polynomial 9, [27, 78, 31, 81, 61], ⟨46, true, (43211/200000)⟩⟩, ⟨.polynomial 143, [4, 13, 23, 87, 48], ⟨248, true, (230839/1000000)⟩⟩, ⟨.polynomial 81, [83, 12, 14, 80, 63], ⟨468, true, (29009/200000)⟩⟩, ⟨.polynomial 153, [46, 86, 4, 16, 52], ⟨345, true, (35573/250000)⟩⟩, ⟨.polynomial 150, [52, 16, 31, 6, 51], ⟨18, true, (80043/200000)⟩⟩, ⟨.polynomial 86, [53, 81, 29, 38, 51], ⟨17, true, (140931/1000000)⟩⟩, ⟨.polynomial 119, [39, 56, 20, 86, 53], ⟨179, true, (127929/1000000)⟩⟩]
def state118 : List Endpoint := [⟨179, true, (127929/1000000)⟩, ⟨17, true, (140931/1000000)⟩, ⟨18, true, (80043/200000)⟩, ⟨345, true, (35573/250000)⟩, ⟨468, true, (29009/200000)⟩, ⟨248, true, (230839/1000000)⟩, ⟨46, true, (43211/200000)⟩, ⟨389, true, (153207/1000000)⟩] ++ kept118
theorem checked118 : replayWithCorners facts clauses kept118 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 17, [22, 82, 9, 65, 67], ⟨137, true, (5513/50000)⟩⟩, ⟨.polynomial 89, [32, 86, 52, 89, 34], ⟨169, true, (4851/25000)⟩⟩, ⟨.polynomial 19, [100, 20, 99, 22, 61], ⟨579, true, (138273/1000000)⟩⟩, ⟨.polynomial 147, [53, 90, 2, 23, 27], ⟨157, true, (163049/1000000)⟩⟩, ⟨.polynomial 92, [31, 15, 41, 103, 62, 59, 84], ⟨128, true, (48007/125000)⟩⟩, ⟨.polynomial 129, [49, 99, 67, 69, 56, 46, 84], ⟨267, true, (1859/10000)⟩⟩, ⟨.polynomial 148, [25, 18, 15, 34, 99, 32, 60], ⟨289, true, (29517/62500)⟩⟩, ⟨.polynomial 96, [90, 0, 89, 70, 23, 101, 78], ⟨678, true, (215589/1000000)⟩⟩]
def state119 : List Endpoint := [⟨678, true, (215589/1000000)⟩, ⟨289, true, (29517/62500)⟩, ⟨267, true, (1859/10000)⟩, ⟨128, true, (48007/125000)⟩, ⟨157, true, (163049/1000000)⟩, ⟨579, true, (138273/1000000)⟩, ⟨169, true, (4851/25000)⟩, ⟨137, true, (5513/50000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 154, [35, 12, 3, 99, 66, 96, 75], ⟨246, true, (100331/500000)⟩⟩, ⟨.polynomial 155, [70, 26, 67, 47, 23, 98, 86], ⟨249, true, (573777/1000000)⟩⟩, ⟨.polynomial 28, [25, 94, 48, 105, 70, 101, 83], ⟨56, true, (136521/1000000)⟩⟩, ⟨.polynomial 156, [36, 58, 98, 103, 10, 102, 35], ⟨156, true, (166629/1000000)⟩⟩, ⟨.polynomial 131, [31, 104, 21, 103, 105, 0, 66], ⟨568, true, (114031/1000000)⟩⟩, ⟨.polynomial 101, [112, 10, 25, 111, 73, 63, 92], ⟨257, true, (242501/1000000)⟩⟩, ⟨.polynomial 149, [75, 96, 72, 15, 28, 10, 91], ⟨127, true, (140201/1000000)⟩⟩, ⟨.polynomial 140, [109, 17, 112, 10, 75, 97, 81], ⟨27, true, (155491/1000000)⟩⟩]
def state120 : List Endpoint := [⟨27, true, (155491/1000000)⟩, ⟨127, true, (140201/1000000)⟩, ⟨257, true, (242501/1000000)⟩, ⟨568, true, (114031/1000000)⟩, ⟨156, true, (166629/1000000)⟩, ⟨56, true, (136521/1000000)⟩, ⟨249, true, (573777/1000000)⟩, ⟨246, true, (100331/500000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 122, [51, 98, 36, 18, 114, 35, 83], ⟨47, true, (124793/500000)⟩⟩, ⟨.polynomial 133, [35, 12, 111, 36, 7, 99, 83], ⟨247, true, (33141/100000)⟩⟩, ⟨.polynomial 102, [21, 100, 38, 27, 68, 37, 85], ⟨347, true, (327531/1000000)⟩⟩, ⟨.polynomial 157, [55, 35, 51, 64, 74, 6, 89], ⟨68, true, (387959/1000000)⟩⟩, ⟨.polynomial 134, [50, 36, 47, 65, 33, 7, 90], ⟨268, true, (171313/500000)⟩⟩, ⟨.polynomial 158, [82, 102, 79, 72, 35, 105, 98], ⟨269, true, (279223/1000000)⟩⟩, ⟨.polynomial 104, [58, 103, 30, 73, 33, 106, 99], ⟨369, true, (134957/1000000)⟩⟩, ⟨.polynomial 123, [59, 105, 55, 71, 78, 69, 93], ⟨78, true, (40047/125000)⟩⟩]
def state121 : List Endpoint := [⟨78, true, (40047/125000)⟩, ⟨369, true, (134957/1000000)⟩, ⟨269, true, (279223/1000000)⟩, ⟨268, true, (171313/500000)⟩, ⟨68, true, (387959/1000000)⟩, ⟨347, true, (327531/1000000)⟩, ⟨247, true, (33141/100000)⟩, ⟨47, true, (124793/500000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def kept122 : List Endpoint := [⟨78, true, (40047/125000)⟩, ⟨369, true, (134957/1000000)⟩, ⟨269, true, (279223/1000000)⟩, ⟨268, true, (171313/500000)⟩, ⟨68, true, (387959/1000000)⟩, ⟨347, true, (327531/1000000)⟩, ⟨247, true, (33141/100000)⟩, ⟨47, true, (124793/500000)⟩, ⟨27, true, (155491/1000000)⟩, ⟨127, true, (140201/1000000)⟩, ⟨257, true, (242501/1000000)⟩, ⟨568, true, (114031/1000000)⟩, ⟨156, true, (166629/1000000)⟩, ⟨56, true, (136521/1000000)⟩, ⟨249, true, (573777/1000000)⟩, ⟨246, true, (100331/500000)⟩, ⟨678, true, (215589/1000000)⟩, ⟨267, true, (1859/10000)⟩, ⟨128, true, (48007/125000)⟩, ⟨157, true, (163049/1000000)⟩, ⟨579, true, (138273/1000000)⟩, ⟨169, true, (4851/25000)⟩, ⟨137, true, (5513/50000)⟩, ⟨179, true, (127929/1000000)⟩, ⟨17, true, (140931/1000000)⟩, ⟨18, true, (80043/200000)⟩, ⟨345, true, (35573/250000)⟩, ⟨468, true, (29009/200000)⟩, ⟨248, true, (230839/1000000)⟩, ⟨46, true, (43211/200000)⟩, ⟨389, true, (153207/1000000)⟩, ⟨358, true, (133667/1000000)⟩, ⟨138, true, (149071/1000000)⟩, ⟨38, true, (4993/50000)⟩, ⟨123, true, (305571/1000000)⟩, ⟨479, true, (323773/1000000)⟩, ⟨148, true, (480649/1000000)⟩, ⟨135, true, (706979/1000000)⟩, ⟨235, true, (2003/4000)⟩, ⟨35, true, (307017/500000)⟩, ⟨158, true, (44147/62500)⟩, ⟨49, true, (364291/500000)⟩, ⟨379, false, (192581/500000)⟩, ⟨37, true, (156927/500000)⟩, ⟨236, true, (1259/4000)⟩, ⟨36, true, (96259/250000)⟩, ⟨367, true, (23347/100000)⟩, ⟨357, true, (436301/1000000)⟩, ⟨69, true, (47679/125000)⟩, ⟨67, true, (32183/250000)⟩, ⟨134, false, (649471/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨245, false, (5398881989/8000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked122 : references state121 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 42, 43, 46, 54, 60, 61, 62, 63, 66, 67, 68, 73, 74, 75, 76, 78, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept122 := by decide +kernel

def steps122 : List Step := [⟨.polynomial 32, [81, 20, 38, 79, 39, 76, 42], ⟨25, true, (302559/1000000)⟩⟩, ⟨.polynomial 105, [39, 24, 38, 77, 35, 21, 57], ⟨379, true, (213139/1000000)⟩⟩, ⟨.polynomial 124, [38, 0, 34, 37, 77, 25, 52], ⟨789, true, (250369/1000000)⟩⟩, ⟨.polynomial 106, [11, 82, 79], ⟨29, true, (341491/1000000)⟩⟩, ⟨.polynomial 107, [49, 17, 78], ⟨35, true, (614557/1000000)⟩⟩, ⟨.polynomial 108, [66, 84, 40], ⟨47, false, (413977/1000000)⟩⟩, ⟨.polynomial 37, [86, 30, 25], ⟨15, true, (19849/50000)⟩⟩, ⟨.polynomial 38, [87, 86, 27], ⟨59, true, (324273/1000000)⟩⟩]
def state122 : List Endpoint := [⟨59, true, (324273/1000000)⟩, ⟨15, true, (19849/50000)⟩, ⟨47, false, (413977/1000000)⟩, ⟨35, true, (614557/1000000)⟩, ⟨29, true, (341491/1000000)⟩, ⟨789, true, (250369/1000000)⟩, ⟨379, true, (213139/1000000)⟩, ⟨25, true, (302559/1000000)⟩] ++ kept122
theorem checked122 : replayWithCorners facts clauses kept122 steps122 = some state122 := by
  decide +kernel

def steps123 : List Step := [⟨.polynomial 109, [32, 57, 74], ⟨16, true, (362663/1000000)⟩⟩, ⟨.polynomial 125, [9, 88, 6], ⟨89, true, (132749/200000)⟩⟩, ⟨.polynomial 135, [16, 19, 80], ⟨124, true, (564611/1000000)⟩⟩, ⟨.polynomial 41, [88, 14, 22], ⟨258, true, (549657/1000000)⟩⟩, ⟨.polynomial 42, [21, 29, 78], ⟨126, true, (419101/1000000)⟩⟩, ⟨.polynomial 126, [18, 35, 83], ⟨134, true, (530791/1000000)⟩⟩, ⟨.polynomial 159, [61, 36, 33], ⟨135, true, (70961/100000)⟩⟩, ⟨.polynomial 45, [89, 16, 82], ⟨359, true, (320957/1000000)⟩⟩]
def state123 : List Endpoint := [⟨359, true, (320957/1000000)⟩, ⟨135, true, (70961/100000)⟩, ⟨134, true, (530791/1000000)⟩, ⟨126, true, (419101/1000000)⟩, ⟨258, true, (549657/1000000)⟩, ⟨124, true, (564611/1000000)⟩, ⟨89, true, (132749/200000)⟩, ⟨16, true, (362663/1000000)⟩] ++ state122
theorem checked123 : replayWithCorners facts clauses state122 steps123 = some state123 := by
  decide +kernel

def steps124 : List Step := [⟨.polynomial 46, [38, 62, 82], ⟨136, true, (43673/100000)⟩⟩, ⟨.polynomial 47, [39, 15, 40], ⟨139, true, (7052/15625)⟩⟩, ⟨.polynomial 48, [91, 89, 30], ⟨145, true, (352629/1000000)⟩⟩, ⟨.polynomial 111, [90, 87, 40], ⟨149, true, (9501/25000)⟩⟩, ⟨.polynomial 112, [47, 88, 84], ⟨489, true, (66209/200000)⟩⟩, ⟨.polynomial 151, [40, 73, 86], ⟨578, false, (139437/250000)⟩⟩, ⟨.polynomial 113, [33, 89, 86], ⟨589, true, (300031/1000000)⟩⟩, ⟨.polynomial 50, [89, 88, 39], ⟨168, true, (401589/1000000)⟩⟩]
def state124 : List Endpoint := [⟨168, true, (401589/1000000)⟩, ⟨589, true, (300031/1000000)⟩, ⟨578, false, (139437/250000)⟩, ⟨489, true, (66209/200000)⟩, ⟨149, true, (9501/25000)⟩, ⟨145, true, (352629/1000000)⟩, ⟨139, true, (7052/15625)⟩, ⟨136, true, (43673/100000)⟩] ++ state123
theorem checked124 : replayWithCorners facts clauses state123 steps124 = some state124 := by
  decide +kernel

def steps125 : List Step := [⟨.polynomial 54, [17], ⟨13, true, (19849/50000)⟩⟩, ⟨.polynomial 55, [6], ⟨134, false, (647371/1000000)⟩⟩, ⟨.polynomial 55, [12], ⟨145, false, (469209/1000000)⟩⟩, ⟨.polynomial 160, [12], ⟨345, false, (29039/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [89, 96, 76, 57, 3, 2, 82], ⟨136, false, (539753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [89, 40, 33, 42, 54, 81], ⟨168, false, (526887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [89, 104, 107, 74, 38, 73, 110], ⟨67, true, (6497/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [88, 104, 108, 46, 27, 72, 23], ⟨69, true, (191181/500000)⟩⟩]
def state125 : List Endpoint := [⟨69, true, (191181/500000)⟩, ⟨67, true, (6497/50000)⟩, ⟨168, false, (526887/1000000)⟩, ⟨136, false, (539753/1000000)⟩, ⟨345, false, (29039/100000)⟩, ⟨145, false, (469209/1000000)⟩, ⟨134, false, (647371/1000000)⟩, ⟨13, true, (19849/50000)⟩] ++ state124
theorem checked125 : replayWithCorners facts clauses state124 steps125 = some state125 := by
  decide +kernel

def steps126 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [89, 105, 109, 47, 108, 67, 52], ⟨679, true, (138263/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [88, 56, 109, 42, 71, 18, 17], ⟨357, true, (110253/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [89, 57, 110, 43, 78, 17, 35], ⟨367, true, (238611/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [90, 58, 111, 44, 63, 71, 14], ⟨478, true, (153257/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [91, 59, 112, 45, 113, 48, 103], ⟨567, true, (106899/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,8, true⟩, [92, 60, 113, 46, 25, 77, 14], ⟨578, true, (88311/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 6,8, true⟩, [93, 61, 114, 47, 41, 14, 102], ⟨678, true, (8643/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [13, 109, 61, 44, 13], ⟨347, false, (444111/1000000)⟩⟩]
def state126 : List Endpoint := [⟨347, false, (444111/1000000)⟩, ⟨678, true, (8643/40000)⟩, ⟨578, true, (88311/200000)⟩, ⟨567, true, (106899/1000000)⟩, ⟨478, true, (153257/500000)⟩, ⟨367, true, (238611/1000000)⟩, ⟨357, true, (110253/250000)⟩, ⟨679, true, (138263/1000000)⟩] ++ state125
theorem checked126 : replayWithCorners facts clauses state125 steps126 = some state126 := by
  decide +kernel

def kept127 : List Endpoint := [⟨347, false, (444111/1000000)⟩, ⟨678, true, (8643/40000)⟩, ⟨578, true, (88311/200000)⟩, ⟨567, true, (106899/1000000)⟩, ⟨478, true, (153257/500000)⟩, ⟨367, true, (238611/1000000)⟩, ⟨357, true, (110253/250000)⟩, ⟨679, true, (138263/1000000)⟩, ⟨69, true, (191181/500000)⟩, ⟨67, true, (6497/50000)⟩, ⟨168, false, (526887/1000000)⟩, ⟨136, false, (539753/1000000)⟩, ⟨345, false, (29039/100000)⟩, ⟨145, false, (469209/1000000)⟩, ⟨134, false, (647371/1000000)⟩, ⟨13, true, (19849/50000)⟩, ⟨168, true, (401589/1000000)⟩, ⟨578, false, (139437/250000)⟩, ⟨149, true, (9501/25000)⟩, ⟨139, true, (7052/15625)⟩, ⟨359, true, (320957/1000000)⟩, ⟨135, true, (70961/100000)⟩, ⟨126, true, (419101/1000000)⟩, ⟨124, true, (564611/1000000)⟩, ⟨89, true, (132749/200000)⟩, ⟨16, true, (362663/1000000)⟩, ⟨47, false, (413977/1000000)⟩, ⟨35, true, (614557/1000000)⟩, ⟨29, true, (341491/1000000)⟩, ⟨379, true, (213139/1000000)⟩, ⟨25, true, (302559/1000000)⟩, ⟨369, true, (134957/1000000)⟩, ⟨269, true, (279223/1000000)⟩, ⟨347, true, (327531/1000000)⟩, ⟨47, true, (124793/500000)⟩, ⟨257, true, (242501/1000000)⟩, ⟨568, true, (114031/1000000)⟩, ⟨156, true, (166629/1000000)⟩, ⟨56, true, (136521/1000000)⟩, ⟨249, true, (573777/1000000)⟩, ⟨128, true, (48007/125000)⟩, ⟨157, true, (163049/1000000)⟩, ⟨169, true, (4851/25000)⟩, ⟨137, true, (5513/50000)⟩, ⟨345, true, (35573/250000)⟩, ⟨389, true, (153207/1000000)⟩, ⟨358, true, (133667/1000000)⟩, ⟨138, true, (149071/1000000)⟩, ⟨38, true, (4993/50000)⟩, ⟨123, true, (305571/1000000)⟩, ⟨235, true, (2003/4000)⟩, ⟨158, true, (44147/62500)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked127 : references state126 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 25, 27, 29, 30, 31, 34, 35, 36, 38, 39, 41, 42, 45, 47, 50, 51, 52, 53, 54, 58, 59, 61, 62, 66, 70, 71, 72, 73, 74, 78, 80, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept127 := by decide +kernel

def steps127 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [14, 70, 43, 33, 12, 13], ⟨457, false, (72721/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [15, 71, 44, 34, 20, 19], ⟨179, true, (25913/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [13, 68, 7, 45, 17, 27], ⟨17, true, (35621/250000)⟩⟩, ⟨.barycentric ⟨(4,5,7), 6, 3,4, true⟩, [2, 6, 72, 76, 15, 3], ⟨346, false, (137113/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 6, 2,4, false⟩, [58, 46, 72, 75, 27, 43], ⟨246, true, (203933/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [58, 21, 41, 42, 32, 20, 53], ⟨36, true, (395483/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [59, 22, 42, 43, 56, 55, 84], ⟨236, true, (81/250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [60, 72, 9, 48, 34, 22, 55], ⟨37, true, (79973/250000)⟩⟩]
def state127 : List Endpoint := [⟨37, true, (79973/250000)⟩, ⟨236, true, (81/250)⟩, ⟨36, true, (395483/1000000)⟩, ⟨246, true, (203933/1000000)⟩, ⟨346, false, (137113/500000)⟩, ⟨17, true, (35621/250000)⟩, ⟨179, true, (25913/200000)⟩, ⟨457, false, (72721/200000)⟩] ++ kept127
theorem checked127 : replayWithCorners facts clauses kept127 steps127 = some state127 := by
  decide +kernel

def steps128 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,1, true⟩, [61, 73, 10, 49, 29, 55], ⟨137, true, (1387/12500)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 5,1, false⟩, [26, 10, 45, 12, 50, 60], ⟨156, true, (33743/200000)⟩⟩, ⟨.barycentric ⟨(1,8,6), 7, 2,1, true⟩, [20, 11, 75, 76, 32, 50], ⟨127, true, (141763/1000000)⟩⟩, ⟨.polynomial 57, [20, 80], ⟨49, true, (72979/100000)⟩⟩, ⟨.polynomial 61, [6, 50, 86], ⟨35, true, (156251/250000)⟩⟩, ⟨.polynomial 62, [5, 92, 42], ⟨39, true, (626031/1000000)⟩⟩, ⟨.polynomial 141, [48, 11, 84], ⟨14, true, (48507/100000)⟩⟩, ⟨.polynomial 114, [95, 12, 56], ⟨15, true, (398533/1000000)⟩⟩]
def state128 : List Endpoint := [⟨15, true, (398533/1000000)⟩, ⟨14, true, (48507/100000)⟩, ⟨39, true, (626031/1000000)⟩, ⟨35, true, (156251/250000)⟩, ⟨49, true, (72979/100000)⟩, ⟨127, true, (141763/1000000)⟩, ⟨156, true, (33743/200000)⟩, ⟨137, true, (1387/12500)⟩] ++ state127
theorem checked128 : replayWithCorners facts clauses state127 steps128 = some state128 := by
  decide +kernel

def steps129 : List Step := [⟨.polynomial 66, [13, 25, 82], ⟨16, true, (22839/62500)⟩⟩, ⟨.polynomial 67, [10, 94, 91], ⟨235, true, (51/100)⟩⟩, ⟨.polynomial 161, [13, 95, 91], ⟨245, true, (389933/1000000)⟩⟩, ⟨.polynomial 115, [14, 51, 87], ⟨249, true, (144039/250000)⟩⟩, ⟨.polynomial 68, [55, 9, 61], ⟨125, true, (547313/1000000)⟩⟩, ⟨.polynomial 145, [10, 97, 19], ⟨129, true, (45541/125000)⟩⟩, ⟨.polynomial 127, [55, 13, 92], ⟨134, true, (531491/1000000)⟩⟩, ⟨.polynomial 127, [37, 14, 93], ⟨347, false, (443411/1000000)⟩⟩]
def state129 : List Endpoint := [⟨347, false, (443411/1000000)⟩, ⟨134, true, (531491/1000000)⟩, ⟨129, true, (45541/125000)⟩, ⟨125, true, (547313/1000000)⟩, ⟨249, true, (144039/250000)⟩, ⟨245, true, (389933/1000000)⟩, ⟨235, true, (51/100)⟩, ⟨16, true, (22839/62500)⟩] ++ state128
theorem checked129 : replayWithCorners facts clauses state128 steps129 = some state129 := by
  decide +kernel

def kept130 : List Endpoint := [⟨347, false, (443411/1000000)⟩, ⟨134, true, (531491/1000000)⟩, ⟨129, true, (45541/125000)⟩, ⟨125, true, (547313/1000000)⟩, ⟨249, true, (144039/250000)⟩, ⟨245, true, (389933/1000000)⟩, ⟨235, true, (51/100)⟩, ⟨16, true, (22839/62500)⟩, ⟨15, true, (398533/1000000)⟩, ⟨14, true, (48507/100000)⟩, ⟨39, true, (626031/1000000)⟩, ⟨35, true, (156251/250000)⟩, ⟨49, true, (72979/100000)⟩, ⟨156, true, (33743/200000)⟩, ⟨137, true, (1387/12500)⟩, ⟨236, true, (81/250)⟩, ⟨346, false, (137113/500000)⟩, ⟨179, true, (25913/200000)⟩, ⟨678, true, (8643/40000)⟩, ⟨567, true, (106899/1000000)⟩, ⟨478, true, (153257/500000)⟩, ⟨367, true, (238611/1000000)⟩, ⟨357, true, (110253/250000)⟩, ⟨679, true, (138263/1000000)⟩, ⟨69, true, (191181/500000)⟩, ⟨67, true, (6497/50000)⟩, ⟨136, false, (539753/1000000)⟩, ⟨134, false, (647371/1000000)⟩, ⟨13, true, (19849/50000)⟩, ⟨578, false, (139437/250000)⟩, ⟨149, true, (9501/25000)⟩, ⟨359, true, (320957/1000000)⟩, ⟨89, true, (132749/200000)⟩, ⟨47, false, (413977/1000000)⟩, ⟨29, true, (341491/1000000)⟩, ⟨379, true, (213139/1000000)⟩, ⟨25, true, (302559/1000000)⟩, ⟨369, true, (134957/1000000)⟩, ⟨269, true, (279223/1000000)⟩, ⟨157, true, (163049/1000000)⟩, ⟨345, true, (35573/250000)⟩, ⟨389, true, (153207/1000000)⟩, ⟨358, true, (133667/1000000)⟩, ⟨38, true, (4993/50000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨149, false, (8111565743/15625000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨239, false, (71333/100000)⟩, ⟨235, false, (71333/100000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨39, false, (811738197921/1000000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked130 : references state129 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 20, 22, 25, 27, 28, 29, 30, 31, 32, 33, 35, 38, 39, 41, 42, 44, 48, 50, 52, 53, 54, 55, 56, 65, 68, 69, 70, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept130 := by decide +kernel

def steps130 : List Step := [⟨.polynomial 152, [22, 14, 39], ⟨135, true, (715021/1000000)⟩⟩, ⟨.polynomial 162, [15, 22, 59], ⟨136, true, (442571/1000000)⟩⟩, ⟨.polynomial 71, [16, 37, 19], ⟨139, true, (14177/31250)⟩⟩, ⟨.polynomial 72, [68, 66, 16], ⟨145, true, (70943/200000)⟩⟩, ⟨.polynomial 73, [69, 65, 23], ⟨457, true, (292899/1000000)⟩⟩, ⟨.polynomial 74, [67, 25, 62], ⟨148, true, (246257/500000)⟩⟩, ⟨.polynomial 75, [67, 66, 29], ⟨479, true, (324263/1000000)⟩⟩, ⟨.polynomial 77, [65, 64, 25], ⟨168, true, (16083/40000)⟩⟩]
def state130 : List Endpoint := [⟨168, true, (16083/40000)⟩, ⟨479, true, (324263/1000000)⟩, ⟨148, true, (246257/500000)⟩, ⟨457, true, (292899/1000000)⟩, ⟨145, true, (70943/200000)⟩, ⟨139, true, (14177/31250)⟩, ⟨136, true, (442571/1000000)⟩, ⟨135, true, (715021/1000000)⟩] ++ kept130
theorem checked130 : replayWithCorners facts clauses kept130 steps130 = some state130 := by
  decide +kernel

def steps131 : List Step := [⟨.polynomial 128, [81, 40, 42, 51, 62], ⟨28, true, (59027/500000)⟩⟩, ⟨.polynomial 6, [82, 8, 37, 15, 64], ⟨123, true, (156607/500000)⟩⟩, ⟨.polynomial 79, [83, 41, 20, 16, 65], ⟨239, true, (203287/500000)⟩⟩, ⟨.polynomial 146, [84, 52, 21, 81, 61], ⟨38, true, (12699/125000)⟩⟩, ⟨.polynomial 7, [2, 54, 82, 11, 63], ⟨138, true, (151911/1000000)⟩⟩, ⟨.polynomial 8, [53, 0, 80, 12, 40], ⟨358, true, (34027/250000)⟩⟩, ⟨.polynomial 9, [23, 74, 26, 77, 60], ⟨46, true, (6801/31250)⟩⟩, ⟨.polynomial 153, [37, 79, 1, 10, 44], ⟨345, true, (145011/1000000)⟩⟩]
def state131 : List Endpoint := [⟨345, true, (145011/1000000)⟩, ⟨46, true, (6801/31250)⟩, ⟨358, true, (34027/250000)⟩, ⟨138, true, (151911/1000000)⟩, ⟨38, true, (12699/125000)⟩, ⟨239, true, (203287/500000)⟩, ⟨123, true, (156607/500000)⟩, ⟨28, true, (59027/500000)⟩] ++ state130
theorem checked131 : replayWithCorners facts clauses state130 steps131 = some state131 := by
  decide +kernel

def steps132 : List Step := [⟨.polynomial 150, [44, 10, 25, 3, 43], ⟨18, true, (103961/250000)⟩⟩, ⟨.polynomial 86, [45, 75, 24, 31, 43], ⟨17, true, (71761/500000)⟩⟩, ⟨.polynomial 88, [17, 80, 32, 14, 45], ⟨157, true, (40879/250000)⟩⟩, ⟨.polynomial 119, [33, 49, 16, 81, 46], ⟨179, true, (130311/1000000)⟩⟩, ⟨.polynomial 17, [19, 77, 7, 1, 65], ⟨137, true, (22447/200000)⟩⟩, ⟨.polynomial 163, [19, 81, 58, 84, 37], ⟨169, true, (9793/50000)⟩⟩, ⟨.polynomial 19, [94, 15, 93, 17, 55], ⟨579, true, (27729/200000)⟩⟩, ⟨.polynomial 147, [45, 85, 2, 18, 23], ⟨157, true, (83317/500000)⟩⟩]
def state132 : List Endpoint := [⟨157, true, (83317/500000)⟩, ⟨579, true, (27729/200000)⟩, ⟨169, true, (9793/50000)⟩, ⟨137, true, (22447/200000)⟩, ⟨179, true, (130311/1000000)⟩, ⟨157, true, (40879/250000)⟩, ⟨17, true, (71761/500000)⟩, ⟨18, true, (103961/250000)⟩] ++ state131
theorem checked132 : replayWithCorners facts clauses state131 steps132 = some state132 := by
  decide +kernel

def kept133 : List Endpoint := [⟨157, true, (83317/500000)⟩, ⟨579, true, (27729/200000)⟩, ⟨169, true, (9793/50000)⟩, ⟨137, true, (22447/200000)⟩, ⟨179, true, (130311/1000000)⟩, ⟨17, true, (71761/500000)⟩, ⟨18, true, (103961/250000)⟩, ⟨345, true, (145011/1000000)⟩, ⟨46, true, (6801/31250)⟩, ⟨358, true, (34027/250000)⟩, ⟨138, true, (151911/1000000)⟩, ⟨38, true, (12699/125000)⟩, ⟨239, true, (203287/500000)⟩, ⟨123, true, (156607/500000)⟩, ⟨28, true, (59027/500000)⟩, ⟨168, true, (16083/40000)⟩, ⟨148, true, (246257/500000)⟩, ⟨457, true, (292899/1000000)⟩, ⟨135, true, (715021/1000000)⟩, ⟨347, false, (443411/1000000)⟩, ⟨134, true, (531491/1000000)⟩, ⟨129, true, (45541/125000)⟩, ⟨125, true, (547313/1000000)⟩, ⟨249, true, (144039/250000)⟩, ⟨245, true, (389933/1000000)⟩, ⟨235, true, (51/100)⟩, ⟨15, true, (398533/1000000)⟩, ⟨35, true, (156251/250000)⟩, ⟨49, true, (72979/100000)⟩, ⟨236, true, (81/250)⟩, ⟨567, true, (106899/1000000)⟩, ⟨367, true, (238611/1000000)⟩, ⟨357, true, (110253/250000)⟩, ⟨69, true, (191181/500000)⟩, ⟨67, true, (6497/50000)⟩, ⟨134, false, (647371/1000000)⟩, ⟨13, true, (19849/50000)⟩, ⟨29, true, (341491/1000000)⟩, ⟨25, true, (302559/1000000)⟩, ⟨269, true, (279223/1000000)⟩, ⟨189, false, (209717699/312500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨125, false, (807271877789/1000000000000)⟩, ⟨58, false, (869731/1000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨35, false, (858699/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked133 : references state132 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 32, 35, 36, 39, 43, 45, 46, 48, 49, 51, 52, 58, 60, 62, 68, 69, 71, 72, 73, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96] = some kept133 := by decide +kernel

def steps133 : List Step := [⟨.polynomial 164, [16, 25, 10, 24, 58, 22, 35], ⟨258, true, (55813/100000)⟩⟩, ⟨.polynomial 165, [19, 15, 27, 62, 37, 0, 48], ⟨128, true, (399489/1000000)⟩⟩, ⟨.polynomial 148, [18, 14, 12, 25, 60, 23, 37], ⟨289, true, (62107/125000)⟩⟩, ⟨.polynomial 96, [53, 0, 52, 42, 18, 62, 46], ⟨678, true, (44481/200000)⟩⟩, ⟨.polynomial 156, [24, 34, 58, 61, 7, 60, 23], ⟨156, true, (171179/1000000)⟩⟩, ⟨.polynomial 131, [21, 62, 15, 61, 63, 0, 40], ⟨568, true, (7323/62500)⟩⟩, ⟨.polynomial 149, [44, 55, 5, 11, 20, 6, 51], ⟨127, true, (2298/15625)⟩⟩, ⟨.polynomial 140, [66, 13, 69, 5, 44, 56, 47], ⟨27, true, (160311/1000000)⟩⟩]
def state133 : List Endpoint := [⟨27, true, (160311/1000000)⟩, ⟨127, true, (2298/15625)⟩, ⟨568, true, (7323/62500)⟩, ⟨156, true, (171179/1000000)⟩, ⟨678, true, (44481/200000)⟩, ⟨289, true, (62107/125000)⟩, ⟨128, true, (399489/1000000)⟩, ⟨258, true, (55813/100000)⟩] ++ kept133
theorem checked133 : replayWithCorners facts clauses kept133 steps133 = some state133 := by
  decide +kernel

def steps134 : List Step := [⟨.polynomial 102, [15, 57, 25, 18, 40, 24, 49], ⟨347, true, (338149/1000000)⟩⟩, ⟨.polynomial 104, [36, 57, 18, 42, 20, 60, 54], ⟨369, true, (34383/250000)⟩⟩, ⟨.polynomial 105, [35, 14, 28, 69, 23, 11, 54], ⟨379, true, (21849/100000)⟩⟩, ⟨.polynomial 106, [3, 73, 70], ⟨29, true, (346311/1000000)⟩⟩, ⟨.polynomial 37, [75, 17, 12], ⟨15, true, (100789/250000)⟩⟩, ⟨.polynomial 109, [18, 47, 63], ⟨16, true, (183231/500000)⟩⟩, ⟨.polynomial 46, [17, 45, 64], ⟨136, true, (221923/500000)⟩⟩, ⟨.polynomial 47, [18, 4, 19], ⟨139, true, (115259/250000)⟩⟩]
def state134 : List Endpoint := [⟨139, true, (115259/250000)⟩, ⟨136, true, (221923/500000)⟩, ⟨16, true, (183231/500000)⟩, ⟨15, true, (100789/250000)⟩, ⟨29, true, (346311/1000000)⟩, ⟨379, true, (21849/100000)⟩, ⟨369, true, (34383/250000)⟩, ⟨347, true, (338149/1000000)⟩] ++ state133
theorem checked134 : replayWithCorners facts clauses state133 steps134 = some state134 := by
  decide +kernel

def kept135 : List Endpoint := [⟨139, true, (115259/250000)⟩, ⟨136, true, (221923/500000)⟩, ⟨16, true, (183231/500000)⟩, ⟨15, true, (100789/250000)⟩, ⟨29, true, (346311/1000000)⟩, ⟨369, true, (34383/250000)⟩, ⟨347, true, (338149/1000000)⟩, ⟨127, true, (2298/15625)⟩, ⟨568, true, (7323/62500)⟩, ⟨156, true, (171179/1000000)⟩, ⟨678, true, (44481/200000)⟩, ⟨169, true, (9793/50000)⟩, ⟨137, true, (22447/200000)⟩, ⟨179, true, (130311/1000000)⟩, ⟨46, true, (6801/31250)⟩, ⟨123, true, (156607/500000)⟩, ⟨235, true, (51/100)⟩, ⟨49, true, (72979/100000)⟩, ⟨236, true, (81/250)⟩, ⟨69, true, (191181/500000)⟩, ⟨158, false, (16275939983/20000000000)⟩, ⟨139, false, (669037835571/1000000000000)⟩, ⟨129, false, (3079063207/6250000000)⟩, ⟨49, false, (415374549079/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩]
theorem retainChecked135 : references state134 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 18, 19, 20, 24, 29, 41, 44, 45, 49, 57, 58, 59, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept135 := by decide +kernel

def steps135 : List Step := [⟨.polynomial 48, [31, 30, 9], ⟨145, true, (357179/1000000)⟩⟩, ⟨.polynomial 111, [31, 28, 12], ⟨149, true, (19093/50000)⟩⟩, ⟨.polynomial 50, [28, 27, 12], ⟨168, true, (81681/200000)⟩⟩, ⟨.polynomial 54, [6], ⟨13, true, (100789/250000)⟩⟩, ⟨.polynomial 55, [3], ⟨134, false, (642821/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [28, 32, 24, 19, 1, 0, 26], ⟨136, false, (536943/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [28, 19, 40, 13, 24, 7, 11], ⟨367, true, (244679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 1,9, true⟩, [2, 36, 19, 13, 7, 5], ⟨179, true, (33343/250000)⟩⟩]
def state135 : List Endpoint := [⟨179, true, (33343/250000)⟩, ⟨367, true, (244679/1000000)⟩, ⟨136, false, (536943/1000000)⟩, ⟨134, false, (642821/1000000)⟩, ⟨13, true, (100789/250000)⟩, ⟨168, true, (81681/200000)⟩, ⟨149, true, (19093/50000)⟩, ⟨145, true, (357179/1000000)⟩] ++ kept135
theorem checked135 : replayWithCorners facts clauses kept135 steps135 = some state135 := by
  decide +kernel

def steps136 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [2, 34, 1, 20, 4, 10], ⟨17, true, (146427/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [29, 6, 17, 18, 25, 24, 45], ⟨236, true, (333977/1000000)⟩⟩]
def state136 : List Endpoint := [⟨236, true, (333977/1000000)⟩, ⟨17, true, (146427/1000000)⟩] ++ state135
theorem checked136 : replayWithCorners facts clauses state135 steps136 = some state136 := by
  decide +kernel

namespace CoordinateRelation0
def terms : SignedPoly := [((-2697/5000),[]), (1,[(4,9,1)]), (1,[(4,1,8)]), (1,[(9,6,7)]), (-1,[(8,6,7)])]
end CoordinateRelation0
def factor0 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[3, 12]), (-1,[11]), (-1,[5, 10]), (1,[3, 10]), (1,[8, 13]), (-1,[6, 13]), (-1,[9, 12]), (1,[7, 12]), (-1,[8, 11]), (1,[6, 11]), (1,[9, 10]), (-1,[7, 10]), ((-2697/5000),[])]
namespace CoordinateRelation1
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
end CoordinateRelation1
def factor1 : Polynomial := [(1,[2, 5]), (-1,[2, 3]), (-1,[4, 5]), (1,[3, 4])]
def factor2 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-346311/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-72979/100000),[])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-100789/250000),[])]
def factor5 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-146427/1000000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-33343/250000),[])]
def factor17 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-333977/1000000),[])]
def factor18 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((907/1000),[]), (1,[3, 6])]
def factor20 : Polynomial := [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[0]), ((-130269/1000000),[])]
def factor22 : Polynomial := [(1,[1]), ((-145369/1000000),[])]
def factor23 : Polynomial := [(1,[4]), ((-279187/500000),[])]
def factor24 : Polynomial := [(-1,[1]), ((7102/15625),[])]
def factor25 : Polynomial := [(1,[7]), ((-34199/62500),[])]
def factor26 : Polynomial := [(-1,[9]), ((753679/1000000),[])]
def factor27 : Polynomial := [(1,[8]), ((-135571/1000000),[])]
def factor28 : Polynomial := [(1,[11]), ((-130269/1000000),[])]
def factor29 : Polynomial := [(-1,[13]), (1,[])]
def factor30 : Polynomial := [(-1,[12]), ((15569/31250),[])]
def factor31 : Polynomial := [(-1,[2]), ((858699/1000000),[])]
def factor32 : Polynomial := [(-1,[3]), ((788437/1000000),[])]
def factor33 : Polynomial := [(1,[5]), ((-526119/1000000),[])]
def factor34 : Polynomial := [(-1,[7]), ((220/251),[])]
def factor35 : Polynomial := [(-1,[6]), ((766503/1000000),[])]
def factor36 : Polynomial := [(1,[3]), ((-17411/40000),[])]
def factor37 : Polynomial := [(-1,[10]), (1,[])]
def factor38 : Polynomial := [(-1,[4]), ((858699/1000000),[])]
def factor39 : Polynomial := [(-1,[5]), ((872759/1000000),[])]
def factor40 : Polynomial := [(1,[9]), ((-9369/25000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40], [(45,[21, 22]), (4,[21, 23]), (23,[24, 25]), (53,[24, 26]), (29,[21, 27]), (34,[22, 28]), (98,[22, 29]), (79,[21, 30]), (69,[31, 32]), (3,[31, 33]), (20,[31, 34]), (100,[31, 28]), (6,[32, 35]), (11,[32, 27]), (86,[36, 37]), (47,[32, 30]), (1,[38, 33]), (10,[33, 35]), (35,[39, 37]), (46,[33, 30]), (35,[27, 28]), (35,[40, 37]), (20,[37, 29]), (20,[28, 30]), (20,[0]), (3,[1]), (45,[2]), (27,[3]), (4,[4]), (21,[5]), (8,[6]), (34,[7]), (60,[8]), (53,[9]), (66,[10]), (57,[11]), (4,[12]), (6,[13]), (6,[14]), (14,[15]), (25,[16]), (37,[17]), (3,[18]), (3,[19]), (20,[20])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors BoundsRmpmmp.Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state136, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := BoundsRmpmmp.Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have hr := signed_clause hs CoordinateRelation0.terms (by
      have hSpread := p.quad_spread (i := 4) (j := 6) (k := 7) (l := 3) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 4) (b := 9)
          (c := 1) (d := 8) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 4) (b := 9) (c := 1) (d := 8) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 4) (b := 9) (c := 1) (d := 8) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (9,8,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (9,8,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (4,1,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (4,1,7)) (sg := true) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 8) (W 6) (W 7)-sarea (W 9) (W 6) (W 7))
      norm_num [CoordinateRelation0.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation0.terms) hs (by decide +kernel) hr
    unfold factor0
    norm_num [CoordinateRelation0.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation1.terms (by
      have h := p.upper_area.1
      norm_num [CoordinateRelation1.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation1.terms) hs (by decide +kernel) hr
    unfold factor1
    norm_num [CoordinateRelation1.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨29, true, (346311/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((346311/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (72979/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((72979/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (100789/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((100789/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (146427/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((146427/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (33343/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((33343/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (333977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((333977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (130269/1000000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (145369/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (279187/500000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (7102/15625) := by
      norm_num [Box.upper,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (34199/62500) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (753679/1000000) := by
      norm_num [Box.upper,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (135571/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (130269/1000000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (15569/31250) := by
      norm_num [Box.upper,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (858699/1000000) := by
      norm_num [Box.upper,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (788437/1000000) := by
      norm_num [Box.upper,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (526119/1000000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (220/251) := by
      norm_num [Box.upper,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (766503/1000000) := by
      norm_num [Box.upper,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (17411/40000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (858699/1000000) := by
      norm_num [Box.upper,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (872759/1000000) := by
      norm_num [Box.upper,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (9369/25000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,BoundsRmpmmp.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hAQS hBFP hBQS hCFP hEPS hHQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hkept118 := retain_endpoints hstate117 retainChecked118
  have hstate118 := replayWithCorners_sound hs hx hr hkept118 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hkept122 := retain_endpoints hstate121 retainChecked122
  have hstate122 := replayWithCorners_sound hs hx hr hkept122 checked122
  have hstate123 := replayWithCorners_sound hs hx hr hstate122 checked123
  have hstate124 := replayWithCorners_sound hs hx hr hstate123 checked124
  have hstate125 := replayWithCorners_sound hs hx hr hstate124 checked125
  have hstate126 := replayWithCorners_sound hs hx hr hstate125 checked126
  have hkept127 := retain_endpoints hstate126 retainChecked127
  have hstate127 := replayWithCorners_sound hs hx hr hkept127 checked127
  have hstate128 := replayWithCorners_sound hs hx hr hstate127 checked128
  have hstate129 := replayWithCorners_sound hs hx hr hstate128 checked129
  have hkept130 := retain_endpoints hstate129 retainChecked130
  have hstate130 := replayWithCorners_sound hs hx hr hkept130 checked130
  have hstate131 := replayWithCorners_sound hs hx hr hstate130 checked131
  have hstate132 := replayWithCorners_sound hs hx hr hstate131 checked132
  have hkept133 := retain_endpoints hstate132 retainChecked133
  have hstate133 := replayWithCorners_sound hs hx hr hkept133 checked133
  have hstate134 := replayWithCorners_sound hs hx hr hstate133 checked134
  have hkept135 := retain_endpoints hstate134 retainChecked135
  have hstate135 := replayWithCorners_sound hs hx hr hkept135 checked135
  have hstate136 := replayWithCorners_sound hs hx hr hstate135 checked136
  exact weighted_false p hbox hs hstate136


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 4 7)
    (hEHP : OrientHolds false (Bracket.eval W (4,1,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hEPS : OrientHolds false (Bracket.eval W (4,6,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRmpmmp.bounds_hold p hc  hEHP hAQS hBFP hBQS hCFP
  exact Stage0.excluded p hc hbox hEHP hAQS hBFP hBQS hCFP hEPS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Rmpmmpmm
