module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRppmmp

/-! The scalar contradiction of the AB/EF route Rppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rppmmpm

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

def facts : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (9,3,7) true, Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (4,0,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (6,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-50904525083/627500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-149526459407/2761000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((2210738709/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((11906597199231/276100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((4408721846981/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (5,6,8) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (6,0,3) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb8 := (Bracket.fact (3,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb9 := (Bracket.fact (6,2,1) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,2,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,9,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,9,0) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,9,0) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb14 := (Bracket.fact (7,9,4) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht14 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 4) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb15 := (Bracket.fact (4,0,7) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb16 := (Bracket.fact (2,5,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    apply Bracket.fact_intro (2,9,7) false
    change sarea (W 2) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,9,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,9,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (0,2,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 9 true
          [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (2,9,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (9,3,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,8⟩) ht18
      (by decide : Plucker.infer ⟨0,2,4,7,8⟩ tb18 = some (Bracket.fact (0,7,8) false))
  let tb19 := (Bracket.fact (0,7,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (11991/25000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (34954091/62750000)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (51770779331/156875000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨34, true, (128193024993/392187500000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (11991/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((11991/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (11991/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((11991/25000))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (3262110413/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((3262110413/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (5759397/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((5759397/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (1510758081/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((1510758081/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (105104220669/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((105104220669/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (105104220669/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((105104220669/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (34954091/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((34954091/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (1723689/2510000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((1723689/2510000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1614241919/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1614241919/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (51770779331/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-51770779331/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (644331/1255000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-644331/1255000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (128193024993/392187500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-128193024993/392187500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(-1,[236, 59]), (1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 8 3 4 6 9
def clause : Clause := [[(1,[346, 289]), (-1,[469, 238]), (-1,[369, 248]), (-1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (-1,[146, 239]), (-1,[136, 249]), (1,[346, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(1,[246, 139]), (-1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,4,5,1,7⟩
def clause : Clause := [[(1,[456, 167]), (-1,[146, 567]), (-1,[467, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(1,[256, 139]), (-1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(-1,[24, 136]), (1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C79

namespace C80
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [[(-1,[234, 256]), (1,[235, 246]), (-1,[236, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,3,4,6,9⟩
def clause : Clause := [[(-1,[234, 269]), (-1,[236, 249]), (1,[239, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (1,[369, 124]), (-1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [[(-1,[135, 467]), (1,[156, 347]), (-1,[136, 457]), (-1,[356, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 4 7 3 1 6 9
def clause : Clause := [[(-1,[136, 479]), (1,[169, 347]), (-1,[369, 147]), (-1,[139, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 9 0 2 4 8
def clause : Clause := [[(1,[24, 689]), (-1,[248, 69]), (-1,[48, 269]), (-1,[28, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.supportPent (6,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.supportPent (4,5,9,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(-1,[236, 469]), (1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 4 2 6 8 9
def clause : Clause := [[(-1,[268, 49]), (1,[689, 24]), (-1,[289, 46]), (-1,[269, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (3,7,9,6,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.supportPent (7,3,2,6,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def terms : SignedPoly := earSupportTerms (3,2,0,7,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(1,[346, 169]), (-1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,3,4,8,9⟩
def clause : Clause := [[(1,[346, 689]), (-1,[368, 469]), (-1,[369, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(-1,[45]), (1,[56]), (-1,[46]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,5,1)
def clause : Clause := [[(-1,[245]), (-1,[125]), (1,[124]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [[(-1,[125, 269]), (1,[256, 129]), (-1,[259, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [[(-1,[126, 279]), (-1,[127, 269]), (1,[129, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(1,[267]), (-1,[279]), (-1,[269]), (1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(-1,[236, 279]), (-1,[237, 269]), (1,[239, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨4,3,5,1,6⟩
def clause : Clause := [[(1,[345, 146]), (-1,[134, 456]), (1,[346, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(-1,[145, 369]), (-1,[159, 346]), (1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(1,[246, 156]), (-1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [[(1,[256, 169]), (-1,[126, 569]), (-1,[269, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(1,[457, 167]), (-1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (-1,[167, 235]), (1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 1 4 5 6 7
def clause : Clause := [[(1,[456, 127]), (-1,[567, 124]), (-1,[467, 125]), (-1,[457, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 2 9 3 1 6 7
def clause : Clause := [[(-1,[136, 279]), (-1,[167, 239]), (1,[367, 129]), (-1,[137, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (1,[167, 249]), (-1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C79.terms (by simpa [C79.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C80.terms (by
      have h := p.upper_area.2
      norm_num [C80.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,6,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,6,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,3,2,6,9) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 2 0 7 4 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,7) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 40, 33], ⟨346, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [86, 58, 83, 64, 27], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [87, 43, 79, 62, 23], ⟨235, true, (101243/1000000)⟩⟩, ⟨.polynomial 3, [1, 47, 63, 48, 7], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 4, [88, 36, 76, 61, 23], ⟨247, true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [83, 37, 77, 50, 24], ⟨347, true, (25217/200000)⟩⟩, ⟨.polynomial 6, [64, 34, 60, 40, 8], ⟨259, true, (29521/250000)⟩⟩, ⟨.polynomial 7, [53, 35, 49, 41, 9], ⟨359, true, (24821/200000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (24821/200000)⟩, ⟨259, true, (29521/250000)⟩, ⟨347, true, (25217/200000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (101243/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨346, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 53, 82, 6, 21], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 9, [7, 42, 66, 49, 17], ⟨126, true, (107401/1000000)⟩⟩, ⟨.polynomial 10, [67, 38, 60, 48, 21], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 11, [1, 81, 58, 85, 61, 84, 37], ⟨169, true, (29659/250000)⟩⟩, ⟨.polynomial 12, [74, 80, 59, 89, 71, 81, 37], ⟨369, true, (23567/250000)⟩⟩, ⟨.polynomial 13, [87, 65, 45, 96, 85, 67, 27], ⟨17, true, (123263/1000000)⟩⟩, ⟨.polynomial 14, [47, 66, 45, 68, 46, 67, 28], ⟨167, true, (19489/200000)⟩⟩, ⟨.polynomial 15, [88, 65, 45, 97, 85, 5, 28], ⟨69, true, (93393/1000000)⟩⟩]
def state1 : List Endpoint := [⟨69, true, (93393/1000000)⟩, ⟨167, true, (19489/200000)⟩, ⟨17, true, (123263/1000000)⟩, ⟨369, true, (23567/250000)⟩, ⟨169, true, (29659/250000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨126, true, (107401/1000000)⟩, ⟨13, true, (107401/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [58, 63, 44, 78, 8, 6, 19], ⟨256, true, (4059/40000)⟩⟩, ⟨.polynomial 17, [45, 12, 6, 69, 51, 68, 19], ⟨279, true, (100267/1000000)⟩⟩, ⟨.polynomial 18, [48, 78, 5, 74, 61, 66, 17], ⟨289, true, (1503/12500)⟩⟩, ⟨.polynomial 19, [92, 0, 83, 74, 90, 66, 43], ⟨468, true, (109587/1000000)⟩⟩, ⟨.polynomial 20, [65, 67, 53, 79, 60, 75, 30], ⟨346, true, (50573/250000)⟩⟩, ⟨.polynomial 21, [96, 61, 58, 12, 94, 63, 29], ⟨56, true, (118599/1000000)⟩⟩, ⟨.polynomial 22, [52, 20, 69, 67, 77, 62, 25], ⟨246, true, (174033/1000000)⟩⟩, ⟨.polynomial 23, [106, 55, 75, 97, 103, 61, 36], ⟨57, true, (98519/1000000)⟩⟩]
def state2 : List Endpoint := [⟨57, true, (98519/1000000)⟩, ⟨246, true, (174033/1000000)⟩, ⟨56, true, (118599/1000000)⟩, ⟨346, true, (50573/250000)⟩, ⟨468, true, (109587/1000000)⟩, ⟨289, true, (1503/12500)⟩, ⟨279, true, (100267/1000000)⟩, ⟨256, true, (4059/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [104, 13, 6, 98, 103, 56, 37], ⟨79, true, (12383/125000)⟩⟩, ⟨.polynomial 25, [82, 52, 14, 77, 75, 61, 37], ⟨157, true, (57877/500000)⟩⟩, ⟨.polynomial 26, [22, 11, 71, 75, 24, 57, 39], ⟨367, true, (1211/12500)⟩⟩, ⟨.polynomial 27, [23, 15, 72, 74, 25, 57, 40], ⟨369, true, (30499/250000)⟩⟩, ⟨.polynomial 28, [109, 101, 5], ⟨24, true, (360033/1000000)⟩⟩, ⟨.polynomial 29, [110, 13, 76], ⟨29, true, (279393/1000000)⟩⟩, ⟨.polynomial 30, [106, 103, 9], ⟨34, true, (97073/250000)⟩⟩, ⟨.polynomial 31, [107, 96, 4], ⟨37, true, (884/3125)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (884/3125)⟩, ⟨34, true, (97073/250000)⟩, ⟨29, true, (279393/1000000)⟩, ⟨24, true, (360033/1000000)⟩, ⟨369, true, (30499/250000)⟩, ⟨367, true, (1211/12500)⟩, ⟨157, true, (57877/500000)⟩, ⟨79, true, (12383/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨37, true, (884/3125)⟩, ⟨34, true, (97073/250000)⟩, ⟨29, true, (279393/1000000)⟩, ⟨24, true, (360033/1000000)⟩, ⟨369, true, (30499/250000)⟩, ⟨367, true, (1211/12500)⟩, ⟨157, true, (57877/500000)⟩, ⟨79, true, (12383/125000)⟩, ⟨57, true, (98519/1000000)⟩, ⟨246, true, (174033/1000000)⟩, ⟨56, true, (118599/1000000)⟩, ⟨468, true, (109587/1000000)⟩, ⟨256, true, (4059/40000)⟩, ⟨69, true, (93393/1000000)⟩, ⟨167, true, (19489/200000)⟩, ⟨17, true, (123263/1000000)⟩, ⟨169, true, (29659/250000)⟩, ⟨126, true, (107401/1000000)⟩, ⟨359, true, (24821/200000)⟩, ⟨259, true, (29521/250000)⟩, ⟨347, true, (25217/200000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (101243/1000000)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 20, 22, 24, 25, 26, 28, 29, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 84, 89, 92, 93, 96, 97, 98, 99, 100, 104, 105, 108, 109, 113, 114, 117] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [76, 8, 56], ⟨45, true, (284519/1000000)⟩⟩, ⟨.polynomial 33, [77, 16, 54], ⟨14, true, (309263/1000000)⟩⟩, ⟨.polynomial 34, [79, 73, 13], ⟨48, true, (295587/1000000)⟩⟩, ⟨.polynomial 35, [79, 10, 53], ⟨49, true, (35633/125000)⟩⟩, ⟨.polynomial 36, [21, 70, 18], ⟨127, true, (148923/500000)⟩⟩, ⟨.polynomial 37, [22, 69, 21], ⟨129, true, (319037/1000000)⟩⟩, ⟨.polynomial 38, [26, 64, 56], ⟨349, true, (62417/200000)⟩⟩, ⟨.polynomial 39, [66, 12, 21], ⟨137, true, (11493/40000)⟩⟩]
def state4 : List Endpoint := [⟨137, true, (11493/40000)⟩, ⟨349, true, (62417/200000)⟩, ⟨129, true, (319037/1000000)⟩, ⟨127, true, (148923/500000)⟩, ⟨49, true, (35633/125000)⟩, ⟨48, true, (295587/1000000)⟩, ⟨14, true, (309263/1000000)⟩, ⟨45, true, (284519/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [61, 60, 22], ⟨146, true, (56689/200000)⟩⟩, ⟨.polynomial 41, [6, 56], ⟨248, true, (96217/1000000)⟩⟩, ⟨.polynomial 42, [8, 52], ⟨15, true, (106719/1000000)⟩⟩, ⟨.polynomial 43, [32], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 44, [74], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [59, 25, 23, 93, 86, 7, 62], ⟨169, true, (131851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 78, 27, 94, 93, 36, 32], ⟨356, true, (171533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [60, 79, 28, 95, 15, 85, 73], ⟨367, true, (123679/1000000)⟩⟩]
def state5 : List Endpoint := [⟨367, true, (123679/1000000)⟩, ⟨356, true, (171533/1000000)⟩, ⟨169, true, (131851/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (21567/200000)⟩, ⟨15, true, (106719/1000000)⟩, ⟨248, true, (96217/1000000)⟩, ⟨146, true, (56689/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 1, 26, 94, 13, 77, 71], ⟨468, true, (66323/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [60, 1, 89, 95, 92, 35, 65], ⟨569, true, (24303/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [59, 71, 33, 94, 58, 57], ⟨78, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [60, 72, 34, 95, 101, 40, 7], ⟨237, true, (4863/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [61, 73, 35, 96, 23, 88], ⟨247, true, (130181/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [62, 74, 36, 97, 22, 83], ⟨347, true, (133671/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [62, 5, 93, 99, 104, 43, 91], ⟨236, true, (5927/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [59, 79, 90, 2, 25, 19, 98], ⟨79, true, (145533/1000000)⟩⟩]
def state6 : List Endpoint := [⟨79, true, (145533/1000000)⟩, ⟨236, true, (5927/62500)⟩, ⟨347, true, (133671/1000000)⟩, ⟨247, true, (130181/1000000)⟩, ⟨237, true, (4863/50000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨569, true, (24303/250000)⟩, ⟨468, true, (66323/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [60, 80, 91, 3, 88, 75, 6], ⟨679, true, (29909/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 78, 20, 4, 44, 79, 74], ⟨579, true, (95661/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [58, 12, 90, 43, 47, 88, 19], ⟨346, true, (240657/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [59, 13, 91, 44, 7, 19, 85], ⟨367, true, (62687/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [60, 14, 92, 45, 95, 34, 2], ⟨567, true, (97173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [59, 20, 88, 2, 111, 32, 110], ⟨26, true, (121333/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [60, 21, 89, 3, 18, 98], ⟨126, true, (27127/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [61, 22, 90, 4, 61], ⟨346, false, (10001/20000)⟩⟩]
def state7 : List Endpoint := [⟨346, false, (10001/20000)⟩, ⟨126, true, (27127/250000)⟩, ⟨26, true, (121333/1000000)⟩, ⟨567, true, (97173/1000000)⟩, ⟨367, true, (62687/500000)⟩, ⟨346, true, (240657/1000000)⟩, ⟨579, true, (95661/1000000)⟩, ⟨679, true, (29909/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨346, false, (10001/20000)⟩, ⟨126, true, (27127/250000)⟩, ⟨26, true, (121333/1000000)⟩, ⟨567, true, (97173/1000000)⟩, ⟨367, true, (62687/500000)⟩, ⟨346, true, (240657/1000000)⟩, ⟨679, true, (29909/250000)⟩, ⟨79, true, (145533/1000000)⟩, ⟨236, true, (5927/62500)⟩, ⟨347, true, (133671/1000000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨468, true, (66323/500000)⟩, ⟨169, true, (131851/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (21567/200000)⟩, ⟨15, true, (106719/1000000)⟩, ⟨248, true, (96217/1000000)⟩, ⟨146, true, (56689/200000)⟩, ⟨137, true, (11493/40000)⟩, ⟨14, true, (309263/1000000)⟩, ⟨45, true, (284519/1000000)⟩, ⟨369, true, (30499/250000)⟩, ⟨246, true, (174033/1000000)⟩, ⟨56, true, (118599/1000000)⟩, ⟨256, true, (4059/40000)⟩, ⟨69, true, (93393/1000000)⟩, ⟨359, true, (24821/200000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (101243/1000000)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 15, 18, 19, 20, 21, 22, 23, 24, 30, 31, 36, 41, 42, 44, 45, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 106, 108, 109, 110, 111, 113, 114] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [36, 17, 60, 5, 64, 33], ⟨356, false, (97389/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [37, 18, 61, 6, 38, 14], ⟨456, false, (95857/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [38, 19, 62, 7, 38], ⟨146, false, (271419/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [39, 20, 63, 8, 64, 61], ⟨156, true, (180151/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 58, 22, 13, 30, 59, 55], ⟨579, true, (963/10000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [39, 57, 64, 14, 13, 27, 70], ⟨267, true, (51151/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [4, 9, 59, 63, 26, 29], ⟨57, true, (12609/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [5, 10, 60, 64, 26, 22, 79], ⟨17, true, (30227/200000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (30227/200000)⟩, ⟨57, true, (12609/125000)⟩, ⟨267, true, (51151/500000)⟩, ⟨579, true, (963/10000)⟩, ⟨156, true, (180151/1000000)⟩, ⟨146, false, (271419/500000)⟩, ⟨456, false, (95857/250000)⟩, ⟨356, false, (97389/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [6, 11, 61, 65, 45, 8], ⟨347, false, (184647/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,1, true⟩, [7, 12, 62, 66, 72, 70, 69], ⟨137, true, (174023/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [8, 13, 63, 67, 27, 6], ⟨167, true, (115529/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [8, 0, 64, 65, 38, 25, 19], ⟨237, true, (99827/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [9, 1, 65, 66, 80, 34], ⟨247, true, (148713/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [10, 2, 66, 67, 76, 18], ⟨347, true, (160127/1000000)⟩⟩, ⟨.polynomial 45, [82, 52], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 46, [17, 89, 37], ⟨24, true, (194183/500000)⟩⟩]
def state9 : List Endpoint := [⟨24, true, (194183/500000)⟩, ⟨249, true, (24029/62500)⟩, ⟨347, true, (160127/1000000)⟩, ⟨247, true, (148713/1000000)⟩, ⟨237, true, (99827/1000000)⟩, ⟨167, true, (115529/1000000)⟩, ⟨137, true, (174023/500000)⟩, ⟨347, false, (184647/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [18, 39, 40], ⟨25, true, (341407/1000000)⟩⟩, ⟨.polynomial 48, [19, 88, 11], ⟨27, true, (63327/200000)⟩⟩, ⟨.polynomial 49, [20, 43, 83], ⟨29, true, (153863/500000)⟩⟩, ⟨.polynomial 50, [94, 90, 23], ⟨37, true, (155687/500000)⟩⟩, ⟨.polynomial 51, [93, 13, 77], ⟨45, true, (35859/125000)⟩⟩, ⟨.polynomial 52, [94, 13, 75], ⟨14, true, (67427/200000)⟩⟩, ⟨.polynomial 53, [96, 92, 33], ⟨48, true, (159323/500000)⟩⟩, ⟨.polynomial 54, [96, 30, 75], ⟨49, true, (331533/1000000)⟩⟩]
def state10 : List Endpoint := [⟨49, true, (331533/1000000)⟩, ⟨48, true, (159323/500000)⟩, ⟨14, true, (67427/200000)⟩, ⟨45, true, (35859/125000)⟩, ⟨37, true, (155687/500000)⟩, ⟨29, true, (153863/500000)⟩, ⟨27, true, (63327/200000)⟩, ⟨25, true, (341407/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [11, 91, 81], ⟨245, true, (334713/1000000)⟩⟩, ⟨.polynomial 56, [49, 26, 21], ⟨125, true, (195067/500000)⟩⟩, ⟨.polynomial 57, [27, 20, 15], ⟨127, true, (326339/1000000)⟩⟩, ⟨.polynomial 58, [28, 92, 39], ⟨129, true, (333359/1000000)⟩⟩, ⟨.polynomial 59, [14, 87, 80], ⟨349, true, (346127/1000000)⟩⟩, ⟨.polynomial 60, [89, 50, 41], ⟨139, true, (346847/1000000)⟩⟩, ⟨.polynomial 61, [87, 83, 33], ⟨456, true, (283173/1000000)⟩⟩, ⟨.polynomial 62, [85, 84, 20], ⟨146, true, (301529/1000000)⟩⟩]
def state11 : List Endpoint := [⟨146, true, (301529/1000000)⟩, ⟨456, true, (283173/1000000)⟩, ⟨139, true, (346847/1000000)⟩, ⟨349, true, (346127/1000000)⟩, ⟨129, true, (333359/1000000)⟩, ⟨127, true, (326339/1000000)⟩, ⟨125, true, (195067/500000)⟩, ⟨245, true, (334713/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [85, 84, 38], ⟨469, true, (76409/250000)⟩⟩, ⟨.polynomial 1, [111, 101, 110, 60, 83], ⟨123, true, (108073/1000000)⟩⟩, ⟨.polynomial 64, [102, 99, 19, 35, 72], ⟨246, true, (46153/250000)⟩⟩, ⟨.polynomial 3, [1, 97, 104, 98, 67], ⟨234, true, (21621/200000)⟩⟩, ⟨.polynomial 65, [104, 89, 1, 90, 33], ⟨247, true, (6021/40000)⟩⟩, ⟨.polynomial 66, [16, 88, 52, 92, 50], ⟨59, true, (5981/50000)⟩⟩, ⟨.polynomial 6, [13, 89, 12, 93, 51], ⟨259, true, (27537/125000)⟩⟩, ⟨.polynomial 7, [103, 90, 100, 94, 52], ⟨359, true, (194529/1000000)⟩⟩]
def state12 : List Endpoint := [⟨359, true, (194529/1000000)⟩, ⟨259, true, (27537/125000)⟩, ⟨59, true, (5981/50000)⟩, ⟨247, true, (6021/40000)⟩, ⟨234, true, (21621/200000)⟩, ⟨246, true, (46153/250000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨469, true, (76409/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [9, 91, 95, 36, 53], ⟨569, true, (70407/500000)⟩⟩, ⟨.polynomial 8, [118, 104, 19, 7, 82], ⟨13, true, (23041/200000)⟩⟩, ⟨.polynomial 9, [8, 10, 110, 102, 78], ⟨126, true, (22163/200000)⟩⟩, ⟨.polynomial 10, [111, 94, 15, 101, 82], ⟨149, true, (2519/20000)⟩⟩, ⟨.polynomial 68, [105, 12, 104, 102, 80], ⟨156, true, (190809/1000000)⟩⟩, ⟨.polynomial 69, [13, 48, 98, 0, 43], ⟨167, true, (122697/1000000)⟩⟩, ⟨.polynomial 70, [26, 100, 119, 36, 37], ⟨17, true, (83031/500000)⟩⟩, ⟨.polynomial 11, [4, 23, 112, 25, 19, 121, 97], ⟨169, true, (28723/200000)⟩⟩]
def state13 : List Endpoint := [⟨169, true, (28723/200000)⟩, ⟨17, true, (83031/500000)⟩, ⟨167, true, (122697/1000000)⟩, ⟨156, true, (190809/1000000)⟩, ⟨149, true, (2519/20000)⟩, ⟨126, true, (22163/200000)⟩, ⟨13, true, (23041/200000)⟩, ⟨569, true, (70407/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨169, true, (28723/200000)⟩, ⟨17, true, (83031/500000)⟩, ⟨167, true, (122697/1000000)⟩, ⟨149, true, (2519/20000)⟩, ⟨126, true, (22163/200000)⟩, ⟨13, true, (23041/200000)⟩, ⟨569, true, (70407/500000)⟩, ⟨359, true, (194529/1000000)⟩, ⟨259, true, (27537/125000)⟩, ⟨59, true, (5981/50000)⟩, ⟨247, true, (6021/40000)⟩, ⟨234, true, (21621/200000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨469, true, (76409/250000)⟩, ⟨456, true, (283173/1000000)⟩, ⟨139, true, (346847/1000000)⟩, ⟨349, true, (346127/1000000)⟩, ⟨129, true, (333359/1000000)⟩, ⟨127, true, (326339/1000000)⟩, ⟨49, true, (331533/1000000)⟩, ⟨48, true, (159323/500000)⟩, ⟨14, true, (67427/200000)⟩, ⟨45, true, (35859/125000)⟩, ⟨29, true, (153863/500000)⟩, ⟨27, true, (63327/200000)⟩, ⟨25, true, (341407/1000000)⟩, ⟨24, true, (194183/500000)⟩, ⟨249, true, (24029/62500)⟩, ⟨347, true, (160127/1000000)⟩, ⟨237, true, (99827/1000000)⟩, ⟨137, true, (174023/500000)⟩, ⟨267, true, (51151/500000)⟩, ⟨579, true, (963/10000)⟩, ⟨146, false, (271419/500000)⟩, ⟨356, false, (97389/200000)⟩, ⟨346, false, (10001/20000)⟩, ⟨26, true, (121333/1000000)⟩, ⟨346, true, (240657/1000000)⟩, ⟨236, true, (5927/62500)⟩, ⟨78, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨248, true, (96217/1000000)⟩, ⟨369, true, (30499/250000)⟩, ⟨235, true, (101243/1000000)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 38, 42, 43, 45, 47, 48, 50, 53, 56, 58, 61, 64, 69, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 17, [64, 10, 3, 79, 68, 18, 40], ⟨279, true, (22901/125000)⟩⟩, ⟨.polynomial 18, [14, 82, 43, 42, 17, 79, 36], ⟨289, true, (144689/1000000)⟩⟩, ⟨.polynomial 19, [88, 0, 84, 29, 22, 79, 63], ⟨468, true, (136983/1000000)⟩⟩, ⟨.polynomial 21, [25, 76, 17, 8, 89, 77, 53], ⟨56, true, (122467/1000000)⟩⟩, ⟨.polynomial 71, [90, 19, 17, 9, 23, 77, 54], ⟨69, true, (112151/1000000)⟩⟩, ⟨.polynomial 72, [11, 17, 82, 79, 13, 78, 51], ⟨256, true, (12137/100000)⟩⟩, ⟨.polynomial 73, [32, 79, 27, 44, 94, 43, 60], ⟨36, true, (51609/500000)⟩⟩, ⟨.polynomial 23, [32, 74, 86, 28, 31, 78, 61], ⟨57, true, (116613/1000000)⟩⟩]
def state14 : List Endpoint := [⟨57, true, (116613/1000000)⟩, ⟨36, true, (51609/500000)⟩, ⟨256, true, (12137/100000)⟩, ⟨69, true, (112151/1000000)⟩, ⟨56, true, (122467/1000000)⟩, ⟨468, true, (136983/1000000)⟩, ⟨289, true, (144689/1000000)⟩, ⟨279, true, (22901/125000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [32, 11, 7, 29, 31, 75, 62], ⟨79, true, (148619/1000000)⟩⟩, ⟨.polynomial 25, [89, 41, 12, 88, 26, 79, 62], ⟨157, true, (15623/125000)⟩⟩, ⟨.polynomial 27, [21, 10, 86, 87, 22, 23, 64], ⟨369, true, (25807/200000)⟩⟩, ⟨.polynomial 29, [47, 6, 88], ⟨29, true, (81621/250000)⟩⟩, ⟨.polynomial 32, [97, 4, 82], ⟨45, true, (302613/1000000)⟩⟩, ⟨.polynomial 33, [98, 14, 80], ⟨14, true, (176031/500000)⟩⟩, ⟨.polynomial 34, [100, 96, 11], ⟨48, true, (322983/1000000)⟩⟩, ⟨.polynomial 35, [100, 6, 80], ⟨49, true, (334619/1000000)⟩⟩]
def state15 : List Endpoint := [⟨49, true, (334619/1000000)⟩, ⟨48, true, (322983/1000000)⟩, ⟨14, true, (176031/500000)⟩, ⟨45, true, (302613/1000000)⟩, ⟨29, true, (81621/250000)⟩, ⟨369, true, (25807/200000)⟩, ⟨157, true, (15623/125000)⟩, ⟨79, true, (148619/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 74, [26, 15, 81], ⟨249, true, (426733/1000000)⟩⟩, ⟨.polynomial 36, [21, 48, 19], ⟨127, true, (167907/500000)⟩⟩, ⟨.polynomial 37, [22, 70, 95], ⟨169, false, (371767/1000000)⟩⟩, ⟨.polynomial 75, [92, 8, 19], ⟨139, true, (7313/20000)⟩⟩, ⟨.polynomial 40, [87, 86, 22], ⟨146, true, (308697/1000000)⟩⟩, ⟨.polynomial 41, [6, 84], ⟨248, true, (21027/200000)⟩⟩, ⟨.polynomial 76, [46, 61], ⟨28, true, (112357/1000000)⟩⟩, ⟨.polynomial 42, [9, 82], ⟨15, true, (7593/62500)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (7593/62500)⟩, ⟨28, true, (112357/1000000)⟩, ⟨248, true, (21027/200000)⟩, ⟨146, true, (308697/1000000)⟩, ⟨139, true, (7313/20000)⟩, ⟨169, false, (371767/1000000)⟩, ⟨127, true, (167907/500000)⟩, ⟨249, true, (426733/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 77, [38, 58], ⟨345, true, (148383/1000000)⟩⟩, ⟨.polynomial 78, [39, 58], ⟨145, true, (132911/1000000)⟩⟩, ⟨.polynomial 43, [37], ⟨123, true, (21621/200000)⟩⟩, ⟨.polynomial 79, [3], ⟨13, true, (7593/62500)⟩⟩, ⟨.polynomial 44, [2], ⟨134, false, (867089/1000000)⟩⟩, ⟨.polynomial 80, [4], ⟨135, false, (851617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [91, 107, 25, 66, 117, 73, 37], ⟨356, true, (11719/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [91, 0, 27, 24, 16, 106, 100], ⟨468, true, (142199/1000000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (142199/1000000)⟩, ⟨356, true, (11719/62500)⟩, ⟨135, false, (851617/1000000)⟩, ⟨134, false, (867089/1000000)⟩, ⟨13, true, (7593/62500)⟩, ⟨123, true, (21621/200000)⟩, ⟨145, true, (132911/1000000)⟩, ⟨345, true, (148383/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨468, true, (142199/1000000)⟩, ⟨356, true, (11719/62500)⟩, ⟨135, false, (851617/1000000)⟩, ⟨134, false, (867089/1000000)⟩, ⟨13, true, (7593/62500)⟩, ⟨123, true, (21621/200000)⟩, ⟨145, true, (132911/1000000)⟩, ⟨345, true, (148383/1000000)⟩, ⟨15, true, (7593/62500)⟩, ⟨28, true, (112357/1000000)⟩, ⟨248, true, (21027/200000)⟩, ⟨146, true, (308697/1000000)⟩, ⟨139, true, (7313/20000)⟩, ⟨169, false, (371767/1000000)⟩, ⟨127, true, (167907/500000)⟩, ⟨249, true, (426733/1000000)⟩, ⟨49, true, (334619/1000000)⟩, ⟨14, true, (176031/500000)⟩, ⟨45, true, (302613/1000000)⟩, ⟨29, true, (81621/250000)⟩, ⟨369, true, (25807/200000)⟩, ⟨157, true, (15623/125000)⟩, ⟨36, true, (51609/500000)⟩, ⟨256, true, (12137/100000)⟩, ⟨56, true, (122467/1000000)⟩, ⟨279, true, (22901/125000)⟩, ⟨169, true, (28723/200000)⟩, ⟨167, true, (122697/1000000)⟩, ⟨149, true, (2519/20000)⟩, ⟨126, true, (22163/200000)⟩, ⟨569, true, (70407/500000)⟩, ⟨259, true, (27537/125000)⟩, ⟨59, true, (5981/50000)⟩, ⟨247, true, (6021/40000)⟩, ⟨234, true, (21621/200000)⟩, ⟨469, true, (76409/250000)⟩, ⟨349, true, (346127/1000000)⟩, ⟨27, true, (63327/200000)⟩, ⟨347, true, (160127/1000000)⟩, ⟨237, true, (99827/1000000)⟩, ⟨137, true, (174023/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 25, 26, 28, 31, 32, 34, 35, 36, 38, 40, 41, 42, 43, 45, 48, 56, 60, 61, 62, 72, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [55, 0, 76, 80, 83, 34, 75], ⟨236, true, (18973/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [53, 66, 74, 34, 20, 17, 33], ⟨79, true, (89089/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [54, 67, 75, 35, 73, 37, 32], ⟨679, true, (66629/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [54, 66, 17, 36, 34, 67, 63], ⟨579, true, (53253/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [53, 30, 75, 33, 78, 19], ⟨246, true, (194291/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [54, 31, 76, 34, 39, 75, 41], ⟨346, true, (248597/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [55, 32, 77, 35, 45, 46, 72], ⟨367, true, (16989/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [56, 33, 78, 36, 80, 28, 3], ⟨567, true, (3149/31250)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (3149/31250)⟩, ⟨367, true, (16989/125000)⟩, ⟨346, true, (248597/1000000)⟩, ⟨246, true, (194291/1000000)⟩, ⟨579, true, (53253/500000)⟩, ⟨679, true, (66629/500000)⟩, ⟨79, true, (89089/500000)⟩, ⟨236, true, (18973/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [11, 19, 75, 2, 42, 59], ⟨246, false, (431953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [12, 20, 76, 3, 14, 83], ⟨126, true, (56461/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [13, 21, 77, 4, 13], ⟨346, false, (29087/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [14, 22, 78, 5, 18, 13], ⟨356, false, (441173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [15, 23, 79, 6, 60, 53], ⟨456, false, (190359/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [16, 24, 80, 7, 16], ⟨146, false, (131373/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, false⟩, [17, 25, 81, 8, 61, 57], ⟨468, false, (66857/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [18, 26, 82, 9, 83, 21], ⟨156, true, (198157/1000000)⟩⟩]
def state19 : List Endpoint := [⟨156, true, (198157/1000000)⟩, ⟨468, false, (66857/125000)⟩, ⟨146, false, (131373/250000)⟩, ⟨456, false, (190359/500000)⟩, ⟨356, false, (441173/1000000)⟩, ⟨346, false, (29087/62500)⟩, ⟨126, true, (56461/500000)⟩, ⟨246, false, (431953/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [19, 27, 83, 10, 28, 44], ⟨169, true, (28737/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [20, 80, 57, 55, 20], ⟨137, false, (306981/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [64, 79, 84, 56, 17, 13, 89], ⟨267, true, (104579/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 46, 12, 86, 102, 101, 56], ⟨26, true, (203/1600)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [7, 12, 82, 85, 37, 28, 98], ⟨17, true, (168527/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [8, 13, 83, 86, 69, 10], ⟨347, false, (351077/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [9, 14, 84, 87, 33, 6], ⟨167, true, (13011/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [9, 0, 85, 86, 57, 28, 22], ⟨237, true, (50243/500000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (50243/500000)⟩, ⟨167, true, (13011/100000)⟩, ⟨347, false, (351077/1000000)⟩, ⟨17, true, (168527/1000000)⟩, ⟨26, true, (203/1600)⟩, ⟨267, true, (104579/1000000)⟩, ⟨137, false, (306981/500000)⟩, ⟨169, true, (28737/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [10, 1, 86, 87, 98, 19], ⟨247, true, (157207/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [11, 2, 87, 88, 95, 19], ⟨347, true, (166817/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, false⟩, [12, 3, 88, 89, 72, 38, 46], ⟨379, false, (17907/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, false⟩, [13, 4, 89, 90, 69, 40], ⟨179, false, (23479/62500)⟩⟩, ⟨.polynomial 46, [8, 108, 23], ⟨24, true, (207083/500000)⟩⟩, ⟨.polynomial 47, [9, 53, 52], ⟨25, true, (46339/125000)⟩⟩, ⟨.polynomial 48, [10, 107, 11], ⟨27, true, (162227/500000)⟩⟩, ⟨.polynomial 50, [53, 108, 24], ⟨37, true, (33213/100000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (33213/100000)⟩, ⟨27, true, (162227/500000)⟩, ⟨25, true, (46339/125000)⟩, ⟨24, true, (207083/500000)⟩, ⟨179, false, (23479/62500)⟩, ⟨379, false, (17907/40000)⟩, ⟨347, true, (166817/1000000)⟩, ⟨247, true, (157207/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 52, [111, 11, 95], ⟨14, true, (354527/1000000)⟩⟩, ⟨.polynomial 53, [113, 109, 33], ⟨48, true, (328199/1000000)⟩⟩, ⟨.polynomial 54, [113, 32, 95], ⟨49, true, (182089/500000)⟩⟩, ⟨.polynomial 55, [10, 108, 100], ⟨245, true, (343207/1000000)⟩⟩, ⟨.polynomial 81, [11, 61, 97], ⟨249, true, (86683/200000)⟩⟩, ⟨.polynomial 56, [60, 27, 21], ⟨125, true, (432449/1000000)⟩⟩, ⟨.polynomial 57, [28, 19, 15], ⟨127, true, (347611/1000000)⟩⟩, ⟨.polynomial 58, [29, 110, 22], ⟨129, true, (349607/1000000)⟩⟩]
def state22 : List Endpoint := [⟨129, true, (349607/1000000)⟩, ⟨127, true, (347611/1000000)⟩, ⟨125, true, (432449/1000000)⟩, ⟨249, true, (86683/200000)⟩, ⟨245, true, (343207/1000000)⟩, ⟨49, true, (182089/500000)⟩, ⟨48, true, (328199/1000000)⟩, ⟨14, true, (354527/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨129, true, (349607/1000000)⟩, ⟨127, true, (347611/1000000)⟩, ⟨125, true, (432449/1000000)⟩, ⟨249, true, (86683/200000)⟩, ⟨245, true, (343207/1000000)⟩, ⟨49, true, (182089/500000)⟩, ⟨48, true, (328199/1000000)⟩, ⟨14, true, (354527/1000000)⟩, ⟨37, true, (33213/100000)⟩, ⟨27, true, (162227/500000)⟩, ⟨25, true, (46339/125000)⟩, ⟨24, true, (207083/500000)⟩, ⟨179, false, (23479/62500)⟩, ⟨379, false, (17907/40000)⟩, ⟨347, true, (166817/1000000)⟩, ⟨237, true, (50243/500000)⟩, ⟨167, true, (13011/100000)⟩, ⟨347, false, (351077/1000000)⟩, ⟨26, true, (203/1600)⟩, ⟨267, true, (104579/1000000)⟩, ⟨169, true, (28737/200000)⟩, ⟨156, true, (198157/1000000)⟩, ⟨468, false, (66857/125000)⟩, ⟨146, false, (131373/250000)⟩, ⟨456, false, (190359/500000)⟩, ⟨356, false, (441173/1000000)⟩, ⟨346, false, (29087/62500)⟩, ⟨126, true, (56461/500000)⟩, ⟨246, false, (431953/1000000)⟩, ⟨567, true, (3149/31250)⟩, ⟨367, true, (16989/125000)⟩, ⟨346, true, (248597/1000000)⟩, ⟨579, true, (53253/500000)⟩, ⟨679, true, (66629/500000)⟩, ⟨236, true, (18973/200000)⟩, ⟨356, true, (11719/62500)⟩, ⟨135, false, (851617/1000000)⟩, ⟨134, false, (867089/1000000)⟩, ⟨13, true, (7593/62500)⟩, ⟨145, true, (132911/1000000)⟩, ⟨345, true, (148383/1000000)⟩, ⟨15, true, (7593/62500)⟩, ⟨28, true, (112357/1000000)⟩, ⟨248, true, (21027/200000)⟩, ⟨45, true, (302613/1000000)⟩, ⟨369, true, (25807/200000)⟩, ⟨256, true, (12137/100000)⟩, ⟨234, true, (21621/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 41, 42, 43, 44, 46, 47, 48, 49, 50, 58, 60, 63, 74, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [14, 71, 66], ⟨349, true, (352817/1000000)⟩⟩, ⟨.polynomial 82, [73, 31, 17], ⟨137, true, (179511/500000)⟩⟩, ⟨.polynomial 60, [74, 47, 22], ⟨139, true, (9143/25000)⟩⟩, ⟨.polynomial 61, [73, 70, 32], ⟨456, true, (17923/62500)⟩⟩, ⟨.polynomial 62, [72, 71, 20], ⟨146, true, (31611/100000)⟩⟩, ⟨.polynomial 63, [72, 71, 38], ⟨469, true, (159629/500000)⟩⟩, ⟨.polynomial 1, [93, 85, 92, 53, 70], ⟨123, true, (108109/1000000)⟩⟩, ⟨.polynomial 83, [54, 53, 41, 11, 35], ⟨235, true, (423/4000)⟩⟩]
def state23 : List Endpoint := [⟨235, true, (423/4000)⟩, ⟨123, true, (108109/1000000)⟩, ⟨469, true, (159629/500000)⟩, ⟨146, true, (31611/100000)⟩, ⟨456, true, (17923/62500)⟩, ⟨139, true, (9143/25000)⟩, ⟨137, true, (179511/500000)⟩, ⟨349, true, (352817/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 84, [55, 84, 42, 11, 36], ⟨239, true, (118461/1000000)⟩⟩, ⟨.polynomial 64, [88, 85, 12, 36, 65], ⟨246, true, (49291/250000)⟩⟩, ⟨.polynomial 3, [3, 84, 90, 85, 62], ⟨234, true, (10811/100000)⟩⟩, ⟨.polynomial 3, [4, 85, 91, 86, 70], ⟨138, true, (56513/500000)⟩⟩, ⟨.polynomial 65, [91, 79, 2, 80, 35], ⟨247, true, (31543/200000)⟩⟩, ⟨.polynomial 66, [57, 78, 54, 82, 61], ⟨59, true, (128893/1000000)⟩⟩, ⟨.polynomial 6, [18, 79, 16, 83, 62], ⟨259, true, (117869/500000)⟩⟩, ⟨.polynomial 7, [55, 80, 88, 84, 63], ⟨359, true, (202089/1000000)⟩⟩]
def state24 : List Endpoint := [⟨359, true, (202089/1000000)⟩, ⟨259, true, (117869/500000)⟩, ⟨59, true, (128893/1000000)⟩, ⟨247, true, (31543/200000)⟩, ⟨138, true, (56513/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨246, true, (49291/250000)⟩, ⟨239, true, (118461/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 67, [12, 81, 85, 37, 64], ⟨569, true, (147379/1000000)⟩⟩, ⟨.polynomial 9, [10, 12, 96, 89, 54], ⟨126, true, (113847/1000000)⟩⟩, ⟨.polynomial 68, [91, 13, 90, 57, 55], ⟨156, true, (101287/500000)⟩⟩, ⟨.polynomial 85, [94, 84, 16, 58, 55], ⟨149, true, (26573/200000)⟩⟩, ⟨.polynomial 69, [15, 49, 87, 1, 44], ⟨167, true, (133151/1000000)⟩⟩, ⟨.polynomial 70, [29, 89, 104, 19, 38], ⟨17, true, (36617/200000)⟩⟩, ⟨.polynomial 17, [87, 9, 2, 100, 91, 23, 70], ⟨279, true, (4849/25000)⟩⟩, ⟨.polynomial 18, [17, 103, 68, 66, 22, 100, 49], ⟨289, true, (163451/1000000)⟩⟩]
def state25 : List Endpoint := [⟨289, true, (163451/1000000)⟩, ⟨279, true, (4849/25000)⟩, ⟨17, true, (36617/200000)⟩, ⟨167, true, (133151/1000000)⟩, ⟨149, true, (26573/200000)⟩, ⟨156, true, (101287/500000)⟩, ⟨126, true, (113847/1000000)⟩, ⟨569, true, (147379/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 19, [108, 0, 105, 27, 30, 100, 86], ⟨468, true, (149467/1000000)⟩⟩, ⟨.polynomial 21, [69, 97, 21, 63, 109, 98, 62], ⟨56, true, (128039/1000000)⟩⟩, ⟨.polynomial 71, [110, 23, 20, 64, 31, 98, 63], ⟨69, true, (15377/125000)⟩⟩, ⟨.polynomial 22, [21, 20, 103, 102, 30, 99, 78], ⟨246, true, (201977/1000000)⟩⟩, ⟨.polynomial 22, [56, 79, 104, 103, 31, 100, 22], ⟨123, false, (605147/1000000)⟩⟩, ⟨.polynomial 72, [12, 22, 105, 102, 14, 101, 80], ⟨256, true, (124487/1000000)⟩⟩, ⟨.polynomial 73, [41, 102, 37, 64, 116, 61, 88], ⟨36, true, (108693/1000000)⟩⟩, ⟨.polynomial 23, [41, 99, 109, 38, 40, 70, 89], ⟨57, true, (126151/1000000)⟩⟩]
def state26 : List Endpoint := [⟨57, true, (126151/1000000)⟩, ⟨36, true, (108693/1000000)⟩, ⟨256, true, (124487/1000000)⟩, ⟨123, false, (605147/1000000)⟩, ⟨246, true, (201977/1000000)⟩, ⟨69, true, (15377/125000)⟩, ⟨56, true, (128039/1000000)⟩, ⟨468, true, (149467/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 86, [66, 12, 108, 107, 23, 27, 90], ⟨369, true, (6537/50000)⟩⟩, ⟨.polynomial 87, [106, 100, 105, 103, 68, 101, 50], ⟨156, true, (10557/50000)⟩⟩, ⟨.polynomial 88, [106, 100, 1, 102, 31, 101, 51], ⟨169, true, (156147/1000000)⟩⟩, ⟨.polynomial 25, [114, 67, 15, 113, 35, 105, 92], ⟨157, true, (67761/500000)⟩⟩, ⟨.polynomial 89, [79, 9, 42, 112, 78, 30, 100], ⟨689, true, (57483/500000)⟩⟩, ⟨.polynomial 27, [26, 2, 112, 113, 30, 31, 95], ⟨369, true, (66137/500000)⟩⟩, ⟨.polynomial 29, [56, 11, 114], ⟨29, true, (342891/1000000)⟩⟩, ⟨.polynomial 32, [122, 7, 109], ⟨45, true, (312151/1000000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (312151/1000000)⟩, ⟨29, true, (342891/1000000)⟩, ⟨369, true, (66137/500000)⟩, ⟨689, true, (57483/500000)⟩, ⟨157, true, (67761/500000)⟩, ⟨169, true, (156147/1000000)⟩, ⟨156, true, (10557/50000)⟩, ⟨369, true, (6537/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨45, true, (312151/1000000)⟩, ⟨29, true, (342891/1000000)⟩, ⟨369, true, (66137/500000)⟩, ⟨689, true, (57483/500000)⟩, ⟨157, true, (67761/500000)⟩, ⟨169, true, (156147/1000000)⟩, ⟨156, true, (10557/50000)⟩, ⟨36, true, (108693/1000000)⟩, ⟨256, true, (124487/1000000)⟩, ⟨123, false, (605147/1000000)⟩, ⟨246, true, (201977/1000000)⟩, ⟨69, true, (15377/125000)⟩, ⟨56, true, (128039/1000000)⟩, ⟨468, true, (149467/1000000)⟩, ⟨289, true, (163451/1000000)⟩, ⟨279, true, (4849/25000)⟩, ⟨17, true, (36617/200000)⟩, ⟨167, true, (133151/1000000)⟩, ⟨126, true, (113847/1000000)⟩, ⟨569, true, (147379/1000000)⟩, ⟨359, true, (202089/1000000)⟩, ⟨259, true, (117869/500000)⟩, ⟨59, true, (128893/1000000)⟩, ⟨247, true, (31543/200000)⟩, ⟨138, true, (56513/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨239, true, (118461/1000000)⟩, ⟨235, true, (423/4000)⟩, ⟨469, true, (159629/500000)⟩, ⟨456, true, (17923/62500)⟩, ⟨349, true, (352817/1000000)⟩, ⟨49, true, (182089/500000)⟩, ⟨27, true, (162227/500000)⟩, ⟨179, false, (23479/62500)⟩, ⟨379, false, (17907/40000)⟩, ⟨347, true, (166817/1000000)⟩, ⟨237, true, (50243/500000)⟩, ⟨26, true, (203/1600)⟩, ⟨267, true, (104579/1000000)⟩, ⟨468, false, (66857/125000)⟩, ⟨146, false, (131373/250000)⟩, ⟨456, false, (190359/500000)⟩, ⟨356, false, (441173/1000000)⟩, ⟨246, false, (431953/1000000)⟩, ⟨367, true, (16989/125000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 36, 39, 45, 49, 52, 53, 54, 55, 58, 59, 62, 63, 64, 65, 68, 70, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 33, [78, 16, 64], ⟨14, true, (73817/200000)⟩⟩, ⟨.polynomial 34, [80, 77, 14], ⟨48, true, (335467/1000000)⟩⟩, ⟨.polynomial 36, [20, 40, 19], ⟨127, true, (351577/1000000)⟩⟩, ⟨.polynomial 37, [21, 56, 75], ⟨169, false, (73747/200000)⟩⟩, ⟨.polynomial 39, [72, 48, 21], ⟨137, true, (362063/1000000)⟩⟩, ⟨.polynomial 75, [73, 7, 10], ⟨139, true, (381421/1000000)⟩⟩, ⟨.polynomial 40, [70, 69, 23], ⟨146, true, (319151/1000000)⟩⟩, ⟨.polynomial 41, [5, 67], ⟨248, true, (54599/500000)⟩⟩]
def state28 : List Endpoint := [⟨248, true, (54599/500000)⟩, ⟨146, true, (319151/1000000)⟩, ⟨139, true, (381421/1000000)⟩, ⟨137, true, (362063/1000000)⟩, ⟨169, false, (73747/200000)⟩, ⟨127, true, (351577/1000000)⟩, ⟨48, true, (335467/1000000)⟩, ⟨14, true, (73817/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 42, [7, 65], ⟨15, true, (63681/500000)⟩⟩, ⟨.polynomial 90, [19, 48], ⟨268, true, (96377/1000000)⟩⟩, ⟨.polynomial 91, [51, 53], ⟨245, false, (658957/1000000)⟩⟩, ⟨.polynomial 77, [40, 53], ⟨345, true, (81549/500000)⟩⟩, ⟨.polynomial 78, [41, 52], ⟨145, true, (139461/1000000)⟩⟩, ⟨.polynomial 43, [38], ⟨123, true, (10811/100000)⟩⟩, ⟨.polynomial 43, [23], ⟨234, false, (605147/1000000)⟩⟩, ⟨.polynomial 79, [6], ⟨13, true, (63681/500000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (63681/500000)⟩, ⟨234, false, (605147/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨145, true, (139461/1000000)⟩, ⟨345, true, (81549/500000)⟩, ⟨245, false, (658957/1000000)⟩, ⟨268, true, (96377/1000000)⟩, ⟨15, true, (63681/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [3], ⟨134, false, (860539/1000000)⟩⟩, ⟨.polynomial 80, [5], ⟨135, false, (418451/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 90, 29, 55, 98, 45, 38], ⟨356, true, (96427/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [75, 22, 30, 95, 101, 94, 45], ⟨236, true, (95701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [9, 86, 93, 43, 21, 51, 42], ⟨79, true, (192301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [10, 87, 94, 44, 93, 49, 40], ⟨679, true, (137947/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 15, 40, 32, 97, 92, 46], ⟨368, true, (48807/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [78, 87, 20, 46, 44, 88, 84], ⟨579, true, (21629/200000)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (21629/200000)⟩, ⟨368, true, (48807/500000)⟩, ⟨679, true, (137947/1000000)⟩, ⟨79, true, (192301/1000000)⟩, ⟨236, true, (95701/1000000)⟩, ⟨356, true, (96427/500000)⟩, ⟨135, false, (418451/500000)⟩, ⟨134, false, (860539/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [77, 29, 96, 42, 49, 95, 54], ⟨346, true, (251177/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [78, 30, 97, 43, 61, 20, 92], ⟨367, true, (17313/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [79, 31, 98, 44, 99, 30, 2], ⟨567, true, (51433/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [10, 20, 95, 2, 52, 82], ⟨246, false, (416607/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [11, 21, 96, 3, 14, 102], ⟨126, true, (14387/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [12, 22, 97, 4, 12], ⟨346, false, (112097/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [13, 23, 98, 5, 18, 12], ⟨356, false, (209223/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, true⟩, [14, 24, 99, 6, 61, 79], ⟨369, false, (321399/1000000)⟩⟩]
def state31 : List Endpoint := [⟨369, false, (321399/1000000)⟩, ⟨356, false, (209223/500000)⟩, ⟨346, false, (112097/250000)⟩, ⟨126, true, (14387/125000)⟩, ⟨246, false, (416607/1000000)⟩, ⟨567, true, (51433/500000)⟩, ⟨367, true, (17313/125000)⟩, ⟨346, true, (251177/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [15, 25, 100, 7, 84, 77], ⟨456, false, (94851/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [16, 26, 101, 8, 16], ⟨146, false, (258181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, false⟩, [17, 27, 102, 9, 85, 81], ⟨468, false, (132127/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [18, 28, 103, 10, 85, 81], ⟨469, false, (79639/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [19, 100, 31, 71, 19], ⟨137, false, (300361/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [87, 99, 104, 72, 17, 47, 109], ⟨267, true, (1649/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 55, 12, 106, 120, 119, 70], ⟨26, true, (2013/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 7,9, true⟩, [2, 56, 13, 107, 73, 72], ⟨679, false, (180883/500000)⟩⟩]
def state32 : List Endpoint := [⟨679, false, (180883/500000)⟩, ⟨26, true, (2013/15625)⟩, ⟨267, true, (1649/15625)⟩, ⟨137, false, (300361/500000)⟩, ⟨469, false, (79639/125000)⟩, ⟨468, false, (132127/250000)⟩, ⟨146, false, (258181/500000)⟩, ⟨456, false, (94851/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨679, false, (180883/500000)⟩, ⟨26, true, (2013/15625)⟩, ⟨267, true, (1649/15625)⟩, ⟨469, false, (79639/125000)⟩, ⟨468, false, (132127/250000)⟩, ⟨146, false, (258181/500000)⟩, ⟨456, false, (94851/250000)⟩, ⟨369, false, (321399/1000000)⟩, ⟨356, false, (209223/500000)⟩, ⟨346, false, (112097/250000)⟩, ⟨126, true, (14387/125000)⟩, ⟨246, false, (416607/1000000)⟩, ⟨567, true, (51433/500000)⟩, ⟨367, true, (17313/125000)⟩, ⟨346, true, (251177/1000000)⟩, ⟨579, true, (21629/200000)⟩, ⟨368, true, (48807/500000)⟩, ⟨679, true, (137947/1000000)⟩, ⟨79, true, (192301/1000000)⟩, ⟨236, true, (95701/1000000)⟩, ⟨356, true, (96427/500000)⟩, ⟨135, false, (418451/500000)⟩, ⟨134, false, (860539/1000000)⟩, ⟨13, true, (63681/500000)⟩, ⟨234, false, (605147/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨145, true, (139461/1000000)⟩, ⟨345, true, (81549/500000)⟩, ⟨268, true, (96377/1000000)⟩, ⟨15, true, (63681/500000)⟩, ⟨248, true, (54599/500000)⟩, ⟨146, true, (319151/1000000)⟩, ⟨139, true, (381421/1000000)⟩, ⟨169, false, (73747/200000)⟩, ⟨48, true, (335467/1000000)⟩, ⟨14, true, (73817/200000)⟩, ⟨45, true, (312151/1000000)⟩, ⟨369, true, (66137/500000)⟩, ⟨169, true, (156147/1000000)⟩, ⟨156, true, (10557/50000)⟩, ⟨36, true, (108693/1000000)⟩, ⟨256, true, (124487/1000000)⟩, ⟨246, true, (201977/1000000)⟩, ⟨56, true, (128039/1000000)⟩, ⟨289, true, (163451/1000000)⟩, ⟨279, true, (4849/25000)⟩, ⟨234, true, (10811/100000)⟩, ⟨239, true, (118461/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 38, 39, 40, 42, 45, 46, 47, 48, 50, 52, 54, 55, 65, 66, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [6, 12, 66, 69, 55, 9], ⟨347, false, (343777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [7, 13, 67, 70, 32, 40], ⟨167, true, (34571/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 0, 68, 69, 79, 44], ⟨247, true, (161371/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 1, 69, 70, 77, 17], ⟨347, true, (21279/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,6, false⟩, [9, 2, 70, 71, 13, 75], ⟨367, false, (67531/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, false⟩, [10, 3, 71, 72, 54, 38], ⟨179, false, (2333/6250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [9, 23, 71, 72, 52, 25, 53], ⟨237, true, (10171/100000)⟩⟩, ⟨.polynomial 46, [8, 89, 49], ⟨24, true, (423809/1000000)⟩⟩]
def state33 : List Endpoint := [⟨24, true, (423809/1000000)⟩, ⟨237, true, (10171/100000)⟩, ⟨179, false, (2333/6250)⟩, ⟨367, false, (67531/250000)⟩, ⟨347, true, (21279/125000)⟩, ⟨247, true, (161371/1000000)⟩, ⟨167, true, (34571/250000)⟩, ⟨347, false, (343777/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 47, [9, 51, 49], ⟨25, true, (190679/500000)⟩⟩, ⟨.polynomial 48, [10, 89, 11], ⟨27, true, (40921/125000)⟩⟩, ⟨.polynomial 50, [50, 90, 23], ⟨37, true, (340197/1000000)⟩⟩, ⟨.polynomial 54, [92, 29, 76], ⟨49, true, (378301/1000000)⟩⟩, ⟨.polynomial 55, [9, 88, 81], ⟨245, true, (347371/1000000)⟩⟩, ⟨.polynomial 81, [10, 58, 78], ⟨249, true, (448331/1000000)⟩⟩, ⟨.polynomial 56, [55, 24, 53], ⟨125, true, (450723/1000000)⟩⟩, ⟨.polynomial 57, [25, 17, 13], ⟨127, true, (89729/250000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (89729/250000)⟩, ⟨125, true, (450723/1000000)⟩, ⟨249, true, (448331/1000000)⟩, ⟨245, true, (347371/1000000)⟩, ⟨49, true, (378301/1000000)⟩, ⟨37, true, (340197/1000000)⟩, ⟨27, true, (40921/125000)⟩, ⟨25, true, (190679/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 58, [26, 91, 54], ⟨129, true, (364243/1000000)⟩⟩, ⟨.polynomial 59, [13, 87, 82], ⟨349, true, (44529/125000)⟩⟩, ⟨.polynomial 82, [89, 31, 16], ⟨137, true, (92447/250000)⟩⟩, ⟨.polynomial 61, [88, 85, 31], ⟨456, true, (144433/500000)⟩⟩, ⟨.polynomial 62, [87, 86, 18], ⟨146, true, (81071/250000)⟩⟩, ⟨.polynomial 63, [87, 86, 38], ⟨469, true, (323947/1000000)⟩⟩, ⟨.polynomial 83, [68, 63, 41, 9, 33], ⟨235, true, (1121/10000)⟩⟩, ⟨.polynomial 84, [69, 98, 42, 9, 34], ⟨239, true, (63561/500000)⟩⟩]
def state35 : List Endpoint := [⟨239, true, (63561/500000)⟩, ⟨235, true, (1121/10000)⟩, ⟨469, true, (323947/1000000)⟩, ⟨146, true, (81071/250000)⟩, ⟨456, true, (144433/500000)⟩, ⟨137, true, (92447/250000)⟩, ⟨349, true, (44529/125000)⟩, ⟨129, true, (364243/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 3, [49, 97, 102, 98, 48], ⟨138, true, (123269/1000000)⟩⟩, ⟨.polynomial 92, [98, 62, 7, 41, 34], ⟨389, true, (52493/500000)⟩⟩, ⟨.polynomial 66, [62, 90, 55, 94, 74], ⟨59, true, (133577/1000000)⟩⟩, ⟨.polynomial 6, [14, 91, 12, 95, 75], ⟨259, true, (242557/1000000)⟩⟩, ⟨.polynomial 7, [55, 92, 100, 96, 76], ⟨359, true, (206561/1000000)⟩⟩, ⟨.polynomial 67, [9, 93, 97, 68, 77], ⟨569, true, (75981/500000)⟩⟩, ⟨.polynomial 9, [55, 9, 107, 101, 52], ⟨126, true, (115741/1000000)⟩⟩, ⟨.polynomial 85, [105, 95, 63, 57, 52], ⟨149, true, (140679/1000000)⟩⟩]
def state36 : List Endpoint := [⟨149, true, (140679/1000000)⟩, ⟨126, true, (115741/1000000)⟩, ⟨569, true, (75981/500000)⟩, ⟨359, true, (206561/1000000)⟩, ⟨259, true, (242557/1000000)⟩, ⟨59, true, (133577/1000000)⟩, ⟨389, true, (52493/500000)⟩, ⟨138, true, (123269/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 93, [43, 39, 107, 46, 10], ⟨236, false, (170611/500000)⟩⟩, ⟨.polynomial 69, [12, 45, 99, 72, 39], ⟨167, true, (34919/250000)⟩⟩, ⟨.polynomial 70, [23, 101, 115, 15, 33], ⟨17, true, (48017/250000)⟩⟩, ⟨.polynomial 94, [63, 23, 79, 117, 110, 69, 98], ⟨689, true, (24017/200000)⟩⟩, ⟨.polynomial 17, [100, 33, 4, 112, 104, 20, 84], ⟨279, true, (200881/1000000)⟩⟩, ⟨.polynomial 18, [15, 115, 74, 67, 19, 65, 46], ⟨289, true, (175971/1000000)⟩⟩, ⟨.polynomial 19, [120, 0, 117, 24, 72, 113, 99], ⟨468, true, (6203/40000)⟩⟩, ⟨.polynomial 20, [113, 114, 18, 15, 110, 25, 95], ⟨346, true, (256193/1000000)⟩⟩]
def state37 : List Endpoint := [⟨346, true, (256193/1000000)⟩, ⟨468, true, (6203/40000)⟩, ⟨289, true, (175971/1000000)⟩, ⟨279, true, (200881/1000000)⟩, ⟨689, true, (24017/200000)⟩, ⟨17, true, (48017/250000)⟩, ⟨167, true, (34919/250000)⟩, ⟨236, false, (170611/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨346, true, (256193/1000000)⟩, ⟨468, true, (6203/40000)⟩, ⟨289, true, (175971/1000000)⟩, ⟨279, true, (200881/1000000)⟩, ⟨689, true, (24017/200000)⟩, ⟨17, true, (48017/250000)⟩, ⟨167, true, (34919/250000)⟩, ⟨236, false, (170611/500000)⟩, ⟨149, true, (140679/1000000)⟩, ⟨126, true, (115741/1000000)⟩, ⟨569, true, (75981/500000)⟩, ⟨359, true, (206561/1000000)⟩, ⟨259, true, (242557/1000000)⟩, ⟨59, true, (133577/1000000)⟩, ⟨389, true, (52493/500000)⟩, ⟨138, true, (123269/1000000)⟩, ⟨239, true, (63561/500000)⟩, ⟨235, true, (1121/10000)⟩, ⟨469, true, (323947/1000000)⟩, ⟨146, true, (81071/250000)⟩, ⟨456, true, (144433/500000)⟩, ⟨349, true, (44529/125000)⟩, ⟨129, true, (364243/1000000)⟩, ⟨249, true, (448331/1000000)⟩, ⟨49, true, (378301/1000000)⟩, ⟨27, true, (40921/125000)⟩, ⟨25, true, (190679/500000)⟩, ⟨24, true, (423809/1000000)⟩, ⟨237, true, (10171/100000)⟩, ⟨179, false, (2333/6250)⟩, ⟨367, false, (67531/250000)⟩, ⟨347, true, (21279/125000)⟩, ⟨247, true, (161371/1000000)⟩, ⟨347, false, (343777/1000000)⟩, ⟨679, false, (180883/500000)⟩, ⟨26, true, (2013/15625)⟩, ⟨267, true, (1649/15625)⟩, ⟨468, false, (132127/250000)⟩, ⟨456, false, (94851/250000)⟩, ⟨356, false, (209223/500000)⟩, ⟨246, false, (416607/1000000)⟩, ⟨367, true, (17313/125000)⟩, ⟨579, true, (21629/200000)⟩, ⟨236, true, (95701/1000000)⟩, ⟨356, true, (96427/500000)⟩, ⟨134, false, (860539/1000000)⟩, ⟨13, true, (63681/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨145, true, (139461/1000000)⟩, ⟨139, true, (381421/1000000)⟩, ⟨14, true, (73817/200000)⟩, ⟨45, true, (312151/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 46, 48, 51, 53, 55, 59, 60, 62, 63, 65, 66, 72, 75, 76, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 21, [51, 76, 20, 46, 87, 77, 45], ⟨56, true, (16539/125000)⟩⟩, ⟨.polynomial 71, [88, 50, 19, 47, 25, 77, 46], ⟨69, true, (130049/1000000)⟩⟩, ⟨.polynomial 22, [20, 49, 82, 81, 25, 78, 58], ⟨246, true, (102361/500000)⟩⟩, ⟨.polynomial 72, [13, 50, 83, 80, 15, 79, 59], ⟨256, true, (1009/8000)⟩⟩, ⟨.polynomial 73, [31, 80, 54, 47, 93, 4, 67], ⟨36, true, (2249/20000)⟩⟩, ⟨.polynomial 23, [31, 77, 86, 55, 30, 53, 68], ⟨57, true, (131713/1000000)⟩⟩, ⟨.polynomial 86, [49, 14, 86, 85, 22, 25, 69], ⟨369, true, (136029/1000000)⟩⟩, ⟨.polynomial 87, [84, 78, 83, 81, 51, 79, 40], ⟨156, true, (217071/1000000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (217071/1000000)⟩, ⟨369, true, (136029/1000000)⟩, ⟨57, true, (131713/1000000)⟩, ⟨36, true, (2249/20000)⟩, ⟨256, true, (1009/8000)⟩, ⟨246, true, (102361/500000)⟩, ⟨69, true, (130049/1000000)⟩, ⟨56, true, (16539/125000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 88, [84, 78, 1, 80, 57, 79, 41], ⟨169, true, (165141/1000000)⟩⟩, ⟨.polynomial 25, [91, 51, 17, 90, 31, 83, 71], ⟨157, true, (69601/500000)⟩⟩, ⟨.polynomial 29, [45, 8, 90], ⟨29, true, (351881/1000000)⟩⟩, ⟨.polynomial 32, [97, 5, 85], ⟨45, true, (317713/1000000)⟩⟩, ⟨.polynomial 33, [98, 17, 84], ⟨14, true, (94517/250000)⟩⟩, ⟨.polynomial 34, [100, 97, 14], ⟨48, true, (13643/40000)⟩⟩, ⟨.polynomial 36, [23, 50, 20], ⟨127, true, (360953/1000000)⟩⟩, ⟨.polynomial 37, [24, 76, 95], ⟨169, false, (366841/1000000)⟩⟩]
def state39 : List Endpoint := [⟨169, false, (366841/1000000)⟩, ⟨127, true, (360953/1000000)⟩, ⟨48, true, (13643/40000)⟩, ⟨14, true, (94517/250000)⟩, ⟨45, true, (317713/1000000)⟩, ⟨29, true, (351881/1000000)⟩, ⟨157, true, (69601/500000)⟩, ⟨169, true, (165141/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 95, [61, 16, 92], ⟨146, false, (255673/500000)⟩⟩, ⟨.polynomial 39, [93, 58, 23], ⟨137, true, (18559/50000)⟩⟩, ⟨.polynomial 75, [94, 11, 9], ⟨139, true, (39417/100000)⟩⟩, ⟨.polynomial 40, [91, 90, 25], ⟨146, true, (81419/250000)⟩⟩, ⟨.polynomial 41, [6, 88], ⟨248, true, (6939/62500)⟩⟩, ⟨.polynomial 42, [8, 86], ⟨15, true, (65231/500000)⟩⟩, ⟨.polynomial 90, [19, 59], ⟨268, true, (98957/1000000)⟩⟩, ⟨.polynomial 96, [53, 30], ⟨237, false, (202659/500000)⟩⟩]
def state40 : List Endpoint := [⟨237, false, (202659/500000)⟩, ⟨268, true, (98957/1000000)⟩, ⟨15, true, (65231/500000)⟩, ⟨248, true, (6939/62500)⟩, ⟨146, true, (81419/250000)⟩, ⟨139, true, (39417/100000)⟩, ⟨137, true, (18559/50000)⟩, ⟨146, false, (255673/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 97, [54, 58], ⟨379, false, (417911/1000000)⟩⟩, ⟨.polynomial 91, [63, 65], ⟨245, false, (10001/15625)⟩⟩, ⟨.polynomial 77, [46, 65], ⟨345, true, (42677/250000)⟩⟩, ⟨.polynomial 78, [47, 10], ⟨145, true, (36119/250000)⟩⟩, ⟨.polynomial 79, [6], ⟨13, true, (65231/500000)⟩⟩, ⟨.polynomial 44, [1], ⟨134, false, (213881/250000)⟩⟩, ⟨.polynomial 80, [3], ⟨135, false, (207323/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [97, 111, 29, 66, 119, 48, 42], ⟨356, true, (39617/200000)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (39617/200000)⟩, ⟨135, false, (207323/250000)⟩, ⟨134, false, (213881/250000)⟩, ⟨13, true, (65231/500000)⟩, ⟨145, true, (36119/250000)⟩, ⟨345, true, (42677/250000)⟩, ⟨245, false, (10001/15625)⟩, ⟨379, false, (417911/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨356, true, (39617/200000)⟩, ⟨135, false, (207323/250000)⟩, ⟨134, false, (213881/250000)⟩, ⟨13, true, (65231/500000)⟩, ⟨145, true, (36119/250000)⟩, ⟨345, true, (42677/250000)⟩, ⟨245, false, (10001/15625)⟩, ⟨379, false, (417911/1000000)⟩, ⟨237, false, (202659/500000)⟩, ⟨268, true, (98957/1000000)⟩, ⟨15, true, (65231/500000)⟩, ⟨248, true, (6939/62500)⟩, ⟨146, true, (81419/250000)⟩, ⟨139, true, (39417/100000)⟩, ⟨137, true, (18559/50000)⟩, ⟨169, false, (366841/1000000)⟩, ⟨127, true, (360953/1000000)⟩, ⟨48, true, (13643/40000)⟩, ⟨14, true, (94517/250000)⟩, ⟨45, true, (317713/1000000)⟩, ⟨29, true, (351881/1000000)⟩, ⟨157, true, (69601/500000)⟩, ⟨169, true, (165141/1000000)⟩, ⟨156, true, (217071/1000000)⟩, ⟨369, true, (136029/1000000)⟩, ⟨36, true, (2249/20000)⟩, ⟨256, true, (1009/8000)⟩, ⟨246, true, (102361/500000)⟩, ⟨69, true, (130049/1000000)⟩, ⟨56, true, (16539/125000)⟩, ⟨346, true, (256193/1000000)⟩, ⟨289, true, (175971/1000000)⟩, ⟨279, true, (200881/1000000)⟩, ⟨689, true, (24017/200000)⟩, ⟨167, true, (34919/250000)⟩, ⟨149, true, (140679/1000000)⟩, ⟨126, true, (115741/1000000)⟩, ⟨569, true, (75981/500000)⟩, ⟨259, true, (242557/1000000)⟩, ⟨59, true, (133577/1000000)⟩, ⟨389, true, (52493/500000)⟩, ⟨138, true, (123269/1000000)⟩, ⟨239, true, (63561/500000)⟩, ⟨469, true, (323947/1000000)⟩, ⟨349, true, (44529/125000)⟩, ⟨49, true, (378301/1000000)⟩, ⟨27, true, (40921/125000)⟩, ⟨237, true, (10171/100000)⟩, ⟨179, false, (2333/6250)⟩, ⟨347, true, (21279/125000)⟩, ⟨247, true, (161371/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 40, 41, 42, 44, 45, 46, 47, 48, 50, 53, 56, 57, 60, 61, 63, 64, 79, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [64, 33, 28, 84, 90, 83, 42], ⟨236, true, (4831/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [7, 75, 82, 51, 21, 46, 40], ⟨79, true, (100427/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [8, 76, 83, 52, 82, 45, 39], ⟨679, true, (141421/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 75, 19, 53, 41, 76, 72], ⟨579, true, (27217/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [65, 26, 84, 40, 51, 18, 79], ⟨367, true, (70223/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [66, 27, 85, 41, 88, 46, 45], ⟨368, true, (1003/10000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [67, 28, 86, 42, 87, 27, 2], ⟨567, true, (20731/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [9, 19, 83, 37, 59, 70], ⟨246, false, (203201/500000)⟩⟩]
def state42 : List Endpoint := [⟨246, false, (203201/500000)⟩, ⟨567, true, (20731/200000)⟩, ⟨368, true, (1003/10000)⟩, ⟨367, true, (70223/500000)⟩, ⟨579, true, (27217/250000)⟩, ⟨679, true, (141421/1000000)⟩, ⟨79, true, (100427/500000)⟩, ⟨236, true, (4831/50000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 20, 84, 38, 59, 90], ⟨126, true, (29149/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [11, 21, 85, 39, 11], ⟨346, false, (27303/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [12, 22, 86, 40, 15, 11], ⟨356, false, (404897/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, true⟩, [13, 23, 87, 41, 55, 67], ⟨369, false, (78401/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 24, 88, 42, 72, 65], ⟨456, false, (188877/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [15, 25, 89, 43, 15], ⟨146, false, (506331/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, false⟩, [16, 26, 90, 44, 73, 69], ⟨468, false, (2097/4000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [17, 27, 91, 45, 73, 69], ⟨469, false, (126789/200000)⟩⟩]
def state43 : List Endpoint := [⟨469, false, (126789/200000)⟩, ⟨468, false, (2097/4000)⟩, ⟨146, false, (506331/1000000)⟩, ⟨456, false, (188877/500000)⟩, ⟨369, false, (78401/250000)⟩, ⟨356, false, (404897/1000000)⟩, ⟨346, false, (27303/62500)⟩, ⟨126, true, (29149/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [18, 28, 92, 46, 29, 51], ⟨169, true, (82671/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [19, 89, 31, 66, 19], ⟨137, false, (148073/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [76, 88, 93, 67, 17, 45, 98], ⟨267, true, (105947/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 53, 14, 95, 109, 108, 65], ⟨26, true, (129799/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 7,9, true⟩, [2, 54, 15, 96, 27, 68], ⟨679, false, (341709/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [8, 14, 92, 95, 81, 11], ⟨347, false, (84829/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [9, 15, 93, 96, 34, 45], ⟨167, true, (71403/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [9, 0, 94, 95, 105, 50], ⟨247, true, (10317/62500)⟩⟩]
def state44 : List Endpoint := [⟨247, true, (10317/62500)⟩, ⟨167, true, (71403/500000)⟩, ⟨347, false, (84829/250000)⟩, ⟨679, false, (341709/1000000)⟩, ⟨26, true, (129799/1000000)⟩, ⟨267, true, (105947/1000000)⟩, ⟨137, false, (148073/250000)⟩, ⟨169, true, (82671/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [10, 1, 95, 96, 103, 54], ⟨347, true, (87263/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,6, false⟩, [11, 2, 96, 97, 15, 101], ⟨367, false, (259291/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, false⟩, [12, 3, 97, 98, 80, 41], ⟨179, false, (14833/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [11, 24, 97, 98, 79, 26, 69], ⟨237, true, (103657/1000000)⟩⟩, ⟨.polynomial 98, [36, 6], ⟨234, false, (137477/250000)⟩⟩, ⟨.polynomial 46, [9, 116, 56], ⟨24, true, (427521/1000000)⟩⟩, ⟨.polynomial 47, [10, 59, 56], ⟨25, true, (97059/250000)⟩⟩, ⟨.polynomial 48, [11, 116, 12], ⟨27, true, (164373/500000)⟩⟩]
def state45 : List Endpoint := [⟨27, true, (164373/500000)⟩, ⟨25, true, (97059/250000)⟩, ⟨24, true, (427521/1000000)⟩, ⟨234, false, (137477/250000)⟩, ⟨237, true, (103657/1000000)⟩, ⟨179, false, (14833/40000)⟩, ⟨367, false, (259291/1000000)⟩, ⟨347, true, (87263/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨27, true, (164373/500000)⟩, ⟨25, true, (97059/250000)⟩, ⟨24, true, (427521/1000000)⟩, ⟨234, false, (137477/250000)⟩, ⟨237, true, (103657/1000000)⟩, ⟨179, false, (14833/40000)⟩, ⟨367, false, (259291/1000000)⟩, ⟨347, true, (87263/500000)⟩, ⟨247, true, (10317/62500)⟩, ⟨167, true, (71403/500000)⟩, ⟨347, false, (84829/250000)⟩, ⟨679, false, (341709/1000000)⟩, ⟨26, true, (129799/1000000)⟩, ⟨267, true, (105947/1000000)⟩, ⟨169, true, (82671/500000)⟩, ⟨468, false, (2097/4000)⟩, ⟨146, false, (506331/1000000)⟩, ⟨456, false, (188877/500000)⟩, ⟨369, false, (78401/250000)⟩, ⟨356, false, (404897/1000000)⟩, ⟨346, false, (27303/62500)⟩, ⟨126, true, (29149/250000)⟩, ⟨246, false, (203201/500000)⟩, ⟨567, true, (20731/200000)⟩, ⟨368, true, (1003/10000)⟩, ⟨367, true, (70223/500000)⟩, ⟨579, true, (27217/250000)⟩, ⟨679, true, (141421/1000000)⟩, ⟨79, true, (100427/500000)⟩, ⟨236, true, (4831/50000)⟩, ⟨356, true, (39617/200000)⟩, ⟨135, false, (207323/250000)⟩, ⟨134, false, (213881/250000)⟩, ⟨13, true, (65231/500000)⟩, ⟨145, true, (36119/250000)⟩, ⟨345, true, (42677/250000)⟩, ⟨268, true, (98957/1000000)⟩, ⟨15, true, (65231/500000)⟩, ⟨248, true, (6939/62500)⟩, ⟨48, true, (13643/40000)⟩, ⟨14, true, (94517/250000)⟩, ⟨45, true, (317713/1000000)⟩, ⟨156, true, (217071/1000000)⟩, ⟨369, true, (136029/1000000)⟩, ⟨36, true, (2249/20000)⟩, ⟨256, true, (1009/8000)⟩, ⟨346, true, (256193/1000000)⟩, ⟨289, true, (175971/1000000)⟩, ⟨279, true, (200881/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 41, 42, 43, 49, 50, 51, 55, 56, 57, 58, 62, 63, 64, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 50, [44, 83, 25], ⟨37, true, (43237/125000)⟩⟩, ⟨.polynomial 54, [85, 29, 69], ⟨49, true, (193427/500000)⟩⟩, ⟨.polynomial 55, [10, 81, 74], ⟨245, true, (10971/31250)⟩⟩, ⟨.polynomial 81, [11, 51, 71], ⟨249, true, (458953/1000000)⟩⟩, ⟨.polynomial 56, [49, 25, 46], ⟨125, true, (28737/62500)⟩⟩, ⟨.polynomial 57, [26, 18, 14], ⟨127, true, (365349/1000000)⟩⟩, ⟨.polynomial 58, [27, 84, 20], ⟨129, true, (187469/500000)⟩⟩, ⟨.polynomial 59, [14, 80, 75], ⟨349, true, (180263/500000)⟩⟩]
def state46 : List Endpoint := [⟨349, true, (180263/500000)⟩, ⟨129, true, (187469/500000)⟩, ⟨127, true, (365349/1000000)⟩, ⟨125, true, (28737/62500)⟩, ⟨249, true, (458953/1000000)⟩, ⟨245, true, (10971/31250)⟩, ⟨49, true, (193427/500000)⟩, ⟨37, true, (43237/125000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 82, [82, 33, 17], ⟨137, true, (94063/250000)⟩⟩, ⟨.polynomial 60, [83, 52, 23], ⟨139, true, (394371/1000000)⟩⟩, ⟨.polynomial 61, [82, 79, 33], ⟨456, true, (57931/200000)⟩⟩, ⟨.polynomial 62, [81, 80, 20], ⟨146, true, (164403/500000)⟩⟩, ⟨.polynomial 63, [81, 80, 39], ⟨469, true, (327421/1000000)⟩⟩, ⟨.polynomial 83, [63, 58, 42, 10, 35], ⟨235, true, (117017/1000000)⟩⟩, ⟨.polynomial 84, [64, 92, 43, 10, 36], ⟨239, true, (133853/1000000)⟩⟩, ⟨.polynomial 64, [95, 93, 11, 36, 74], ⟨246, true, (205103/1000000)⟩⟩]
def state47 : List Endpoint := [⟨246, true, (205103/1000000)⟩, ⟨239, true, (133853/1000000)⟩, ⟨235, true, (117017/1000000)⟩, ⟨469, true, (327421/1000000)⟩, ⟨146, true, (164403/500000)⟩, ⟨456, true, (57931/200000)⟩, ⟨139, true, (394371/1000000)⟩, ⟨137, true, (94063/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 3, [65, 92, 97, 93, 19], ⟨138, true, (33913/250000)⟩⟩, ⟨.polynomial 92, [93, 60, 9, 41, 37], ⟨389, true, (22347/200000)⟩⟩, ⟨.polynomial 65, [98, 87, 2, 88, 34], ⟨247, true, (82571/500000)⟩⟩, ⟨.polynomial 66, [60, 86, 56, 90, 70], ⟨59, true, (13621/100000)⟩⟩, ⟨.polynomial 6, [17, 87, 15, 91, 71], ⟨259, true, (246439/1000000)⟩⟩, ⟨.polynomial 7, [56, 88, 96, 92, 72], ⟨359, true, (104437/500000)⟩⟩, ⟨.polynomial 67, [11, 89, 93, 64, 73], ⟨569, true, (38501/250000)⟩⟩, ⟨.polynomial 9, [72, 11, 103, 97, 55], ⟨126, true, (116991/1000000)⟩⟩]
def state48 : List Endpoint := [⟨126, true, (116991/1000000)⟩, ⟨569, true, (38501/250000)⟩, ⟨359, true, (104437/500000)⟩, ⟨259, true, (246439/1000000)⟩, ⟨59, true, (13621/100000)⟩, ⟨247, true, (82571/500000)⟩, ⟨389, true, (22347/200000)⟩, ⟨138, true, (33913/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 85, [101, 91, 14, 58, 55], ⟨149, true, (146533/1000000)⟩⟩, ⟨.polynomial 93, [54, 12, 103, 71, 47], ⟨369, true, (136469/1000000)⟩⟩, ⟨.polynomial 93, [48, 44, 104, 72, 13], ⟨236, false, (79121/250000)⟩⟩, ⟨.polynomial 99, [101, 14, 1, 15, 47], ⟨169, true, (172421/1000000)⟩⟩, ⟨.polynomial 69, [16, 51, 97, 70, 45], ⟨167, true, (8979/62500)⟩⟩, ⟨.polynomial 70, [28, 99, 113, 20, 39], ⟨17, true, (98963/500000)⟩⟩, ⟨.polynomial 94, [66, 28, 77, 115, 108, 69, 96], ⟨689, true, (125169/1000000)⟩⟩, ⟨.polynomial 17, [98, 12, 6, 110, 102, 25, 82], ⟨279, true, (102881/500000)⟩⟩]
def state49 : List Endpoint := [⟨279, true, (102881/500000)⟩, ⟨689, true, (125169/1000000)⟩, ⟨17, true, (98963/500000)⟩, ⟨167, true, (8979/62500)⟩, ⟨169, true, (172421/1000000)⟩, ⟨236, false, (79121/250000)⟩, ⟨369, true, (136469/1000000)⟩, ⟨149, true, (146533/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 18, [19, 113, 6, 70, 24, 68, 52], ⟨289, true, (37211/200000)⟩⟩, ⟨.polynomial 19, [118, 0, 115, 29, 72, 111, 97], ⟨468, true, (79663/500000)⟩⟩, ⟨.polynomial 20, [111, 112, 22, 19, 108, 30, 93], ⟨346, true, (262753/1000000)⟩⟩, ⟨.polynomial 21, [76, 109, 24, 68, 120, 110, 67], ⟨56, true, (6743/50000)⟩⟩, ⟨.polynomial 71, [121, 26, 23, 69, 34, 110, 68], ⟨69, true, (33713/250000)⟩⟩, ⟨.polynomial 22, [24, 86, 115, 114, 33, 111, 91], ⟨246, true, (103349/500000)⟩⟩, ⟨.polynomial 72, [15, 87, 116, 113, 17, 112, 92], ⟨256, true, (15871/125000)⟩⟩, ⟨.polynomial 73, [41, 113, 79, 68, 126, 4, 100], ⟨36, true, (114917/1000000)⟩⟩]
def state50 : List Endpoint := [⟨36, true, (114917/1000000)⟩, ⟨256, true, (15871/125000)⟩, ⟨246, true, (103349/500000)⟩, ⟨69, true, (33713/250000)⟩, ⟨56, true, (6743/50000)⟩, ⟨346, true, (262753/1000000)⟩, ⟨468, true, (79663/500000)⟩, ⟨289, true, (37211/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨36, true, (114917/1000000)⟩, ⟨256, true, (15871/125000)⟩, ⟨246, true, (103349/500000)⟩, ⟨69, true, (33713/250000)⟩, ⟨56, true, (6743/50000)⟩, ⟨346, true, (262753/1000000)⟩, ⟨468, true, (79663/500000)⟩, ⟨279, true, (102881/500000)⟩, ⟨689, true, (125169/1000000)⟩, ⟨17, true, (98963/500000)⟩, ⟨167, true, (8979/62500)⟩, ⟨169, true, (172421/1000000)⟩, ⟨236, false, (79121/250000)⟩, ⟨149, true, (146533/1000000)⟩, ⟨126, true, (116991/1000000)⟩, ⟨569, true, (38501/250000)⟩, ⟨359, true, (104437/500000)⟩, ⟨259, true, (246439/1000000)⟩, ⟨59, true, (13621/100000)⟩, ⟨247, true, (82571/500000)⟩, ⟨389, true, (22347/200000)⟩, ⟨138, true, (33913/250000)⟩, ⟨239, true, (133853/1000000)⟩, ⟨235, true, (117017/1000000)⟩, ⟨469, true, (327421/1000000)⟩, ⟨146, true, (164403/500000)⟩, ⟨456, true, (57931/200000)⟩, ⟨349, true, (180263/500000)⟩, ⟨129, true, (187469/500000)⟩, ⟨49, true, (193427/500000)⟩, ⟨27, true, (164373/500000)⟩, ⟨25, true, (97059/250000)⟩, ⟨237, true, (103657/1000000)⟩, ⟨179, false, (14833/40000)⟩, ⟨367, false, (259291/1000000)⟩, ⟨347, true, (87263/500000)⟩, ⟨347, false, (84829/250000)⟩, ⟨679, false, (341709/1000000)⟩, ⟨26, true, (129799/1000000)⟩, ⟨267, true, (105947/1000000)⟩, ⟨468, false, (2097/4000)⟩, ⟨456, false, (188877/500000)⟩, ⟨356, false, (404897/1000000)⟩, ⟨246, false, (203201/500000)⟩, ⟨367, true, (70223/500000)⟩, ⟨579, true, (27217/250000)⟩, ⟨236, true, (4831/50000)⟩, ⟨356, true, (39617/200000)⟩, ⟨134, false, (213881/250000)⟩, ⟨145, true, (36119/250000)⟩, ⟨14, true, (94517/250000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 32, 33, 38, 40, 41, 44, 45, 46, 47, 50, 51, 52, 53, 55, 57, 59, 62, 65, 66, 69, 70, 72, 74, 80, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 23, [31, 72, 81, 50, 30, 49, 63], ⟨57, true, (16937/125000)⟩⟩, ⟨.polynomial 86, [47, 14, 81, 80, 23, 26, 64], ⟨369, true, (70001/500000)⟩⟩, ⟨.polynomial 87, [79, 73, 78, 76, 49, 74, 38], ⟨156, true, (221359/1000000)⟩⟩, ⟨.polynomial 25, [85, 48, 16, 84, 31, 77, 65], ⟨157, true, (141531/1000000)⟩⟩, ⟨.polynomial 29, [42, 7, 84], ⟨29, true, (357651/1000000)⟩⟩, ⟨.polynomial 32, [91, 4, 79], ⟨45, true, (40187/125000)⟩⟩, ⟨.polynomial 33, [92, 15, 78], ⟨14, true, (191963/500000)⟩⟩, ⟨.polynomial 34, [94, 91, 13], ⟨48, true, (172663/500000)⟩⟩]
def state51 : List Endpoint := [⟨48, true, (172663/500000)⟩, ⟨14, true, (191963/500000)⟩, ⟨45, true, (40187/125000)⟩, ⟨29, true, (357651/1000000)⟩, ⟨157, true, (141531/1000000)⟩, ⟨156, true, (221359/1000000)⟩, ⟨369, true, (70001/500000)⟩, ⟨57, true, (16937/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 36, [22, 47, 18], ⟨127, true, (183301/500000)⟩⟩, ⟨.polynomial 37, [70, 89, 20], ⟨126, false, (310161/1000000)⟩⟩, ⟨.polynomial 37, [24, 71, 90], ⟨169, false, (365591/1000000)⟩⟩, ⟨.polynomial 95, [59, 16, 87], ⟨146, false, (499771/1000000)⟩⟩, ⟨.polynomial 39, [88, 56, 22], ⟨137, true, (37711/100000)⟩⟩, ⟨.polynomial 75, [89, 11, 24], ⟨139, true, (405423/1000000)⟩⟩, ⟨.polynomial 40, [86, 85, 24], ⟨146, true, (5151/15625)⟩⟩, ⟨.polynomial 41, [7, 83], ⟨248, true, (14051/125000)⟩⟩]
def state52 : List Endpoint := [⟨248, true, (14051/125000)⟩, ⟨146, true, (5151/15625)⟩, ⟨139, true, (405423/1000000)⟩, ⟨137, true, (37711/100000)⟩, ⟨146, false, (499771/1000000)⟩, ⟨169, false, (365591/1000000)⟩, ⟨126, false, (310161/1000000)⟩, ⟨127, true, (183301/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 42, [9, 81], ⟨15, true, (132483/1000000)⟩⟩, ⟨.polynomial 90, [19, 57], ⟨268, true, (25193/250000)⟩⟩, ⟨.polynomial 96, [52, 30], ⟨237, false, (375441/1000000)⟩⟩, ⟨.polynomial 97, [53, 56], ⟨379, false, (194671/500000)⟩⟩, ⟨.polynomial 91, [61, 63], ⟨245, false, (313367/500000)⟩⟩, ⟨.polynomial 77, [47, 63], ⟨345, true, (175011/1000000)⟩⟩, ⟨.polynomial 78, [48, 10], ⟨145, true, (37037/250000)⟩⟩, ⟨.polynomial 79, [6], ⟨13, true, (132483/1000000)⟩⟩]
def state53 : List Endpoint := [⟨13, true, (132483/1000000)⟩, ⟨145, true, (37037/250000)⟩, ⟨345, true, (175011/1000000)⟩, ⟨245, false, (313367/500000)⟩, ⟨379, false, (194671/500000)⟩, ⟨237, false, (375441/1000000)⟩, ⟨268, true, (25193/250000)⟩, ⟨15, true, (132483/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 44, [1], ⟨134, false, (212963/250000)⟩⟩, ⟨.polynomial 80, [3], ⟨135, false, (824989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [92, 106, 29, 64, 114, 49, 42], ⟨356, true, (201779/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [91, 35, 30, 111, 117, 110, 49], ⟨236, true, (48667/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [7, 102, 109, 47, 23, 57, 46], ⟨79, true, (206261/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [8, 103, 110, 48, 109, 53, 44], ⟨679, true, (143859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [93, 102, 21, 49, 47, 103, 99], ⟨579, true, (683/6250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [92, 42, 111, 45, 63, 18, 106], ⟨367, true, (142097/1000000)⟩⟩]
def state54 : List Endpoint := [⟨367, true, (142097/1000000)⟩, ⟨579, true, (683/6250)⟩, ⟨679, true, (143859/1000000)⟩, ⟨79, true, (206261/1000000)⟩, ⟨236, true, (48667/500000)⟩, ⟨356, true, (201779/1000000)⟩, ⟨135, false, (824989/1000000)⟩, ⟨134, false, (212963/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨367, true, (142097/1000000)⟩, ⟨579, true, (683/6250)⟩, ⟨679, true, (143859/1000000)⟩, ⟨79, true, (206261/1000000)⟩, ⟨236, true, (48667/500000)⟩, ⟨356, true, (201779/1000000)⟩, ⟨135, false, (824989/1000000)⟩, ⟨134, false, (212963/250000)⟩, ⟨13, true, (132483/1000000)⟩, ⟨145, true, (37037/250000)⟩, ⟨345, true, (175011/1000000)⟩, ⟨379, false, (194671/500000)⟩, ⟨237, false, (375441/1000000)⟩, ⟨268, true, (25193/250000)⟩, ⟨15, true, (132483/1000000)⟩, ⟨248, true, (14051/125000)⟩, ⟨146, true, (5151/15625)⟩, ⟨139, true, (405423/1000000)⟩, ⟨137, true, (37711/100000)⟩, ⟨169, false, (365591/1000000)⟩, ⟨126, false, (310161/1000000)⟩, ⟨48, true, (172663/500000)⟩, ⟨14, true, (191963/500000)⟩, ⟨45, true, (40187/125000)⟩, ⟨157, true, (141531/1000000)⟩, ⟨156, true, (221359/1000000)⟩, ⟨369, true, (70001/500000)⟩, ⟨36, true, (114917/1000000)⟩, ⟨256, true, (15871/125000)⟩, ⟨246, true, (103349/500000)⟩, ⟨56, true, (6743/50000)⟩, ⟨346, true, (262753/1000000)⟩, ⟨468, true, (79663/500000)⟩, ⟨279, true, (102881/500000)⟩, ⟨167, true, (8979/62500)⟩, ⟨169, true, (172421/1000000)⟩, ⟨149, true, (146533/1000000)⟩, ⟨126, true, (116991/1000000)⟩, ⟨389, true, (22347/200000)⟩, ⟨138, true, (33913/250000)⟩, ⟨235, true, (117017/1000000)⟩, ⟨349, true, (180263/500000)⟩, ⟨27, true, (164373/500000)⟩, ⟨179, false, (14833/40000)⟩, ⟨347, true, (87263/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 39, 42, 43, 45, 46, 52, 53, 55, 59, 62, 65, 67, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [55, 35, 74, 37, 77, 39, 38], ⟨368, true, (103699/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [56, 36, 75, 38, 76, 25, 2], ⟨567, true, (2083/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [9, 18, 72, 33, 48, 59], ⟨246, false, (199883/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 19, 73, 34, 48, 79], ⟨126, true, (29401/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [11, 20, 74, 35, 11], ⟨346, false, (107297/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [12, 21, 75, 36, 15, 11], ⟨356, false, (99137/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, true⟩, [13, 22, 76, 37, 47, 56], ⟨369, false, (308283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 23, 77, 38, 61, 54], ⟨456, false, (93983/250000)⟩⟩]
def state55 : List Endpoint := [⟨456, false, (93983/250000)⟩, ⟨369, false, (308283/1000000)⟩, ⟨356, false, (99137/250000)⟩, ⟨346, false, (107297/250000)⟩, ⟨126, true, (29401/250000)⟩, ⟨246, false, (199883/500000)⟩, ⟨567, true, (2083/20000)⟩, ⟨368, true, (103699/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [15, 24, 78, 39, 15], ⟨146, false, (496099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, false⟩, [16, 25, 79, 40, 62, 58], ⟨468, false, (521457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [17, 26, 80, 41, 27, 46], ⟨169, true, (86447/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [18, 77, 29, 55, 18], ⟨137, false, (292163/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [64, 76, 81, 56, 16, 41, 86], ⟨267, true, (106249/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 47, 13, 83, 97, 96, 55], ⟨26, true, (3263/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 7,9, true⟩, [2, 48, 14, 84, 25, 57], ⟨679, false, (322873/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [7, 13, 80, 83, 61, 55, 19], ⟨237, true, (26297/250000)⟩⟩]
def state56 : List Endpoint := [⟨237, true, (26297/250000)⟩, ⟨679, false, (322873/1000000)⟩, ⟨26, true, (3263/25000)⟩, ⟨267, true, (106249/1000000)⟩, ⟨137, false, (292163/500000)⟩, ⟨169, true, (86447/500000)⟩, ⟨468, false, (521457/1000000)⟩, ⟨146, false, (496099/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [8, 14, 81, 84, 70, 11], ⟨347, false, (168043/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [9, 15, 82, 85, 33, 42], ⟨167, true, (36523/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [9, 0, 83, 84, 94, 47], ⟨247, true, (168847/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [10, 1, 84, 85, 76, 39], ⟨127, false, (303009/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [11, 2, 85, 86, 93, 51], ⟨347, true, (35871/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,6, false⟩, [12, 3, 86, 87, 16, 91], ⟨367, false, (250841/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, false⟩, [13, 4, 87, 88, 70, 41], ⟨179, false, (184173/500000)⟩⟩, ⟨.polynomial 98, [35, 6], ⟨234, false, (507649/1000000)⟩⟩]
def state57 : List Endpoint := [⟨234, false, (507649/1000000)⟩, ⟨179, false, (184173/500000)⟩, ⟨367, false, (250841/1000000)⟩, ⟨347, true, (35871/200000)⟩, ⟨127, false, (303009/500000)⟩, ⟨247, true, (168847/1000000)⟩, ⟨167, true, (36523/250000)⟩, ⟨347, false, (168043/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 46, [10, 105, 53], ⟨24, true, (215109/500000)⟩⟩, ⟨.polynomial 47, [11, 55, 53], ⟨25, true, (98087/250000)⟩⟩, ⟨.polynomial 48, [12, 105, 13], ⟨27, true, (329769/1000000)⟩⟩, ⟨.polynomial 50, [54, 106, 27], ⟨37, true, (175007/500000)⟩⟩, ⟨.polynomial 54, [108, 31, 92], ⟨49, true, (392261/1000000)⟩⟩, ⟨.polynomial 55, [10, 104, 97], ⟨245, true, (354847/1000000)⟩⟩, ⟨.polynomial 81, [11, 63, 94], ⟨249, true, (467609/1000000)⟩⟩, ⟨.polynomial 56, [59, 27, 56], ⟨125, true, (465931/1000000)⟩⟩]
def state58 : List Endpoint := [⟨125, true, (465931/1000000)⟩, ⟨249, true, (467609/1000000)⟩, ⟨245, true, (354847/1000000)⟩, ⟨49, true, (392261/1000000)⟩, ⟨37, true, (175007/500000)⟩, ⟨27, true, (329769/1000000)⟩, ⟨25, true, (98087/250000)⟩, ⟨24, true, (215109/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 57, [28, 19, 14], ⟨127, true, (73989/200000)⟩⟩, ⟨.polynomial 58, [29, 107, 22], ⟨129, true, (191749/500000)⟩⟩, ⟨.polynomial 59, [13, 103, 98], ⟨349, true, (73071/200000)⟩⟩, ⟨.polynomial 82, [105, 35, 17], ⟨137, true, (381189/1000000)⟩⟩, ⟨.polynomial 60, [106, 62, 25], ⟨139, true, (50737/125000)⟩⟩, ⟨.polynomial 61, [105, 102, 35], ⟨456, true, (5803/20000)⟩⟩, ⟨.polynomial 62, [104, 103, 20], ⟨146, true, (83023/250000)⟩⟩, ⟨.polynomial 63, [104, 103, 41], ⟨469, true, (329859/1000000)⟩⟩]
def state59 : List Endpoint := [⟨469, true, (329859/1000000)⟩, ⟨146, true, (83023/250000)⟩, ⟨456, true, (5803/20000)⟩, ⟨139, true, (50737/125000)⟩, ⟨137, true, (381189/1000000)⟩, ⟨349, true, (73071/200000)⟩, ⟨129, true, (191749/500000)⟩, ⟨127, true, (73989/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 83, [86, 68, 44, 10, 37], ⟨235, true, (120733/1000000)⟩⟩, ⟨.polynomial 84, [87, 115, 45, 10, 38], ⟨239, true, (69501/500000)⟩⟩, ⟨.polynomial 64, [118, 116, 11, 38, 97], ⟨246, true, (51919/250000)⟩⟩, ⟨.polynomial 3, [88, 115, 120, 116, 19], ⟨138, true, (2296/15625)⟩⟩, ⟨.polynomial 92, [116, 70, 9, 43, 39], ⟨389, true, (29653/250000)⟩⟩, ⟨.polynomial 65, [121, 110, 2, 111, 36], ⟨247, true, (16903/100000)⟩⟩, ⟨.polynomial 66, [69, 109, 60, 113, 93], ⟨59, true, (68987/500000)⟩⟩, ⟨.polynomial 6, [17, 110, 15, 114, 94], ⟨259, true, (62363/250000)⟩⟩]
def state60 : List Endpoint := [⟨259, true, (62363/250000)⟩, ⟨59, true, (68987/500000)⟩, ⟨247, true, (16903/100000)⟩, ⟨389, true, (29653/250000)⟩, ⟨138, true, (2296/15625)⟩, ⟨246, true, (51919/250000)⟩, ⟨239, true, (69501/500000)⟩, ⟨235, true, (120733/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨259, true, (62363/250000)⟩, ⟨59, true, (68987/500000)⟩, ⟨247, true, (16903/100000)⟩, ⟨389, true, (29653/250000)⟩, ⟨138, true, (2296/15625)⟩, ⟨246, true, (51919/250000)⟩, ⟨239, true, (69501/500000)⟩, ⟨235, true, (120733/1000000)⟩, ⟨469, true, (329859/1000000)⟩, ⟨146, true, (83023/250000)⟩, ⟨456, true, (5803/20000)⟩, ⟨139, true, (50737/125000)⟩, ⟨137, true, (381189/1000000)⟩, ⟨349, true, (73071/200000)⟩, ⟨129, true, (191749/500000)⟩, ⟨127, true, (73989/200000)⟩, ⟨249, true, (467609/1000000)⟩, ⟨49, true, (392261/1000000)⟩, ⟨37, true, (175007/500000)⟩, ⟨27, true, (329769/1000000)⟩, ⟨25, true, (98087/250000)⟩, ⟨24, true, (215109/500000)⟩, ⟨179, false, (184173/500000)⟩, ⟨367, false, (250841/1000000)⟩, ⟨347, true, (35871/200000)⟩, ⟨127, false, (303009/500000)⟩, ⟨347, false, (168043/500000)⟩, ⟨237, true, (26297/250000)⟩, ⟨679, false, (322873/1000000)⟩, ⟨26, true, (3263/25000)⟩, ⟨267, true, (106249/1000000)⟩, ⟨468, false, (521457/1000000)⟩, ⟨456, false, (93983/250000)⟩, ⟨369, false, (308283/1000000)⟩, ⟨356, false, (99137/250000)⟩, ⟨346, false, (107297/250000)⟩, ⟨246, false, (199883/500000)⟩, ⟨567, true, (2083/20000)⟩, ⟨368, true, (103699/1000000)⟩, ⟨367, true, (142097/1000000)⟩, ⟨579, true, (683/6250)⟩, ⟨236, true, (48667/500000)⟩, ⟨356, true, (201779/1000000)⟩, ⟨135, false, (824989/1000000)⟩, ⟨134, false, (212963/250000)⟩, ⟨13, true, (132483/1000000)⟩, ⟨145, true, (37037/250000)⟩, ⟨345, true, (175011/1000000)⟩, ⟨268, true, (25193/250000)⟩, ⟨248, true, (14051/125000)⟩, ⟨48, true, (172663/500000)⟩, ⟨14, true, (191963/500000)⟩, ⟨45, true, (40187/125000)⟩, ⟨156, true, (221359/1000000)⟩, ⟨346, true, (262753/1000000)⟩, ⟨468, true, (79663/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 31, 32, 33, 34, 35, 38, 40, 41, 42, 43, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 61, 63, 69, 70, 71, 73, 79, 80, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 7, [47, 73, 81, 77, 58], ⟨359, true, (105091/500000)⟩⟩, ⟨.polynomial 67, [11, 74, 78, 54, 59], ⟨569, true, (77729/500000)⟩⟩, ⟨.polynomial 85, [85, 75, 13, 48, 45], ⟨149, true, (75561/500000)⟩⟩, ⟨.polynomial 100, [44, 12, 8, 83, 38], ⟨126, true, (60157/500000)⟩⟩, ⟨.polynomial 93, [45, 12, 88, 58, 40], ⟨369, true, (141439/1000000)⟩⟩, ⟨.polynomial 93, [41, 38, 89, 59, 13], ⟨236, false, (149769/500000)⟩⟩, ⟨.polynomial 99, [86, 14, 1, 15, 41], ⟨169, true, (180917/1000000)⟩⟩, ⟨.polynomial 101, [45, 15, 2, 62, 42], ⟨689, true, (26441/200000)⟩⟩]
def state61 : List Endpoint := [⟨689, true, (26441/200000)⟩, ⟨169, true, (180917/1000000)⟩, ⟨236, false, (149769/500000)⟩, ⟨369, true, (141439/1000000)⟩, ⟨126, true, (60157/500000)⟩, ⟨149, true, (75561/500000)⟩, ⟨569, true, (77729/500000)⟩, ⟨359, true, (105091/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 69, [17, 45, 83, 61, 40], ⟨167, true, (29353/200000)⟩⟩, ⟨.polynomial 70, [27, 85, 99, 21, 35], ⟨17, true, (101167/500000)⟩⟩, ⟨.polynomial 17, [83, 12, 7, 95, 87, 25, 68], ⟨279, true, (41947/200000)⟩⟩, ⟨.polynomial 18, [19, 98, 6, 60, 24, 59, 46], ⟨289, true, (3036/15625)⟩⟩, ⟨.polynomial 19, [103, 0, 100, 28, 62, 96, 82], ⟨468, true, (32549/200000)⟩⟩, ⟨.polynomial 20, [96, 97, 22, 19, 93, 29, 78], ⟨346, true, (267887/1000000)⟩⟩, ⟨.polynomial 21, [66, 94, 24, 59, 105, 95, 58], ⟨56, true, (68309/500000)⟩⟩, ⟨.polynomial 71, [106, 26, 23, 60, 32, 95, 59], ⟨69, true, (69219/500000)⟩⟩]
def state62 : List Endpoint := [⟨69, true, (69219/500000)⟩, ⟨56, true, (68309/500000)⟩, ⟨346, true, (267887/1000000)⟩, ⟨468, true, (32549/200000)⟩, ⟨289, true, (3036/15625)⟩, ⟨279, true, (41947/200000)⟩, ⟨17, true, (101167/500000)⟩, ⟨167, true, (29353/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 22, [24, 72, 100, 99, 32, 96, 77], ⟨246, true, (208247/1000000)⟩⟩, ⟨.polynomial 72, [15, 73, 101, 98, 17, 97, 78], ⟨256, true, (63801/500000)⟩⟩, ⟨.polynomial 73, [39, 98, 69, 59, 111, 4, 85], ⟨36, true, (58353/500000)⟩⟩, ⟨.polynomial 23, [39, 95, 104, 70, 38, 65, 86], ⟨57, true, (17263/125000)⟩⟩, ⟨.polynomial 86, [61, 17, 104, 103, 26, 29, 87], ⟨369, true, (35771/250000)⟩⟩, ⟨.polynomial 87, [102, 96, 101, 99, 63, 97, 47], ⟨156, true, (56127/250000)⟩⟩, ⟨.polynomial 25, [108, 62, 19, 107, 36, 100, 88], ⟨157, true, (35813/250000)⟩⟩, ⟨.polynomial 29, [52, 7, 107], ⟨29, true, (180979/500000)⟩⟩]
def state63 : List Endpoint := [⟨29, true, (180979/500000)⟩, ⟨157, true, (35813/250000)⟩, ⟨156, true, (56127/250000)⟩, ⟨369, true, (35771/250000)⟩, ⟨57, true, (17263/125000)⟩, ⟨36, true, (58353/500000)⟩, ⟨256, true, (63801/500000)⟩, ⟨246, true, (208247/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨29, true, (180979/500000)⟩, ⟨157, true, (35813/250000)⟩, ⟨156, true, (56127/250000)⟩, ⟨369, true, (35771/250000)⟩, ⟨57, true, (17263/125000)⟩, ⟨36, true, (58353/500000)⟩, ⟨256, true, (63801/500000)⟩, ⟨246, true, (208247/1000000)⟩, ⟨69, true, (69219/500000)⟩, ⟨56, true, (68309/500000)⟩, ⟨346, true, (267887/1000000)⟩, ⟨468, true, (32549/200000)⟩, ⟨279, true, (41947/200000)⟩, ⟨17, true, (101167/500000)⟩, ⟨167, true, (29353/200000)⟩, ⟨689, true, (26441/200000)⟩, ⟨169, true, (180917/1000000)⟩, ⟨236, false, (149769/500000)⟩, ⟨126, true, (60157/500000)⟩, ⟨569, true, (77729/500000)⟩, ⟨359, true, (105091/500000)⟩, ⟨259, true, (62363/250000)⟩, ⟨59, true, (68987/500000)⟩, ⟨247, true, (16903/100000)⟩, ⟨389, true, (29653/250000)⟩, ⟨138, true, (2296/15625)⟩, ⟨239, true, (69501/500000)⟩, ⟨235, true, (120733/1000000)⟩, ⟨469, true, (329859/1000000)⟩, ⟨456, true, (5803/20000)⟩, ⟨349, true, (73071/200000)⟩, ⟨49, true, (392261/1000000)⟩, ⟨27, true, (329769/1000000)⟩, ⟨179, false, (184173/500000)⟩, ⟨367, false, (250841/1000000)⟩, ⟨347, true, (35871/200000)⟩, ⟨127, false, (303009/500000)⟩, ⟨237, true, (26297/250000)⟩, ⟨679, false, (322873/1000000)⟩, ⟨26, true, (3263/25000)⟩, ⟨267, true, (106249/1000000)⟩, ⟨468, false, (521457/1000000)⟩, ⟨456, false, (93983/250000)⟩, ⟨356, false, (99137/250000)⟩, ⟨246, false, (199883/500000)⟩, ⟨367, true, (142097/1000000)⟩, ⟨356, true, (201779/1000000)⟩, ⟨134, false, (212963/250000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 37, 41, 43, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 58, 60, 63, 66, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 32, [81, 4, 70], ⟨45, true, (40513/125000)⟩⟩, ⟨.polynomial 33, [82, 14, 69], ⟨14, true, (194167/500000)⟩⟩, ⟨.polynomial 34, [84, 81, 13], ⟨48, true, (69749/200000)⟩⟩, ⟨.polynomial 74, [26, 15, 69], ⟨249, true, (94353/200000)⟩⟩, ⟨.polynomial 102, [10, 22, 6], ⟨125, true, (59053/125000)⟩⟩, ⟨.polynomial 36, [23, 45, 19], ⟨127, true, (23333/62500)⟩⟩, ⟨.polynomial 37, [63, 81, 22], ⟨126, false, (60333/200000)⟩⟩, ⟨.polynomial 37, [25, 82, 23], ⟨129, true, (394231/1000000)⟩⟩]
def state64 : List Endpoint := [⟨129, true, (394231/1000000)⟩, ⟨126, false, (60333/200000)⟩, ⟨127, true, (23333/62500)⟩, ⟨125, true, (59053/125000)⟩, ⟨249, true, (94353/200000)⟩, ⟨48, true, (69749/200000)⟩, ⟨14, true, (194167/500000)⟩, ⟨45, true, (40513/125000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 37, [26, 65, 83], ⟨169, false, (90567/250000)⟩⟩, ⟨.polynomial 95, [56, 19, 81], ⟨146, false, (98193/200000)⟩⟩, ⟨.polynomial 103, [56, 82, 12], ⟨135, true, (519287/1000000)⟩⟩, ⟨.polynomial 39, [83, 56, 25], ⟨137, true, (190931/500000)⟩⟩, ⟨.polynomial 75, [84, 15, 28], ⟨139, true, (417001/1000000)⟩⟩, ⟨.polynomial 40, [81, 80, 27], ⟨146, true, (66553/200000)⟩⟩, ⟨.polynomial 41, [11, 78], ⟨248, true, (113521/1000000)⟩⟩, ⟨.polynomial 42, [13, 76], ⟨15, true, (33501/250000)⟩⟩]
def state65 : List Endpoint := [⟨15, true, (33501/250000)⟩, ⟨248, true, (113521/1000000)⟩, ⟨146, true, (66553/200000)⟩, ⟨139, true, (417001/1000000)⟩, ⟨137, true, (190931/500000)⟩, ⟨135, true, (519287/1000000)⟩, ⟨146, false, (98193/200000)⟩, ⟨169, false, (90567/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 90, [23, 57], ⟨268, true, (6381/62500)⟩⟩, ⟨.polynomial 96, [51, 34], ⟨237, false, (177349/500000)⟩⟩, ⟨.polynomial 97, [52, 56], ⟨379, false, (9163/25000)⟩⟩, ⟨.polynomial 91, [61, 63], ⟨245, false, (61707/100000)⟩⟩, ⟨.polynomial 104, [12, 56], ⟨179, true, (160691/1000000)⟩⟩, ⟨.polynomial 77, [50, 64], ⟨345, true, (88839/500000)⟩⟩, ⟨.polynomial 78, [51, 12], ⟨145, true, (150899/1000000)⟩⟩, ⟨.polynomial 79, [7], ⟨13, true, (33501/250000)⟩⟩]
def state66 : List Endpoint := [⟨13, true, (33501/250000)⟩, ⟨145, true, (150899/1000000)⟩, ⟨345, true, (88839/500000)⟩, ⟨179, true, (160691/1000000)⟩, ⟨245, false, (61707/100000)⟩, ⟨379, false, (9163/25000)⟩, ⟨237, false, (177349/500000)⟩, ⟨268, true, (6381/62500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 44, [1], ⟨134, false, (849101/1000000)⟩⟩, ⟨.polynomial 80, [3], ⟨135, false, (411161/500000)⟩⟩, ⟨.polynomial 80, [15], ⟨345, false, (480713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [89, 102, 35, 66, 110, 54, 47], ⟨356, true, (204463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [88, 43, 36, 107, 113, 106, 54], ⟨236, true, (97881/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [9, 99, 105, 52, 29, 60, 51], ⟨79, true, (42011/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [10, 100, 106, 53, 105, 58, 49], ⟨679, true, (72903/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [90, 99, 25, 54, 52, 100, 96], ⟨579, true, (137/1250)⟩⟩]
def state67 : List Endpoint := [⟨579, true, (137/1250)⟩, ⟨679, true, (72903/500000)⟩, ⟨79, true, (42011/200000)⟩, ⟨236, true, (97881/1000000)⟩, ⟨356, true, (204463/1000000)⟩, ⟨345, false, (480713/1000000)⟩, ⟨135, false, (411161/500000)⟩, ⟨134, false, (849101/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨579, true, (137/1250)⟩, ⟨679, true, (72903/500000)⟩, ⟨79, true, (42011/200000)⟩, ⟨236, true, (97881/1000000)⟩, ⟨356, true, (204463/1000000)⟩, ⟨345, false, (480713/1000000)⟩, ⟨135, false, (411161/500000)⟩, ⟨134, false, (849101/1000000)⟩, ⟨13, true, (33501/250000)⟩, ⟨145, true, (150899/1000000)⟩, ⟨345, true, (88839/500000)⟩, ⟨179, true, (160691/1000000)⟩, ⟨379, false, (9163/25000)⟩, ⟨237, false, (177349/500000)⟩, ⟨268, true, (6381/62500)⟩, ⟨15, true, (33501/250000)⟩, ⟨248, true, (113521/1000000)⟩, ⟨146, true, (66553/200000)⟩, ⟨139, true, (417001/1000000)⟩, ⟨137, true, (190931/500000)⟩, ⟨169, false, (90567/250000)⟩, ⟨129, true, (394231/1000000)⟩, ⟨126, false, (60333/200000)⟩, ⟨125, true, (59053/125000)⟩, ⟨249, true, (94353/200000)⟩, ⟨48, true, (69749/200000)⟩, ⟨14, true, (194167/500000)⟩, ⟨45, true, (40513/125000)⟩, ⟨157, true, (35813/250000)⟩, ⟨156, true, (56127/250000)⟩, ⟨369, true, (35771/250000)⟩, ⟨36, true, (58353/500000)⟩, ⟨56, true, (68309/500000)⟩, ⟨346, true, (267887/1000000)⟩, ⟨468, true, (32549/200000)⟩, ⟨279, true, (41947/200000)⟩, ⟨167, true, (29353/200000)⟩, ⟨169, true, (180917/1000000)⟩, ⟨126, true, (60157/500000)⟩, ⟨259, true, (62363/250000)⟩, ⟨59, true, (68987/500000)⟩, ⟨389, true, (29653/250000)⟩, ⟨138, true, (2296/15625)⟩, ⟨235, true, (120733/1000000)⟩, ⟨349, true, (73071/200000)⟩, ⟨27, true, (329769/1000000)⟩, ⟨179, false, (184173/500000)⟩, ⟨347, true, (35871/200000)⟩, ⟨237, true, (26297/250000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 37, 41, 42, 43, 44, 46, 48, 50, 53, 54, 56, 57, 59, 62, 64, 65, 67, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 0,5, false⟩, [58, 37, 75, 38, 63, 15, 40], ⟨56, false, (38379/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [59, 38, 76, 39, 78, 25], ⟨246, true, (105373/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [60, 39, 77, 40, 25, 41], ⟨256, true, (5139/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [61, 40, 78, 41, 51, 22, 74], ⟨367, true, (143503/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [62, 41, 79, 42, 82, 46, 45], ⟨368, true, (107069/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [63, 42, 80, 43, 81, 33, 5], ⟨567, true, (104589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [13, 23, 78, 39, 56, 66], ⟨246, false, (3157/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [14, 24, 79, 40, 14], ⟨346, false, (52917/125000)⟩⟩]
def state68 : List Endpoint := [⟨346, false, (52917/125000)⟩, ⟨246, false, (3157/8000)⟩, ⟨567, true, (104589/1000000)⟩, ⟨368, true, (107069/1000000)⟩, ⟨367, true, (143503/1000000)⟩, ⟨256, true, (5139/40000)⟩, ⟨246, true, (105373/500000)⟩, ⟨56, false, (38379/100000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [15, 25, 80, 41, 18, 14], ⟨356, false, (15621/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, true⟩, [16, 26, 81, 42, 53, 63], ⟨369, false, (303997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [17, 27, 82, 43, 15, 61], ⟨456, false, (372941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [18, 28, 83, 44, 18], ⟨146, false, (244107/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, false⟩, [19, 29, 84, 45, 69, 65], ⟨468, false, (259649/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [20, 81, 32, 60, 20], ⟨137, false, (288373/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [70, 80, 85, 61, 17, 12, 89], ⟨267, true, (21353/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 51, 11, 87, 99, 98, 60], ⟨26, true, (65589/500000)⟩⟩]
def state69 : List Endpoint := [⟨26, true, (65589/500000)⟩, ⟨267, true, (21353/200000)⟩, ⟨137, false, (288373/500000)⟩, ⟨468, false, (259649/500000)⟩, ⟨146, false, (244107/500000)⟩, ⟨456, false, (372941/1000000)⟩, ⟨369, false, (303997/1000000)⟩, ⟨356, false, (15621/40000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 7,9, true⟩, [2, 52, 12, 88, 28, 62], ⟨679, false, (154243/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [6, 11, 84, 87, 67, 60, 20], ⟨237, true, (6653/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [7, 12, 85, 88, 23, 10], ⟨347, false, (41449/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [8, 13, 86, 89, 36, 48], ⟨167, true, (149307/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 0, 87, 88, 97, 18], ⟨247, true, (34469/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [9, 1, 88, 89, 81, 43], ⟨127, false, (18751/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [10, 2, 89, 90, 96, 55], ⟨347, true, (18323/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,6, false⟩, [11, 3, 90, 91, 15, 95], ⟨367, false, (122169/500000)⟩⟩]
def state70 : List Endpoint := [⟨367, false, (122169/500000)⟩, ⟨347, true, (18323/100000)⟩, ⟨127, false, (18751/31250)⟩, ⟨247, true, (34469/200000)⟩, ⟨167, true, (149307/1000000)⟩, ⟨347, false, (41449/125000)⟩, ⟨237, true, (6653/62500)⟩, ⟨679, false, (154243/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [12, 4, 91, 92, 12], ⟨167, false, (151107/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, false⟩, [13, 5, 92, 93, 77, 45], ⟨179, false, (91479/250000)⟩⟩, ⟨.polynomial 98, [39, 7], ⟨234, false, (238677/500000)⟩⟩, ⟨.polynomial 46, [11, 109, 25], ⟨24, true, (108731/250000)⟩⟩, ⟨.polynomial 47, [12, 60, 25], ⟨25, true, (396271/1000000)⟩⟩, ⟨.polynomial 48, [13, 109, 14], ⟨27, true, (330943/1000000)⟩⟩, ⟨.polynomial 50, [61, 110, 26], ⟨37, true, (353209/1000000)⟩⟩, ⟨.polynomial 54, [112, 33, 97], ⟨49, true, (79211/200000)⟩⟩]
def state71 : List Endpoint := [⟨49, true, (79211/200000)⟩, ⟨37, true, (353209/1000000)⟩, ⟨27, true, (330943/1000000)⟩, ⟨25, true, (396271/1000000)⟩, ⟨24, true, (108731/250000)⟩, ⟨234, false, (238677/500000)⟩, ⟨179, false, (91479/250000)⟩, ⟨167, false, (151107/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 55, [11, 108, 102], ⟨245, true, (71669/200000)⟩⟩, ⟨.polynomial 81, [12, 68, 99], ⟨249, true, (11877/25000)⟩⟩, ⟨.polynomial 56, [31, 72, 63], ⟨125, true, (473297/1000000)⟩⟩, ⟨.polynomial 57, [73, 20, 15], ⟨127, true, (188193/500000)⟩⟩, ⟨.polynomial 59, [13, 107, 102], ⟨349, true, (36923/100000)⟩⟩, ⟨.polynomial 105, [41, 109, 66], ⟨135, true, (521971/1000000)⟩⟩, ⟨.polynomial 82, [110, 34, 18], ⟨137, true, (38581/100000)⟩⟩, ⟨.polynomial 61, [109, 106, 33], ⟨456, true, (290589/1000000)⟩⟩]
def state72 : List Endpoint := [⟨456, true, (290589/1000000)⟩, ⟨137, true, (38581/100000)⟩, ⟨135, true, (521971/1000000)⟩, ⟨349, true, (36923/100000)⟩, ⟨127, true, (188193/500000)⟩, ⟨125, true, (473297/1000000)⟩, ⟨249, true, (11877/25000)⟩, ⟨245, true, (71669/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨456, true, (290589/1000000)⟩, ⟨137, true, (38581/100000)⟩, ⟨135, true, (521971/1000000)⟩, ⟨349, true, (36923/100000)⟩, ⟨127, true, (188193/500000)⟩, ⟨125, true, (473297/1000000)⟩, ⟨249, true, (11877/25000)⟩, ⟨245, true, (71669/200000)⟩, ⟨49, true, (79211/200000)⟩, ⟨37, true, (353209/1000000)⟩, ⟨27, true, (330943/1000000)⟩, ⟨25, true, (396271/1000000)⟩, ⟨24, true, (108731/250000)⟩, ⟨234, false, (238677/500000)⟩, ⟨179, false, (91479/250000)⟩, ⟨167, false, (151107/500000)⟩, ⟨367, false, (122169/500000)⟩, ⟨347, true, (18323/100000)⟩, ⟨127, false, (18751/31250)⟩, ⟨167, true, (149307/1000000)⟩, ⟨347, false, (41449/125000)⟩, ⟨237, true, (6653/62500)⟩, ⟨679, false, (154243/500000)⟩, ⟨267, true, (21353/200000)⟩, ⟨468, false, (259649/500000)⟩, ⟨146, false, (244107/500000)⟩, ⟨456, false, (372941/1000000)⟩, ⟨369, false, (303997/1000000)⟩, ⟨356, false, (15621/40000)⟩, ⟨346, false, (52917/125000)⟩, ⟨246, false, (3157/8000)⟩, ⟨567, true, (104589/1000000)⟩, ⟨368, true, (107069/1000000)⟩, ⟨367, true, (143503/1000000)⟩, ⟨256, true, (5139/40000)⟩, ⟨56, false, (38379/100000)⟩, ⟨579, true, (137/1250)⟩, ⟨679, true, (72903/500000)⟩, ⟨79, true, (42011/200000)⟩, ⟨236, true, (97881/1000000)⟩, ⟨356, true, (204463/1000000)⟩, ⟨135, false, (411161/500000)⟩, ⟨134, false, (849101/1000000)⟩, ⟨13, true, (33501/250000)⟩, ⟨145, true, (150899/1000000)⟩, ⟨345, true, (88839/500000)⟩, ⟨179, true, (160691/1000000)⟩, ⟨268, true, (6381/62500)⟩, ⟨15, true, (33501/250000)⟩, ⟨248, true, (113521/1000000)⟩, ⟨139, true, (417001/1000000)⟩, ⟨129, true, (394231/1000000)⟩, ⟨48, true, (69749/200000)⟩, ⟨14, true, (194167/500000)⟩, ⟨45, true, (40513/125000)⟩, ⟨156, true, (56127/250000)⟩, ⟨369, true, (35771/250000)⟩, ⟨346, true, (267887/1000000)⟩, ⟨468, true, (32549/200000)⟩, ⟨126, true, (60157/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 54, 55, 56, 58, 61, 65, 66, 67, 69, 70, 73, 74, 78, 89, 90, 91, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 62, [75, 74, 19], ⟨146, true, (335307/1000000)⟩⟩, ⟨.polynomial 63, [75, 74, 38], ⟨469, true, (165903/500000)⟩⟩, ⟨.polynomial 83, [63, 36, 41, 9, 32], ⟨235, true, (62039/500000)⟩⟩, ⟨.polynomial 84, [64, 85, 42, 9, 33], ⟨239, true, (71657/500000)⟩⟩, ⟨.polynomial 64, [88, 86, 10, 63, 69], ⟨246, true, (211439/1000000)⟩⟩, ⟨.polynomial 3, [65, 85, 90, 86, 18], ⟨138, true, (15627/100000)⟩⟩, ⟨.polynomial 92, [86, 62, 9, 38, 35], ⟨389, true, (124817/1000000)⟩⟩, ⟨.polynomial 65, [91, 81, 2, 82, 32], ⟨247, true, (172477/1000000)⟩⟩]
def state73 : List Endpoint := [⟨247, true, (172477/1000000)⟩, ⟨389, true, (124817/1000000)⟩, ⟨138, true, (15627/100000)⟩, ⟨246, true, (211439/1000000)⟩, ⟨239, true, (71657/500000)⟩, ⟨235, true, (62039/500000)⟩, ⟨469, true, (165903/500000)⟩, ⟨146, true, (335307/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 66, [62, 80, 56, 84, 70], ⟨59, true, (34807/250000)⟩⟩, ⟨.polynomial 6, [16, 81, 14, 85, 71], ⟨259, true, (252753/1000000)⟩⟩, ⟨.polynomial 7, [55, 82, 12, 86, 72], ⟨359, true, (106319/500000)⟩⟩, ⟨.polynomial 67, [11, 83, 87, 66, 73], ⟨569, true, (156549/1000000)⟩⟩, ⟨.polynomial 85, [93, 84, 62, 56, 53], ⟨149, true, (2422/15625)⟩⟩, ⟨.polynomial 100, [52, 12, 8, 92, 42], ⟨126, true, (123977/1000000)⟩⟩, ⟨.polynomial 93, [53, 12, 96, 71, 44], ⟨369, true, (145431/1000000)⟩⟩, ⟨.polynomial 93, [45, 42, 97, 72, 13], ⟨236, false, (286467/1000000)⟩⟩]
def state74 : List Endpoint := [⟨236, false, (286467/1000000)⟩, ⟨369, true, (145431/1000000)⟩, ⟨126, true, (123977/1000000)⟩, ⟨149, true, (2422/15625)⟩, ⟨569, true, (156549/1000000)⟩, ⟨359, true, (106319/500000)⟩, ⟨259, true, (252753/1000000)⟩, ⟨59, true, (34807/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 106, [56, 15, 95, 16, 45], ⟨156, true, (28223/125000)⟩⟩, ⟨.polynomial 99, [96, 15, 2, 16, 46], ⟨169, true, (94041/500000)⟩⟩, ⟨.polynomial 101, [50, 16, 3, 76, 47], ⟨689, true, (34957/250000)⟩⟩, ⟨.polynomial 69, [18, 50, 93, 2, 45], ⟨167, true, (75169/500000)⟩⟩, ⟨.polynomial 70, [29, 95, 108, 21, 40], ⟨17, true, (207269/1000000)⟩⟩, ⟨.polynomial 107, [96, 58, 95, 67, 36], ⟨479, true, (47159/500000)⟩⟩, ⟨.polynomial 17, [94, 14, 9, 105, 98, 26, 84], ⟨279, true, (213921/1000000)⟩⟩, ⟨.polynomial 18, [21, 108, 8, 72, 26, 70, 52], ⟨289, true, (100469/500000)⟩⟩]
def state75 : List Endpoint := [⟨289, true, (100469/500000)⟩, ⟨279, true, (213921/1000000)⟩, ⟨479, true, (47159/500000)⟩, ⟨17, true, (207269/1000000)⟩, ⟨167, true, (75169/500000)⟩, ⟨689, true, (34957/250000)⟩, ⟨169, true, (94041/500000)⟩, ⟨156, true, (28223/125000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 19, [113, 0, 110, 30, 76, 106, 93], ⟨468, true, (20697/125000)⟩⟩, ⟨.polynomial 20, [106, 107, 24, 21, 104, 31, 90], ⟨346, true, (136191/500000)⟩⟩, ⟨.polynomial 71, [115, 76, 24, 69, 34, 105, 68], ⟨69, true, (141417/1000000)⟩⟩, ⟨.polynomial 72, [15, 87, 109, 29, 17, 106, 90], ⟨256, true, (128947/1000000)⟩⟩, ⟨.polynomial 73, [40, 107, 81, 67, 118, 2, 95], ⟨36, true, (59207/500000)⟩⟩, ⟨.polynomial 23, [40, 104, 112, 82, 39, 73, 96], ⟨57, true, (5609/40000)⟩⟩, ⟨.polynomial 86, [69, 17, 112, 111, 26, 29, 97], ⟨369, true, (36443/250000)⟩⟩, ⟨.polynomial 87, [33, 105, 110, 108, 71, 106, 51], ⟨156, true, (114911/500000)⟩⟩]
def state76 : List Endpoint := [⟨156, true, (114911/500000)⟩, ⟨369, true, (36443/250000)⟩, ⟨57, true, (5609/40000)⟩, ⟨36, true, (59207/500000)⟩, ⟨256, true, (128947/1000000)⟩, ⟨69, true, (141417/1000000)⟩, ⟨346, true, (136191/500000)⟩, ⟨468, true, (20697/125000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨156, true, (114911/500000)⟩, ⟨369, true, (36443/250000)⟩, ⟨57, true, (5609/40000)⟩, ⟨36, true, (59207/500000)⟩, ⟨256, true, (128947/1000000)⟩, ⟨69, true, (141417/1000000)⟩, ⟨346, true, (136191/500000)⟩, ⟨468, true, (20697/125000)⟩, ⟨279, true, (213921/1000000)⟩, ⟨479, true, (47159/500000)⟩, ⟨17, true, (207269/1000000)⟩, ⟨167, true, (75169/500000)⟩, ⟨689, true, (34957/250000)⟩, ⟨169, true, (94041/500000)⟩, ⟨236, false, (286467/1000000)⟩, ⟨126, true, (123977/1000000)⟩, ⟨149, true, (2422/15625)⟩, ⟨569, true, (156549/1000000)⟩, ⟨359, true, (106319/500000)⟩, ⟨259, true, (252753/1000000)⟩, ⟨59, true, (34807/250000)⟩, ⟨247, true, (172477/1000000)⟩, ⟨389, true, (124817/1000000)⟩, ⟨138, true, (15627/100000)⟩, ⟨246, true, (211439/1000000)⟩, ⟨239, true, (71657/500000)⟩, ⟨235, true, (62039/500000)⟩, ⟨146, true, (335307/1000000)⟩, ⟨456, true, (290589/1000000)⟩, ⟨245, true, (71669/200000)⟩, ⟨179, false, (91479/250000)⟩, ⟨367, false, (122169/500000)⟩, ⟨347, true, (18323/100000)⟩, ⟨127, false, (18751/31250)⟩, ⟨237, true, (6653/62500)⟩, ⟨679, false, (154243/500000)⟩, ⟨267, true, (21353/200000)⟩, ⟨468, false, (259649/500000)⟩, ⟨456, false, (372941/1000000)⟩, ⟨356, false, (15621/40000)⟩, ⟨246, false, (3157/8000)⟩, ⟨367, true, (143503/1000000)⟩, ⟨56, false, (38379/100000)⟩, ⟨579, true, (137/1250)⟩, ⟨679, true, (72903/500000)⟩, ⟨79, true, (42011/200000)⟩, ⟨356, true, (204463/1000000)⟩, ⟨134, false, (849101/1000000)⟩, ⟨129, true, (394231/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 39, 46, 48, 49, 50, 53, 54, 55, 56, 58, 60, 62, 65, 67, 68, 69, 70, 72, 74, 83, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 123] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 25, [70, 43, 16, 69, 48, 64, 54], ⟨157, true, (145057/1000000)⟩⟩, ⟨.polynomial 108, [76, 43, 39], ⟨45, false, (663731/1000000)⟩⟩, ⟨.polynomial 32, [76, 4, 66], ⟨45, true, (13049/40000)⟩⟩, ⟨.polynomial 33, [77, 13, 65], ⟨14, true, (393269/1000000)⟩⟩, ⟨.polynomial 34, [79, 76, 11], ⟨48, true, (43947/125000)⟩⟩, ⟨.polynomial 35, [79, 50, 14], ⟨49, true, (397373/1000000)⟩⟩, ⟨.polynomial 109, [35, 61, 57], ⟨125, false, (16483/20000)⟩⟩, ⟨.polynomial 74, [28, 15, 16], ⟨249, true, (120179/250000)⟩⟩]
def state77 : List Endpoint := [⟨249, true, (120179/250000)⟩, ⟨125, false, (16483/20000)⟩, ⟨49, true, (397373/1000000)⟩, ⟨48, true, (43947/125000)⟩, ⟨14, true, (393269/1000000)⟩, ⟨45, true, (13049/40000)⟩, ⟨45, false, (663731/1000000)⟩, ⟨157, true, (145057/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 102, [12, 23, 8], ⟨125, true, (241373/500000)⟩⟩, ⟨.polynomial 36, [24, 45, 20], ⟨127, true, (9527/25000)⟩⟩, ⟨.polynomial 37, [63, 78, 23], ⟨126, false, (589/2000)⟩⟩, ⟨.polynomial 37, [26, 79, 24], ⟨129, true, (405059/1000000)⟩⟩, ⟨.polynomial 95, [18, 78, 39], ⟨134, true, (700689/1000000)⟩⟩, ⟨.polynomial 95, [60, 19, 79], ⟨146, false, (483719/1000000)⟩⟩, ⟨.polynomial 103, [60, 80, 14], ⟨135, true, (105457/200000)⟩⟩, ⟨.polynomial 39, [81, 56, 26], ⟨137, true, (386841/1000000)⟩⟩]
def state78 : List Endpoint := [⟨137, true, (386841/1000000)⟩, ⟨135, true, (105457/200000)⟩, ⟨146, false, (483719/1000000)⟩, ⟨134, true, (700689/1000000)⟩, ⟨129, true, (405059/1000000)⟩, ⟨126, false, (589/2000)⟩, ⟨127, true, (9527/25000)⟩, ⟨125, true, (241373/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 75, [82, 17, 29], ⟨139, true, (213427/500000)⟩⟩, ⟨.polynomial 40, [79, 78, 28], ⟨146, true, (168169/500000)⟩⟩, ⟨.polynomial 110, [79, 27, 62], ⟨469, true, (83281/250000)⟩⟩, ⟨.polynomial 41, [14, 78], ⟨248, true, (57221/500000)⟩⟩, ⟨.polynomial 42, [16, 18], ⟨15, true, (2158/15625)⟩⟩, ⟨.polynomial 90, [45, 58], ⟨268, true, (104107/1000000)⟩⟩, ⟨.polynomial 96, [53, 36], ⟨237, false, (339371/1000000)⟩⟩, ⟨.polynomial 97, [54, 58], ⟨379, false, (34983/100000)⟩⟩]
def state79 : List Endpoint := [⟨379, false, (34983/100000)⟩, ⟨237, false, (339371/1000000)⟩, ⟨268, true, (104107/1000000)⟩, ⟨15, true, (2158/15625)⟩, ⟨248, true, (57221/500000)⟩, ⟨469, true, (83281/250000)⟩, ⟨146, true, (168169/500000)⟩, ⟨139, true, (213427/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 91, [62, 64], ⟨245, false, (37947/62500)⟩⟩, ⟨.polynomial 104, [13, 58], ⟨179, true, (6699/40000)⟩⟩, ⟨.polynomial 77, [54, 65], ⟨345, true, (89829/500000)⟩⟩, ⟨.polynomial 78, [55, 13], ⟨145, true, (30637/200000)⟩⟩, ⟨.polynomial 79, [7], ⟨13, true, (2158/15625)⟩⟩, ⟨.polynomial 44, [1], ⟨134, false, (169363/200000)⟩⟩, ⟨.polynomial 44, [17], ⟨145, false, (299311/1000000)⟩⟩, ⟨.polynomial 80, [4], ⟨135, false, (410171/500000)⟩⟩]
def state80 : List Endpoint := [⟨135, false, (410171/500000)⟩, ⟨145, false, (299311/1000000)⟩, ⟨134, false, (169363/200000)⟩, ⟨13, true, (2158/15625)⟩, ⟨145, true, (30637/200000)⟩, ⟨345, true, (89829/500000)⟩, ⟨179, true, (6699/40000)⟩, ⟨245, false, (37947/62500)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 80, [17], ⟨345, false, (94543/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [89, 45, 38, 105, 109, 104, 58], ⟨236, true, (49169/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [9, 98, 103, 55, 102, 15, 51], ⟨679, true, (147833/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [90, 97, 25, 56, 54, 98, 95], ⟨579, true, (2199/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,5, false⟩, [89, 49, 104, 51, 94, 15, 56], ⟨56, false, (377587/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [90, 50, 105, 52, 107, 29], ⟨246, true, (53919/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [91, 51, 106, 53, 29, 57], ⟨256, true, (132441/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,7, false⟩, [92, 52, 107, 54, 29, 47], ⟨267, true, (2153/20000)⟩⟩]
def state81 : List Endpoint := [⟨267, true, (2153/20000)⟩, ⟨256, true, (132441/1000000)⟩, ⟨246, true, (53919/250000)⟩, ⟨56, false, (377587/1000000)⟩, ⟨579, true, (2199/20000)⟩, ⟨679, true, (147833/1000000)⟩, ⟨236, true, (49169/500000)⟩, ⟨345, false, (94543/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨267, true, (2153/20000)⟩, ⟨256, true, (132441/1000000)⟩, ⟨246, true, (53919/250000)⟩, ⟨56, false, (377587/1000000)⟩, ⟨579, true, (2199/20000)⟩, ⟨679, true, (147833/1000000)⟩, ⟨236, true, (49169/500000)⟩, ⟨345, false, (94543/200000)⟩, ⟨135, false, (410171/500000)⟩, ⟨145, false, (299311/1000000)⟩, ⟨134, false, (169363/200000)⟩, ⟨13, true, (2158/15625)⟩, ⟨145, true, (30637/200000)⟩, ⟨345, true, (89829/500000)⟩, ⟨179, true, (6699/40000)⟩, ⟨379, false, (34983/100000)⟩, ⟨237, false, (339371/1000000)⟩, ⟨268, true, (104107/1000000)⟩, ⟨15, true, (2158/15625)⟩, ⟨248, true, (57221/500000)⟩, ⟨146, true, (168169/500000)⟩, ⟨139, true, (213427/500000)⟩, ⟨137, true, (386841/1000000)⟩, ⟨135, true, (105457/200000)⟩, ⟨134, true, (700689/1000000)⟩, ⟨129, true, (405059/1000000)⟩, ⟨126, false, (589/2000)⟩, ⟨125, false, (16483/20000)⟩, ⟨49, true, (397373/1000000)⟩, ⟨48, true, (43947/125000)⟩, ⟨45, true, (13049/40000)⟩, ⟨157, true, (145057/1000000)⟩, ⟨156, true, (114911/500000)⟩, ⟨369, true, (36443/250000)⟩, ⟨36, true, (59207/500000)⟩, ⟨69, true, (141417/1000000)⟩, ⟨346, true, (136191/500000)⟩, ⟨468, true, (20697/125000)⟩, ⟨279, true, (213921/1000000)⟩, ⟨479, true, (47159/500000)⟩, ⟨167, true, (75169/500000)⟩, ⟨169, true, (94041/500000)⟩, ⟨126, true, (123977/1000000)⟩, ⟨359, true, (106319/500000)⟩, ⟨259, true, (252753/1000000)⟩, ⟨59, true, (34807/250000)⟩, ⟨389, true, (124817/1000000)⟩, ⟨138, true, (15627/100000)⟩, ⟨235, true, (62039/500000)⟩, ⟨179, false, (91479/250000)⟩, ⟨347, true, (18323/100000)⟩, ⟨237, true, (6653/62500)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 33, 34, 35, 37, 39, 40, 41, 43, 45, 46, 47, 48, 49, 51, 53, 55, 58, 59, 60, 62, 63, 66, 70, 72, 74, 89, 90, 92, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [55, 41, 68, 42, 48, 23, 43], ⟨356, true, (208301/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [56, 42, 69, 43, 52, 23, 66], ⟨367, true, (144871/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [57, 43, 70, 44, 73, 49, 48], ⟨368, true, (27519/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [58, 44, 71, 45, 30, 63], ⟨156, false, (493439/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [59, 45, 72, 46, 73, 35, 8], ⟨567, true, (52531/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [15, 25, 71, 41, 58, 62], ⟨246, false, (38917/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 26, 72, 42, 16], ⟨346, false, (417477/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [17, 27, 73, 43, 20, 15], ⟨356, false, (48087/125000)⟩⟩]
def state82 : List Endpoint := [⟨356, false, (48087/125000)⟩, ⟨346, false, (417477/1000000)⟩, ⟨246, false, (38917/100000)⟩, ⟨567, true, (52531/500000)⟩, ⟨156, false, (493439/1000000)⟩, ⟨368, true, (27519/250000)⟩, ⟨367, true, (144871/1000000)⟩, ⟨356, true, (208301/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 28, 74, 44, 15, 17], ⟨456, false, (11407/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [19, 29, 75, 45, 19], ⟨146, false, (481433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [20, 72, 32, 60, 20], ⟨137, false, (114117/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 7,9, true⟩, [0, 51, 9, 77, 26, 60], ⟨679, false, (302037/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [3, 7, 73, 76, 40, 57, 47], ⟨79, true, (42817/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [4, 8, 74, 77, 20, 6], ⟨347, false, (40323/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, true⟩, [5, 9, 75, 78, 23, 10], ⟨157, false, (38981/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [6, 10, 76, 79, 35, 47], ⟨167, true, (155359/1000000)⟩⟩]
def state83 : List Endpoint := [⟨167, true, (155359/1000000)⟩, ⟨157, false, (38981/125000)⟩, ⟨347, false, (40323/125000)⟩, ⟨79, true, (42817/200000)⟩, ⟨679, false, (302037/1000000)⟩, ⟨137, false, (114117/200000)⟩, ⟨146, false, (481433/1000000)⟩, ⟨456, false, (11407/31250)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 0, 77, 78, 86, 18], ⟨247, true, (7029/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [7, 1, 78, 79, 74, 43], ⟨127, false, (297377/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [8, 2, 79, 80, 12, 60], ⟨267, false, (214867/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [9, 3, 80, 81, 43, 55], ⟨347, true, (187971/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [10, 4, 81, 82, 10], ⟨167, false, (295433/1000000)⟩⟩, ⟨.polynomial 98, [37, 7], ⟨234, false, (113119/250000)⟩⟩, ⟨.polynomial 50, [56, 95, 20], ⟨37, true, (71257/200000)⟩⟩, ⟨.polynomial 54, [97, 10, 62], ⟨49, true, (401403/1000000)⟩⟩]
def state84 : List Endpoint := [⟨49, true, (401403/1000000)⟩, ⟨37, true, (71257/200000)⟩, ⟨234, false, (113119/250000)⟩, ⟨167, false, (295433/1000000)⟩, ⟨347, true, (187971/1000000)⟩, ⟨267, false, (214867/1000000)⟩, ⟨127, false, (297377/500000)⟩, ⟨247, true, (7029/40000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 55, [7, 93, 88], ⟨245, true, (14469/40000)⟩⟩, ⟨.polynomial 81, [8, 63, 64], ⟨249, true, (120991/250000)⟩⟩, ⟨.polynomial 56, [27, 68, 58], ⟨125, true, (3039/6250)⟩⟩, ⟨.polynomial 57, [69, 27, 11], ⟨127, true, (193493/500000)⟩⟩, ⟨.polynomial 0, [64, 94, 48], ⟨134, true, (17543/25000)⟩⟩, ⟨.polynomial 59, [9, 94, 68], ⟨349, true, (375289/1000000)⟩⟩, ⟨.polynomial 105, [29, 96, 62], ⟨135, true, (531123/1000000)⟩⟩, ⟨.polynomial 82, [97, 29, 15], ⟨137, true, (39323/100000)⟩⟩]
def state85 : List Endpoint := [⟨137, true, (39323/100000)⟩, ⟨135, true, (531123/1000000)⟩, ⟨349, true, (375289/1000000)⟩, ⟨134, true, (17543/25000)⟩, ⟨127, true, (193493/500000)⟩, ⟨125, true, (3039/6250)⟩, ⟨249, true, (120991/250000)⟩, ⟨245, true, (14469/40000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨137, true, (39323/100000)⟩, ⟨135, true, (531123/1000000)⟩, ⟨349, true, (375289/1000000)⟩, ⟨134, true, (17543/25000)⟩, ⟨127, true, (193493/500000)⟩, ⟨125, true, (3039/6250)⟩, ⟨249, true, (120991/250000)⟩, ⟨245, true, (14469/40000)⟩, ⟨49, true, (401403/1000000)⟩, ⟨37, true, (71257/200000)⟩, ⟨234, false, (113119/250000)⟩, ⟨167, false, (295433/1000000)⟩, ⟨267, false, (214867/1000000)⟩, ⟨127, false, (297377/500000)⟩, ⟨167, true, (155359/1000000)⟩, ⟨157, false, (38981/125000)⟩, ⟨347, false, (40323/125000)⟩, ⟨79, true, (42817/200000)⟩, ⟨679, false, (302037/1000000)⟩, ⟨146, false, (481433/1000000)⟩, ⟨456, false, (11407/31250)⟩, ⟨356, false, (48087/125000)⟩, ⟨346, false, (417477/1000000)⟩, ⟨246, false, (38917/100000)⟩, ⟨567, true, (52531/500000)⟩, ⟨368, true, (27519/250000)⟩, ⟨356, true, (208301/1000000)⟩, ⟨256, true, (132441/1000000)⟩, ⟨56, false, (377587/1000000)⟩, ⟨579, true, (2199/20000)⟩, ⟨679, true, (147833/1000000)⟩, ⟨236, true, (49169/500000)⟩, ⟨135, false, (410171/500000)⟩, ⟨145, false, (299311/1000000)⟩, ⟨134, false, (169363/200000)⟩, ⟨13, true, (2158/15625)⟩, ⟨145, true, (30637/200000)⟩, ⟨345, true, (89829/500000)⟩, ⟨179, true, (6699/40000)⟩, ⟨268, true, (104107/1000000)⟩, ⟨15, true, (2158/15625)⟩, ⟨248, true, (57221/500000)⟩, ⟨139, true, (213427/500000)⟩, ⟨129, true, (405059/1000000)⟩, ⟨48, true, (43947/125000)⟩, ⟨45, true, (13049/40000)⟩, ⟨156, true, (114911/500000)⟩, ⟨369, true, (36443/250000)⟩, ⟨346, true, (136191/500000)⟩, ⟨468, true, (20697/125000)⟩, ⟨279, true, (213921/1000000)⟩, ⟨479, true, (47159/500000)⟩, ⟨126, true, (123977/1000000)⟩, ⟨259, true, (252753/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 49, 50, 51, 53, 57, 61, 62, 64, 65, 68, 69, 70, 71, 74, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 61, [66, 63, 24], ⟨456, true, (145531/500000)⟩⟩, ⟨.polynomial 62, [65, 64, 15], ⟨146, true, (341359/1000000)⟩⟩, ⟨.polynomial 63, [65, 53, 32], ⟨469, true, (335151/1000000)⟩⟩, ⟨.polynomial 83, [58, 30, 34, 10, 26], ⟨235, true, (64097/500000)⟩⟩, ⟨.polynomial 84, [59, 73, 35, 10, 27], ⟨239, true, (74063/500000)⟩⟩, ⟨.polynomial 64, [76, 74, 11, 57, 62], ⟨246, true, (27047/125000)⟩⟩, ⟨.polynomial 111, [11, 75, 59, 58, 63], ⟨256, true, (66503/500000)⟩⟩, ⟨.polynomial 112, [59, 57, 11, 76, 64], ⟨267, true, (27151/250000)⟩⟩]
def state86 : List Endpoint := [⟨267, true, (27151/250000)⟩, ⟨256, true, (66503/500000)⟩, ⟨246, true, (27047/125000)⟩, ⟨239, true, (74063/500000)⟩, ⟨235, true, (64097/500000)⟩, ⟨469, true, (335151/1000000)⟩, ⟨146, true, (341359/1000000)⟩, ⟨456, true, (145531/500000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 3, [62, 76, 80, 11, 64], ⟨234, true, (109151/1000000)⟩⟩, ⟨.polynomial 3, [63, 77, 81, 12, 19], ⟨138, true, (166449/1000000)⟩⟩, ⟨.polynomial 92, [78, 57, 12, 35, 32], ⟨389, true, (5257/40000)⟩⟩, ⟨.polynomial 65, [82, 74, 5, 75, 30], ⟨247, true, (8793/50000)⟩⟩, ⟨.polynomial 66, [57, 74, 52, 77, 45], ⟨59, true, (5771/40000)⟩⟩, ⟨.polynomial 6, [20, 75, 18, 78, 46], ⟨259, true, (131737/500000)⟩⟩, ⟨.polynomial 7, [51, 76, 15, 79, 47], ⟨359, true, (220849/1000000)⟩⟩, ⟨.polynomial 67, [14, 77, 80, 61, 48], ⟨569, true, (32369/200000)⟩⟩]
def state87 : List Endpoint := [⟨569, true, (32369/200000)⟩, ⟨359, true, (220849/1000000)⟩, ⟨259, true, (131737/500000)⟩, ⟨59, true, (5771/40000)⟩, ⟨247, true, (8793/50000)⟩, ⟨389, true, (5257/40000)⟩, ⟨138, true, (166449/1000000)⟩, ⟨234, true, (109151/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 85, [19, 78, 58, 52, 48], ⟨149, true, (159259/1000000)⟩⟩, ⟨.polynomial 100, [48, 15, 11, 84, 39], ⟨126, true, (128609/1000000)⟩⟩, ⟨.polynomial 93, [49, 15, 87, 66, 41], ⟨369, true, (149779/1000000)⟩⟩, ⟨.polynomial 106, [45, 17, 86, 18, 41], ⟨156, true, (5879/25000)⟩⟩, ⟨.polynomial 99, [87, 17, 1, 18, 42], ⟨169, true, (19713/100000)⟩⟩, ⟨.polynomial 101, [46, 18, 2, 70, 43], ⟨689, true, (147773/1000000)⟩⟩, ⟨.polynomial 69, [20, 46, 85, 2, 42], ⟨167, true, (39541/250000)⟩⟩, ⟨.polynomial 70, [32, 87, 97, 23, 39], ⟨17, true, (108041/500000)⟩⟩]
def state88 : List Endpoint := [⟨17, true, (108041/500000)⟩, ⟨167, true, (39541/250000)⟩, ⟨689, true, (147773/1000000)⟩, ⟨169, true, (19713/100000)⟩, ⟨156, true, (5879/25000)⟩, ⟨369, true, (149779/1000000)⟩, ⟨126, true, (128609/1000000)⟩, ⟨149, true, (159259/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 107, [88, 54, 87, 62, 35], ⟨479, true, (12407/125000)⟩⟩, ⟨.polynomial 17, [87, 13, 8, 95, 90, 29, 58], ⟨279, true, (224367/1000000)⟩⟩, ⟨.polynomial 18, [23, 98, 7, 67, 28, 65, 48], ⟨289, true, (41861/200000)⟩⟩, ⟨.polynomial 19, [102, 0, 100, 33, 71, 96, 88], ⟨468, true, (168821/1000000)⟩⟩, ⟨.polynomial 20, [31, 97, 26, 23, 95, 34, 85], ⟨346, true, (139713/500000)⟩⟩, ⟨.polynomial 71, [104, 71, 26, 64, 37, 96, 63], ⟨69, true, (145623/1000000)⟩⟩, ⟨.polynomial 86, [61, 13, 99, 33, 25, 28, 89], ⟨369, true, (37503/250000)⟩⟩, ⟨.polynomial 87, [32, 94, 98, 97, 57, 95, 47], ⟨156, true, (47997/200000)⟩⟩]
def state89 : List Endpoint := [⟨156, true, (47997/200000)⟩, ⟨369, true, (37503/250000)⟩, ⟨69, true, (145623/1000000)⟩, ⟨346, true, (139713/500000)⟩, ⟨468, true, (168821/1000000)⟩, ⟨289, true, (41861/200000)⟩, ⟨279, true, (224367/1000000)⟩, ⟨479, true, (12407/125000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨156, true, (47997/200000)⟩, ⟨369, true, (37503/250000)⟩, ⟨69, true, (145623/1000000)⟩, ⟨346, true, (139713/500000)⟩, ⟨468, true, (168821/1000000)⟩, ⟨279, true, (224367/1000000)⟩, ⟨479, true, (12407/125000)⟩, ⟨17, true, (108041/500000)⟩, ⟨167, true, (39541/250000)⟩, ⟨689, true, (147773/1000000)⟩, ⟨169, true, (19713/100000)⟩, ⟨126, true, (128609/1000000)⟩, ⟨149, true, (159259/1000000)⟩, ⟨569, true, (32369/200000)⟩, ⟨359, true, (220849/1000000)⟩, ⟨259, true, (131737/500000)⟩, ⟨59, true, (5771/40000)⟩, ⟨247, true, (8793/50000)⟩, ⟨389, true, (5257/40000)⟩, ⟨138, true, (166449/1000000)⟩, ⟨234, true, (109151/1000000)⟩, ⟨267, true, (27151/250000)⟩, ⟨256, true, (66503/500000)⟩, ⟨239, true, (74063/500000)⟩, ⟨235, true, (64097/500000)⟩, ⟨146, true, (341359/1000000)⟩, ⟨456, true, (145531/500000)⟩, ⟨267, false, (214867/1000000)⟩, ⟨127, false, (297377/500000)⟩, ⟨157, false, (38981/125000)⟩, ⟨79, true, (42817/200000)⟩, ⟨679, false, (302037/1000000)⟩, ⟨456, false, (11407/31250)⟩, ⟨356, false, (48087/125000)⟩, ⟨246, false, (38917/100000)⟩, ⟨356, true, (208301/1000000)⟩, ⟨56, false, (377587/1000000)⟩, ⟨579, true, (2199/20000)⟩, ⟨679, true, (147833/1000000)⟩, ⟨134, false, (169363/200000)⟩, ⟨129, true, (405059/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 44, 45, 47, 49, 50, 52, 53, 55, 58, 60, 61, 62, 66, 75, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 25, [55, 37, 12, 54, 40, 50, 43], ⟨157, true, (73467/500000)⟩⟩, ⟨.polynomial 108, [60, 37, 33], ⟨45, false, (649611/1000000)⟩⟩, ⟨.polynomial 33, [60, 9, 50], ⟨14, true, (201041/500000)⟩⟩, ⟨.polynomial 35, [61, 33, 9], ⟨49, true, (406341/1000000)⟩⟩, ⟨.polynomial 74, [21, 9, 10], ⟨249, true, (499483/1000000)⟩⟩, ⟨.polynomial 102, [27, 16, 5], ⟨125, true, (627/1250)⟩⟩, ⟨.polynomial 113, [60, 34, 35], ⟨125, false, (406801/500000)⟩⟩, ⟨.polynomial 36, [18, 28, 15], ⟨127, true, (395377/1000000)⟩⟩]
def state90 : List Endpoint := [⟨127, true, (395377/1000000)⟩, ⟨125, false, (406801/500000)⟩, ⟨125, true, (627/1250)⟩, ⟨249, true, (499483/1000000)⟩, ⟨49, true, (406341/1000000)⟩, ⟨14, true, (201041/500000)⟩, ⟨45, false, (649611/1000000)⟩, ⟨157, true, (73467/500000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 37, [50, 61, 18], ⟨126, false, (71363/250000)⟩⟩, ⟨.polynomial 37, [20, 62, 19], ⟨129, true, (418739/1000000)⟩⟩, ⟨.polynomial 37, [21, 52, 63], ⟨169, false, (353973/1000000)⟩⟩, ⟨.polynomial 114, [38, 64, 42], ⟨279, false, (13247/31250)⟩⟩, ⟨.polynomial 115, [15, 45, 38], ⟨345, true, (2903/15625)⟩⟩, ⟨.polynomial 95, [16, 64, 38], ⟨134, true, (142757/200000)⟩⟩, ⟨.polynomial 95, [53, 17, 65], ⟨146, false, (474389/1000000)⟩⟩, ⟨.polynomial 103, [50, 66, 15], ⟨135, true, (270643/500000)⟩⟩]
def state91 : List Endpoint := [⟨135, true, (270643/500000)⟩, ⟨146, false, (474389/1000000)⟩, ⟨134, true, (142757/200000)⟩, ⟨345, true, (2903/15625)⟩, ⟨279, false, (13247/31250)⟩, ⟨169, false, (353973/1000000)⟩, ⟨129, true, (418739/1000000)⟩, ⟨126, false, (71363/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 75, [67, 17, 26], ⟨139, true, (220071/500000)⟩⟩, ⟨.polynomial 40, [65, 64, 25], ⟨146, true, (86041/250000)⟩⟩, ⟨.polynomial 110, [65, 24, 56], ⟨469, true, (340089/1000000)⟩⟩, ⟨.polynomial 42, [16, 17], ⟨15, true, (146757/1000000)⟩⟩, ⟨.polynomial 91, [52, 54], ⟨245, false, (147287/250000)⟩⟩, ⟨.polynomial 104, [11, 49], ⟨179, true, (175291/1000000)⟩⟩, ⟨.polynomial 78, [48, 7], ⟨145, true, (156089/1000000)⟩⟩, ⟨.polynomial 43, [43], ⟨123, true, (109151/1000000)⟩⟩]
def state92 : List Endpoint := [⟨123, true, (109151/1000000)⟩, ⟨145, true, (156089/1000000)⟩, ⟨179, true, (175291/1000000)⟩, ⟨245, false, (147287/250000)⟩, ⟨15, true, (146757/1000000)⟩, ⟨469, true, (340089/1000000)⟩, ⟨146, true, (86041/250000)⟩, ⟨139, true, (220071/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 79, [4], ⟨13, true, (146757/1000000)⟩⟩, ⟨.polynomial 44, [2], ⟨134, false, (843911/1000000)⟩⟩, ⟨.polynomial 44, [12], ⟨145, false, (57243/200000)⟩⟩, ⟨.polynomial 80, [14], ⟨135, false, (12722/15625)⟩⟩, ⟨.polynomial 80, [12], ⟨345, false, (229357/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [74, 38, 31, 86, 89, 85, 52], ⟨236, true, (98849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [9, 80, 84, 47, 83, 11, 43], ⟨679, true, (76277/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 79, 23, 48, 46, 80, 77], ⟨579, true, (6943/62500)⟩⟩]
def state93 : List Endpoint := [⟨579, true, (6943/62500)⟩, ⟨679, true, (76277/500000)⟩, ⟨236, true, (98849/1000000)⟩, ⟨345, false, (229357/500000)⟩, ⟨135, false, (12722/15625)⟩, ⟨145, false, (57243/200000)⟩, ⟨134, false, (843911/1000000)⟩, ⟨13, true, (146757/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨579, true, (6943/62500)⟩, ⟨679, true, (76277/500000)⟩, ⟨236, true, (98849/1000000)⟩, ⟨345, false, (229357/500000)⟩, ⟨135, false, (12722/15625)⟩, ⟨145, false, (57243/200000)⟩, ⟨134, false, (843911/1000000)⟩, ⟨13, true, (146757/1000000)⟩, ⟨123, true, (109151/1000000)⟩, ⟨145, true, (156089/1000000)⟩, ⟨179, true, (175291/1000000)⟩, ⟨146, true, (86041/250000)⟩, ⟨139, true, (220071/500000)⟩, ⟨135, true, (270643/500000)⟩, ⟨345, true, (2903/15625)⟩, ⟨279, false, (13247/31250)⟩, ⟨169, false, (353973/1000000)⟩, ⟨129, true, (418739/1000000)⟩, ⟨126, false, (71363/250000)⟩, ⟨127, true, (395377/1000000)⟩, ⟨125, false, (406801/500000)⟩, ⟨125, true, (627/1250)⟩, ⟨249, true, (499483/1000000)⟩, ⟨49, true, (406341/1000000)⟩, ⟨157, true, (73467/500000)⟩, ⟨156, true, (47997/200000)⟩, ⟨69, true, (145623/1000000)⟩, ⟨346, true, (139713/500000)⟩, ⟨468, true, (168821/1000000)⟩, ⟨279, true, (224367/1000000)⟩, ⟨479, true, (12407/125000)⟩, ⟨169, true, (19713/100000)⟩, ⟨126, true, (128609/1000000)⟩, ⟨359, true, (220849/1000000)⟩, ⟨259, true, (131737/500000)⟩, ⟨59, true, (5771/40000)⟩, ⟨389, true, (5257/40000)⟩, ⟨138, true, (166449/1000000)⟩, ⟨234, true, (109151/1000000)⟩, ⟨235, true, (64097/500000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 35, 36, 37, 38, 42, 43, 46, 47, 48, 50, 51, 52, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [41, 31, 52, 32, 54, 22], ⟨246, true, (111869/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [42, 32, 53, 33, 22, 35], ⟨256, true, (139917/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,7, false⟩, [43, 33, 54, 34, 21, 31], ⟨267, true, (3563/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [44, 34, 55, 35, 42, 16, 36], ⟨356, true, (107821/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [45, 35, 56, 36, 59, 41, 40], ⟨368, true, (113453/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [46, 36, 57, 37, 25, 50], ⟨156, false, (119893/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [47, 37, 58, 38, 59, 30, 6], ⟨567, true, (26439/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [13, 18, 57, 34, 45, 50], ⟨246, false, (188969/500000)⟩⟩]
def state94 : List Endpoint := [⟨246, false, (188969/500000)⟩, ⟨567, true, (26439/250000)⟩, ⟨156, false, (119893/250000)⟩, ⟨368, true, (113453/1000000)⟩, ⟨356, true, (107821/500000)⟩, ⟨267, true, (3563/31250)⟩, ⟨256, true, (139917/1000000)⟩, ⟨246, true, (111869/500000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [14, 19, 58, 35, 14], ⟨346, false, (406747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [15, 20, 59, 36, 23, 13], ⟨356, false, (371957/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [16, 21, 60, 37, 13, 15], ⟨456, false, (43881/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [17, 22, 61, 38, 17], ⟨146, false, (94297/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [1, 5, 58, 61, 35, 47, 38], ⟨79, true, (223581/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [2, 6, 59, 62, 51, 52, 15], ⟨237, true, (54863/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [3, 7, 60, 63, 17, 5], ⟨347, false, (76689/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, true⟩, [4, 8, 61, 64, 20, 9], ⟨157, false, (294273/1000000)⟩⟩]
def state95 : List Endpoint := [⟨157, false, (294273/1000000)⟩, ⟨347, false, (76689/250000)⟩, ⟨237, true, (54863/500000)⟩, ⟨79, true, (223581/1000000)⟩, ⟨146, false, (94297/200000)⟩, ⟨456, false, (43881/125000)⟩, ⟨356, false, (371957/1000000)⟩, ⟨346, false, (406747/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [5, 9, 62, 65, 27, 41], ⟨167, true, (167259/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 0, 63, 64, 71, 16], ⟨247, true, (181023/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [6, 1, 64, 65, 61, 36], ⟨127, false, (36689/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [7, 2, 65, 66, 11, 51], ⟨267, false, (8139/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [8, 3, 66, 67, 8], ⟨167, false, (57097/200000)⟩⟩, ⟨.polynomial 54, [78, 8, 51], ⟨49, true, (415837/1000000)⟩⟩, ⟨.polynomial 55, [4, 75, 71], ⟨245, true, (367023/1000000)⟩⟩, ⟨.polynomial 116, [22, 55, 34], ⟨124, true, (696511/1000000)⟩⟩]
def state96 : List Endpoint := [⟨124, true, (696511/1000000)⟩, ⟨245, true, (367023/1000000)⟩, ⟨49, true, (415837/1000000)⟩, ⟨167, false, (57097/200000)⟩, ⟨267, false, (8139/40000)⟩, ⟨127, false, (36689/62500)⟩, ⟨247, true, (181023/1000000)⟩, ⟨167, true, (167259/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 81, [6, 53, 54], ⟨249, true, (252323/500000)⟩⟩, ⟨.polynomial 56, [23, 57, 50], ⟨125, true, (508511/1000000)⟩⟩, ⟨.polynomial 57, [58, 23, 9], ⟨127, true, (102471/250000)⟩⟩, ⟨.polynomial 0, [54, 77, 38], ⟨134, true, (71659/100000)⟩⟩, ⟨.polynomial 105, [24, 78, 53], ⟨135, true, (548627/1000000)⟩⟩, ⟨.polynomial 61, [78, 75, 22], ⟨456, true, (72939/250000)⟩⟩, ⟨.polynomial 62, [77, 76, 13], ⟨146, true, (353259/1000000)⟩⟩, ⟨.polynomial 63, [77, 61, 32], ⟨469, true, (34481/100000)⟩⟩]
def state97 : List Endpoint := [⟨469, true, (34481/100000)⟩, ⟨146, true, (353259/1000000)⟩, ⟨456, true, (72939/250000)⟩, ⟨135, true, (548627/1000000)⟩, ⟨134, true, (71659/100000)⟩, ⟨127, true, (102471/250000)⟩, ⟨125, true, (508511/1000000)⟩, ⟨249, true, (252323/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 83, [70, 30, 34, 9, 24], ⟨235, true, (136403/1000000)⟩⟩, ⟨.polynomial 117, [35, 62, 19, 85, 13], ⟨239, true, (159149/1000000)⟩⟩, ⟨.polynomial 64, [10, 86, 9, 66, 75], ⟨246, true, (112649/500000)⟩⟩, ⟨.polynomial 111, [9, 87, 69, 67, 76], ⟨256, true, (70517/500000)⟩⟩, ⟨.polynomial 112, [68, 65, 9, 88, 77], ⟨267, true, (2909/25000)⟩⟩, ⟨.polynomial 3, [45, 88, 92, 9, 77], ⟨234, true, (22259/200000)⟩⟩, ⟨.polynomial 65, [14, 84, 3, 85, 26], ⟨247, true, (90913/500000)⟩⟩, ⟨.polynomial 118, [11, 9, 30, 44, 27], ⟨345, true, (196511/1000000)⟩⟩]
def state98 : List Endpoint := [⟨345, true, (196511/1000000)⟩, ⟨247, true, (90913/500000)⟩, ⟨234, true, (22259/200000)⟩, ⟨267, true, (2909/25000)⟩, ⟨256, true, (70517/500000)⟩, ⟨246, true, (112649/500000)⟩, ⟨239, true, (159149/1000000)⟩, ⟨235, true, (136403/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨345, true, (196511/1000000)⟩, ⟨247, true, (90913/500000)⟩, ⟨234, true, (22259/200000)⟩, ⟨267, true, (2909/25000)⟩, ⟨256, true, (70517/500000)⟩, ⟨246, true, (112649/500000)⟩, ⟨239, true, (159149/1000000)⟩, ⟨235, true, (136403/1000000)⟩, ⟨469, true, (34481/100000)⟩, ⟨146, true, (353259/1000000)⟩, ⟨456, true, (72939/250000)⟩, ⟨135, true, (548627/1000000)⟩, ⟨134, true, (71659/100000)⟩, ⟨127, true, (102471/250000)⟩, ⟨125, true, (508511/1000000)⟩, ⟨249, true, (252323/500000)⟩, ⟨124, true, (696511/1000000)⟩, ⟨245, true, (367023/1000000)⟩, ⟨49, true, (415837/1000000)⟩, ⟨167, false, (57097/200000)⟩, ⟨127, false, (36689/62500)⟩, ⟨157, false, (294273/1000000)⟩, ⟨347, false, (76689/250000)⟩, ⟨456, false, (43881/125000)⟩, ⟨356, false, (371957/1000000)⟩, ⟨346, false, (406747/1000000)⟩, ⟨246, false, (188969/500000)⟩, ⟨567, true, (26439/250000)⟩, ⟨368, true, (113453/1000000)⟩, ⟨356, true, (107821/500000)⟩, ⟨579, true, (6943/62500)⟩, ⟨679, true, (76277/500000)⟩, ⟨236, true, (98849/1000000)⟩, ⟨135, false, (12722/15625)⟩, ⟨145, false, (57243/200000)⟩, ⟨134, false, (843911/1000000)⟩, ⟨13, true, (146757/1000000)⟩, ⟨145, true, (156089/1000000)⟩, ⟨179, true, (175291/1000000)⟩, ⟨139, true, (220071/500000)⟩, ⟨279, false, (13247/31250)⟩, ⟨169, false, (353973/1000000)⟩, ⟨129, true, (418739/1000000)⟩, ⟨156, true, (47997/200000)⟩, ⟨346, true, (139713/500000)⟩, ⟨468, true, (168821/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 29, 30, 31, 32, 33, 35, 36, 40, 41, 42, 44, 45, 46, 47, 49, 50, 52, 55, 56, 57, 65, 67, 68, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 98, 99] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 6, [17, 50, 14, 53, 34], ⟨259, true, (284487/1000000)⟩⟩, ⟨.polynomial 7, [1, 51, 12, 54, 35], ⟨359, true, (121059/500000)⟩⟩, ⟨.polynomial 67, [12, 52, 55, 45, 36], ⟨569, true, (86389/500000)⟩⟩, ⟨.polynomial 85, [15, 53, 42, 40, 36], ⟨149, true, (41557/250000)⟩⟩, ⟨.polynomial 100, [36, 13, 9, 59, 29], ⟨126, true, (137363/1000000)⟩⟩, ⟨.polynomial 93, [37, 13, 61, 49, 31], ⟨369, true, (158943/1000000)⟩⟩, ⟨.polynomial 119, [1, 14, 62, 15, 47], ⟨246, true, (226619/1000000)⟩⟩, ⟨.polynomial 106, [36, 16, 62, 17, 32], ⟨156, true, (31749/125000)⟩⟩]
def state99 : List Endpoint := [⟨156, true, (31749/125000)⟩, ⟨246, true, (226619/1000000)⟩, ⟨369, true, (158943/1000000)⟩, ⟨126, true, (137363/1000000)⟩, ⟨149, true, (41557/250000)⟩, ⟨569, true, (86389/500000)⟩, ⟨359, true, (121059/500000)⟩, ⟨259, true, (284487/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 99, [63, 16, 2, 17, 33], ⟨169, true, (2711/12500)⟩⟩, ⟨.polynomial 101, [37, 17, 3, 54, 34], ⟨689, true, (81073/500000)⟩⟩, ⟨.polynomial 69, [19, 37, 61, 2, 33], ⟨167, true, (173709/1000000)⟩⟩, ⟨.polynomial 107, [63, 42, 62, 49, 30], ⟨479, true, (106799/1000000)⟩⟩, ⟨.polynomial 17, [62, 13, 8, 69, 65, 25, 52], ⟨145, true, (166283/1000000)⟩⟩, ⟨.polynomial 17, [63, 14, 9, 70, 66, 26, 47], ⟨279, true, (246277/1000000)⟩⟩, ⟨.polynomial 20, [26, 70, 23, 20, 69, 29, 60], ⟨346, true, (147499/500000)⟩⟩, ⟨.polynomial 71, [75, 54, 23, 51, 33, 70, 50], ⟨69, true, (38573/250000)⟩⟩]
def state100 : List Endpoint := [⟨69, true, (38573/250000)⟩, ⟨346, true, (147499/500000)⟩, ⟨279, true, (246277/1000000)⟩, ⟨145, true, (166283/1000000)⟩, ⟨479, true, (106799/1000000)⟩, ⟨167, true, (173709/1000000)⟩, ⟨689, true, (81073/500000)⟩, ⟨169, true, (2711/12500)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 120, [3, 10, 66, 1, 69, 71, 40], ⟨149, true, (84033/500000)⟩⟩, ⟨.polynomial 87, [28, 68, 72, 71, 46, 69, 39], ⟨156, true, (2599/10000)⟩⟩, ⟨.polynomial 25, [34, 48, 1, 75, 60, 72, 65], ⟨157, true, (150539/1000000)⟩⟩, ⟨.polynomial 121, [12, 14, 28], ⟨124, true, (717241/1000000)⟩⟩, ⟨.polynomial 74, [21, 6, 8], ⟨249, true, (267451/500000)⟩⟩, ⟨.polynomial 102, [25, 16, 3], ⟨125, true, (538297/1000000)⟩⟩, ⟨.polynomial 113, [79, 42, 43], ⟨125, false, (788297/1000000)⟩⟩, ⟨.polynomial 36, [18, 26, 12], ⟨127, true, (53429/125000)⟩⟩]
def state101 : List Endpoint := [⟨127, true, (53429/125000)⟩, ⟨125, false, (788297/1000000)⟩, ⟨125, true, (538297/1000000)⟩, ⟨249, true, (267451/500000)⟩, ⟨124, true, (717241/1000000)⟩, ⟨157, true, (150539/1000000)⟩, ⟨156, true, (2599/10000)⟩, ⟨149, true, (84033/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨127, true, (53429/125000)⟩, ⟨125, false, (788297/1000000)⟩, ⟨125, true, (538297/1000000)⟩, ⟨249, true, (267451/500000)⟩, ⟨124, true, (717241/1000000)⟩, ⟨157, true, (150539/1000000)⟩, ⟨156, true, (2599/10000)⟩, ⟨149, true, (84033/500000)⟩, ⟨69, true, (38573/250000)⟩, ⟨346, true, (147499/500000)⟩, ⟨279, true, (246277/1000000)⟩, ⟨145, true, (166283/1000000)⟩, ⟨479, true, (106799/1000000)⟩, ⟨167, true, (173709/1000000)⟩, ⟨689, true, (81073/500000)⟩, ⟨169, true, (2711/12500)⟩, ⟨126, true, (137363/1000000)⟩, ⟨569, true, (86389/500000)⟩, ⟨359, true, (121059/500000)⟩, ⟨259, true, (284487/1000000)⟩, ⟨247, true, (90913/500000)⟩, ⟨234, true, (22259/200000)⟩, ⟨239, true, (159149/1000000)⟩, ⟨235, true, (136403/1000000)⟩, ⟨146, true, (353259/1000000)⟩, ⟨456, true, (72939/250000)⟩, ⟨127, false, (36689/62500)⟩, ⟨356, true, (107821/500000)⟩, ⟨679, true, (76277/500000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23, 25, 26, 30, 31, 33, 34, 44, 53, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 37, [16, 39, 15], ⟨129, true, (447243/1000000)⟩⟩, ⟨.polynomial 37, [17, 30, 40], ⟨169, false, (345219/1000000)⟩⟩, ⟨.polynomial 95, [11, 40, 26], ⟨134, true, (741257/1000000)⟩⟩, ⟨.polynomial 103, [30, 41, 9], ⟨135, true, (284271/500000)⟩⟩, ⟨.polynomial 40, [39, 38, 17], ⟨146, true, (359709/1000000)⟩⟩, ⟨.polynomial 110, [39, 17, 33], ⟨469, true, (352353/1000000)⟩⟩, ⟨.polynomial 104, [5, 32], ⟨179, true, (190603/1000000)⟩⟩, ⟨.polynomial 44, [18], ⟨134, false, (833717/1000000)⟩⟩]
def state102 : List Endpoint := [⟨134, false, (833717/1000000)⟩, ⟨179, true, (190603/1000000)⟩, ⟨469, true, (352353/1000000)⟩, ⟨146, true, (359709/1000000)⟩, ⟨135, true, (284271/500000)⟩, ⟨134, true, (741257/1000000)⟩, ⟨169, false, (345219/1000000)⟩, ⟨129, true, (447243/1000000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 44, [5], ⟨145, false, (258743/1000000)⟩⟩, ⟨.polynomial 80, [5], ⟨345, false, (215729/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [42, 24, 18, 52, 53, 51, 32], ⟨236, true, (50009/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [42, 46, 11, 31, 30, 47, 44], ⟨579, true, (113317/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [41, 27, 51, 28, 16, 15], ⟨246, true, (243543/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [42, 28, 52, 29, 15, 32], ⟨256, true, (38717/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,7, false⟩, [43, 29, 53, 30, 14, 24], ⟨267, true, (31959/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [44, 30, 54, 31, 38, 11, 33], ⟨356, true, (46291/200000)⟩⟩]
def state103 : List Endpoint := [⟨356, true, (46291/200000)⟩, ⟨267, true, (31959/250000)⟩, ⟨256, true, (38717/250000)⟩, ⟨246, true, (243543/1000000)⟩, ⟨579, true, (113317/1000000)⟩, ⟨236, true, (50009/500000)⟩, ⟨345, false, (215729/500000)⟩, ⟨145, false, (258743/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [45, 31, 55, 32, 56, 21, 4], ⟨567, true, (21429/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [9, 12, 55, 26, 38, 48], ⟨246, false, (352539/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [10, 13, 56, 27, 10], ⟨346, false, (23813/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 14, 57, 28, 9, 10], ⟨456, false, (322217/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [12, 15, 58, 29, 12], ⟨146, false, (445719/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [13, 16, 59, 30, 17, 32], ⟨156, true, (263847/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [2, 5, 56, 59, 43, 45, 11], ⟨237, true, (114269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,1, true⟩, [3, 6, 57, 60, 20, 19, 61], ⟨137, true, (222907/500000)⟩⟩]
def state104 : List Endpoint := [⟨137, true, (222907/500000)⟩, ⟨237, true, (114269/1000000)⟩, ⟨156, true, (263847/1000000)⟩, ⟨146, false, (445719/1000000)⟩, ⟨456, false, (322217/1000000)⟩, ⟨346, false, (23813/62500)⟩, ⟨246, false, (352539/1000000)⟩, ⟨567, true, (21429/200000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 3,6, true⟩, [4, 7, 58, 61, 33, 8], ⟨367, true, (164897/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,5, true⟩, [5, 8, 59, 62, 5], ⟨457, false, (15259/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [6, 9, 60, 63, 21, 4], ⟨167, true, (48941/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 6,9, true⟩, [7, 10, 61, 64, 21, 44], ⟨679, true, (83517/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 1, 62, 63, 32, 15], ⟨247, true, (200469/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [8, 2, 63, 64, 11, 45], ⟨267, false, (176763/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [9, 3, 64, 65, 60, 29, 69], ⟨279, false, (49751/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [10, 4, 65, 66, 28, 40], ⟨347, true, (27027/125000)⟩⟩]
def state105 : List Endpoint := [⟨347, true, (27027/125000)⟩, ⟨279, false, (49751/125000)⟩, ⟨267, false, (176763/1000000)⟩, ⟨247, true, (200469/1000000)⟩, ⟨679, true, (83517/500000)⟩, ⟨167, true, (48941/250000)⟩, ⟨457, false, (15259/125000)⟩, ⟨367, true, (164897/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨347, true, (27027/125000)⟩, ⟨279, false, (49751/125000)⟩, ⟨267, false, (176763/1000000)⟩, ⟨247, true, (200469/1000000)⟩, ⟨679, true, (83517/500000)⟩, ⟨167, true, (48941/250000)⟩, ⟨457, false, (15259/125000)⟩, ⟨367, true, (164897/1000000)⟩, ⟨137, true, (222907/500000)⟩, ⟨237, true, (114269/1000000)⟩, ⟨156, true, (263847/1000000)⟩, ⟨146, false, (445719/1000000)⟩, ⟨456, false, (322217/1000000)⟩, ⟨346, false, (23813/62500)⟩, ⟨246, false, (352539/1000000)⟩, ⟨567, true, (21429/200000)⟩, ⟨267, true, (31959/250000)⟩, ⟨256, true, (38717/250000)⟩, ⟨246, true, (243543/1000000)⟩, ⟨579, true, (113317/1000000)⟩, ⟨236, true, (50009/500000)⟩, ⟨145, false, (258743/1000000)⟩, ⟨179, true, (190603/1000000)⟩, ⟨469, true, (352353/1000000)⟩, ⟨146, true, (359709/1000000)⟩, ⟨169, false, (345219/1000000)⟩, ⟨125, false, (788297/1000000)⟩, ⟨149, true, (84033/500000)⟩, ⟨279, true, (246277/1000000)⟩, ⟨145, true, (166283/1000000)⟩, ⟨126, true, (137363/1000000)⟩, ⟨259, true, (284487/1000000)⟩, ⟨234, true, (22259/200000)⟩, ⟨456, true, (72939/250000)⟩, ⟨129, false, (31657/55000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 25, 26, 27, 30, 33, 39, 42, 43, 48, 51, 53, 57, 61, 65, 66, 67, 68, 70, 71, 72] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,6, false⟩, [11, 5, 36, 37, 13, 39], ⟨367, false, (12663/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [12, 6, 37, 38, 30, 34], ⟨457, true, (9557/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [13, 7, 38, 39, 29, 25], ⟨479, true, (54293/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [14, 8, 39, 40, 14], ⟨167, false, (259719/1000000)⟩⟩, ⟨.polynomial 55, [7, 45, 2], ⟨245, true, (389039/1000000)⟩⟩, ⟨.polynomial 116, [23, 35, 29], ⟨124, true, (148123/200000)⟩⟩, ⟨.polynomial 81, [9, 34, 3], ⟨249, true, (138833/250000)⟩⟩, ⟨.polynomial 56, [24, 37, 17], ⟨125, true, (278039/500000)⟩⟩]
def state106 : List Endpoint := [⟨125, true, (278039/500000)⟩, ⟨249, true, (138833/250000)⟩, ⟨124, true, (148123/200000)⟩, ⟨245, true, (389039/1000000)⟩, ⟨167, false, (259719/1000000)⟩, ⟨479, true, (54293/500000)⟩, ⟨457, true, (9557/100000)⟩, ⟨367, false, (12663/62500)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 57, [38, 24, 13], ⟨127, true, (460963/1000000)⟩⟩, ⟨.polynomial 122, [9, 17, 46], ⟨134, true, (75503/100000)⟩⟩, ⟨.polynomial 82, [49, 17, 15], ⟨137, true, (453661/1000000)⟩⟩, ⟨.polynomial 61, [9, 47, 26], ⟨456, true, (59143/200000)⟩⟩, ⟨.polynomial 62, [49, 48, 17], ⟨146, true, (95441/250000)⟩⟩, ⟨.polynomial 63, [49, 10, 17], ⟨469, true, (18431/50000)⟩⟩, ⟨.polynomial 83, [46, 31, 34, 9, 28], ⟨235, true, (4977/31250)⟩⟩, ⟨.polynomial 117, [35, 43, 24, 55, 17], ⟨239, true, (199471/1000000)⟩⟩]
def state107 : List Endpoint := [⟨239, true, (199471/1000000)⟩, ⟨235, true, (4977/31250)⟩, ⟨469, true, (18431/50000)⟩, ⟨146, true, (95441/250000)⟩, ⟨456, true, (59143/200000)⟩, ⟨137, true, (453661/1000000)⟩, ⟨134, true, (75503/100000)⟩, ⟨127, true, (460963/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 64, [10, 56, 9, 46, 50], ⟨246, true, (50439/200000)⟩⟩, ⟨.polynomial 111, [9, 57, 48, 47, 51], ⟨256, true, (157741/1000000)⟩⟩, ⟨.polynomial 112, [48, 46, 9, 58, 52], ⟨267, true, (66627/500000)⟩⟩, ⟨.polynomial 67, [7, 54, 57, 29, 40], ⟨569, true, (201123/1000000)⟩⟩, ⟨.polynomial 100, [40, 7, 3, 59, 33], ⟨126, true, (80887/500000)⟩⟩, ⟨.polynomial 123, [3, 8, 0, 9, 35], ⟨156, true, (61303/200000)⟩⟩, ⟨.polynomial 119, [1, 8, 62, 9, 47], ⟨246, true, (55117/200000)⟩⟩, ⟨.polynomial 124, [2, 3, 63, 1, 48], ⟨256, true, (88411/500000)⟩⟩]
def state108 : List Endpoint := [⟨256, true, (88411/500000)⟩, ⟨246, true, (55117/200000)⟩, ⟨156, true, (61303/200000)⟩, ⟨126, true, (80887/500000)⟩, ⟨569, true, (201123/1000000)⟩, ⟨267, true, (66627/500000)⟩, ⟨256, true, (157741/1000000)⟩, ⟨246, true, (50439/200000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨256, true, (88411/500000)⟩, ⟨246, true, (55117/200000)⟩, ⟨126, true, (80887/500000)⟩, ⟨267, true, (66627/500000)⟩, ⟨239, true, (199471/1000000)⟩, ⟨235, true, (4977/31250)⟩, ⟨146, true, (95441/250000)⟩, ⟨137, true, (453661/1000000)⟩, ⟨134, true, (75503/100000)⟩, ⟨127, true, (460963/1000000)⟩, ⟨124, true, (148123/200000)⟩, ⟨167, false, (259719/1000000)⟩, ⟨367, false, (12663/62500)⟩, ⟨279, false, (49751/125000)⟩, ⟨457, false, (15259/125000)⟩, ⟨456, false, (322217/1000000)⟩, ⟨346, false, (23813/62500)⟩, ⟨567, true, (21429/200000)⟩, ⟨579, true, (113317/1000000)⟩, ⟨145, false, (258743/1000000)⟩, ⟨179, true, (190603/1000000)⟩, ⟨125, false, (788297/1000000)⟩, ⟨145, true, (166283/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 3, 5, 8, 9, 11, 13, 14, 15, 18, 20, 23, 25, 30, 36, 37, 39, 43, 45, 46, 50, 53, 58, 59, 60, 61, 62, 63, 64, 65] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 125, [9, 25, 3, 26, 11], ⟨247, true, (26597/125000)⟩⟩, ⟨.polynomial 126, [31, 21, 10, 19, 14], ⟨157, true, (175777/1000000)⟩⟩, ⟨.polynomial 127, [28, 19, 27, 0, 13], ⟨457, true, (25327/250000)⟩⟩, ⟨.polynomial 127, [29, 20, 28, 1, 17], ⟨167, true, (107771/500000)⟩⟩, ⟨.polynomial 128, [32, 34, 0, 9, 11, 4, 16], ⟨125, true, (304021/500000)⟩⟩, ⟨.polynomial 128, [17, 26, 33, 35, 1, 10, 12], ⟨256, false, (10293/40000)⟩⟩, ⟨.polynomial 129, [23, 16, 31, 1, 3, 8, 21], ⟨127, true, (59079/125000)⟩⟩, ⟨.polynomial 130, [29, 36, 31, 8, 34, 9, 1], ⟨149, true, (109081/500000)⟩⟩]
def state109 : List Endpoint := [⟨149, true, (109081/500000)⟩, ⟨127, true, (59079/125000)⟩, ⟨256, false, (10293/40000)⟩, ⟨125, true, (304021/500000)⟩, ⟨167, true, (107771/500000)⟩, ⟨457, true, (25327/250000)⟩, ⟨157, true, (175777/1000000)⟩, ⟨247, true, (26597/125000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 17, [32, 7, 0, 38, 35, 1, 27], ⟨279, true, (32477/100000)⟩⟩, ⟨.polynomial 20, [25, 32, 17, 38, 15, 13, 37], ⟨249, false, (392111/500000)⟩⟩, ⟨.polynomial 131, [22, 33, 38, 1, 17, 39, 14], ⟨167, false, (27713/125000)⟩⟩, ⟨.polynomial 131, [39, 2, 7, 15, 18, 40, 23], ⟨129, true, (113903/200000)⟩⟩, ⟨.polynomial 132, [1, 2, 37, 0, 38, 41, 3], ⟨146, false, (172817/500000)⟩⟩]
def state110 : List Endpoint := [⟨146, false, (172817/500000)⟩, ⟨129, true, (113903/200000)⟩, ⟨167, false, (27713/125000)⟩, ⟨249, false, (392111/500000)⟩, ⟨279, true, (32477/100000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAEP hAPR hBFP hBPS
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
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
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
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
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
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  exact false_of_endpoints (index := areaIndex (4,1,6))
    (l := 19) (u := 0) (low := (95441/250000)) (high := (172817/500000))
    hstate110 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsRppmmp.bounds_hold p hc  hEHP hEHQ hAEP hAPR hBFP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAEP hAPR hBFP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rppmmpm
