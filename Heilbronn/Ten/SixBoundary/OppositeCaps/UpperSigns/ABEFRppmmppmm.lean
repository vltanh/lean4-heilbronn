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

/-! The scalar contradiction of the AB/EF route Rppmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rppmmppmm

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

def facts : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf6 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb7 := (Bracket.fact (6,0,9) false) :: tb6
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
  have hf8 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) ((hP 6).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,9)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (6,7,9)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb9 := (Bracket.fact (7,0,9) false) :: tb8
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
  have hf11 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,2,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,9,2) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,9,3) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (0,4,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,8⟩) ht17
      (by decide : Plucker.infer ⟨0,2,4,7,8⟩ tb17 = some (Bracket.fact (0,7,8) false))
  let tb18 := (Bracket.fact (0,7,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨489, false, (11022047447/15750250000)⟩, ⟨149, false, (11991/25000)⟩, ⟨458, false, (25161187/62750000)⟩, ⟨145, false, (11991/25000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨34, true, (128193024993/392187500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (11022047447/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((11022047447/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (11991/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((11991/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (25161187/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((25161187/62750000))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,4,9) true (1303301971/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((1303301971/1575025000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1614241919/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1614241919/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [[(-1,[234, 259]), (1,[235, 249]), (-1,[239, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (1,[356, 24]), (-1,[256, 34]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 7 3 4 1 6
def clause : Clause := [[(-1,[134, 267]), (-1,[146, 237]), (-1,[136, 247]), (1,[346, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (-1,[256, 134]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (1,[356, 124]), (-1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 2 5 6 9
def clause : Clause := [[(-1,[256, 479]), (1,[569, 247]), (-1,[269, 457]), (-1,[259, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [[(-1,[135, 467]), (1,[156, 347]), (-1,[136, 457]), (-1,[356, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 7 3 1 6 9
def clause : Clause := [[(-1,[136, 479]), (1,[169, 347]), (-1,[369, 147]), (-1,[139, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (5,6,2,3,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (3,4,5,6,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (1,[246, 127]), (-1,[247, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(-1,[236, 456]), (1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(1,[145, 379]), (-1,[159, 347]), (-1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 1 2 5 6 9
def clause : Clause := [[(-1,[256, 149]), (1,[569, 124]), (-1,[269, 145]), (-1,[259, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (-1,[349, 256]), (1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 5 7 3 4 1 9
def clause : Clause := [[(-1,[134, 579]), (-1,[149, 357]), (-1,[139, 457]), (1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 5 9 2 4 1 6
def clause : Clause := [[(1,[124, 569]), (-1,[146, 259]), (-1,[126, 459]), (-1,[246, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (4,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (5,6,2,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.supportPent (9,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.supportPent (6,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(1,[346, 169]), (-1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,3,5,8,9⟩
def clause : Clause := [[(1,[356, 689]), (-1,[368, 569]), (-1,[369, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 7 2 5 1 6
def clause : Clause := [[(-1,[125, 467]), (1,[156, 247]), (-1,[126, 457]), (-1,[256, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 6 9 3 5 1 7
def clause : Clause := [[(1,[135, 679]), (-1,[157, 369]), (-1,[137, 569]), (-1,[357, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [[(1,[135, 379]), (-1,[357, 139]), (-1,[359, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(1,[246, 156]), (-1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(1,[356, 169]), (-1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(1,[347, 167]), (-1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,3,5,1,9⟩
def clause : Clause := [[(-1,[357, 179]), (-1,[137, 579]), (1,[379, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(1,[457, 167]), (-1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 6 3 5 1 7
def clause : Clause := [[(1,[135, 267]), (-1,[157, 236]), (-1,[137, 256]), (-1,[357, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 1 2 4 5 9
def clause : Clause := [[(-1,[245, 139]), (-1,[459, 123]), (-1,[259, 134]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 6 2 4 5 9
def clause : Clause := [[(-1,[245, 369]), (-1,[459, 236]), (-1,[259, 346]), (1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 7 2 4 5 6
def clause : Clause := [[(1,[245, 367]), (-1,[456, 237]), (-1,[256, 347]), (-1,[246, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,3,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.2
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 3 4 5 6 2 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,6) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,6,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,6,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 46, 27], ⟨127, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [10, 37, 31], ⟨347, false, (297443/1000000)⟩⟩, ⟨.polynomial 2, [67, 49, 65, 55, 22], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [56, 46, 52, 51, 14], ⟨235, true, (29603/250000)⟩⟩, ⟨.polynomial 4, [1, 42, 54, 43, 9], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 5, [69, 32, 61, 52, 23], ⟨247, true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [67, 33, 62, 45, 4], ⟨14, true, (319189/1000000)⟩⟩, ⟨.polynomial 6, [68, 34, 63, 46, 25], ⟨347, true, (25217/200000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (25217/200000)⟩, ⟨14, true, (319189/1000000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (29603/250000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨347, false, (297443/1000000)⟩, ⟨127, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [20, 6, 3, 35, 47], ⟨247, false, (361209/1000000)⟩⟩, ⟨.polynomial 8, [69, 39, 67, 45, 18], ⟨57, true, (38109/250000)⟩⟩, ⟨.polynomial 9, [47, 40, 46, 42, 19], ⟨157, true, (123129/1000000)⟩⟩, ⟨.polynomial 10, [51, 34, 48, 40, 14], ⟨359, true, (77127/500000)⟩⟩, ⟨.polynomial 11, [75, 51, 5, 9, 24], ⟨13, true, (14033/125000)⟩⟩, ⟨.polynomial 12, [10, 41, 60, 48, 21], ⟨126, true, (107401/1000000)⟩⟩, ⟨.polynomial 13, [53, 37, 48, 46, 20], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 14, [11, 72, 59, 76, 67, 73, 35], ⟨356, true, (4881/50000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (4881/50000)⟩, ⟨149, true, (2259/20000)⟩, ⟨126, true, (107401/1000000)⟩, ⟨13, true, (14033/125000)⟩, ⟨359, true, (77127/500000)⟩, ⟨157, true, (123129/1000000)⟩, ⟨57, true, (38109/250000)⟩, ⟨247, false, (361209/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [55, 58, 44, 67, 51, 10, 15], ⟨346, true, (29447/200000)⟩⟩, ⟨.polynomial 16, [10, 53, 44, 77, 73, 54, 26], ⟨17, true, (259537/1000000)⟩⟩, ⟨.polynomial 17, [74, 6, 42, 78, 73, 54, 27], ⟨79, true, (18211/100000)⟩⟩, ⟨.polynomial 18, [47, 55, 45, 56, 46, 3, 28], ⟨167, true, (8591/50000)⟩⟩, ⟨.polynomial 19, [78, 55, 51, 7, 77, 57, 28], ⟨56, true, (120147/1000000)⟩⟩, ⟨.polynomial 20, [69, 56, 52, 18, 65, 60, 27], ⟨246, true, (34251/250000)⟩⟩, ⟨.polynomial 21, [51, 73, 65, 14, 67, 58, 35], ⟨379, true, (161747/1000000)⟩⟩, ⟨.polynomial 22, [19, 51, 67, 62, 75, 55, 35], ⟨356, true, (124433/1000000)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (124433/1000000)⟩, ⟨379, true, (161747/1000000)⟩, ⟨246, true, (34251/250000)⟩, ⟨56, true, (120147/1000000)⟩, ⟨167, true, (8591/50000)⟩, ⟨79, true, (18211/100000)⟩, ⟨17, true, (259537/1000000)⟩, ⟨346, true, (29447/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [68, 48, 65, 54, 67, 50, 15], ⟨569, true, (59861/500000)⟩⟩, ⟨.polynomial 24, [62, 51, 60, 55, 1, 52, 23], ⟨156, true, (229493/1000000)⟩⟩, ⟨.polynomial 25, [61, 50, 59, 53, 60, 52, 24], ⟨169, true, (145389/1000000)⟩⟩, ⟨.polynomial 26, [22, 49, 72, 63, 76, 57, 34], ⟨257, true, (12133/100000)⟩⟩, ⟨.polynomial 27, [23, 8, 67, 70, 25, 54, 40], ⟨367, true, (10603/100000)⟩⟩, ⟨.polynomial 28, [93, 2, 22, 70, 92, 54, 41], ⟨69, true, (109749/1000000)⟩⟩, ⟨.polynomial 29, [92, 87, 8], ⟨24, true, (80751/250000)⟩⟩, ⟨.polynomial 30, [93, 10, 75], ⟨25, true, (306147/1000000)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (306147/1000000)⟩, ⟨24, true, (80751/250000)⟩, ⟨69, true, (109749/1000000)⟩, ⟨367, true, (10603/100000)⟩, ⟨257, true, (12133/100000)⟩, ⟨169, true, (145389/1000000)⟩, ⟨156, true, (229493/1000000)⟩, ⟨569, true, (59861/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [91, 89, 15], ⟨34, true, (66647/200000)⟩⟩, ⟨.polynomial 32, [89, 23, 63], ⟨45, true, (84609/250000)⟩⟩, ⟨.polynomial 33, [90, 16, 61], ⟨14, true, (445537/1000000)⟩⟩, ⟨.polynomial 34, [79, 76, 10], ⟨259, true, (152861/500000)⟩⟩, ⟨.polynomial 35, [22, 78, 16], ⟨127, true, (372221/1000000)⟩⟩, ⟨.polynomial 36, [29, 73, 67], ⟨345, true, (62417/200000)⟩⟩, ⟨.polynomial 37, [73, 9, 18], ⟨137, true, (7417/20000)⟩⟩, ⟨.polynomial 38, [74, 72, 12], ⟨139, true, (331389/1000000)⟩⟩]
def state4 : List Endpoint := [⟨139, true, (331389/1000000)⟩, ⟨137, true, (7417/20000)⟩, ⟨345, true, (62417/200000)⟩, ⟨127, true, (372221/1000000)⟩, ⟨259, true, (152861/500000)⟩, ⟨14, true, (445537/1000000)⟩, ⟨45, true, (84609/250000)⟩, ⟨34, true, (66647/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨139, true, (331389/1000000)⟩, ⟨137, true, (7417/20000)⟩, ⟨345, true, (62417/200000)⟩, ⟨127, true, (372221/1000000)⟩, ⟨259, true, (152861/500000)⟩, ⟨14, true, (445537/1000000)⟩, ⟨45, true, (84609/250000)⟩, ⟨34, true, (66647/200000)⟩, ⟨25, true, (306147/1000000)⟩, ⟨24, true, (80751/250000)⟩, ⟨69, true, (109749/1000000)⟩, ⟨257, true, (12133/100000)⟩, ⟨156, true, (229493/1000000)⟩, ⟨379, true, (161747/1000000)⟩, ⟨246, true, (34251/250000)⟩, ⟨167, true, (8591/50000)⟩, ⟨79, true, (18211/100000)⟩, ⟨17, true, (259537/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨126, true, (107401/1000000)⟩, ⟨157, true, (123129/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨347, false, (297443/1000000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨149, false, (11991/25000)⟩, ⟨458, false, (25161187/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 18, 20, 21, 22, 25, 26, 29, 35, 38, 40, 41, 42, 44, 45, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 84, 85, 87, 89, 90, 94, 96, 97, 100, 103, 105] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [45, 44, 15], ⟨146, true, (17891/50000)⟩⟩, ⟨.polynomial 40, [6, 40], ⟨15, true, (9609/62500)⟩⟩, ⟨.polynomial 41, [50, 32], ⟨356, true, (9197/62500)⟩⟩, ⟨.polynomial 42, [24], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 43, [2], ⟨13, true, (9609/62500)⟩⟩, ⟨.polynomial 44, [60], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 45, [8], ⟨135, false, (137583/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [45, 52, 24, 70, 16, 66], ⟨247, true, (15701/125000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (15701/125000)⟩, ⟨135, false, (137583/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (9609/62500)⟩, ⟨123, true, (21567/200000)⟩, ⟨356, true, (9197/62500)⟩, ⟨15, true, (9609/62500)⟩, ⟨146, true, (17891/50000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [46, 53, 25, 71, 15, 63], ⟨347, true, (126871/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [46, 52, 25, 72, 76, 30, 69], ⟨237, true, (117169/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [46, 51, 20, 72, 77, 71, 70], ⟨236, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, true⟩, [44, 10, 30, 25, 46, 45], ⟨236, false, (97639/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [45, 11, 31, 26, 70, 30], ⟨469, true, (300973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [46, 12, 32, 27, 17, 59, 55], ⟨569, true, (179841/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [47, 59, 17, 6, 18, 60, 56], ⟨579, true, (11557/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [46, 27, 34, 72, 36, 17, 70], ⟨346, true, (198919/1000000)⟩⟩]
def state6 : List Endpoint := [⟨346, true, (198919/1000000)⟩, ⟨579, true, (11557/100000)⟩, ⟨569, true, (179841/1000000)⟩, ⟨469, true, (300973/1000000)⟩, ⟨236, false, (97639/250000)⟩, ⟨236, true, (22547/200000)⟩, ⟨237, true, (117169/1000000)⟩, ⟨347, true, (126871/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [47, 28, 35, 73, 6, 68, 17], ⟨367, true, (65197/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [47, 64, 69, 8, 82, 23], ⟨57, true, (16387/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [48, 65, 70, 9, 7, 32, 75], ⟨267, true, (105261/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [49, 66, 71, 10, 69, 6, 5], ⟨679, true, (155797/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [49, 19, 71, 4, 16, 79], ⟨126, true, (117659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [50, 20, 72, 5, 50], ⟨346, false, (17027/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [51, 21, 73, 6, 24, 15], ⟨356, false, (18811/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [52, 22, 74, 7, 23, 41], ⟨169, true, (14727/100000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (14727/100000)⟩, ⟨356, false, (18811/62500)⟩, ⟨346, false, (17027/40000)⟩, ⟨126, true, (117659/1000000)⟩, ⟨679, true, (155797/1000000)⟩, ⟨267, true, (105261/1000000)⟩, ⟨57, true, (16387/100000)⟩, ⟨367, true, (65197/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [17, 36, 75, 21, 91, 32, 90], ⟨26, true, (24363/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 37, 76, 22, 55, 19], ⟨456, false, (380129/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [19, 38, 77, 23, 55, 75], ⟨146, false, (138453/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [20, 39, 78, 24, 55, 73, 51], ⟨469, false, (629271/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [21, 40, 79, 25, 21], ⟨156, false, (447763/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [55, 5, 79, 80, 81, 49, 14], ⟨567, true, (50051/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, true⟩, [4, 0, 74, 77, 24, 1], ⟨157, false, (60177/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 46, 75, 76, 90, 45], ⟨247, true, (34887/250000)⟩⟩]
def state8 : List Endpoint := [⟨247, true, (34887/250000)⟩, ⟨157, false, (60177/200000)⟩, ⟨567, true, (50051/500000)⟩, ⟨156, false, (447763/1000000)⟩, ⟨469, false, (629271/1000000)⟩, ⟨146, false, (138453/250000)⟩, ⟨456, false, (380129/1000000)⟩, ⟨26, true, (24363/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [5, 47, 76, 77, 87, 16], ⟨347, true, (29989/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, false⟩, [6, 48, 77, 78, 61, 33, 83], ⟨379, false, (59869/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [6, 14, 77, 78, 55, 23, 94], ⟨237, true, (26771/200000)⟩⟩, ⟨.polynomial 46, [13, 23], ⟨234, false, (26981/50000)⟩⟩, ⟨.polynomial 47, [11, 100, 50], ⟨24, true, (351819/1000000)⟩⟩, ⟨.polynomial 48, [100, 19, 84], ⟨45, true, (34987/100000)⟩⟩, ⟨.polynomial 49, [27, 94, 88], ⟨239, true, (59747/200000)⟩⟩, ⟨.polynomial 50, [7, 50, 86], ⟨245, true, (176939/500000)⟩⟩]
def state9 : List Endpoint := [⟨245, true, (176939/500000)⟩, ⟨239, true, (59747/200000)⟩, ⟨45, true, (34987/100000)⟩, ⟨24, true, (351819/1000000)⟩, ⟨234, false, (26981/50000)⟩, ⟨237, true, (26771/200000)⟩, ⟨379, false, (59869/125000)⟩, ⟨347, true, (29989/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨245, true, (176939/500000)⟩, ⟨239, true, (59747/200000)⟩, ⟨45, true, (34987/100000)⟩, ⟨24, true, (351819/1000000)⟩, ⟨234, false, (26981/50000)⟩, ⟨237, true, (26771/200000)⟩, ⟨379, false, (59869/125000)⟩, ⟨347, true, (29989/200000)⟩, ⟨247, true, (34887/250000)⟩, ⟨157, false, (60177/200000)⟩, ⟨567, true, (50051/500000)⟩, ⟨156, false, (447763/1000000)⟩, ⟨146, false, (138453/250000)⟩, ⟨456, false, (380129/1000000)⟩, ⟨26, true, (24363/200000)⟩, ⟨169, true, (14727/100000)⟩, ⟨356, false, (18811/62500)⟩, ⟨346, false, (17027/40000)⟩, ⟨126, true, (117659/1000000)⟩, ⟨679, true, (155797/1000000)⟩, ⟨267, true, (105261/1000000)⟩, ⟨367, true, (65197/500000)⟩, ⟨346, true, (198919/1000000)⟩, ⟨579, true, (11557/100000)⟩, ⟨569, true, (179841/1000000)⟩, ⟨236, true, (22547/200000)⟩, ⟨135, false, (137583/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (9609/62500)⟩, ⟨356, true, (9197/62500)⟩, ⟨146, true, (17891/50000)⟩, ⟨14, true, (445537/1000000)⟩, ⟨379, true, (161747/1000000)⟩, ⟨167, true, (8591/50000)⟩, ⟨149, true, (2259/20000)⟩, ⟨234, true, (21567/200000)⟩, ⟨347, false, (297443/1000000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨458, false, (25161187/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 33, 34, 35, 37, 39, 45, 53, 55, 58, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 76, 80, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [45, 8, 51], ⟨127, false, (643947/1000000)⟩⟩, ⟨.polynomial 51, [62, 61, 25], ⟨259, true, (365841/1000000)⟩⟩, ⟨.polynomial 1, [9, 58, 55], ⟨345, true, (67189/200000)⟩⟩, ⟨.polynomial 52, [10, 35, 52], ⟨349, true, (101173/250000)⟩⟩, ⟨.polynomial 53, [59, 25, 37], ⟨137, true, (197607/500000)⟩⟩, ⟨.polynomial 54, [60, 59, 20], ⟨139, true, (33327/100000)⟩⟩, ⟨.polynomial 55, [59, 56, 16], ⟨456, true, (143051/500000)⟩⟩, ⟨.polynomial 56, [57, 56, 26], ⟨469, true, (341797/1000000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (341797/1000000)⟩, ⟨456, true, (143051/500000)⟩, ⟨139, true, (33327/100000)⟩, ⟨137, true, (197607/500000)⟩, ⟨349, true, (101173/250000)⟩, ⟨345, true, (67189/200000)⟩, ⟨259, true, (365841/1000000)⟩, ⟨127, false, (643947/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [78, 71, 77, 43, 55], ⟨123, true, (108073/1000000)⟩⟩, ⟨.polynomial 3, [44, 7, 10, 9, 53], ⟨235, true, (165621/1000000)⟩⟩, ⟨.polynomial 57, [73, 30, 18, 28, 9], ⟨246, true, (6947/50000)⟩⟩, ⟨.polynomial 4, [2, 69, 75, 70, 51], ⟨234, true, (21621/200000)⟩⟩, ⟨.polynomial 4, [3, 70, 76, 71, 16], ⟨138, true, (17279/125000)⟩⟩, ⟨.polynomial 58, [76, 63, 2, 64, 25], ⟨247, true, (139873/1000000)⟩⟩, ⟨.polynomial 59, [11, 48, 73, 66, 55], ⟨145, true, (123707/1000000)⟩⟩, ⟨.polynomial 10, [12, 63, 72, 67, 42], ⟨359, true, (259093/1000000)⟩⟩]
def state11 : List Endpoint := [⟨359, true, (259093/1000000)⟩, ⟨145, true, (123707/1000000)⟩, ⟨247, true, (139873/1000000)⟩, ⟨138, true, (17279/125000)⟩, ⟨234, true, (21621/200000)⟩, ⟨246, true, (6947/50000)⟩, ⟨235, true, (165621/1000000)⟩, ⟨123, true, (108073/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [75, 64, 10, 1, 42], ⟨149, true, (76877/500000)⟩⟩, ⟨.polynomial 60, [42, 10, 78, 39, 33], ⟨246, true, (42157/250000)⟩⟩, ⟨.polynomial 61, [43, 48, 0, 73, 35], ⟨126, true, (26321/200000)⟩⟩, ⟨.polynomial 16, [50, 75, 70, 87, 85, 76, 62], ⟨17, true, (283843/1000000)⟩⟩, ⟨.polynomial 18, [50, 76, 70, 77, 71, 49, 63], ⟨167, true, (196511/1000000)⟩⟩, ⟨.polynomial 19, [23, 76, 14, 49, 88, 78, 63], ⟨56, true, (35529/250000)⟩⟩, ⟨.polynomial 20, [22, 77, 15, 13, 83, 81, 48], ⟨246, true, (186611/1000000)⟩⟩, ⟨.polynomial 62, [71, 30, 6, 79, 75, 18, 29], ⟨145, true, (13571/100000)⟩⟩]
def state12 : List Endpoint := [⟨145, true, (13571/100000)⟩, ⟨246, true, (186611/1000000)⟩, ⟨56, true, (35529/250000)⟩, ⟨167, true, (196511/1000000)⟩, ⟨17, true, (283843/1000000)⟩, ⟨126, true, (26321/200000)⟩, ⟨246, true, (42157/250000)⟩, ⟨149, true, (76877/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [72, 31, 7, 80, 76, 19, 51], ⟨379, true, (106207/500000)⟩⟩, ⟨.polynomial 22, [15, 55, 86, 84, 50, 1, 70], ⟨356, true, (9919/62500)⟩⟩, ⟨.polynomial 63, [87, 9, 86, 2, 24, 56, 71], ⟨569, true, (5627/31250)⟩⟩, ⟨.polynomial 24, [84, 77, 82, 80, 1, 78, 38], ⟨347, true, (159567/1000000)⟩⟩, ⟨.polynomial 64, [76, 0, 22, 81, 12, 79, 54], ⟨479, true, (50827/500000)⟩⟩, ⟨.polynomial 25, [84, 0, 83, 80, 23, 79, 65], ⟨169, true, (165063/1000000)⟩⟩, ⟨.polynomial 65, [18, 3, 26, 91, 31, 23, 74], ⟨356, true, (8133/50000)⟩⟩, ⟨.polynomial 26, [19, 54, 93, 87, 32, 84, 72], ⟨257, true, (126521/1000000)⟩⟩]
def state13 : List Endpoint := [⟨257, true, (126521/1000000)⟩, ⟨356, true, (8133/50000)⟩, ⟨169, true, (165063/1000000)⟩, ⟨479, true, (50827/500000)⟩, ⟨347, true, (159567/1000000)⟩, ⟨569, true, (5627/31250)⟩, ⟨356, true, (9919/62500)⟩, ⟨379, true, (106207/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨257, true, (126521/1000000)⟩, ⟨356, true, (8133/50000)⟩, ⟨169, true, (165063/1000000)⟩, ⟨479, true, (50827/500000)⟩, ⟨347, true, (159567/1000000)⟩, ⟨379, true, (106207/500000)⟩, ⟨145, true, (13571/100000)⟩, ⟨246, true, (186611/1000000)⟩, ⟨56, true, (35529/250000)⟩, ⟨167, true, (196511/1000000)⟩, ⟨17, true, (283843/1000000)⟩, ⟨126, true, (26321/200000)⟩, ⟨149, true, (76877/500000)⟩, ⟨247, true, (139873/1000000)⟩, ⟨138, true, (17279/125000)⟩, ⟨234, true, (21621/200000)⟩, ⟨469, true, (341797/1000000)⟩, ⟨456, true, (143051/500000)⟩, ⟨139, true, (33327/100000)⟩, ⟨259, true, (365841/1000000)⟩, ⟨239, true, (59747/200000)⟩, ⟨24, true, (351819/1000000)⟩, ⟨237, true, (26771/200000)⟩, ⟨157, false, (60177/200000)⟩, ⟨456, false, (380129/1000000)⟩, ⟨26, true, (24363/200000)⟩, ⟨679, true, (155797/1000000)⟩, ⟨267, true, (105261/1000000)⟩, ⟨367, true, (65197/500000)⟩, ⟨579, true, (11557/100000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (17891/50000)⟩, ⟨14, true, (445537/1000000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨458, false, (25161187/62750000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 24, 25, 26, 30, 33, 35, 37, 41, 45, 46, 51, 52, 53, 55, 59, 62, 63, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 66, [53, 29, 12, 50, 18, 47, 37], ⟨157, true, (37871/250000)⟩⟩, ⟨.polynomial 67, [32, 20, 12, 47, 8, 44, 41], ⟨569, true, (36623/200000)⟩⟩, ⟨.polynomial 28, [23, 4, 34, 56, 64, 18, 42], ⟨69, true, (74897/500000)⟩⟩, ⟨.polynomial 30, [28, 11, 58], ⟨25, true, (356931/1000000)⟩⟩, ⟨.polynomial 33, [64, 14, 49], ⟨14, true, (469843/1000000)⟩⟩, ⟨.polynomial 68, [45, 18, 50], ⟨127, false, (321811/500000)⟩⟩, ⟨.polynomial 69, [13, 45, 60], ⟨469, false, (149221/250000)⟩⟩, ⟨.polynomial 70, [7, 1, 30], ⟨125, false, (408993/500000)⟩⟩]
def state14 : List Endpoint := [⟨125, false, (408993/500000)⟩, ⟨469, false, (149221/250000)⟩, ⟨127, false, (321811/500000)⟩, ⟨14, true, (469843/1000000)⟩, ⟨25, true, (356931/1000000)⟩, ⟨69, true, (74897/500000)⟩, ⟨569, true, (36623/200000)⟩, ⟨157, true, (37871/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [63, 62, 6], ⟨259, true, (73823/200000)⟩⟩, ⟨.polynomial 35, [20, 36, 18], ⟨127, true, (433377/1000000)⟩⟩, ⟨.polynomial 36, [14, 60, 57], ⟨345, true, (345567/1000000)⟩⟩, ⟨.polynomial 37, [60, 39, 20], ⟨137, true, (83981/200000)⟩⟩, ⟨.polynomial 38, [61, 60, 14], ⟨139, true, (351063/1000000)⟩⟩, ⟨.polynomial 39, [58, 57, 22], ⟨146, true, (382511/1000000)⟩⟩, ⟨.polynomial 71, [58, 17, 40], ⟨469, true, (350451/1000000)⟩⟩, ⟨.polynomial 72, [4, 39], ⟨346, true, (5429/25000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (5429/25000)⟩, ⟨469, true, (350451/1000000)⟩, ⟨146, true, (382511/1000000)⟩, ⟨139, true, (351063/1000000)⟩, ⟨137, true, (83981/200000)⟩, ⟨345, true, (345567/1000000)⟩, ⟨127, true, (433377/1000000)⟩, ⟨259, true, (73823/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 73, [33, 50], ⟨568, true, (173961/1000000)⟩⟩, ⟨.polynomial 74, [2, 50], ⟨689, true, (55359/500000)⟩⟩, ⟨.polynomial 75, [4, 42], ⟨156, true, (30047/125000)⟩⟩, ⟨.polynomial 44, [25], ⟨134, false, (86429/100000)⟩⟩, ⟨.polynomial 45, [9], ⟨135, false, (654433/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 3, 18, 80, 84, 79, 41], ⟨236, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [62, 8, 33, 29, 62], ⟨126, false, (307373/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 9, 34, 30, 81, 75, 37], ⟨368, true, (10263/100000)⟩⟩]
def state16 : List Endpoint := [⟨368, true, (10263/100000)⟩, ⟨126, false, (307373/1000000)⟩, ⟨236, true, (114829/1000000)⟩, ⟨135, false, (654433/1000000)⟩, ⟨134, false, (86429/100000)⟩, ⟨156, true, (30047/125000)⟩, ⟨689, true, (55359/500000)⟩, ⟨568, true, (173961/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [64, 10, 35, 31, 15, 70, 67], ⟨569, true, (213499/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 70, 15, 38, 16, 71, 68], ⟨579, true, (122297/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [18, 7, 37, 81, 48, 76, 14], ⟨367, true, (35543/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [65, 74, 77, 31, 5, 34, 82], ⟨267, true, (115207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [66, 75, 78, 32, 76, 13, 3], ⟨679, true, (91149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [9, 15, 78, 13, 9], ⟨346, false, (388779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 16, 79, 14, 19, 9], ⟨356, false, (257197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [11, 17, 80, 15, 82, 37], ⟨156, true, (15201/62500)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (15201/62500)⟩, ⟨356, false, (257197/1000000)⟩, ⟨346, false, (388779/1000000)⟩, ⟨679, true, (91149/500000)⟩, ⟨267, true, (115207/1000000)⟩, ⟨367, true, (35543/250000)⟩, ⟨579, true, (122297/1000000)⟩, ⟨569, true, (213499/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨156, true, (15201/62500)⟩, ⟨356, false, (257197/1000000)⟩, ⟨346, false, (388779/1000000)⟩, ⟨679, true, (91149/500000)⟩, ⟨267, true, (115207/1000000)⟩, ⟨367, true, (35543/250000)⟩, ⟨579, true, (122297/1000000)⟩, ⟨569, true, (213499/1000000)⟩, ⟨368, true, (10263/100000)⟩, ⟨126, false, (307373/1000000)⟩, ⟨236, true, (114829/1000000)⟩, ⟨135, false, (654433/1000000)⟩, ⟨134, false, (86429/100000)⟩, ⟨568, true, (173961/1000000)⟩, ⟨346, true, (5429/25000)⟩, ⟨146, true, (382511/1000000)⟩, ⟨139, true, (351063/1000000)⟩, ⟨345, true, (345567/1000000)⟩, ⟨469, false, (149221/250000)⟩, ⟨14, true, (469843/1000000)⟩, ⟨25, true, (356931/1000000)⟩, ⟨157, true, (37871/250000)⟩, ⟨257, true, (126521/1000000)⟩, ⟨356, true, (8133/50000)⟩, ⟨479, true, (50827/500000)⟩, ⟨379, true, (106207/500000)⟩, ⟨145, true, (13571/100000)⟩, ⟨246, true, (186611/1000000)⟩, ⟨167, true, (196511/1000000)⟩, ⟨126, true, (26321/200000)⟩, ⟨149, true, (76877/500000)⟩, ⟨234, true, (21621/200000)⟩, ⟨239, true, (59747/200000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 21, 25, 27, 28, 31, 32, 33, 35, 37, 38, 39, 41, 43, 44, 47, 52, 62, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [12, 15, 48, 14, 16, 30], ⟨169, true, (34383/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [12, 1, 49, 24, 62, 21, 61], ⟨26, true, (65253/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [13, 2, 50, 25, 19, 54], ⟨346, true, (110801/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 3, 51, 26, 40, 36], ⟨456, false, (370639/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 4, 52, 27, 16, 30], ⟨146, false, (507363/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [16, 5, 53, 28, 16], ⟨156, false, (398773/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [40, 5, 53, 54, 55, 27, 12], ⟨567, true, (104831/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, true⟩, [3, 0, 50, 53, 40, 1], ⟨157, false, (136237/500000)⟩⟩]
def state18 : List Endpoint := [⟨157, false, (136237/500000)⟩, ⟨567, true, (104831/1000000)⟩, ⟨156, false, (398773/1000000)⟩, ⟨146, false, (507363/1000000)⟩, ⟨456, false, (370639/1000000)⟩, ⟨346, true, (110801/500000)⟩, ⟨26, true, (65253/500000)⟩, ⟨169, true, (34383/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 36, 51, 52, 64, 35], ⟨247, true, (20177/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [4, 37, 52, 53, 48, 18], ⟨127, false, (76439/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [5, 38, 53, 54, 62, 7], ⟨347, true, (16783/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, false⟩, [6, 39, 54, 55, 47, 27, 58], ⟨379, false, (110837/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [30, 15, 36, 55, 43, 22, 44], ⟨237, true, (17369/125000)⟩⟩, ⟨.polynomial 47, [11, 72, 40], ⟨24, true, (410117/1000000)⟩⟩, ⟨.polynomial 49, [24, 67, 61], ⟨239, true, (300829/1000000)⟩⟩, ⟨.polynomial 50, [6, 37, 61], ⟨245, true, (380937/1000000)⟩⟩]
def state19 : List Endpoint := [⟨245, true, (380937/1000000)⟩, ⟨239, true, (300829/1000000)⟩, ⟨24, true, (410117/1000000)⟩, ⟨237, true, (17369/125000)⟩, ⟨379, false, (110837/250000)⟩, ⟨347, true, (16783/100000)⟩, ⟨127, false, (76439/125000)⟩, ⟨247, true, (20177/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 76, [43, 45, 31], ⟨124, true, (700727/1000000)⟩⟩, ⟨.polynomial 77, [71, 46, 17], ⟨125, true, (467821/1000000)⟩⟩, ⟨.polynomial 51, [72, 71, 25], ⟨259, true, (399499/1000000)⟩⟩, ⟨.polynomial 1, [8, 68, 65], ⟨345, true, (35383/100000)⟩⟩, ⟨.polynomial 78, [17, 68, 35], ⟨134, true, (697113/1000000)⟩⟩, ⟨.polynomial 52, [10, 46, 45], ⟨349, true, (240949/500000)⟩⟩, ⟨.polynomial 53, [70, 27, 50], ⟨137, true, (431683/1000000)⟩⟩, ⟨.polynomial 54, [71, 70, 22], ⟨139, true, (71583/200000)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (71583/200000)⟩, ⟨137, true, (431683/1000000)⟩, ⟨349, true, (240949/500000)⟩, ⟨134, true, (697113/1000000)⟩, ⟨345, true, (35383/100000)⟩, ⟨259, true, (399499/1000000)⟩, ⟨125, true, (467821/1000000)⟩, ⟨124, true, (700727/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [70, 67, 17], ⟨456, true, (290831/1000000)⟩⟩, ⟨.polynomial 56, [68, 49, 28], ⟨469, true, (47119/125000)⟩⟩, ⟨.polynomial 2, [87, 9, 86, 57, 67], ⟨123, true, (13627/125000)⟩⟩, ⟨.polynomial 3, [58, 8, 12, 11, 65], ⟨235, true, (90009/500000)⟩⟩, ⟨.polynomial 4, [1, 79, 85, 7, 63], ⟨234, true, (27163/250000)⟩⟩, ⟨.polynomial 79, [9, 77, 8, 52, 40], ⟨346, true, (4471/20000)⟩⟩, ⟨.polynomial 58, [13, 73, 57, 74, 25], ⟨247, true, (162649/1000000)⟩⟩, ⟨.polynomial 59, [11, 61, 10, 76, 67], ⟨145, true, (71961/500000)⟩⟩]
def state21 : List Endpoint := [⟨145, true, (71961/500000)⟩, ⟨247, true, (162649/1000000)⟩, ⟨346, true, (4471/20000)⟩, ⟨234, true, (27163/250000)⟩, ⟨235, true, (90009/500000)⟩, ⟨123, true, (13627/125000)⟩, ⟨469, true, (47119/125000)⟩, ⟨456, true, (290831/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨145, true, (71961/500000)⟩, ⟨247, true, (162649/1000000)⟩, ⟨346, true, (4471/20000)⟩, ⟨234, true, (27163/250000)⟩, ⟨235, true, (90009/500000)⟩, ⟨469, true, (47119/125000)⟩, ⟨456, true, (290831/1000000)⟩, ⟨139, true, (71583/200000)⟩, ⟨137, true, (431683/1000000)⟩, ⟨349, true, (240949/500000)⟩, ⟨134, true, (697113/1000000)⟩, ⟨345, true, (35383/100000)⟩, ⟨259, true, (399499/1000000)⟩, ⟨125, true, (467821/1000000)⟩, ⟨245, true, (380937/1000000)⟩, ⟨239, true, (300829/1000000)⟩, ⟨24, true, (410117/1000000)⟩, ⟨237, true, (17369/125000)⟩, ⟨379, false, (110837/250000)⟩, ⟨127, false, (76439/125000)⟩, ⟨157, false, (136237/500000)⟩, ⟨156, false, (398773/1000000)⟩, ⟨146, false, (507363/1000000)⟩, ⟨356, false, (257197/1000000)⟩, ⟨346, false, (388779/1000000)⟩, ⟨267, true, (115207/1000000)⟩, ⟨367, true, (35543/250000)⟩, ⟨579, true, (122297/1000000)⟩, ⟨569, true, (213499/1000000)⟩, ⟨368, true, (10263/100000)⟩, ⟨236, true, (114829/1000000)⟩, ⟨135, false, (654433/1000000)⟩, ⟨568, true, (173961/1000000)⟩, ⟨146, true, (382511/1000000)⟩, ⟨14, true, (469843/1000000)⟩, ⟨356, true, (8133/50000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 24, 26, 27, 33, 34, 36, 37, 38, 39, 40, 42, 43, 45, 47, 51, 55, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 89, 90, 92, 93] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 80, [10, 45, 2, 46, 22], ⟨347, true, (84379/500000)⟩⟩, ⟨.polynomial 10, [12, 45, 53, 48, 37], ⟨359, true, (264529/1000000)⟩⟩, ⟨.polynomial 13, [12, 46, 9, 2, 33], ⟨149, true, (177777/1000000)⟩⟩, ⟨.polynomial 60, [33, 9, 57, 5, 26], ⟨246, true, (105339/500000)⟩⟩, ⟨.polynomial 61, [34, 37, 0, 54, 28], ⟨126, true, (81687/500000)⟩⟩, ⟨.polynomial 81, [55, 10, 54, 38, 29], ⟨169, true, (181671/1000000)⟩⟩, ⟨.polynomial 82, [35, 34, 55, 38, 29], ⟨689, true, (29619/200000)⟩⟩, ⟨.polynomial 83, [18, 2, 7, 37, 17, 61, 38], ⟨246, true, (212649/1000000)⟩⟩]
def state22 : List Endpoint := [⟨246, true, (212649/1000000)⟩, ⟨689, true, (29619/200000)⟩, ⟨169, true, (181671/1000000)⟩, ⟨126, true, (81687/500000)⟩, ⟨246, true, (105339/500000)⟩, ⟨149, true, (177777/1000000)⟩, ⟨359, true, (264529/1000000)⟩, ⟨347, true, (84379/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 15, [18, 33, 41, 25, 58, 9, 27], ⟨346, true, (121493/500000)⟩⟩, ⟨.polynomial 18, [42, 60, 54, 61, 55, 44, 48], ⟨167, true, (40849/200000)⟩⟩, ⟨.polynomial 62, [54, 9, 7, 61, 57, 18, 28], ⟨145, true, (40811/250000)⟩⟩, ⟨.polynomial 22, [15, 44, 65, 21, 41, 0, 52], ⟨356, true, (34783/200000)⟩⟩, ⟨.polynomial 84, [25, 57, 7, 60, 66, 58, 33], ⟨247, true, (168893/1000000)⟩⟩, ⟨.polynomial 24, [65, 58, 63, 61, 1, 59, 34], ⟨347, true, (182717/1000000)⟩⟩, ⟨.polynomial 64, [58, 0, 21, 62, 12, 60, 45], ⟨479, true, (114419/1000000)⟩⟩, ⟨.polynomial 65, [18, 43, 24, 69, 30, 21, 55], ⟨356, true, (35483/200000)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (35483/200000)⟩, ⟨479, true, (114419/1000000)⟩, ⟨347, true, (182717/1000000)⟩, ⟨247, true, (168893/1000000)⟩, ⟨356, true, (34783/200000)⟩, ⟨145, true, (40811/250000)⟩, ⟨167, true, (40849/200000)⟩, ⟨346, true, (121493/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 26, [19, 43, 71, 67, 31, 64, 54], ⟨257, true, (25543/200000)⟩⟩, ⟨.polynomial 66, [27, 44, 14, 68, 24, 65, 55], ⟨157, true, (81521/500000)⟩⟩, ⟨.polynomial 67, [51, 30, 13, 65, 10, 62, 59], ⟨569, true, (214243/1000000)⟩⟩, ⟨.polynomial 85, [33, 13, 66, 14, 31, 52, 59], ⟨156, true, (270637/1000000)⟩⟩, ⟨.polynomial 28, [36, 14, 54, 73, 78, 25, 61], ⟨69, true, (174853/1000000)⟩⟩, ⟨.polynomial 86, [3, 70, 29, 2, 72, 15, 52], ⟨679, true, (190307/1000000)⟩⟩, ⟨.polynomial 87, [14, 17, 55], ⟨124, true, (379267/500000)⟩⟩, ⟨.polynomial 69, [15, 63, 76], ⟨469, false, (285423/500000)⟩⟩]
def state24 : List Endpoint := [⟨469, false, (285423/500000)⟩, ⟨124, true, (379267/500000)⟩, ⟨679, true, (190307/1000000)⟩, ⟨69, true, (174853/1000000)⟩, ⟨156, true, (270637/1000000)⟩, ⟨569, true, (214243/1000000)⟩, ⟨157, true, (81521/500000)⟩, ⟨257, true, (25543/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨469, false, (285423/500000)⟩, ⟨124, true, (379267/500000)⟩, ⟨679, true, (190307/1000000)⟩, ⟨69, true, (174853/1000000)⟩, ⟨156, true, (270637/1000000)⟩, ⟨569, true, (214243/1000000)⟩, ⟨157, true, (81521/500000)⟩, ⟨257, true, (25543/200000)⟩, ⟨356, true, (35483/200000)⟩, ⟨479, true, (114419/1000000)⟩, ⟨347, true, (182717/1000000)⟩, ⟨247, true, (168893/1000000)⟩, ⟨145, true, (40811/250000)⟩, ⟨167, true, (40849/200000)⟩, ⟨346, true, (121493/500000)⟩, ⟨246, true, (212649/1000000)⟩, ⟨689, true, (29619/200000)⟩, ⟨169, true, (181671/1000000)⟩, ⟨126, true, (81687/500000)⟩, ⟨149, true, (177777/1000000)⟩, ⟨234, true, (27163/250000)⟩, ⟨239, true, (300829/1000000)⟩, ⟨237, true, (17369/125000)⟩, ⟨127, false, (76439/125000)⟩, ⟨157, false, (136237/500000)⟩, ⟨267, true, (115207/1000000)⟩, ⟨367, true, (35543/250000)⟩, ⟨146, true, (382511/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 27, 39, 41, 43, 44, 49, 50, 57, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 88, [43, 18, 4], ⟨125, true, (527011/1000000)⟩⟩, ⟨.polynomial 70, [8, 24, 25], ⟨125, false, (756271/1000000)⟩⟩, ⟨.polynomial 34, [45, 44, 7], ⟨259, true, (400243/1000000)⟩⟩, ⟨.polynomial 35, [21, 28, 16], ⟨127, true, (241413/500000)⟩⟩, ⟨.polynomial 36, [14, 45, 42], ⟨345, true, (368717/1000000)⟩⟩, ⟨.polynomial 89, [19, 45, 32], ⟨134, true, (718497/1000000)⟩⟩, ⟨.polynomial 90, [14, 46, 10], ⟨135, true, (135263/250000)⟩⟩, ⟨.polynomial 37, [47, 33, 20], ⟨137, true, (439417/1000000)⟩⟩]
def state25 : List Endpoint := [⟨137, true, (439417/1000000)⟩, ⟨135, true, (135263/250000)⟩, ⟨134, true, (718497/1000000)⟩, ⟨345, true, (368717/1000000)⟩, ⟨127, true, (241413/500000)⟩, ⟨259, true, (400243/1000000)⟩, ⟨125, false, (756271/1000000)⟩, ⟨125, true, (527011/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 38, [48, 47, 25], ⟨139, true, (367671/1000000)⟩⟩, ⟨.polynomial 39, [45, 44, 22], ⟨146, true, (78049/200000)⟩⟩, ⟨.polynomial 71, [45, 19, 12], ⟨469, true, (198863/500000)⟩⟩, ⟨.polynomial 44, [23], ⟨134, false, (209189/250000)⟩⟩, ⟨.polynomial 45, [7], ⟨135, false, (631283/1000000)⟩⟩, ⟨.polynomial 45, [6], ⟨345, false, (114737/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [46, 30, 17, 59, 61, 58, 35], ⟨236, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [46, 5, 33, 30, 46], ⟨126, false, (273601/1000000)⟩⟩]
def state26 : List Endpoint := [⟨126, false, (273601/1000000)⟩, ⟨236, true, (115051/1000000)⟩, ⟨345, false, (114737/250000)⟩, ⟨135, false, (631283/1000000)⟩, ⟨134, false, (209189/250000)⟩, ⟨469, true, (198863/500000)⟩, ⟨146, true, (78049/200000)⟩, ⟨139, true, (367671/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [47, 6, 34, 31, 13, 53, 50], ⟨569, true, (45959/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 53, 13, 28, 14, 54, 51], ⟨579, true, (125599/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [16, 22, 36, 61, 40, 59, 10], ⟨367, true, (152043/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [42, 32, 44, 37, 39, 13, 29], ⟨346, true, (60833/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [6, 58, 61, 30, 5, 35, 63], ⟨267, true, (121713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [7, 59, 62, 31, 12, 40, 55], ⟨179, true, (165837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [8, 60, 63, 32, 61, 11, 5], ⟨679, true, (209209/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [11, 13, 63, 3, 43, 54], ⟨246, false, (319627/1000000)⟩⟩]
def state27 : List Endpoint := [⟨246, false, (319627/1000000)⟩, ⟨679, true, (209209/1000000)⟩, ⟨179, true, (165837/1000000)⟩, ⟨267, true, (121713/1000000)⟩, ⟨346, true, (60833/250000)⟩, ⟨367, true, (152043/1000000)⟩, ⟨579, true, (125599/1000000)⟩, ⟨569, true, (45959/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [12, 14, 64, 4, 12], ⟨346, false, (353511/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [13, 15, 65, 5, 20, 12], ⟨356, false, (225723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [14, 16, 66, 6, 17, 45], ⟨169, true, (2988/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [14, 31, 67, 35, 22, 21], ⟨346, true, (64061/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 32, 68, 36, 16, 40], ⟨146, false, (454277/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [16, 33, 69, 37, 16], ⟨156, false, (90217/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [58, 3, 69, 70, 71, 36, 12], ⟨567, true, (53417/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 44, 66, 67, 32, 46], ⟨247, true, (198821/1000000)⟩⟩]
def state28 : List Endpoint := [⟨247, true, (198821/1000000)⟩, ⟨567, true, (53417/500000)⟩, ⟨156, false, (90217/250000)⟩, ⟨146, false, (454277/1000000)⟩, ⟨346, true, (64061/250000)⟩, ⟨169, true, (2988/15625)⟩, ⟨356, false, (225723/1000000)⟩, ⟨346, false, (353511/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨247, true, (198821/1000000)⟩, ⟨567, true, (53417/500000)⟩, ⟨156, false, (90217/250000)⟩, ⟨146, false, (454277/1000000)⟩, ⟨346, true, (64061/250000)⟩, ⟨169, true, (2988/15625)⟩, ⟨356, false, (225723/1000000)⟩, ⟨346, false, (353511/1000000)⟩, ⟨246, false, (319627/1000000)⟩, ⟨679, true, (209209/1000000)⟩, ⟨179, true, (165837/1000000)⟩, ⟨267, true, (121713/1000000)⟩, ⟨367, true, (152043/1000000)⟩, ⟨579, true, (125599/1000000)⟩, ⟨569, true, (45959/200000)⟩, ⟨126, false, (273601/1000000)⟩, ⟨236, true, (115051/1000000)⟩, ⟨135, false, (631283/1000000)⟩, ⟨469, true, (198863/500000)⟩, ⟨146, true, (78049/200000)⟩, ⟨139, true, (367671/1000000)⟩, ⟨135, true, (135263/250000)⟩, ⟨134, true, (718497/1000000)⟩, ⟨127, true, (241413/500000)⟩, ⟨125, true, (527011/1000000)⟩, ⟨469, false, (285423/500000)⟩, ⟨356, true, (35483/200000)⟩, ⟨167, true, (40849/200000)⟩, ⟨126, true, (81687/500000)⟩, ⟨149, true, (177777/1000000)⟩, ⟨234, true, (27163/250000)⟩, ⟨239, true, (300829/1000000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 26, 28, 31, 32, 40, 45, 50, 51, 52, 53, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [3, 27, 37, 38, 34, 15], ⟨127, false, (573633/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [4, 28, 38, 39, 23, 5], ⟨347, true, (199549/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,6, false⟩, [5, 29, 39, 40, 9, 44], ⟨367, false, (18973/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, false⟩, [6, 30, 40, 41, 35, 23, 44], ⟨379, false, (78989/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [7, 31, 41, 42, 33, 22], ⟨479, true, (117817/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [8, 32, 42, 43, 8], ⟨167, false, (268277/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [31, 15, 1, 43, 36, 22, 37], ⟨237, true, (141281/1000000)⟩⟩, ⟨.polynomial 0, [7, 30, 45], ⟨124, true, (774647/1000000)⟩⟩]
def state29 : List Endpoint := [⟨124, true, (774647/1000000)⟩, ⟨237, true, (141281/1000000)⟩, ⟨167, false, (268277/1000000)⟩, ⟨479, true, (117817/1000000)⟩, ⟨379, false, (78989/200000)⟩, ⟨367, false, (18973/100000)⟩, ⟨347, true, (199549/1000000)⟩, ⟨127, false, (573633/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [53, 52, 22], ⟨259, true, (83159/200000)⟩⟩, ⟨.polynomial 91, [37, 20, 36], ⟨127, true, (122333/250000)⟩⟩, ⟨.polynomial 92, [21, 54, 19], ⟨279, true, (211961/500000)⟩⟩, ⟨.polynomial 1, [9, 54, 51], ⟨345, true, (385549/1000000)⟩⟩, ⟨.polynomial 78, [16, 54, 31], ⟨134, true, (739489/1000000)⟩⟩, ⟨.polynomial 53, [55, 25, 40], ⟨137, true, (56161/125000)⟩⟩, ⟨.polynomial 54, [56, 55, 19], ⟨139, true, (23577/62500)⟩⟩, ⟨.polynomial 55, [55, 52, 16], ⟨456, true, (146417/500000)⟩⟩]
def state30 : List Endpoint := [⟨456, true, (146417/500000)⟩, ⟨139, true, (23577/62500)⟩, ⟨137, true, (56161/125000)⟩, ⟨134, true, (739489/1000000)⟩, ⟨345, true, (385549/1000000)⟩, ⟨279, true, (211961/500000)⟩, ⟨127, true, (122333/250000)⟩, ⟨259, true, (83159/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 2, [63, 8, 62, 46, 51], ⟨123, true, (119053/1000000)⟩⟩, ⟨.polynomial 79, [5, 59, 4, 43, 34], ⟨346, true, (264623/1000000)⟩⟩, ⟨.polynomial 93, [35, 14, 61, 3, 4], ⟨359, false, (476843/1000000)⟩⟩, ⟨.polynomial 10, [7, 55, 40, 58, 0], ⟨145, true, (180717/1000000)⟩⟩, ⟨.polynomial 60, [36, 4, 65, 2, 26], ⟨246, true, (64571/250000)⟩⟩, ⟨.polynomial 61, [37, 40, 0, 63, 28], ⟨126, true, (97477/500000)⟩⟩, ⟨.polynomial 94, [67, 41, 0, 6, 30], ⟨156, true, (292159/1000000)⟩⟩, ⟨.polynomial 95, [65, 37, 64, 0, 29], ⟨169, true, (215049/1000000)⟩⟩]
def state31 : List Endpoint := [⟨169, true, (215049/1000000)⟩, ⟨156, true, (292159/1000000)⟩, ⟨126, true, (97477/500000)⟩, ⟨246, true, (64571/250000)⟩, ⟨145, true, (180717/1000000)⟩, ⟨359, false, (476843/1000000)⟩, ⟨346, true, (264623/1000000)⟩, ⟨123, true, (119053/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨169, true, (215049/1000000)⟩, ⟨126, true, (97477/500000)⟩, ⟨145, true, (180717/1000000)⟩, ⟨123, true, (119053/1000000)⟩, ⟨456, true, (146417/500000)⟩, ⟨139, true, (23577/62500)⟩, ⟨137, true, (56161/125000)⟩, ⟨134, true, (739489/1000000)⟩, ⟨345, true, (385549/1000000)⟩, ⟨279, true, (211961/500000)⟩, ⟨127, true, (122333/250000)⟩, ⟨259, true, (83159/200000)⟩, ⟨237, true, (141281/1000000)⟩, ⟨167, false, (268277/1000000)⟩, ⟨379, false, (78989/200000)⟩, ⟨367, false, (18973/100000)⟩, ⟨127, false, (573633/1000000)⟩, ⟨567, true, (53417/500000)⟩, ⟨156, false, (90217/250000)⟩, ⟨179, true, (165837/1000000)⟩, ⟨267, true, (121713/1000000)⟩, ⟨367, true, (152043/1000000)⟩, ⟨579, true, (125599/1000000)⟩, ⟨236, true, (115051/1000000)⟩, ⟨135, false, (631283/1000000)⟩, ⟨146, true, (78049/200000)⟩, ⟨125, true, (527011/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 2, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 25, 26, 34, 35, 36, 37, 40, 41, 43, 48, 57, 61, 62, 63, 65, 66, 67, 69] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 96, [12, 22, 9, 33, 14], ⟨257, true, (144753/1000000)⟩⟩, ⟨.polynomial 97, [11, 29, 21, 30, 14], ⟨247, true, (105911/500000)⟩⟩, ⟨.polynomial 98, [8, 30, 23, 31, 15], ⟨347, true, (41691/200000)⟩⟩, ⟨.polynomial 99, [36, 22, 9, 25, 17], ⟨157, true, (181931/1000000)⟩⟩, ⟨.polynomial 100, [33, 21, 32, 0, 17], ⟨457, true, (50051/500000)⟩⟩, ⟨.polynomial 101, [30, 4, 33, 31, 34, 39, 18], ⟨245, true, (425493/1000000)⟩⟩, ⟨.polynomial 83, [14, 7, 8, 29, 13, 40, 30], ⟨246, true, (130471/500000)⟩⟩, ⟨.polynomial 102, [3, 30, 13, 41, 40, 8, 31], ⟨267, true, (25613/200000)⟩⟩]
def state32 : List Endpoint := [⟨267, true, (25613/200000)⟩, ⟨246, true, (130471/500000)⟩, ⟨245, true, (425493/1000000)⟩, ⟨457, true, (50051/500000)⟩, ⟨157, true, (181931/1000000)⟩, ⟨347, true, (41691/200000)⟩, ⟨247, true, (105911/500000)⟩, ⟨257, true, (144753/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 15, [15, 0, 33, 20, 40, 6, 24], ⟨346, true, (73887/250000)⟩⟩, ⟨.polynomial 103, [3, 14, 39, 12, 20, 16, 36], ⟨135, true, (1708/3125)⟩⟩, ⟨.polynomial 104, [4, 41, 40, 33, 21, 1, 37], ⟨356, true, (197557/1000000)⟩⟩, ⟨.polynomial 105, [15, 23, 45, 8, 4, 44, 26], ⟨245, true, (448141/1000000)⟩⟩, ⟨.polynomial 24, [2, 40, 44, 7, 1, 41, 30], ⟨347, true, (43513/200000)⟩⟩, ⟨.polynomial 85, [1, 13, 43, 14, 24, 38, 40], ⟨156, true, (315763/1000000)⟩⟩, ⟨.polynomial 36, [1, 47, 9], ⟨345, true, (410667/1000000)⟩⟩, ⟨.polynomial 90, [4, 47, 1], ⟨135, true, (7579/12500)⟩⟩]
def state33 : List Endpoint := [⟨135, true, (7579/12500)⟩, ⟨345, true, (410667/1000000)⟩, ⟨156, true, (315763/1000000)⟩, ⟨347, true, (43513/200000)⟩, ⟨245, true, (448141/1000000)⟩, ⟨356, true, (197557/1000000)⟩, ⟨135, true, (1708/3125)⟩, ⟨346, true, (73887/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨135, true, (7579/12500)⟩, ⟨345, true, (410667/1000000)⟩]
theorem retainChecked34 : references state33 [0, 1] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [1], ⟨135, false, (589333/1000000)⟩⟩]
def state34 : List Endpoint := [⟨135, false, (589333/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAEP hAPR hBFP hBPS hCFQ hCPS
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  exact false_of_endpoints (index := areaIndex (3,5,1))
    (l := 1) (u := 0) (low := (7579/12500)) (high := (589333/1000000))
    hstate34 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRppmmp.bounds_hold p hc  hEHP hEHQ hAEP hAPR hBFP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAEP hAPR hBFP hBPS hCFQ hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rppmmppmm
