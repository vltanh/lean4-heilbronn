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

/-! The scalar contradiction of the AB/EF route Rppmmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rppmmppmp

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

def facts : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) true] ++ base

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
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf12 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,9,2) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,9,3) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb15 := (Bracket.fact (7,9,4) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (0,4,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,8⟩) ht16
      (by decide : Plucker.infer ⟨0,2,4,7,8⟩ tb16 = some (Bracket.fact (0,7,8) false))
  let tb17 := (Bracket.fact (0,7,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨458, false, (25161187/62750000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (34954091/62750000)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (6574851793/7875125000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨34, true, (128193024993/392187500000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (25161187/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((25161187/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,3,4) true (6574851793/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((6574851793/7875125000))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1614241919/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1614241919/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (1,[356, 24]), (-1,[256, 34]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 3 4 6 9
def clause : Clause := [[(1,[346, 259]), (-1,[469, 235]), (-1,[369, 245]), (-1,[349, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [[(-1,[467, 359]), (1,[679, 345]), (-1,[479, 356]), (-1,[469, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(-1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (-1,[456, 239]), (-1,[256, 349]), (1,[246, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 2 4 1 6
def clause : Clause := [[(-1,[124, 369]), (-1,[146, 239]), (1,[126, 349]), (-1,[246, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (1,[356, 124]), (-1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [[(-1,[135, 467]), (1,[156, 347]), (-1,[136, 457]), (-1,[356, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 7 3 5 6 9
def clause : Clause := [[(-1,[356, 479]), (1,[569, 347]), (-1,[369, 457]), (-1,[359, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (5,6,2,3,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (5,6,2,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [[(-1,[234, 256]), (1,[235, 246]), (-1,[236, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 3 2 4 1 9
def clause : Clause := [[(1,[124, 39]), (-1,[149, 23]), (-1,[129, 34]), (-1,[249, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 9 0 4 5 6
def clause : Clause := [[(-1,[45, 369]), (-1,[456, 39]), (1,[56, 349]), (-1,[46, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 7 2 5 1 6
def clause : Clause := [[(-1,[125, 467]), (1,[156, 247]), (-1,[126, 457]), (-1,[256, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 1 6 3 4 5 9
def clause : Clause := [[(-1,[345, 169]), (-1,[459, 136]), (-1,[359, 146]), (1,[349, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(-1,[236, 456]), (1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(1,[246, 156]), (-1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 7 3 4 1 6
def clause : Clause := [[(-1,[134, 267]), (-1,[146, 237]), (-1,[136, 247]), (1,[346, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(-1,[146, 359]), (-1,[169, 345]), (1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (-1,[256, 134]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 5 9 3 4 1 6
def clause : Clause := [[(1,[134, 569]), (-1,[146, 359]), (-1,[136, 459]), (-1,[346, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,7,9) 6
def clause : Clause := [[(1,[379]), (-1,[367]), (-1,[679]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,5,1,6,9⟩
def clause : Clause := [[(1,[145, 469]), (-1,[456, 149]), (-1,[459, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(-1,[236, 469]), (-1,[246, 369]), (1,[269, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (-1,[126, 369]), (1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(-1,[236, 679]), (-1,[267, 369]), (1,[269, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(1,[246, 167]), (-1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(1,[246, 679]), (-1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(-1,[356, 167]), (-1,[136, 567]), (1,[367, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,2,3,6,9⟩
def clause : Clause := [[(-1,[237, 679]), (-1,[267, 379]), (1,[279, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(1,[247, 679]), (-1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(1,[347, 167]), (-1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [[(1,[347, 679]), (-1,[367, 479]), (-1,[379, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(1,[457, 679]), (-1,[467, 579]), (-1,[479, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 4 3 5 6 7
def clause : Clause := [[(-1,[356, 247]), (-1,[567, 234]), (1,[367, 245]), (-1,[357, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 5 3 4 1 6
def clause : Clause := [[(-1,[134, 256]), (-1,[146, 235]), (-1,[136, 245]), (1,[346, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 2 1 3 4 5 7
def clause : Clause := [[(1,[345, 127]), (-1,[457, 123]), (-1,[357, 124]), (-1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 2 6 3 4 5 7
def clause : Clause := [[(1,[345, 267]), (-1,[457, 236]), (-1,[357, 246]), (-1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,3,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.1
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.2
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 38, 32], ⟨347, false, (297443/1000000)⟩⟩, ⟨.polynomial 1, [69, 49, 67, 54, 20], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [70, 49, 66, 55, 21], ⟨239, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [70, 48, 69, 50, 13], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [53, 47, 51, 50, 11], ⟨246, true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [73, 42, 67, 55, 20], ⟨235, true, (101243/1000000)⟩⟩, ⟨.polynomial 6, [4, 47, 56, 48, 8], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 7, [70, 36, 65, 49, 6], ⟨14, true, (319189/1000000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (319189/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (101243/1000000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨347, false, (297443/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [71, 37, 66, 50, 21], ⟨347, true, (25217/200000)⟩⟩, ⟨.polynomial 8, [71, 41, 69, 47, 15], ⟨57, true, (38109/250000)⟩⟩, ⟨.polynomial 9, [76, 52, 2, 8, 20], ⟨13, true, (14033/125000)⟩⟩, ⟨.polynomial 10, [77, 39, 67, 59, 24], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [1, 40, 68, 54, 25], ⟨139, true, (4979/50000)⟩⟩, ⟨.polynomial 12, [53, 36, 0, 44, 16], ⟨149, true, (98013/1000000)⟩⟩, ⟨.polynomial 13, [8, 73, 60, 77, 66, 74, 33], ⟨356, true, (47653/500000)⟩⟩, ⟨.polynomial 14, [35, 8, 50, 63, 2, 10, 24], ⟨136, true, (98731/1000000)⟩⟩]
def state1 : List Endpoint := [⟨136, true, (98731/1000000)⟩, ⟨356, true, (47653/500000)⟩, ⟨149, true, (98013/1000000)⟩, ⟨139, true, (4979/50000)⟩, ⟨129, true, (243/2500)⟩, ⟨13, true, (14033/125000)⟩, ⟨57, true, (38109/250000)⟩, ⟨347, true, (25217/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [42, 10, 51, 65, 56, 62, 23], ⟨346, true, (78843/500000)⟩⟩, ⟨.polynomial 16, [9, 55, 46, 79, 75, 56, 23], ⟨17, true, (259537/1000000)⟩⟩, ⟨.polynomial 17, [48, 56, 45, 57, 47, 3, 24], ⟨167, true, (1371/8000)⟩⟩, ⟨.polynomial 18, [46, 55, 43, 4, 45, 57, 25], ⟨679, true, (31419/250000)⟩⟩, ⟨.polynomial 19, [80, 4, 53, 9, 79, 59, 25], ⟨56, true, (121971/1000000)⟩⟩, ⟨.polynomial 20, [69, 56, 7, 73, 9, 4, 30], ⟨136, true, (50761/500000)⟩⟩, ⟨.polynomial 21, [71, 57, 55, 19, 68, 62, 25], ⟨246, true, (6379/40000)⟩⟩, ⟨.polynomial 22, [71, 58, 53, 20, 0, 10, 27], ⟨126, true, (33199/250000)⟩⟩]
def state2 : List Endpoint := [⟨126, true, (33199/250000)⟩, ⟨246, true, (6379/40000)⟩, ⟨136, true, (50761/500000)⟩, ⟨56, true, (121971/1000000)⟩, ⟨679, true, (31419/250000)⟩, ⟨167, true, (1371/8000)⟩, ⟨17, true, (259537/1000000)⟩, ⟨346, true, (78843/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [18, 54, 70, 66, 76, 58, 34], ⟨356, true, (14871/125000)⟩⟩, ⟨.polynomial 24, [64, 52, 3, 57, 0, 54, 24], ⟨156, true, (14403/62500)⟩⟩, ⟨.polynomial 25, [1, 50, 61, 58, 62, 53, 25], ⟨569, true, (38377/250000)⟩⟩, ⟨.polynomial 26, [20, 1, 69, 73, 25, 60, 37], ⟨356, true, (135753/1000000)⟩⟩, ⟨.polynomial 27, [21, 49, 75, 66, 25, 60, 32], ⟨257, true, (50959/500000)⟩⟩, ⟨.polynomial 28, [22, 10, 71, 73, 27, 56, 39], ⟨367, true, (4239/40000)⟩⟩, ⟨.polynomial 29, [23, 50, 78, 65, 28, 56, 35], ⟨269, true, (59421/500000)⟩⟩, ⟨.polynomial 30, [96, 10, 77], ⟨25, true, (307971/1000000)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (307971/1000000)⟩, ⟨269, true, (59421/500000)⟩, ⟨367, true, (4239/40000)⟩, ⟨257, true, (50959/500000)⟩, ⟨356, true, (135753/1000000)⟩, ⟨569, true, (38377/250000)⟩, ⟨156, true, (14403/62500)⟩, ⟨356, true, (14871/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [93, 91, 15], ⟨34, true, (171843/500000)⟩⟩, ⟨.polynomial 32, [94, 88, 3], ⟨37, true, (11679/40000)⟩⟩, ⟨.polynomial 33, [92, 24, 66], ⟨45, true, (84609/250000)⟩⟩, ⟨.polynomial 34, [93, 17, 64], ⟨14, true, (445537/1000000)⟩⟩, ⟨.polynomial 35, [82, 5, 9], ⟨259, true, (7307/20000)⟩⟩, ⟨.polynomial 36, [28, 75, 69], ⟨345, true, (62417/200000)⟩⟩, ⟨.polynomial 37, [10, 73, 11], ⟨359, true, (382261/1000000)⟩⟩, ⟨.polynomial 38, [17, 9, 20], ⟨137, true, (47359/125000)⟩⟩]
def state4 : List Endpoint := [⟨137, true, (47359/125000)⟩, ⟨359, true, (382261/1000000)⟩, ⟨345, true, (62417/200000)⟩, ⟨259, true, (7307/20000)⟩, ⟨14, true, (445537/1000000)⟩, ⟨45, true, (84609/250000)⟩, ⟨37, true, (11679/40000)⟩, ⟨34, true, (171843/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨137, true, (47359/125000)⟩, ⟨359, true, (382261/1000000)⟩, ⟨345, true, (62417/200000)⟩, ⟨259, true, (7307/20000)⟩, ⟨14, true, (445537/1000000)⟩, ⟨45, true, (84609/250000)⟩, ⟨37, true, (11679/40000)⟩, ⟨34, true, (171843/500000)⟩, ⟨25, true, (307971/1000000)⟩, ⟨269, true, (59421/500000)⟩, ⟨257, true, (50959/500000)⟩, ⟨156, true, (14403/62500)⟩, ⟨126, true, (33199/250000)⟩, ⟨246, true, (6379/40000)⟩, ⟨136, true, (50761/500000)⟩, ⟨56, true, (121971/1000000)⟩, ⟨679, true, (31419/250000)⟩, ⟨167, true, (1371/8000)⟩, ⟨17, true, (259537/1000000)⟩, ⟨149, true, (98013/1000000)⟩, ⟨139, true, (4979/50000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨347, false, (297443/1000000)⟩, ⟨458, false, (25161187/62750000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (6574851793/7875125000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 33, 36, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 62, 63, 64, 65, 67, 69, 71, 72, 73, 74, 75, 78, 79, 80, 81, 82, 86, 87, 88, 90, 91, 94, 95, 96, 97, 98, 99, 101, 102, 105, 106, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [48, 47, 17], ⟨146, true, (2859/8000)⟩⟩, ⟨.polynomial 40, [48, 46, 17], ⟨469, true, (77919/250000)⟩⟩, ⟨.polynomial 41, [6, 40], ⟨15, true, (9609/62500)⟩⟩, ⟨.polynomial 42, [54, 33], ⟨356, true, (9197/62500)⟩⟩, ⟨.polynomial 43, [55, 29], ⟨568, true, (169643/1000000)⟩⟩, ⟨.polynomial 44, [27], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 45, [3], ⟨13, true, (9609/62500)⟩⟩, ⟨.polynomial 46, [65], ⟨145, false, (153/500)⟩⟩]
def state5 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨13, true, (9609/62500)⟩, ⟨123, true, (21567/200000)⟩, ⟨568, true, (169643/1000000)⟩, ⟨356, true, (9197/62500)⟩, ⟨15, true, (9609/62500)⟩, ⟨469, true, (77919/250000)⟩, ⟨146, true, (2859/8000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [10], ⟨135, false, (137583/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [50, 68, 24, 81, 16, 31, 11], ⟨346, true, (10447/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [51, 69, 25, 82, 16, 73, 64], ⟨367, true, (59909/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [51, 1, 80, 81, 77, 31, 30], ⟨169, true, (94291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [51, 1, 77, 82, 79, 69, 58], ⟨468, true, (31363/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [50, 61, 31, 81, 87, 35, 7], ⟨237, true, (19989/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [51, 62, 32, 82, 21, 72], ⟨347, true, (64081/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 2, 79, 84, 89, 37, 77], ⟨236, true, (5927/62500)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (5927/62500)⟩, ⟨347, true, (64081/500000)⟩, ⟨237, true, (19989/200000)⟩, ⟨468, true, (31363/250000)⟩, ⟨169, true, (94291/1000000)⟩, ⟨367, true, (59909/500000)⟩, ⟨346, true, (10447/62500)⟩, ⟨135, false, (137583/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [50, 15, 28, 29, 49, 37], ⟨269, false, (341959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [51, 16, 29, 30, 20, 66, 61], ⟨569, true, (40809/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [50, 29, 30, 77, 4, 72, 18], ⟨367, true, (63291/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [50, 1, 28, 78, 41, 21, 75], ⟨346, true, (212467/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [50, 70, 74, 5, 91, 25], ⟨57, true, (16387/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [51, 71, 75, 6, 5, 34, 80], ⟨267, true, (5307/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [51, 21, 36, 2, 23, 71, 66], ⟨569, true, (210941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [52, 71, 23, 8, 24, 72, 67], ⟨579, true, (123691/1000000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (123691/1000000)⟩, ⟨569, true, (210941/1000000)⟩, ⟨267, true, (5307/50000)⟩, ⟨57, true, (16387/100000)⟩, ⟨346, true, (212467/1000000)⟩, ⟨367, true, (63291/500000)⟩, ⟨569, true, (40809/200000)⟩, ⟨269, false, (341959/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨579, true, (123691/1000000)⟩, ⟨569, true, (210941/1000000)⟩, ⟨267, true, (5307/50000)⟩, ⟨57, true, (16387/100000)⟩, ⟨346, true, (212467/1000000)⟩, ⟨367, true, (63291/500000)⟩, ⟨269, false, (341959/1000000)⟩, ⟨236, true, (5927/62500)⟩, ⟨169, true, (94291/1000000)⟩, ⟨135, false, (137583/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (9609/62500)⟩, ⟨123, true, (21567/200000)⟩, ⟨568, true, (169643/1000000)⟩, ⟨356, true, (9197/62500)⟩, ⟨469, true, (77919/250000)⟩, ⟨146, true, (2859/8000)⟩, ⟨14, true, (445537/1000000)⟩, ⟨25, true, (307971/1000000)⟩, ⟨257, true, (50959/500000)⟩, ⟨156, true, (14403/62500)⟩, ⟨246, true, (6379/40000)⟩, ⟨167, true, (1371/8000)⟩, ⟨149, true, (98013/1000000)⟩, ⟨139, true, (4979/50000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨347, false, (297443/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 12, 15, 16, 17, 18, 19, 20, 22, 23, 28, 32, 34, 35, 37, 41, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 57, 58, 59, 61, 62, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 93, 95, 97, 98] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [31, 15, 49, 4, 12, 57, 25], ⟨126, true, (33639/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [32, 16, 50, 5, 55, 25], ⟨136, true, (25861/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [33, 17, 51, 6, 34, 25], ⟨146, false, (26409/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [34, 18, 52, 7, 34], ⟨469, false, (522993/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [13, 24, 2, 18, 70, 22, 69], ⟨26, true, (5013/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [14, 25, 3, 19, 69, 16], ⟨36, true, (11009/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 26, 4, 20, 39, 16], ⟨456, false, (372789/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [16, 27, 5, 21, 16], ⟨156, false, (437319/1000000)⟩⟩]
def state8 : List Endpoint := [⟨156, false, (437319/1000000)⟩, ⟨456, false, (372789/1000000)⟩, ⟨36, true, (11009/100000)⟩, ⟨26, true, (5013/40000)⟩, ⟨469, false, (522993/1000000)⟩, ⟨146, false, (26409/50000)⟩, ⟨136, true, (25861/250000)⟩, ⟨126, true, (33639/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 5,1, true⟩, [1, 48, 51, 54, 18, 0], ⟨157, false, (295461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 6,9, true⟩, [2, 49, 52, 55, 24, 10], ⟨679, true, (130377/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 32, 53, 54, 36, 22, 17], ⟨237, true, (5067/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [8, 33, 54, 55, 45, 36, 17], ⟨279, false, (610931/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, false⟩, [8, 2, 54, 55, 33, 68], ⟨247, true, (151767/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,4, false⟩, [9, 3, 55, 56, 17, 65], ⟨347, true, (16119/100000)⟩⟩, ⟨.polynomial 48, [9, 74, 16], ⟨27, true, (64893/200000)⟩⟩, ⟨.polynomial 49, [9, 78, 19], ⟨34, true, (415557/1000000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (415557/1000000)⟩, ⟨27, true, (64893/200000)⟩, ⟨347, true, (16119/100000)⟩, ⟨247, true, (151767/1000000)⟩, ⟨279, false, (610931/1000000)⟩, ⟨237, true, (5067/50000)⟩, ⟨679, true, (130377/1000000)⟩, ⟨157, false, (295461/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [78, 19, 62], ⟨45, true, (34987/100000)⟩⟩, ⟨.polynomial 51, [4, 36, 63], ⟨245, true, (69337/200000)⟩⟩, ⟨.polynomial 52, [53, 17, 34], ⟨246, false, (14037/40000)⟩⟩, ⟨.polynomial 53, [74, 18, 39], ⟨125, true, (491643/1000000)⟩⟩, ⟨.polynomial 0, [6, 70, 66], ⟨345, true, (34719/100000)⟩⟩, ⟨.polynomial 54, [35, 70, 22], ⟨359, true, (451093/1000000)⟩⟩, ⟨.polynomial 55, [65, 64, 12], ⟨469, true, (316377/1000000)⟩⟩, ⟨.polynomial 2, [89, 79, 50, 49, 62], ⟨239, true, (109673/1000000)⟩⟩]
def state10 : List Endpoint := [⟨239, true, (109673/1000000)⟩, ⟨469, true, (316377/1000000)⟩, ⟨359, true, (451093/1000000)⟩, ⟨345, true, (34719/100000)⟩, ⟨125, true, (491643/1000000)⟩, ⟨246, false, (14037/40000)⟩, ⟨245, true, (69337/200000)⟩, ⟨45, true, (34987/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [50, 79, 31, 6, 5], ⟨235, true, (122263/1000000)⟩⟩, ⟨.polynomial 57, [83, 77, 1, 78, 54], ⟨234, true, (108321/1000000)⟩⟩, ⟨.polynomial 8, [90, 72, 9, 76, 59], ⟨57, true, (166069/1000000)⟩⟩, ⟨.polynomial 10, [92, 50, 88, 84, 64], ⟨129, true, (97819/1000000)⟩⟩, ⟨.polynomial 11, [39, 51, 89, 82, 65], ⟨139, true, (52863/500000)⟩⟩, ⟨.polynomial 58, [83, 70, 0, 77, 38], ⟨149, true, (28201/250000)⟩⟩, ⟨.polynomial 59, [0, 96, 2, 14, 86, 41, 65], ⟨39, true, (180079/1000000)⟩⟩, ⟨.polynomial 60, [10, 30, 79, 38, 85, 86, 40], ⟨246, true, (24467/125000)⟩⟩]
def state11 : List Endpoint := [⟨246, true, (24467/125000)⟩, ⟨39, true, (180079/1000000)⟩, ⟨149, true, (28201/250000)⟩, ⟨139, true, (52863/500000)⟩, ⟨129, true, (97819/1000000)⟩, ⟨57, true, (166069/1000000)⟩, ⟨234, true, (108321/1000000)⟩, ⟨235, true, (122263/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [49, 82, 76, 96, 94, 83, 65], ⟨17, true, (283843/1000000)⟩⟩, ⟨.polynomial 17, [49, 83, 76, 84, 77, 47, 66], ⟨167, true, (98213/500000)⟩⟩, ⟨.polynomial 18, [77, 12, 76, 48, 11, 84, 67], ⟨679, true, (87973/500000)⟩⟩, ⟨.polynomial 20, [92, 84, 5, 42, 7, 39, 69], ⟨136, true, (109553/1000000)⟩⟩, ⟨.polynomial 61, [19, 85, 83, 5, 99, 14, 67], ⟨56, true, (75279/500000)⟩⟩, ⟨.polynomial 62, [17, 80, 36, 83, 92, 81, 29], ⟨247, true, (80049/500000)⟩⟩, ⟨.polynomial 24, [89, 81, 2, 84, 52, 82, 30], ⟨347, true, (164441/1000000)⟩⟩, ⟨.polynomial 63, [80, 0, 10, 85, 17, 83, 48], ⟨479, true, (97507/1000000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (97507/1000000)⟩, ⟨347, true, (164441/1000000)⟩, ⟨247, true, (80049/500000)⟩, ⟨56, true, (75279/500000)⟩, ⟨136, true, (109553/1000000)⟩, ⟨679, true, (87973/500000)⟩, ⟨167, true, (98213/500000)⟩, ⟨17, true, (283843/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨479, true, (97507/1000000)⟩, ⟨347, true, (164441/1000000)⟩, ⟨247, true, (80049/500000)⟩, ⟨56, true, (75279/500000)⟩, ⟨136, true, (109553/1000000)⟩, ⟨679, true, (87973/500000)⟩, ⟨167, true, (98213/500000)⟩, ⟨17, true, (283843/1000000)⟩, ⟨246, true, (24467/125000)⟩, ⟨149, true, (28201/250000)⟩, ⟨139, true, (52863/500000)⟩, ⟨129, true, (97819/1000000)⟩, ⟨57, true, (166069/1000000)⟩, ⟨234, true, (108321/1000000)⟩, ⟨235, true, (122263/1000000)⟩, ⟨239, true, (109673/1000000)⟩, ⟨359, true, (451093/1000000)⟩, ⟨345, true, (34719/100000)⟩, ⟨27, true, (64893/200000)⟩, ⟨279, false, (610931/1000000)⟩, ⟨237, true, (5067/50000)⟩, ⟨157, false, (295461/1000000)⟩, ⟨26, true, (5013/40000)⟩, ⟨126, true, (33639/200000)⟩, ⟨579, true, (123691/1000000)⟩, ⟨267, true, (5307/50000)⟩, ⟨367, true, (63291/500000)⟩, ⟨169, true, (94291/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨568, true, (169643/1000000)⟩, ⟨356, true, (9197/62500)⟩, ⟨146, true, (2859/8000)⟩, ⟨347, false, (297443/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 25, 28, 29, 31, 35, 39, 40, 42, 45, 48, 50, 53, 54, 56, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [30, 0, 49, 47, 16, 44, 32], ⟨569, true, (218357/1000000)⟩⟩, ⟨.polynomial 27, [14, 25, 57, 51, 16, 48, 35], ⟨257, true, (10639/100000)⟩⟩, ⟨.polynomial 64, [19, 29, 48, 6, 18, 33, 36], ⟨156, true, (123201/500000)⟩⟩, ⟨.polynomial 33, [63, 15, 50], ⟨45, true, (352069/1000000)⟩⟩, ⟨.polynomial 34, [64, 11, 49], ⟨14, true, (469843/1000000)⟩⟩, ⟨.polynomial 65, [13, 28, 36], ⟨124, true, (360653/500000)⟩⟩, ⟨.polynomial 65, [43, 14, 29], ⟨146, false, (128141/250000)⟩⟩, ⟨.polynomial 66, [44, 9, 52], ⟨127, false, (623397/1000000)⟩⟩]
def state13 : List Endpoint := [⟨127, false, (623397/1000000)⟩, ⟨146, false, (128141/250000)⟩, ⟨124, true, (360653/500000)⟩, ⟨14, true, (469843/1000000)⟩, ⟨45, true, (352069/1000000)⟩, ⟨156, true, (123201/500000)⟩, ⟨257, true, (10639/100000)⟩, ⟨569, true, (218357/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [63, 31, 5], ⟨125, true, (507597/1000000)⟩⟩, ⟨.polynomial 68, [7, 1, 30], ⟨125, false, (203117/250000)⟩⟩, ⟨.polynomial 69, [33, 35, 16], ⟨127, true, (470761/1000000)⟩⟩, ⟨.polynomial 36, [12, 61, 58], ⟨345, true, (350441/1000000)⟩⟩, ⟨.polynomial 37, [42, 61, 11], ⟨359, true, (458509/1000000)⟩⟩, ⟨.polynomial 38, [17, 39, 19], ⟨137, true, (432561/1000000)⟩⟩, ⟨.polynomial 39, [59, 58, 20], ⟨146, true, (191213/500000)⟩⟩, ⟨.polynomial 40, [59, 15, 20], ⟨469, true, (366453/1000000)⟩⟩]
def state14 : List Endpoint := [⟨469, true, (366453/1000000)⟩, ⟨146, true, (191213/500000)⟩, ⟨137, true, (432561/1000000)⟩, ⟨359, true, (458509/1000000)⟩, ⟨345, true, (350441/1000000)⟩, ⟨127, true, (470761/1000000)⟩, ⟨125, false, (203117/250000)⟩, ⟨125, true, (507597/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 70, [34, 35], ⟨29, true, (26139/200000)⟩⟩, ⟨.polynomial 41, [12, 57], ⟨15, true, (162131/1000000)⟩⟩, ⟨.polynomial 71, [66, 11], ⟨145, true, (139209/1000000)⟩⟩, ⟨.polynomial 44, [32], ⟨123, true, (108321/1000000)⟩⟩, ⟨.polynomial 45, [2], ⟨13, true, (162131/1000000)⟩⟩, ⟨.polynomial 46, [2], ⟨134, false, (860791/1000000)⟩⟩, ⟨.polynomial 47, [10], ⟨135, false, (649559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [64, 31, 84, 45, 82, 34, 32], ⟨169, true, (48623/500000)⟩⟩]
def state15 : List Endpoint := [⟨169, true, (48623/500000)⟩, ⟨135, false, (649559/1000000)⟩, ⟨134, false, (860791/1000000)⟩, ⟨13, true, (162131/1000000)⟩, ⟨123, true, (108321/1000000)⟩, ⟨145, true, (139209/1000000)⟩, ⟨15, true, (162131/1000000)⟩, ⟨29, true, (26139/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [62, 53, 82, 27, 88, 38, 81], ⟨236, true, (12013/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [62, 10, 48, 33, 62], ⟨126, false, (298333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [63, 11, 49, 34, 17, 7], ⟨156, true, (31023/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [64, 72, 16, 29, 42, 61, 37], ⟨379, false, (139571/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [18, 1, 51, 83, 41, 16, 82], ⟨346, true, (56371/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [19, 2, 52, 84, 49, 79, 15], ⟨367, true, (26883/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [65, 77, 80, 31, 92, 26], ⟨57, true, (41623/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [66, 78, 81, 32, 6, 39, 86], ⟨267, true, (1417/12500)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (1417/12500)⟩, ⟨57, true, (41623/250000)⟩, ⟨367, true, (26883/200000)⟩, ⟨346, true, (56371/250000)⟩, ⟨379, false, (139571/250000)⟩, ⟨156, true, (31023/125000)⟩, ⟨126, false, (298333/1000000)⟩, ⟨236, true, (12013/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨267, true, (1417/12500)⟩, ⟨57, true, (41623/250000)⟩, ⟨367, true, (26883/200000)⟩, ⟨346, true, (56371/250000)⟩, ⟨379, false, (139571/250000)⟩, ⟨156, true, (31023/125000)⟩, ⟨126, false, (298333/1000000)⟩, ⟨236, true, (12013/125000)⟩, ⟨169, true, (48623/500000)⟩, ⟨135, false, (649559/1000000)⟩, ⟨134, false, (860791/1000000)⟩, ⟨13, true, (162131/1000000)⟩, ⟨123, true, (108321/1000000)⟩, ⟨145, true, (139209/1000000)⟩, ⟨29, true, (26139/200000)⟩, ⟨469, true, (366453/1000000)⟩, ⟨146, true, (191213/500000)⟩, ⟨359, true, (458509/1000000)⟩, ⟨124, true, (360653/500000)⟩, ⟨257, true, (10639/100000)⟩, ⟨136, true, (109553/1000000)⟩, ⟨679, true, (87973/500000)⟩, ⟨167, true, (98213/500000)⟩, ⟨246, true, (24467/125000)⟩, ⟨149, true, (28201/250000)⟩, ⟨139, true, (52863/500000)⟩, ⟨129, true, (97819/1000000)⟩, ⟨234, true, (108321/1000000)⟩, ⟨235, true, (122263/1000000)⟩, ⟨27, true, (64893/200000)⟩, ⟨145, false, (153/500)⟩, ⟨568, true, (169643/1000000)⟩, ⟨356, true, (9197/62500)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 26, 30, 36, 37, 38, 40, 41, 42, 43, 45, 46, 50, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [10, 16, 20, 3, 17, 45, 42], ⟨569, true, (51077/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [35, 16, 49, 4, 13, 19, 27], ⟨126, true, (86227/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 7, 22, 34, 37, 32], ⟨456, false, (361709/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [12, 8, 23, 35, 13, 16], ⟨146, false, (497129/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [13, 9, 24, 36, 13], ⟨156, false, (196427/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,2, false⟩, [9, 26, 53, 7, 67, 34, 19], ⟨26, true, (140633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [3, 47, 49, 52, 33, 34, 13], ⟨237, true, (10597/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, true⟩, [4, 48, 50, 53, 37, 2], ⟨157, false, (53903/200000)⟩⟩]
def state17 : List Endpoint := [⟨157, false, (53903/200000)⟩, ⟨237, true, (10597/100000)⟩, ⟨26, true, (140633/1000000)⟩, ⟨156, false, (196427/500000)⟩, ⟨146, false, (497129/1000000)⟩, ⟨456, false, (361709/1000000)⟩, ⟨126, true, (86227/500000)⟩, ⟨569, true, (51077/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 30, 51, 52, 26, 31], ⟨247, true, (85777/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [5, 31, 52, 53, 46, 15], ⟨127, false, (302183/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [6, 32, 53, 54, 63, 13], ⟨347, true, (172011/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [7, 33, 54, 55, 7], ⟨167, false, (311129/1000000)⟩⟩, ⟨.polynomial 50, [70, 13, 58], ⟨45, true, (88123/250000)⟩⟩, ⟨.polynomial 51, [4, 32, 59], ⟨245, true, (5796/15625)⟩⟩, ⟨.polynomial 52, [37, 12, 30], ⟨124, true, (93827/125000)⟩⟩, ⟨.polynomial 52, [52, 13, 31], ⟨246, false, (64323/200000)⟩⟩]
def state18 : List Endpoint := [⟨246, false, (64323/200000)⟩, ⟨124, true, (93827/125000)⟩, ⟨245, true, (5796/15625)⟩, ⟨45, true, (88123/250000)⟩, ⟨167, false, (311129/1000000)⟩, ⟨347, true, (172011/1000000)⟩, ⟨127, false, (302183/500000)⟩, ⟨247, true, (85777/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [70, 14, 21], ⟨125, true, (256819/500000)⟩⟩, ⟨.polynomial 72, [15, 17, 39], ⟨127, true, (1507/3125)⟩⟩, ⟨.polynomial 0, [7, 67, 64], ⟨345, true, (358011/1000000)⟩⟩, ⟨.polynomial 73, [22, 39, 35], ⟨134, true, (717463/1000000)⟩⟩, ⟨.polynomial 54, [52, 68, 19], ⟨359, true, (495537/1000000)⟩⟩, ⟨.polynomial 1, [83, 6, 82, 48, 61], ⟨123, true, (115769/1000000)⟩⟩, ⟨.polynomial 56, [49, 76, 29, 8, 6], ⟨235, true, (142167/1000000)⟩⟩, ⟨.polynomial 74, [83, 48, 34, 2, 32], ⟨39, true, (51813/250000)⟩⟩]
def state19 : List Endpoint := [⟨39, true, (51813/250000)⟩, ⟨235, true, (142167/1000000)⟩, ⟨123, true, (115769/1000000)⟩, ⟨359, true, (495537/1000000)⟩, ⟨134, true, (717463/1000000)⟩, ⟨345, true, (358011/1000000)⟩, ⟨127, true, (1507/3125)⟩, ⟨125, true, (256819/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 6, [2, 76, 79, 4, 57], ⟨234, true, (22461/200000)⟩⟩, ⟨.polynomial 75, [5, 68, 28, 69, 21], ⟨347, true, (176401/1000000)⟩⟩, ⟨.polynomial 76, [0, 50, 77, 70, 36], ⟨479, true, (6131/62500)⟩⟩, ⟨.polynomial 10, [88, 51, 84, 12, 66], ⟨129, true, (106639/1000000)⟩⟩, ⟨.polynomial 11, [39, 52, 85, 8, 67], ⟨139, true, (1129/10000)⟩⟩, ⟨.polynomial 58, [9, 71, 0, 42, 38], ⟨149, true, (63459/500000)⟩⟩, ⟨.polynomial 77, [37, 77, 84, 33, 14], ⟨356, true, (37143/250000)⟩⟩, ⟨.polynomial 78, [85, 47, 29, 78, 26], ⟨246, true, (106503/500000)⟩⟩]
def state20 : List Endpoint := [⟨246, true, (106503/500000)⟩, ⟨356, true, (37143/250000)⟩, ⟨149, true, (63459/500000)⟩, ⟨139, true, (1129/10000)⟩, ⟨129, true, (106639/1000000)⟩, ⟨479, true, (6131/62500)⟩, ⟨347, true, (176401/1000000)⟩, ⟨234, true, (22461/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨246, true, (106503/500000)⟩, ⟨356, true, (37143/250000)⟩, ⟨149, true, (63459/500000)⟩, ⟨139, true, (1129/10000)⟩, ⟨129, true, (106639/1000000)⟩, ⟨479, true, (6131/62500)⟩, ⟨234, true, (22461/200000)⟩, ⟨39, true, (51813/250000)⟩, ⟨235, true, (142167/1000000)⟩, ⟨123, true, (115769/1000000)⟩, ⟨359, true, (495537/1000000)⟩, ⟨134, true, (717463/1000000)⟩, ⟨345, true, (358011/1000000)⟩, ⟨127, true, (1507/3125)⟩, ⟨125, true, (256819/500000)⟩, ⟨124, true, (93827/125000)⟩, ⟨245, true, (5796/15625)⟩, ⟨45, true, (88123/250000)⟩, ⟨167, false, (311129/1000000)⟩, ⟨127, false, (302183/500000)⟩, ⟨157, false, (53903/200000)⟩, ⟨237, true, (10597/100000)⟩, ⟨26, true, (140633/1000000)⟩, ⟨156, false, (196427/500000)⟩, ⟨126, true, (86227/500000)⟩, ⟨267, true, (1417/12500)⟩, ⟨367, true, (26883/200000)⟩, ⟨236, true, (12013/125000)⟩, ⟨169, true, (48623/500000)⟩, ⟨135, false, (649559/1000000)⟩, ⟨134, false, (860791/1000000)⟩, ⟨145, true, (139209/1000000)⟩, ⟨146, true, (191213/500000)⟩, ⟨568, true, (169643/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 27, 30, 32, 34, 39, 40, 41, 42, 45, 48, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 91, 93, 94] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 79, [13, 43, 25, 44, 18], ⟨247, true, (178031/1000000)⟩⟩, ⟨.polynomial 14, [29, 7, 49, 16, 4, 1, 38], ⟨136, true, (5977/50000)⟩⟩, ⟨.polynomial 80, [13, 27, 34, 23, 0, 1, 21], ⟨346, true, (236841/1000000)⟩⟩, ⟨.polynomial 17, [35, 52, 46, 53, 47, 4, 39], ⟨167, true, (100759/500000)⟩⟩, ⟨.polynomial 81, [36, 14, 32, 16, 6, 5, 33], ⟨469, true, (374373/1000000)⟩⟩, ⟨.polynomial 18, [48, 15, 10, 6, 0, 54, 41], ⟨679, true, (197491/1000000)⟩⟩, ⟨.polynomial 82, [22, 4, 53, 15, 58, 17, 35], ⟨246, true, (220713/1000000)⟩⟩, ⟨.polynomial 20, [22, 55, 9, 34, 11, 4, 44], ⟨136, true, (979/8000)⟩⟩]
def state21 : List Endpoint := [⟨136, true, (979/8000)⟩, ⟨246, true, (220713/1000000)⟩, ⟨679, true, (197491/1000000)⟩, ⟨469, true, (374373/1000000)⟩, ⟨167, true, (100759/500000)⟩, ⟨346, true, (236841/1000000)⟩, ⟨136, true, (5977/50000)⟩, ⟨247, true, (178031/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 61, [25, 56, 55, 15, 64, 18, 43], ⟨56, true, (164993/1000000)⟩⟩, ⟨.polynomial 23, [17, 41, 61, 20, 36, 40, 47], ⟨356, true, (153419/1000000)⟩⟩, ⟨.polynomial 83, [18, 54, 59, 25, 31, 41, 40], ⟨257, true, (56797/500000)⟩⟩, ⟨.polynomial 62, [25, 54, 35, 57, 63, 55, 34], ⟨247, true, (184433/1000000)⟩⟩, ⟨.polynomial 24, [62, 55, 4, 58, 2, 56, 35], ⟨347, true, (46893/250000)⟩⟩, ⟨.polynomial 63, [55, 0, 16, 59, 23, 57, 42], ⟨479, true, (113967/1000000)⟩⟩, ⟨.polynomial 84, [46, 24, 6, 59, 11, 56, 44], ⟨569, true, (258963/1000000)⟩⟩, ⟨.polynomial 64, [27, 43, 60, 7, 25, 47, 50], ⟨156, true, (142253/500000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (142253/500000)⟩, ⟨569, true, (258963/1000000)⟩, ⟨479, true, (113967/1000000)⟩, ⟨347, true, (46893/250000)⟩, ⟨247, true, (184433/1000000)⟩, ⟨257, true, (56797/500000)⟩, ⟨356, true, (153419/1000000)⟩, ⟨56, true, (164993/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [9, 40, 48], ⟨124, true, (775593/1000000)⟩⟩, ⟨.polynomial 65, [55, 10, 41], ⟨146, false, (7552/15625)⟩⟩, ⟨.polynomial 66, [56, 6, 62], ⟨127, false, (299531/500000)⟩⟩, ⟨.polynomial 68, [8, 0, 39], ⟨125, false, (754983/1000000)⟩⟩, ⟨.polynomial 36, [7, 69, 66], ⟨345, true, (93393/250000)⟩⟩, ⟨.polynomial 85, [18, 13, 53], ⟨134, true, (370821/500000)⟩⟩, ⟨.polynomial 86, [12, 14, 6], ⟨135, true, (5603/10000)⟩⟩, ⟨.polynomial 37, [13, 71, 8], ⟨359, true, (252691/500000)⟩⟩]
def state23 : List Endpoint := [⟨359, true, (252691/500000)⟩, ⟨135, true, (5603/10000)⟩, ⟨134, true, (370821/500000)⟩, ⟨345, true, (93393/250000)⟩, ⟨125, false, (754983/1000000)⟩, ⟨127, false, (299531/500000)⟩, ⟨146, false, (7552/15625)⟩, ⟨124, true, (775593/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 38, [16, 50, 20], ⟨137, true, (114577/250000)⟩⟩, ⟨.polynomial 39, [69, 68, 21], ⟨146, true, (193759/500000)⟩⟩, ⟨.polynomial 40, [69, 12, 20], ⟨469, true, (202229/500000)⟩⟩, ⟨.polynomial 71, [74, 9], ⟨145, true, (147183/1000000)⟩⟩, ⟨.polynomial 46, [0], ⟨134, false, (852817/1000000)⟩⟩, ⟨.polynomial 46, [7], ⟨145, false, (129179/500000)⟩⟩, ⟨.polynomial 47, [9], ⟨135, false, (156607/250000)⟩⟩, ⟨.polynomial 47, [8], ⟨345, false, (4397/10000)⟩⟩]
def state24 : List Endpoint := [⟨345, false, (4397/10000)⟩, ⟨135, false, (156607/250000)⟩, ⟨145, false, (129179/500000)⟩, ⟨134, false, (852817/1000000)⟩, ⟨145, true, (147183/1000000)⟩, ⟨469, true, (202229/500000)⟩, ⟨146, true, (193759/500000)⟩, ⟨137, true, (114577/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨345, false, (4397/10000)⟩, ⟨135, false, (156607/250000)⟩, ⟨145, false, (129179/500000)⟩, ⟨134, false, (852817/1000000)⟩, ⟨145, true, (147183/1000000)⟩, ⟨469, true, (202229/500000)⟩, ⟨146, true, (193759/500000)⟩, ⟨137, true, (114577/250000)⟩, ⟨359, true, (252691/500000)⟩, ⟨134, true, (370821/500000)⟩, ⟨345, true, (93393/250000)⟩, ⟨125, false, (754983/1000000)⟩, ⟨127, false, (299531/500000)⟩, ⟨124, true, (775593/1000000)⟩, ⟨156, true, (142253/500000)⟩, ⟨479, true, (113967/1000000)⟩, ⟨347, true, (46893/250000)⟩, ⟨257, true, (56797/500000)⟩, ⟨356, true, (153419/1000000)⟩, ⟨56, true, (164993/1000000)⟩, ⟨136, true, (979/8000)⟩, ⟨246, true, (220713/1000000)⟩, ⟨167, true, (100759/500000)⟩, ⟨149, true, (63459/500000)⟩, ⟨129, true, (106639/1000000)⟩, ⟨234, true, (22461/200000)⟩, ⟨235, true, (142167/1000000)⟩, ⟨123, true, (115769/1000000)⟩, ⟨237, true, (10597/100000)⟩, ⟨26, true, (140633/1000000)⟩, ⟨126, true, (86227/500000)⟩, ⟨267, true, (1417/12500)⟩, ⟨568, true, (169643/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 24, 25, 28, 34, 36, 38, 40, 41, 53, 54, 56, 57, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [38, 21, 53, 29, 52, 24, 23], ⟨169, true, (101751/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [38, 33, 52, 20, 56, 27, 51], ⟨236, true, (12277/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [38, 8, 32, 23, 38], ⟨126, false, (33533/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [39, 9, 33, 24, 38, 27], ⟨269, false, (24141/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [15, 18, 34, 53, 32, 51, 11], ⟨367, true, (71443/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [17, 27, 36, 35, 30, 14, 21], ⟨346, true, (253061/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [6, 50, 53, 22, 4, 27, 55], ⟨267, true, (24223/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [7, 51, 54, 23, 7], ⟨347, false, (2537/10000)⟩⟩]
def state25 : List Endpoint := [⟨347, false, (2537/10000)⟩, ⟨267, true, (24223/200000)⟩, ⟨346, true, (253061/1000000)⟩, ⟨367, true, (71443/500000)⟩, ⟨269, false, (24141/100000)⟩, ⟨126, false, (33533/125000)⟩, ⟨236, true, (12277/125000)⟩, ⟨169, true, (101751/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 14, 28, 2, 18, 9], ⟨356, false, (99143/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [12, 15, 29, 3, 17, 52, 49], ⟨569, true, (56077/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [13, 52, 17, 26, 18, 53, 50], ⟨579, true, (13797/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,4, true⟩, [45, 16, 57, 5, 36, 46], ⟨246, false, (147683/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [46, 17, 58, 6, 39, 25, 36], ⟨126, true, (18619/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,4, true⟩, [47, 18, 59, 7, 47], ⟨346, false, (165501/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [15, 28, 34, 32, 24, 23], ⟨346, true, (127307/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 29, 35, 33, 15, 17], ⟨456, false, (309391/1000000)⟩⟩]
def state26 : List Endpoint := [⟨456, false, (309391/1000000)⟩, ⟨346, true, (127307/500000)⟩, ⟨346, false, (165501/500000)⟩, ⟨126, true, (18619/100000)⟩, ⟨246, false, (147683/500000)⟩, ⟨579, true, (13797/100000)⟩, ⟨569, true, (56077/200000)⟩, ⟨356, false, (99143/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [17, 30, 36, 34, 19, 20], ⟨146, false, (2243/5000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 31, 37, 35, 18], ⟨156, false, (175317/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [2, 57, 59, 62, 43, 44, 16], ⟨237, true, (57831/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [3, 58, 60, 63, 25, 33], ⟨167, true, (50501/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [4, 59, 61, 64, 43, 60, 19], ⟨179, true, (4233/40000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 6,9, true⟩, [5, 60, 62, 65, 26, 11], ⟨679, true, (205857/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 2, 63, 64, 35, 43], ⟨247, true, (41309/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [6, 3, 64, 65, 59, 20], ⟨127, false, (284347/500000)⟩⟩]
def state27 : List Endpoint := [⟨127, false, (284347/500000)⟩, ⟨247, true, (41309/200000)⟩, ⟨679, true, (205857/1000000)⟩, ⟨179, true, (4233/40000)⟩, ⟨167, true, (50501/250000)⟩, ⟨237, true, (57831/500000)⟩, ⟨156, false, (175317/500000)⟩, ⟨146, false, (2243/5000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 4, 65, 66, 59, 48, 20], ⟨279, false, (541019/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 5, 66, 67, 34, 10], ⟨347, true, (41307/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,6, false⟩, [9, 6, 67, 68, 12, 46], ⟨367, false, (21049/125000)⟩⟩, ⟨.polynomial 51, [4, 44, 71], ⟨245, true, (413139/1000000)⟩⟩, ⟨.polynomial 52, [49, 15, 34], ⟨124, true, (794421/1000000)⟩⟩, ⟨.polynomial 72, [16, 22, 9], ⟨127, true, (509309/1000000)⟩⟩, ⟨.polynomial 87, [5, 23, 8], ⟨269, false, (214047/1000000)⟩⟩, ⟨.polynomial 0, [5, 78, 75], ⟨345, true, (78507/200000)⟩⟩]
def state28 : List Endpoint := [⟨345, true, (78507/200000)⟩, ⟨269, false, (214047/1000000)⟩, ⟨127, true, (509309/1000000)⟩, ⟨124, true, (794421/1000000)⟩, ⟨245, true, (413139/1000000)⟩, ⟨367, false, (21049/125000)⟩, ⟨347, true, (41307/200000)⟩, ⟨279, false, (541019/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨345, true, (78507/200000)⟩, ⟨269, false, (214047/1000000)⟩, ⟨127, true, (509309/1000000)⟩, ⟨124, true, (794421/1000000)⟩, ⟨245, true, (413139/1000000)⟩, ⟨367, false, (21049/125000)⟩, ⟨127, false, (284347/500000)⟩, ⟨679, true, (205857/1000000)⟩, ⟨179, true, (4233/40000)⟩, ⟨167, true, (50501/250000)⟩, ⟨237, true, (57831/500000)⟩, ⟨156, false, (175317/500000)⟩, ⟨346, true, (127307/500000)⟩, ⟨346, false, (165501/500000)⟩, ⟨246, false, (147683/500000)⟩, ⟨579, true, (13797/100000)⟩, ⟨356, false, (99143/500000)⟩, ⟨347, false, (2537/10000)⟩, ⟨267, true, (24223/200000)⟩, ⟨367, true, (71443/500000)⟩, ⟨236, true, (12277/125000)⟩, ⟨169, true, (101751/1000000)⟩, ⟨345, false, (4397/10000)⟩, ⟨135, false, (156607/250000)⟩, ⟨146, true, (193759/500000)⟩, ⟨479, true, (113967/1000000)⟩, ⟨356, true, (153419/1000000)⟩, ⟨136, true, (979/8000)⟩, ⟨149, true, (63459/500000)⟩, ⟨234, true, (22461/200000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 17, 18, 20, 21, 23, 24, 25, 27, 30, 31, 32, 33, 38, 47, 50, 52, 55, 57, 65, 66, 70, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82, 86, 87] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 73, [12, 27, 24], ⟨134, true, (764507/1000000)⟩⟩, ⟨.polynomial 88, [32, 13, 39], ⟨469, false, (240423/500000)⟩⟩, ⟨.polynomial 89, [29, 21, 11], ⟨137, true, (93453/200000)⟩⟩, ⟨.polynomial 90, [22, 41, 10], ⟨379, true, (441743/1000000)⟩⟩, ⟨.polynomial 91, [39, 38, 13], ⟨146, true, (97001/250000)⟩⟩, ⟨.polynomial 55, [39, 30, 12], ⟨469, true, (51603/125000)⟩⟩, ⟨.polynomial 1, [50, 9, 49, 35, 38], ⟨123, true, (12221/100000)⟩⟩, ⟨.polynomial 56, [36, 48, 27, 11, 21], ⟨235, true, (86369/500000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (86369/500000)⟩, ⟨123, true, (12221/100000)⟩, ⟨469, true, (51603/125000)⟩, ⟨146, true, (97001/250000)⟩, ⟨379, true, (441743/1000000)⟩, ⟨137, true, (93453/200000)⟩, ⟨469, false, (240423/500000)⟩, ⟨134, true, (764507/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 6, [1, 48, 50, 7, 38], ⟨234, true, (59757/500000)⟩⟩, ⟨.polynomial 92, [9, 36, 8, 35, 32], ⟨346, true, (263919/1000000)⟩⟩, ⟨.polynomial 93, [47, 38, 46, 5, 8], ⟨145, true, (37171/250000)⟩⟩, ⟨.polynomial 77, [31, 48, 52, 1, 27], ⟨246, true, (130989/500000)⟩⟩, ⟨.polynomial 77, [32, 49, 53, 2, 26], ⟨356, true, (2748/15625)⟩⟩, ⟨.polynomial 94, [33, 8, 1, 40, 26], ⟨126, true, (42397/200000)⟩⟩, ⟨.polynomial 95, [34, 8, 2, 52, 27], ⟨269, true, (196101/1000000)⟩⟩, ⟨.polynomial 96, [35, 36, 1, 53, 16], ⟨136, true, (17349/125000)⟩⟩]
def state30 : List Endpoint := [⟨136, true, (17349/125000)⟩, ⟨269, true, (196101/1000000)⟩, ⟨126, true, (42397/200000)⟩, ⟨356, true, (2748/15625)⟩, ⟨246, true, (130989/500000)⟩, ⟨145, true, (37171/250000)⟩, ⟨346, true, (263919/1000000)⟩, ⟨234, true, (59757/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 97, [17, 21, 34, 54, 36], ⟨679, false, (252303/1000000)⟩⟩, ⟨.polynomial 78, [58, 12, 3, 54, 28], ⟨246, true, (67897/250000)⟩⟩, ⟨.polynomial 78, [32, 29, 59, 13, 55], ⟨126, false, (60467/250000)⟩⟩, ⟨.polynomial 98, [5, 53, 37, 14, 33], ⟨167, true, (225847/1000000)⟩⟩, ⟨.polynomial 99, [2, 41, 5, 15, 1], ⟨469, true, (214419/500000)⟩⟩, ⟨.polynomial 100, [39, 0, 6, 55, 4], ⟨246, true, (139071/500000)⟩⟩, ⟨.polynomial 100, [40, 1, 7, 56, 36], ⟨679, true, (23759/100000)⟩⟩, ⟨.polynomial 100, [37, 6, 8, 57, 2], ⟨267, false, (131249/1000000)⟩⟩]
def state31 : List Endpoint := [⟨267, false, (131249/1000000)⟩, ⟨679, true, (23759/100000)⟩, ⟨246, true, (139071/500000)⟩, ⟨469, true, (214419/500000)⟩, ⟨167, true, (225847/1000000)⟩, ⟨126, false, (60467/250000)⟩, ⟨246, true, (67897/250000)⟩, ⟨679, false, (252303/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 100, [38, 7, 9, 58, 42], ⟨469, false, (464719/1000000)⟩⟩, ⟨.polynomial 101, [43, 46, 10, 5, 8], ⟨126, true, (112191/500000)⟩⟩, ⟨.polynomial 101, [7, 9, 44, 47, 11], ⟨167, false, (31043/125000)⟩⟩, ⟨.polynomial 102, [14, 22, 11, 64, 38], ⟨346, true, (305053/1000000)⟩⟩, ⟨.polynomial 103, [0, 49, 66, 23, 3], ⟨136, true, (144439/1000000)⟩⟩, ⟨.polynomial 104, [16, 9, 0, 62, 40], ⟨367, true, (151591/1000000)⟩⟩, ⟨.polynomial 105, [40, 7, 48, 26, 35], ⟨279, true, (30057/62500)⟩⟩, ⟨.polynomial 79, [33, 65, 49, 66, 4], ⟨247, true, (236081/1000000)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (236081/1000000)⟩, ⟨279, true, (30057/62500)⟩, ⟨367, true, (151591/1000000)⟩, ⟨136, true, (144439/1000000)⟩, ⟨346, true, (305053/1000000)⟩, ⟨167, false, (31043/125000)⟩, ⟨126, true, (112191/500000)⟩, ⟨469, false, (464719/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨247, true, (236081/1000000)⟩, ⟨279, true, (30057/62500)⟩, ⟨367, true, (151591/1000000)⟩, ⟨136, true, (144439/1000000)⟩, ⟨167, false, (31043/125000)⟩, ⟨126, true, (112191/500000)⟩, ⟨267, false, (131249/1000000)⟩, ⟨246, true, (139071/500000)⟩, ⟨679, false, (252303/1000000)⟩, ⟨356, true, (2748/15625)⟩, ⟨145, true, (37171/250000)⟩, ⟨234, true, (59757/500000)⟩, ⟨235, true, (86369/500000)⟩, ⟨123, true, (12221/100000)⟩, ⟨146, true, (97001/250000)⟩, ⟨379, true, (441743/1000000)⟩, ⟨137, true, (93453/200000)⟩, ⟨134, true, (764507/1000000)⟩, ⟨124, true, (794421/1000000)⟩, ⟨367, false, (21049/125000)⟩, ⟨127, false, (284347/500000)⟩, ⟨179, true, (4233/40000)⟩, ⟨346, false, (165501/500000)⟩, ⟨579, true, (13797/100000)⟩, ⟨347, false, (2537/10000)⟩, ⟨267, true, (24223/200000)⟩, ⟨236, true, (12277/125000)⟩, ⟨345, false, (4397/10000)⟩, ⟨135, false, (156607/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 5, 6, 8, 10, 15, 19, 21, 23, 24, 25, 27, 28, 29, 31, 35, 37, 38, 40, 45, 47, 49, 50, 52, 54, 55, 65, 66, 67, 71, 73] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 106, [0, 21, 1, 31, 20], ⟨479, true, (4903/40000)⟩⟩, ⟨.polynomial 107, [26, 0, 2, 31, 9], ⟨247, true, (118053/500000)⟩⟩, ⟨.polynomial 108, [18, 32, 4, 33, 6], ⟨347, true, (231749/1000000)⟩⟩, ⟨.polynomial 108, [27, 7, 5, 34, 33], ⟨137, false, (525881/1000000)⟩⟩, ⟨.polynomial 109, [1, 25, 19, 35, 0], ⟨479, true, (31189/250000)⟩⟩, ⟨.polynomial 110, [7, 0, 20, 35, 13], ⟨347, true, (47557/200000)⟩⟩, ⟨.polynomial 111, [36, 29, 1, 35, 14], ⟨457, true, (96841/1000000)⟩⟩, ⟨.polynomial 112, [16, 5, 36, 18, 39, 14, 26], ⟨245, true, (116553/250000)⟩⟩]
def state33 : List Endpoint := [⟨245, true, (116553/250000)⟩, ⟨457, true, (96841/1000000)⟩, ⟨347, true, (47557/200000)⟩, ⟨479, true, (31189/250000)⟩, ⟨137, false, (525881/1000000)⟩, ⟨347, true, (231749/1000000)⟩, ⟨247, true, (118053/500000)⟩, ⟨479, true, (4903/40000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 113, [25, 41, 22, 20, 11, 0, 30], ⟨125, true, (24829/40000)⟩⟩, ⟨.polynomial 114, [2, 22, 41, 27, 3, 0, 29], ⟨345, true, (51283/125000)⟩⟩, ⟨.polynomial 60, [0, 15, 20, 36, 27, 43, 38], ⟨246, true, (70941/250000)⟩⟩, ⟨.polynomial 115, [4, 37, 43, 0, 5, 44, 17], ⟨345, true, (17681/40000)⟩⟩]
def state34 : List Endpoint := [⟨345, true, (17681/40000)⟩, ⟨246, true, (70941/250000)⟩, ⟨345, true, (51283/125000)⟩, ⟨125, true, (24829/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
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
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  exact false_of_endpoints (index := areaIndex (3,4,5))
    (l := 0) (u := 39) (low := (17681/40000)) (high := (4397/10000))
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
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRppmmp.bounds_hold p hc  hEHP hEHQ hAEP hAPR hBFP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAEP hAPR hBFP hBPS hCFQ hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rppmmppmp
