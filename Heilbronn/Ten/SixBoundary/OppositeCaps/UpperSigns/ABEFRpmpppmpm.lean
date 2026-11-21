module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmppp

/-! The scalar contradiction of the AB/EF route Rpmpppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmpppmpm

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

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2555954633587/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-95942336733/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((8244354766383/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (4,6,9) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (6,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hP 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (2,6,9)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (6,0,9) false
    exact h
  let tb4 := (Bracket.fact (6,0,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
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
  have hf9 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb10 := (Bracket.fact (6,9,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb11 := (Bracket.fact (3,6,5) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb12 := (Bracket.fact (6,2,1) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb13 := (Bracket.fact (7,2,5) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb14 := (Bracket.fact (4,6,0) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb15 := (Bracket.fact (6,8,2) false) :: tb14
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
  have hf18 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (7,9,2) true) :: tb18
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
  have hf20 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 9) (W 3) := ⟨Bracket.read_sound (b := (8,9,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (9,3,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 9) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb21 := (Bracket.fact (8,9,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (343342967453/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (343342967453/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((343342967453/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (143881391/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((143881391/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 2 8 true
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,4,8,9⟩
def clause : Clause := [[(1,[24, 89]), (-1,[28, 49]), (-1,[29, 48])]]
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
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [[(-1,[239, 149]), (1,[249, 139]), (-1,[129, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,3,4,6⟩
def clause : Clause := [[(-1,[239, 469]), (-1,[249, 369]), (1,[269, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 4 8 9
def clause : Clause := [[(-1,[348, 59]), (-1,[489, 35]), (-1,[389, 45]), (1,[349, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 3 5 6
def clause : Clause := [[(-1,[235, 68]), (1,[356, 28]), (-1,[256, 38]), (-1,[236, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 3 4 6 9
def clause : Clause := [[(1,[346, 259]), (-1,[469, 235]), (-1,[369, 245]), (-1,[349, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 1 3 4 6 9
def clause : Clause := [[(-1,[346, 129]), (-1,[469, 123]), (-1,[369, 124]), (1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 7 3 4 6 9
def clause : Clause := [[(1,[346, 279]), (-1,[469, 237]), (-1,[369, 247]), (-1,[349, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(-1,[147, 359]), (1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [[(-1,[467, 359]), (1,[679, 345]), (-1,[479, 356]), (-1,[469, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(-1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (-1,[456, 239]), (-1,[256, 349]), (1,[246, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (-1,[349, 256]), (1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 0 2 4 6
def clause : Clause := [[(1,[24, 167]), (-1,[246, 17]), (-1,[46, 127]), (-1,[26, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 2 3 4 9
def clause : Clause := [[(-1,[234, 679]), (-1,[349, 267]), (1,[249, 367]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (1,[379]), (-1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (9,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,7,9) 6
def clause : Clause := [[(1,[379]), (-1,[367]), (-1,[679]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [[(-1,[234, 256]), (1,[235, 246]), (-1,[236, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(1,[36, 146]), (-1,[46, 136]), (-1,[16, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(-1,[236, 456]), (1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [[(-1,[34, 129]), (-1,[349, 12]), (-1,[49, 123]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 7 0 3 6 9
def clause : Clause := [[(1,[36, 279]), (-1,[369, 27]), (-1,[69, 237]), (-1,[39, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 8 3 4 1 9
def clause : Clause := [[(1,[134, 289]), (-1,[149, 238]), (-1,[139, 248]), (-1,[349, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 1 3 5 6 9
def clause : Clause := [[(-1,[356, 149]), (1,[569, 134]), (-1,[369, 145]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(-1,[367, 149]), (1,[679, 134]), (-1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 9 2 3 5 1
def clause : Clause := [[(-1,[235, 149]), (1,[135, 249]), (-1,[125, 349]), (-1,[123, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 4 9 2 3 5 7
def clause : Clause := [[(-1,[235, 479]), (-1,[357, 249]), (1,[257, 349]), (-1,[237, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 9 2 5 1 7
def clause : Clause := [[(-1,[125, 479]), (1,[157, 249]), (-1,[127, 459]), (-1,[257, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 5 1 0 2 4 6
def clause : Clause := [[(1,[24, 156]), (-1,[246, 15]), (-1,[46, 125]), (-1,[26, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def terms : SignedPoly := earSupportTerms (9,4,8,6,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(-1,[14, 469]), (-1,[46, 149]), (1,[49, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨1,0,4,6,8⟩
def clause : Clause := [[(-1,[14, 168]), (-1,[16, 148]), (1,[18, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (-1,[16, 469]), (1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(1,[46, 689]), (-1,[68, 469]), (-1,[69, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(-1,[236, 469]), (-1,[246, 369]), (1,[269, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 2 6 4 5 7 9
def clause : Clause := [[(-1,[457, 269]), (1,[579, 246]), (-1,[479, 256]), (-1,[459, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 2 7 3 1 6 9
def clause : Clause := [[(1,[136, 279]), (-1,[169, 237]), (-1,[369, 127]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 4 1 0 2 6 8
def clause : Clause := [[(-1,[26, 148]), (-1,[268, 14]), (-1,[68, 124]), (1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 5 7 4 1 6 9
def clause : Clause := [[(-1,[146, 579]), (-1,[169, 457]), (1,[469, 157]), (-1,[149, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 1 6 3 4 8 9
def clause : Clause := [[(-1,[348, 169]), (-1,[489, 136]), (1,[389, 146]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 7 9 0 4 1 6
def clause : Clause := [[(-1,[14, 679]), (1,[146, 79]), (-1,[16, 479]), (-1,[46, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.2
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 9 4 8 6 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,6) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 51, 23], ⟨279, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [78, 68, 77, 69, 18], ⟨89, true, (125347/1000000)⟩⟩, ⟨.polynomial 2, [83, 52, 78, 61, 19], ⟨239, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [83, 49, 82, 53, 13], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [58, 45, 1, 46, 5], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 5, [0, 27, 55, 47, 8], ⟨248, true, (56371/500000)⟩⟩, ⟨.polynomial 6, [58, 29, 56, 35, 6], ⟨247, true, (180709/1000000)⟩⟩, ⟨.polynomial 7, [50, 30, 48, 36, 7], ⟨347, true, (180709/1000000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (180709/1000000)⟩, ⟨247, true, (180709/1000000)⟩, ⟨248, true, (56371/500000)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨89, true, (125347/1000000)⟩, ⟨279, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [51, 30, 50, 36, 11], ⟨148, true, (85997/500000)⟩⟩, ⟨.polynomial 9, [49, 40, 48, 42, 14], ⟨157, true, (22731/200000)⟩⟩, ⟨.polynomial 10, [89, 38, 71, 62, 17], ⟨14, true, (115271/1000000)⟩⟩, ⟨.polynomial 11, [83, 33, 9, 53, 12], ⟨48, true, (129707/1000000)⟩⟩, ⟨.polynomial 12, [8, 40, 73, 62, 23], ⟨129, true, (55607/500000)⟩⟩, ⟨.polynomial 13, [10, 41, 0, 54, 22], ⟨139, true, (60911/500000)⟩⟩, ⟨.polynomial 14, [11, 39, 64, 49, 17], ⟨269, true, (28039/250000)⟩⟩, ⟨.polynomial 15, [57, 80, 37, 90, 49, 86, 18], ⟨58, true, (122063/500000)⟩⟩]
def state1 : List Endpoint := [⟨58, true, (122063/500000)⟩, ⟨269, true, (28039/250000)⟩, ⟨139, true, (60911/500000)⟩, ⟨129, true, (55607/500000)⟩, ⟨48, true, (129707/1000000)⟩, ⟨14, true, (115271/1000000)⟩, ⟨157, true, (22731/200000)⟩, ⟨148, true, (85997/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [44, 94, 3, 86, 66, 80, 26], ⟨69, true, (719/6250)⟩⟩, ⟨.polynomial 17, [11, 0, 39, 95, 67, 77, 23], ⟨46, true, (118037/1000000)⟩⟩, ⟨.polynomial 18, [46, 91, 4, 0, 59, 82, 22], ⟨69, true, (23929/200000)⟩⟩, ⟨.polynomial 19, [61, 0, 41, 92, 60, 79, 20], ⟨46, true, (147269/1000000)⟩⟩, ⟨.polynomial 20, [78, 80, 69, 92, 76, 4, 35], ⟨356, true, (1991/20000)⟩⟩, ⟨.polynomial 21, [49, 98, 8, 9, 71, 83, 31], ⟨89, true, (178903/1000000)⟩⟩, ⟨.polynomial 22, [71, 0, 7, 6, 70, 82, 37], ⟨569, true, (24311/200000)⟩⟩, ⟨.polynomial 23, [48, 81, 58, 76, 64, 72, 31], ⟨346, true, (154631/1000000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (154631/1000000)⟩, ⟨569, true, (24311/200000)⟩, ⟨89, true, (178903/1000000)⟩, ⟨356, true, (1991/20000)⟩, ⟨46, true, (147269/1000000)⟩, ⟨69, true, (23929/200000)⟩, ⟨46, true, (118037/1000000)⟩, ⟨69, true, (719/6250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [0, 11, 49, 81, 59, 76, 27], ⟨126, true, (98429/1000000)⟩⟩, ⟨.polynomial 25, [50, 80, 60, 18, 66, 70, 24], ⟨346, true, (38847/250000)⟩⟩, ⟨.polynomial 26, [95, 64, 49, 101, 93, 65, 31], ⟨79, true, (79367/500000)⟩⟩, ⟨.polynomial 27, [56, 65, 50, 67, 55, 66, 32], ⟨179, true, (79367/500000)⟩⟩, ⟨.polynomial 28, [55, 66, 51, 7, 53, 67, 33], ⟨679, true, (26561/250000)⟩⟩, ⟨.polynomial 29, [100, 66, 61, 103, 9, 69, 33], ⟨56, true, (130517/1000000)⟩⟩, ⟨.polynomial 30, [82, 65, 58, 86, 17, 4, 39], ⟨136, true, (5897/62500)⟩⟩, ⟨.polynomial 31, [84, 66, 63, 28, 80, 72, 33], ⟨246, true, (6379/40000)⟩⟩]
def state3 : List Endpoint := [⟨246, true, (6379/40000)⟩, ⟨136, true, (5897/62500)⟩, ⟨56, true, (130517/1000000)⟩, ⟨679, true, (26561/250000)⟩, ⟨179, true, (79367/500000)⟩, ⟨79, true, (79367/500000)⟩, ⟨346, true, (38847/250000)⟩, ⟨126, true, (98429/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨246, true, (6379/40000)⟩, ⟨136, true, (5897/62500)⟩, ⟨56, true, (130517/1000000)⟩, ⟨679, true, (26561/250000)⟩, ⟨179, true, (79367/500000)⟩, ⟨79, true, (79367/500000)⟩, ⟨346, true, (38847/250000)⟩, ⟨126, true, (98429/1000000)⟩, ⟨569, true, (24311/200000)⟩, ⟨46, true, (147269/1000000)⟩, ⟨69, true, (23929/200000)⟩, ⟨269, true, (28039/250000)⟩, ⟨139, true, (60911/500000)⟩, ⟨129, true, (55607/500000)⟩, ⟨14, true, (115271/1000000)⟩, ⟨157, true, (22731/200000)⟩, ⟨148, true, (85997/500000)⟩, ⟨347, true, (180709/1000000)⟩, ⟨247, true, (180709/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (343342967453/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 61, 62, 63, 64, 67, 68, 71, 72, 73, 74, 76, 77, 79, 81, 82, 84, 86, 88, 92, 93, 95, 98, 99, 101, 104, 105, 106, 107, 110, 111, 113] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [19, 8, 54, 59, 21, 49, 28], ⟨356, true, (24471/200000)⟩⟩, ⟨.polynomial 33, [20, 40, 61, 53, 22, 49, 25], ⟨257, true, (50299/500000)⟩⟩, ⟨.polynomial 34, [2, 68, 11, 60, 76, 48, 38], ⟨167, true, (93577/1000000)⟩⟩, ⟨.polynomial 35, [22, 6, 57, 60, 24, 48, 31], ⟨367, true, (48981/500000)⟩⟩, ⟨.polynomial 36, [64, 68, 72, 60, 24, 48, 40], ⟨689, true, (72529/500000)⟩⟩, ⟨.polynomial 37, [79, 14, 5], ⟨24, true, (6246/15625)⟩⟩, ⟨.polynomial 38, [77, 15, 12], ⟨34, true, (395657/1000000)⟩⟩, ⟨.polynomial 39, [76, 12, 49], ⟨49, true, (172367/500000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (172367/500000)⟩, ⟨34, true, (395657/1000000)⟩, ⟨24, true, (6246/15625)⟩, ⟨689, true, (72529/500000)⟩, ⟨367, true, (48981/500000)⟩, ⟨167, true, (93577/1000000)⟩, ⟨257, true, (50299/500000)⟩, ⟨356, true, (24471/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [26, 6, 56], ⟨245, true, (374307/1000000)⟩⟩, ⟨.polynomial 41, [27, 37, 51], ⟨279, false, (301393/500000)⟩⟩, ⟨.polynomial 42, [69, 21, 18], ⟨259, true, (326711/1000000)⟩⟩, ⟨.polynomial 43, [18, 68, 8], ⟨127, true, (142503/500000)⟩⟩, ⟨.polynomial 44, [69, 23, 15], ⟨279, true, (1557/5000)⟩⟩, ⟨.polynomial 45, [30, 65, 61], ⟨345, true, (366709/1000000)⟩⟩, ⟨.polynomial 46, [20, 38, 64], ⟨469, false, (295471/500000)⟩⟩, ⟨.polynomial 47, [32, 39, 57], ⟨379, false, (565621/1000000)⟩⟩]
def state5 : List Endpoint := [⟨379, false, (565621/1000000)⟩, ⟨469, false, (295471/500000)⟩, ⟨345, true, (366709/1000000)⟩, ⟨279, true, (1557/5000)⟩, ⟨127, true, (142503/500000)⟩, ⟨259, true, (326711/1000000)⟩, ⟨279, false, (301393/500000)⟩, ⟨245, true, (374307/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [15, 66, 24], ⟨359, true, (33691/100000)⟩⟩, ⟨.polynomial 49, [13, 67, 20], ⟨379, true, (148603/500000)⟩⟩, ⟨.polynomial 50, [69, 68, 13], ⟨389, true, (165529/500000)⟩⟩, ⟨.polynomial 51, [67, 65, 34], ⟨145, true, (59931/200000)⟩⟩, ⟨.polynomial 52, [66, 62, 24], ⟨149, true, (172367/500000)⟩⟩, ⟨.polynomial 53, [0, 6], ⟨169, true, (36399/250000)⟩⟩, ⟨.polynomial 54, [41], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 55, [3], ⟨134, false, (140069/200000)⟩⟩]
def state6 : List Endpoint := [⟨134, false, (140069/200000)⟩, ⟨123, true, (21567/200000)⟩, ⟨169, true, (36399/250000)⟩, ⟨149, true, (172367/500000)⟩, ⟨145, true, (59931/200000)⟩, ⟨389, true, (165529/500000)⟩, ⟨379, true, (148603/500000)⟩, ⟨359, true, (33691/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [10], ⟨135, false, (633291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [61, 25, 34, 99, 95, 87, 80], ⟨368, true, (33997/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [62, 26, 35, 100, 92, 14, 72], ⟨167, true, (6699/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [62, 86, 29, 101, 20, 46, 13], ⟨346, true, (2269/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 84, 92, 102, 42, 89, 44], ⟨146, true, (87193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 85, 93, 103, 98, 47, 72], ⟨467, true, (107171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [62, 2, 39, 101, 97, 83, 10], ⟨156, true, (5439/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [62, 5, 95, 102, 23, 85, 72], ⟨469, true, (22599/62500)⟩⟩]
def state7 : List Endpoint := [⟨469, true, (22599/62500)⟩, ⟨156, true, (5439/31250)⟩, ⟨467, true, (107171/1000000)⟩, ⟨146, true, (87193/500000)⟩, ⟨346, true, (2269/12500)⟩, ⟨167, true, (6699/50000)⟩, ⟨368, true, (33997/250000)⟩, ⟨135, false, (633291/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [63, 6, 96, 103, 37, 14, 69], ⟨679, true, (5661/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [63, 75, 38, 102, 109, 52, 54], ⟨237, true, (48627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [62, 2, 45, 34, 109, 48, 99], ⟨16, true, (95849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [63, 3, 46, 35, 24, 82], ⟨569, true, (146679/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [64, 78, 23, 54, 111, 50, 101], ⟨17, true, (6307/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 79, 24, 55, 99, 92, 18], ⟨378, true, (142081/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [65, 2, 49, 97, 57, 24, 92], ⟨346, true, (218789/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [66, 3, 50, 98, 5, 91, 21], ⟨367, true, (119049/1000000)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (119049/1000000)⟩, ⟨346, true, (218789/1000000)⟩, ⟨378, true, (142081/1000000)⟩, ⟨17, true, (6307/62500)⟩, ⟨569, true, (146679/1000000)⟩, ⟨16, true, (95849/1000000)⟩, ⟨237, true, (48627/500000)⟩, ⟨679, true, (5661/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨367, true, (119049/1000000)⟩, ⟨346, true, (218789/1000000)⟩, ⟨378, true, (142081/1000000)⟩, ⟨17, true, (6307/62500)⟩, ⟨16, true, (95849/1000000)⟩, ⟨679, true, (5661/40000)⟩, ⟨469, true, (22599/62500)⟩, ⟨156, true, (5439/31250)⟩, ⟨467, true, (107171/1000000)⟩, ⟨146, true, (87193/500000)⟩, ⟨167, true, (6699/50000)⟩, ⟨135, false, (633291/1000000)⟩, ⟨134, false, (140069/200000)⟩, ⟨123, true, (21567/200000)⟩, ⟨169, true, (36399/250000)⟩, ⟨149, true, (172367/500000)⟩, ⟨145, true, (59931/200000)⟩, ⟨389, true, (165529/500000)⟩, ⟨359, true, (33691/100000)⟩, ⟨379, false, (565621/1000000)⟩, ⟨345, true, (366709/1000000)⟩, ⟨279, false, (301393/500000)⟩, ⟨245, true, (374307/1000000)⟩, ⟨49, true, (172367/500000)⟩, ⟨24, true, (6246/15625)⟩, ⟨356, true, (24471/200000)⟩, ⟨246, true, (6379/40000)⟩, ⟨136, true, (5897/62500)⟩, ⟨179, true, (79367/500000)⟩, ⟨46, true, (147269/1000000)⟩, ⟨69, true, (23929/200000)⟩, ⟨269, true, (28039/250000)⟩, ⟨139, true, (60911/500000)⟩, ⟨129, true, (55607/500000)⟩, ⟨347, true, (180709/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (343342967453/605000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 30, 31, 32, 34, 39, 40, 41, 44, 49, 50, 51, 52, 53, 57, 59, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 76, 77, 78, 80, 81, 82, 83, 86, 87, 88, 90, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 111, 112, 113, 115, 116] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [21, 5, 31, 64, 68, 2, 17], ⟨368, true, (6943/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [41, 58, 60, 35, 70, 27, 66], ⟨267, true, (5187/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [42, 59, 61, 36, 62, 18], ⟨157, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 12, 30, 4, 80, 27, 79], ⟨26, true, (5373/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,4, true⟩, [43, 10, 62, 5, 39, 46], ⟨246, false, (355327/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [44, 11, 63, 6, 18, 72, 38], ⟨126, true, (71897/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, false⟩, [45, 12, 64, 7, 24, 62], ⟨569, true, (31089/200000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [26, 12, 65, 7, 19, 62, 22], ⟨146, false, (17497/50000)⟩⟩]
def state9 : List Endpoint := [⟨146, false, (17497/50000)⟩, ⟨569, true, (31089/200000)⟩, ⟨126, true, (71897/500000)⟩, ⟨246, false, (355327/1000000)⟩, ⟨26, true, (5373/40000)⟩, ⟨157, true, (1828/15625)⟩, ⟨267, true, (5187/50000)⟩, ⟨368, true, (6943/50000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [27, 13, 66, 8, 70, 62, 60], ⟨468, true, (33037/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [46, 37, 62, 64, 38, 13, 39], ⟨67, true, (56937/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,9, false⟩, [47, 38, 63, 65, 54, 81], ⟨79, false, (553073/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [48, 39, 64, 66, 46, 24, 47], ⟨237, true, (106843/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [49, 40, 65, 67, 54, 45], ⟨279, false, (115057/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,9, false⟩, [50, 41, 66, 68, 52, 45], ⟨379, false, (8569/15625)⟩⟩, ⟨.polynomial 57, [10, 43, 40], ⟨24, true, (441069/1000000)⟩⟩, ⟨.polynomial 58, [11, 5, 13], ⟨27, true, (351939/1000000)⟩⟩]
def state10 : List Endpoint := [⟨27, true, (351939/1000000)⟩, ⟨24, true, (441069/1000000)⟩, ⟨379, false, (8569/15625)⟩, ⟨279, false, (115057/200000)⟩, ⟨237, true, (106843/1000000)⟩, ⟨79, false, (553073/1000000)⟩, ⟨67, true, (56937/500000)⟩, ⟨468, true, (33037/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [89, 45, 17], ⟨34, true, (229529/500000)⟩⟩, ⟨.polynomial 60, [43, 11, 26], ⟨124, true, (95531/200000)⟩⟩, ⟨.polynomial 61, [83, 12, 25], ⟨125, true, (205421/500000)⟩⟩, ⟨.polynomial 62, [13, 17, 29], ⟨127, true, (190757/500000)⟩⟩, ⟨.polynomial 63, [14, 83, 70], ⟨128, true, (164897/500000)⟩⟩, ⟨.polynomial 64, [22, 48, 30], ⟨134, true, (487527/1000000)⟩⟩, ⟨.polynomial 65, [47, 80, 15], ⟨359, true, (927/2500)⟩⟩, ⟨.polynomial 66, [50, 22, 73], ⟨138, true, (81553/250000)⟩⟩]
def state11 : List Endpoint := [⟨138, true, (81553/250000)⟩, ⟨359, true, (927/2500)⟩, ⟨134, true, (487527/1000000)⟩, ⟨128, true, (164897/500000)⟩, ⟨127, true, (190757/500000)⟩, ⟨125, true, (205421/500000)⟩, ⟨124, true, (95531/200000)⟩, ⟨34, true, (229529/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [24, 82, 29], ⟨379, true, (176787/500000)⟩⟩, ⟨.polynomial 68, [82, 80, 22], ⟨145, true, (18937/62500)⟩⟩, ⟨.polynomial 69, [83, 34, 77], ⟨456, true, (293171/1000000)⟩⟩, ⟨.polynomial 70, [12, 98, 103, 50, 73], ⟨14, true, (63743/500000)⟩⟩, ⟨.polynomial 3, [13, 61, 104, 94, 71], ⟨29, true, (129601/1000000)⟩⟩, ⟨.polynomial 71, [64, 94, 98, 51, 24], ⟨235, true, (126191/1000000)⟩⟩, ⟨.polynomial 72, [65, 62, 43, 91, 42], ⟨239, true, (25123/200000)⟩⟩, ⟨.polynomial 4, [99, 92, 0, 93, 69], ⟨234, true, (110469/1000000)⟩⟩]
def state12 : List Endpoint := [⟨234, true, (110469/1000000)⟩, ⟨239, true, (25123/200000)⟩, ⟨235, true, (126191/1000000)⟩, ⟨29, true, (129601/1000000)⟩, ⟨14, true, (63743/500000)⟩, ⟨456, true, (293171/1000000)⟩, ⟨145, true, (18937/62500)⟩, ⟨379, true, (176787/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨234, true, (110469/1000000)⟩, ⟨239, true, (25123/200000)⟩, ⟨235, true, (126191/1000000)⟩, ⟨29, true, (129601/1000000)⟩, ⟨14, true, (63743/500000)⟩, ⟨456, true, (293171/1000000)⟩, ⟨145, true, (18937/62500)⟩, ⟨379, true, (176787/500000)⟩, ⟨138, true, (81553/250000)⟩, ⟨359, true, (927/2500)⟩, ⟨134, true, (487527/1000000)⟩, ⟨128, true, (164897/500000)⟩, ⟨127, true, (190757/500000)⟩, ⟨125, true, (205421/500000)⟩, ⟨124, true, (95531/200000)⟩, ⟨34, true, (229529/500000)⟩, ⟨27, true, (351939/1000000)⟩, ⟨379, false, (8569/15625)⟩, ⟨279, false, (115057/200000)⟩, ⟨237, true, (106843/1000000)⟩, ⟨79, false, (553073/1000000)⟩, ⟨468, true, (33037/250000)⟩, ⟨146, false, (17497/50000)⟩, ⟨126, true, (71897/500000)⟩, ⟨246, false, (355327/1000000)⟩, ⟨26, true, (5373/40000)⟩, ⟨267, true, (5187/50000)⟩, ⟨368, true, (6943/50000)⟩, ⟨367, true, (119049/1000000)⟩, ⟨346, true, (218789/1000000)⟩, ⟨17, true, (6307/62500)⟩, ⟨16, true, (95849/1000000)⟩, ⟨469, true, (22599/62500)⟩, ⟨146, true, (87193/500000)⟩, ⟨135, false, (633291/1000000)⟩, ⟨134, false, (140069/200000)⟩, ⟨123, true, (21567/200000)⟩, ⟨169, true, (36399/250000)⟩, ⟨149, true, (172367/500000)⟩, ⟨345, true, (366709/1000000)⟩, ⟨245, true, (374307/1000000)⟩, ⟨136, true, (5897/62500)⟩, ⟨46, true, (147269/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (343342967453/605000000000)⟩, ⟨249, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 32, 33, 35, 36, 38, 41, 43, 44, 45, 46, 47, 52, 54, 59, 61, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 100, 101, 102, 103, 104, 106, 107, 108, 109] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [15, 38, 4, 65, 35], ⟨49, true, (70459/200000)⟩⟩, ⟨.polynomial 74, [49, 36, 1, 39, 66], ⟨124, false, (414817/500000)⟩⟩, ⟨.polynomial 5, [2, 58, 70, 68, 47], ⟨248, true, (113617/1000000)⟩⟩, ⟨.polynomial 6, [17, 60, 71, 62, 46], ⟨247, true, (18931/100000)⟩⟩, ⟨.polynomial 7, [14, 61, 69, 63, 47], ⟨347, true, (38181/200000)⟩⟩, ⟨.polynomial 8, [15, 61, 71, 43, 50], ⟨148, true, (40051/200000)⟩⟩, ⟨.polynomial 10, [82, 44, 78, 20, 53], ⟨14, true, (8423/62500)⟩⟩, ⟨.polynomial 75, [49, 48, 38, 36, 29], ⟨36, true, (99633/1000000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (99633/1000000)⟩, ⟨14, true, (8423/62500)⟩, ⟨148, true, (40051/200000)⟩, ⟨347, true, (38181/200000)⟩, ⟨247, true, (18931/100000)⟩, ⟨248, true, (113617/1000000)⟩, ⟨124, false, (414817/500000)⟩, ⟨49, true, (70459/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [78, 13, 75, 37, 32], ⟨356, true, (26799/200000)⟩⟩, ⟨.polynomial 12, [12, 47, 81, 77, 58], ⟨129, true, (130127/1000000)⟩⟩, ⟨.polynomial 13, [11, 48, 0, 75, 58], ⟨139, true, (152439/1000000)⟩⟩, ⟨.polynomial 18, [49, 3, 0, 53, 76, 42, 46], ⟨69, true, (88039/500000)⟩⟩, ⟨.polynomial 19, [78, 0, 68, 4, 77, 83, 56], ⟨46, true, (157557/1000000)⟩⟩, ⟨.polynomial 77, [28, 3, 78, 89, 12, 49, 11], ⟨39, true, (195589/1000000)⟩⟩, ⟨.polynomial 78, [53, 37, 20, 84, 24, 81, 48], ⟨246, true, (199353/1000000)⟩⟩, ⟨.polynomial 79, [9, 85, 23, 0, 81, 38, 50], ⟨268, true, (138543/1000000)⟩⟩]
def state14 : List Endpoint := [⟨268, true, (138543/1000000)⟩, ⟨246, true, (199353/1000000)⟩, ⟨39, true, (195589/1000000)⟩, ⟨46, true, (157557/1000000)⟩, ⟨69, true, (88039/500000)⟩, ⟨139, true, (152439/1000000)⟩, ⟨129, true, (130127/1000000)⟩, ⟨356, true, (26799/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [78, 32, 4, 35, 2, 42, 34], ⟨36, true, (24973/200000)⟩⟩, ⟨.polynomial 25, [49, 36, 79, 13, 82, 43, 35], ⟨346, true, (44581/200000)⟩⟩, ⟨.polynomial 81, [56, 87, 7, 15, 83, 29, 53], ⟨289, true, (198657/500000)⟩⟩, ⟨.polynomial 82, [12, 28, 57, 94, 91, 58, 53], ⟨49, true, (363793/1000000)⟩⟩, ⟨.polynomial 27, [79, 29, 77, 84, 58, 83, 66], ⟨179, true, (46047/250000)⟩⟩, ⟨.polynomial 30, [35, 83, 59, 91, 11, 3, 69], ⟨136, true, (3761/31250)⟩⟩, ⟨.polynomial 31, [62, 84, 27, 23, 89, 87, 46], ⟨359, true, (1533/4000)⟩⟩, ⟨.polynomial 83, [14, 61, 85, 29, 0, 56, 58], ⟨569, true, (201621/1000000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (201621/1000000)⟩, ⟨359, true, (1533/4000)⟩, ⟨136, true, (3761/31250)⟩, ⟨179, true, (46047/250000)⟩, ⟨49, true, (363793/1000000)⟩, ⟨289, true, (198657/500000)⟩, ⟨346, true, (44581/200000)⟩, ⟨36, true, (24973/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [52, 62, 31, 57, 86, 83, 59], ⟨679, true, (158989/1000000)⟩⟩, ⟨.polynomial 85, [101, 57, 15, 12, 97, 10, 47], ⟨29, true, (103831/500000)⟩⟩, ⟨.polynomial 86, [101, 85, 99, 21, 100, 87, 60], ⟨47, true, (52009/500000)⟩⟩, ⟨.polynomial 87, [61, 75, 29, 65, 63, 87, 92], ⟨125, false, (11292/15625)⟩⟩, ⟨.polynomial 88, [30, 85, 91, 96, 47, 88, 73], ⟨257, true, (102717/1000000)⟩⟩, ⟨.polynomial 89, [42, 86, 41, 89, 0, 67, 77], ⟨157, true, (15559/125000)⟩⟩, ⟨.polynomial 90, [15, 103, 17, 43, 55, 36, 83], ⟨156, true, (179667/1000000)⟩⟩, ⟨.polynomial 32, [31, 7, 96, 98, 32, 36, 79], ⟨356, true, (141063/1000000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (141063/1000000)⟩, ⟨156, true, (179667/1000000)⟩, ⟨157, true, (15559/125000)⟩, ⟨257, true, (102717/1000000)⟩, ⟨125, false, (11292/15625)⟩, ⟨47, true, (52009/500000)⟩, ⟨29, true, (103831/500000)⟩, ⟨679, true, (158989/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨356, true, (141063/1000000)⟩, ⟨156, true, (179667/1000000)⟩, ⟨157, true, (15559/125000)⟩, ⟨125, false, (11292/15625)⟩, ⟨47, true, (52009/500000)⟩, ⟨29, true, (103831/500000)⟩, ⟨679, true, (158989/1000000)⟩, ⟨569, true, (201621/1000000)⟩, ⟨136, true, (3761/31250)⟩, ⟨179, true, (46047/250000)⟩, ⟨49, true, (363793/1000000)⟩, ⟨289, true, (198657/500000)⟩, ⟨346, true, (44581/200000)⟩, ⟨36, true, (24973/200000)⟩, ⟨268, true, (138543/1000000)⟩, ⟨246, true, (199353/1000000)⟩, ⟨46, true, (157557/1000000)⟩, ⟨139, true, (152439/1000000)⟩, ⟨129, true, (130127/1000000)⟩, ⟨14, true, (8423/62500)⟩, ⟨148, true, (40051/200000)⟩, ⟨347, true, (38181/200000)⟩, ⟨247, true, (18931/100000)⟩, ⟨248, true, (113617/1000000)⟩, ⟨234, true, (110469/1000000)⟩, ⟨235, true, (126191/1000000)⟩, ⟨379, true, (176787/500000)⟩, ⟨127, true, (190757/500000)⟩, ⟨124, true, (95531/200000)⟩, ⟨34, true, (229529/500000)⟩, ⟨379, false, (8569/15625)⟩, ⟨279, false, (115057/200000)⟩, ⟨237, true, (106843/1000000)⟩, ⟨79, false, (553073/1000000)⟩, ⟨468, true, (33037/250000)⟩, ⟨126, true, (71897/500000)⟩, ⟨26, true, (5373/40000)⟩, ⟨267, true, (5187/50000)⟩, ⟨368, true, (6943/50000)⟩, ⟨367, true, (119049/1000000)⟩, ⟨17, true, (6307/62500)⟩, ⟨469, true, (22599/62500)⟩, ⟨146, true, (87193/500000)⟩, ⟨134, false, (140069/200000)⟩, ⟨123, true, (21567/200000)⟩, ⟨169, true, (36399/250000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (343342967453/605000000000)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 25, 26, 27, 28, 29, 32, 34, 39, 44, 46, 47, 49, 50, 51, 52, 53, 55, 57, 58, 59, 60, 62, 64, 65, 67, 68, 69, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 34, [15, 40, 16, 27, 36, 60, 54], ⟨167, true, (16797/125000)⟩⟩, ⟨.polynomial 91, [24, 10, 58, 28, 12, 61, 51], ⟨178, true, (187473/1000000)⟩⟩, ⟨.polynomial 92, [30, 73, 21, 16, 77, 36, 56], ⟨168, true, (437/4000)⟩⟩, ⟨.polynomial 36, [71, 74, 13, 17, 8, 37, 57], ⟨689, true, (41271/200000)⟩⟩, ⟨.polynomial 93, [28, 49, 32, 67, 48, 45, 47], ⟨269, true, (35517/250000)⟩⟩, ⟨.polynomial 94, [34, 14, 24, 31, 79, 63, 48], ⟨79, true, (100559/500000)⟩⟩, ⟨.polynomial 37, [42, 22, 21], ⟨24, true, (98247/200000)⟩⟩, ⟨.polynomial 95, [20, 78, 45], ⟨38, true, (14269/40000)⟩⟩]
def state17 : List Endpoint := [⟨38, true, (14269/40000)⟩, ⟨24, true, (98247/200000)⟩, ⟨79, true, (100559/500000)⟩, ⟨269, true, (35517/250000)⟩, ⟨689, true, (41271/200000)⟩, ⟨168, true, (437/4000)⟩, ⟨178, true, (187473/1000000)⟩, ⟨167, true, (16797/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 39, [12, 2, 66], ⟨49, true, (49767/125000)⟩⟩, ⟨.polynomial 96, [24, 44, 51], ⟨124, true, (517533/1000000)⟩⟩, ⟨.polynomial 97, [77, 45, 11], ⟨125, true, (416461/1000000)⟩⟩, ⟨.polynomial 43, [46, 48, 10], ⟨127, true, (38191/100000)⟩⟩, ⟨.polynomial 44, [49, 7, 18], ⟨279, true, (404797/1000000)⟩⟩, ⟨.polynomial 45, [34, 77, 75], ⟨345, true, (75381/200000)⟩⟩, ⟨.polynomial 98, [26, 22, 56], ⟨134, true, (517643/1000000)⟩⟩, ⟨.polynomial 46, [27, 63, 78], ⟨469, false, (20937/40000)⟩⟩]
def state18 : List Endpoint := [⟨469, false, (20937/40000)⟩, ⟨134, true, (517643/1000000)⟩, ⟨345, true, (75381/200000)⟩, ⟨279, true, (404797/1000000)⟩, ⟨127, true, (38191/100000)⟩, ⟨125, true, (416461/1000000)⟩, ⟨124, true, (517533/1000000)⟩, ⟨49, true, (49767/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 99, [16, 24, 17], ⟨135, true, (220541/500000)⟩⟩, ⟨.polynomial 48, [17, 80, 24], ⟨359, true, (108921/250000)⟩⟩, ⟨.polynomial 100, [26, 57, 17], ⟨137, true, (373777/1000000)⟩⟩, ⟨.polynomial 49, [58, 82, 25], ⟨379, true, (185519/500000)⟩⟩, ⟨.polynomial 50, [58, 83, 16], ⟨389, true, (87643/200000)⟩⟩, ⟨.polynomial 51, [83, 81, 23], ⟨145, true, (38809/125000)⟩⟩, ⟨.polynomial 52, [82, 80, 31], ⟨149, true, (92547/250000)⟩⟩, ⟨.polynomial 53, [0, 7], ⟨169, true, (90389/500000)⟩⟩]
def state19 : List Endpoint := [⟨169, true, (90389/500000)⟩, ⟨149, true, (92547/250000)⟩, ⟨145, true, (38809/125000)⟩, ⟨389, true, (87643/200000)⟩, ⟨379, true, (185519/500000)⟩, ⟨137, true, (373777/1000000)⟩, ⟨359, true, (108921/250000)⟩, ⟨135, true, (220541/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [48], ⟨123, true, (110469/1000000)⟩⟩, ⟨.polynomial 55, [3], ⟨134, false, (86191/125000)⟩⟩, ⟨.polynomial 55, [11], ⟨145, false, (482357/1000000)⟩⟩, ⟨.polynomial 56, [13], ⟨135, false, (124619/200000)⟩⟩, ⟨.polynomial 56, [11], ⟨345, false, (279459/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [83, 44, 45, 65, 21, 98, 95], ⟨368, true, (84597/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [84, 45, 46, 66, 103, 19, 8], ⟨156, true, (52299/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 45, 102, 67, 50, 21, 51], ⟨146, true, (26487/125000)⟩⟩]
def state20 : List Endpoint := [⟨146, true, (26487/125000)⟩, ⟨156, true, (52299/250000)⟩, ⟨368, true, (84597/500000)⟩, ⟨345, false, (279459/500000)⟩, ⟨135, false, (124619/200000)⟩, ⟨145, false, (482357/1000000)⟩, ⟨134, false, (86191/125000)⟩, ⟨123, true, (110469/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 46, 103, 68, 72, 20, 30], ⟨167, true, (33303/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [84, 3, 104, 46, 37, 54, 92], ⟨467, true, (112057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [85, 4, 105, 47, 25, 99, 91], ⟨469, true, (190537/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [86, 5, 106, 48, 29, 15, 90], ⟨679, true, (33941/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [86, 1, 31, 51, 111, 55, 108], ⟨16, true, (9977/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 95, 24, 59, 106, 103, 16], ⟨378, true, (167561/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [88, 96, 25, 60, 56, 15], ⟨179, true, (184773/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [42, 8, 74, 106, 71, 103, 20], ⟨367, true, (133139/1000000)⟩⟩]
def state21 : List Endpoint := [⟨367, true, (133139/1000000)⟩, ⟨179, true, (184773/1000000)⟩, ⟨378, true, (167561/1000000)⟩, ⟨16, true, (9977/100000)⟩, ⟨679, true, (33941/200000)⟩, ⟨469, true, (190537/500000)⟩, ⟨467, true, (112057/1000000)⟩, ⟨167, true, (33303/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨367, true, (133139/1000000)⟩, ⟨179, true, (184773/1000000)⟩, ⟨378, true, (167561/1000000)⟩, ⟨16, true, (9977/100000)⟩, ⟨679, true, (33941/200000)⟩, ⟨469, true, (190537/500000)⟩, ⟨467, true, (112057/1000000)⟩, ⟨167, true, (33303/200000)⟩, ⟨146, true, (26487/125000)⟩, ⟨156, true, (52299/250000)⟩, ⟨345, false, (279459/500000)⟩, ⟨135, false, (124619/200000)⟩, ⟨145, false, (482357/1000000)⟩, ⟨134, false, (86191/125000)⟩, ⟨123, true, (110469/1000000)⟩, ⟨169, true, (90389/500000)⟩, ⟨149, true, (92547/250000)⟩, ⟨145, true, (38809/125000)⟩, ⟨389, true, (87643/200000)⟩, ⟨359, true, (108921/250000)⟩, ⟨135, true, (220541/500000)⟩, ⟨134, true, (517643/1000000)⟩, ⟨127, true, (38191/100000)⟩, ⟨24, true, (98247/200000)⟩, ⟨269, true, (35517/250000)⟩, ⟨168, true, (437/4000)⟩, ⟨356, true, (141063/1000000)⟩, ⟨29, true, (103831/500000)⟩, ⟨136, true, (3761/31250)⟩, ⟨246, true, (199353/1000000)⟩, ⟨46, true, (157557/1000000)⟩, ⟨139, true, (152439/1000000)⟩, ⟨129, true, (130127/1000000)⟩, ⟨347, true, (38181/200000)⟩, ⟨234, true, (110469/1000000)⟩, ⟨235, true, (126191/1000000)⟩, ⟨379, false, (8569/15625)⟩, ⟨279, false, (115057/200000)⟩, ⟨79, false, (553073/1000000)⟩, ⟨267, true, (5187/50000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (343342967453/605000000000)⟩, ⟨249, false, (220/251)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 28, 33, 35, 37, 40, 45, 48, 55, 56, 57, 58, 61, 64, 65, 70, 71, 73, 77, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 114, 115, 116] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,9, false⟩, [37, 4, 24, 39, 45, 38], ⟨69, false, (92977/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [38, 5, 25, 40, 35, 34, 59], ⟨346, true, (235559/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [39, 6, 26, 41, 63, 4, 20], ⟨368, true, (5427/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [13, 58, 60, 36, 65, 32, 63], ⟨267, true, (13837/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [14, 59, 61, 37, 24, 21], ⟨157, true, (125053/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [18, 13, 33, 3, 18], ⟨346, false, (2233/6250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [48, 11, 62, 4, 73, 29, 33], ⟨26, true, (33861/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,4, true⟩, [49, 12, 63, 5, 41, 51], ⟨246, false, (165637/500000)⟩⟩]
def state22 : List Endpoint := [⟨246, false, (165637/500000)⟩, ⟨26, true, (33861/200000)⟩, ⟨346, false, (2233/6250)⟩, ⟨157, true, (125053/1000000)⟩, ⟨267, true, (13837/125000)⟩, ⟨368, true, (5427/31250)⟩, ⟨346, true, (235559/1000000)⟩, ⟨69, false, (92977/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [50, 13, 64, 6, 50], ⟨469, false, (510771/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, false⟩, [51, 14, 65, 7, 28, 63], ⟨569, true, (104057/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 8,9, true⟩, [52, 15, 66, 8, 51, 60], ⟨689, false, (388983/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [47, 15, 67, 11, 25, 33, 43], ⟨126, true, (20159/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [48, 16, 68, 12, 25, 65, 28], ⟨146, false, (299561/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [49, 17, 69, 13, 72, 65, 63], ⟨468, true, (27631/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [26, 9, 67, 69, 48, 49, 28], ⟨237, true, (227/2000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [55, 16, 66, 68, 59, 47], ⟨279, false, (572229/1000000)⟩⟩]
def state23 : List Endpoint := [⟨279, false, (572229/1000000)⟩, ⟨237, true, (227/2000)⟩, ⟨468, true, (27631/200000)⟩, ⟨146, false, (299561/1000000)⟩, ⟨126, true, (20159/125000)⟩, ⟨689, false, (388983/1000000)⟩, ⟨569, true, (104057/500000)⟩, ⟨469, false, (510771/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [56, 17, 67, 69, 37, 74], ⟨347, true, (195771/1000000)⟩⟩, ⟨.polynomial 101, [8, 16], ⟨49, false, (99797/125000)⟩⟩, ⟨.polynomial 57, [11, 48, 47], ⟨24, true, (105243/200000)⟩⟩, ⟨.polynomial 60, [48, 7, 27], ⟨124, true, (572521/1000000)⟩⟩, ⟨.polynomial 102, [49, 44, 25], ⟨249, true, (144499/200000)⟩⟩, ⟨.polynomial 62, [9, 17, 28], ⟨127, true, (438483/1000000)⟩⟩, ⟨.polynomial 103, [5, 79, 77], ⟨345, true, (381771/1000000)⟩⟩, ⟨.polynomial 64, [21, 51, 31], ⟨134, true, (567807/1000000)⟩⟩]
def state24 : List Endpoint := [⟨134, true, (567807/1000000)⟩, ⟨345, true, (381771/1000000)⟩, ⟨127, true, (438483/1000000)⟩, ⟨249, true, (144499/200000)⟩, ⟨124, true, (572521/1000000)⟩, ⟨24, true, (105243/200000)⟩, ⟨49, false, (99797/125000)⟩, ⟨347, true, (195771/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 104, [22, 80, 29], ⟨349, true, (709633/1000000)⟩⟩, ⟨.polynomial 105, [51, 53, 34], ⟨135, true, (470611/1000000)⟩⟩, ⟨.polynomial 65, [52, 82, 16], ⟨359, true, (442177/1000000)⟩⟩, ⟨.polynomial 66, [55, 24, 52], ⟨138, true, (201633/500000)⟩⟩, ⟨.polynomial 67, [28, 84, 32], ⟨379, true, (98961/250000)⟩⟩, ⟨.polynomial 68, [84, 82, 24], ⟨145, true, (311053/1000000)⟩⟩, ⟨.polynomial 69, [85, 36, 79], ⟨456, true, (298057/1000000)⟩⟩, ⟨.polynomial 106, [84, 82, 32], ⟨149, true, (370773/1000000)⟩⟩]
def state25 : List Endpoint := [⟨149, true, (370773/1000000)⟩, ⟨456, true, (298057/1000000)⟩, ⟨145, true, (311053/1000000)⟩, ⟨379, true, (98961/250000)⟩, ⟨138, true, (201633/500000)⟩, ⟨359, true, (442177/1000000)⟩, ⟨135, true, (470611/1000000)⟩, ⟨349, true, (709633/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨149, true, (370773/1000000)⟩, ⟨456, true, (298057/1000000)⟩, ⟨145, true, (311053/1000000)⟩, ⟨379, true, (98961/250000)⟩, ⟨138, true, (201633/500000)⟩, ⟨359, true, (442177/1000000)⟩, ⟨135, true, (470611/1000000)⟩, ⟨349, true, (709633/1000000)⟩, ⟨134, true, (567807/1000000)⟩, ⟨345, true, (381771/1000000)⟩, ⟨127, true, (438483/1000000)⟩, ⟨249, true, (144499/200000)⟩, ⟨124, true, (572521/1000000)⟩, ⟨24, true, (105243/200000)⟩, ⟨49, false, (99797/125000)⟩, ⟨279, false, (572229/1000000)⟩, ⟨237, true, (227/2000)⟩, ⟨468, true, (27631/200000)⟩, ⟨146, false, (299561/1000000)⟩, ⟨689, false, (388983/1000000)⟩, ⟨469, false, (510771/1000000)⟩, ⟨246, false, (165637/500000)⟩, ⟨346, false, (2233/6250)⟩, ⟨267, true, (13837/125000)⟩, ⟨346, true, (235559/1000000)⟩, ⟨367, true, (133139/1000000)⟩, ⟨16, true, (9977/100000)⟩, ⟨469, true, (190537/500000)⟩, ⟨345, false, (279459/500000)⟩, ⟨135, false, (124619/200000)⟩, ⟨134, false, (86191/125000)⟩, ⟨123, true, (110469/1000000)⟩, ⟨169, true, (90389/500000)⟩, ⟨168, true, (437/4000)⟩, ⟨136, true, (3761/31250)⟩, ⟨246, true, (199353/1000000)⟩, ⟨46, true, (157557/1000000)⟩, ⟨139, true, (152439/1000000)⟩, ⟨234, true, (110469/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (343342967453/605000000000)⟩, ⟨249, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 26, 28, 30, 32, 35, 37, 42, 43, 45, 46, 47, 57, 60, 61, 62, 63, 66, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [38, 37, 31, 7, 30], ⟨239, true, (2158/15625)⟩⟩, ⟨.polynomial 4, [58, 8, 0, 56, 41], ⟨234, true, (114261/1000000)⟩⟩, ⟨.polynomial 107, [16, 20, 38, 2, 29], ⟨14, false, (474303/1000000)⟩⟩, ⟨.polynomial 5, [1, 51, 14, 58, 44], ⟨248, true, (23607/200000)⟩⟩, ⟨.polynomial 6, [16, 53, 15, 54, 43], ⟨247, true, (209243/1000000)⟩⟩, ⟨.polynomial 108, [17, 53, 1, 5, 48], ⟨148, true, (58043/250000)⟩⟩, ⟨.polynomial 7, [14, 55, 13, 56, 45], ⟨347, true, (206403/1000000)⟩⟩, ⟨.polynomial 10, [69, 7, 67, 19, 49], ⟨14, true, (154581/1000000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (154581/1000000)⟩, ⟨347, true, (206403/1000000)⟩, ⟨148, true, (58043/250000)⟩, ⟨247, true, (209243/1000000)⟩, ⟨248, true, (23607/200000)⟩, ⟨14, false, (474303/1000000)⟩, ⟨234, true, (114261/1000000)⟩, ⟨239, true, (2158/15625)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 10, [70, 8, 68, 20, 5], ⟨129, true, (92479/500000)⟩⟩, ⟨.polynomial 109, [1, 42, 35, 3, 27], ⟨18, true, (133701/1000000)⟩⟩, ⟨.polynomial 75, [46, 44, 36, 34, 28], ⟨36, true, (70877/500000)⟩⟩, ⟨.polynomial 110, [47, 43, 37, 38, 29], ⟨69, true, (111/500)⟩⟩, ⟨.polynomial 111, [71, 39, 0, 29, 31], ⟨46, true, (42489/250000)⟩⟩, ⟨.polynomial 76, [71, 14, 69, 37, 34], ⟨356, true, (37451/250000)⟩⟩, ⟨.polynomial 112, [72, 41, 49, 67, 36], ⟨269, true, (30217/200000)⟩⟩, ⟨.polynomial 13, [14, 15, 6, 22, 58], ⟨139, true, (20817/100000)⟩⟩]
def state27 : List Endpoint := [⟨139, true, (20817/100000)⟩, ⟨269, true, (30217/200000)⟩, ⟨356, true, (37451/250000)⟩, ⟨46, true, (42489/250000)⟩, ⟨69, true, (111/500)⟩, ⟨36, true, (70877/500000)⟩, ⟨18, true, (133701/1000000)⟩, ⟨129, true, (92479/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 18, [16, 5, 0, 3, 23, 42, 46], ⟨69, true, (230213/1000000)⟩⟩, ⟨.polynomial 19, [72, 0, 65, 6, 24, 76, 57], ⟨46, true, (22999/125000)⟩⟩, ⟨.polynomial 113, [44, 14, 77, 30, 8, 53, 63], ⟨168, true, (132861/1000000)⟩⟩, ⟨.polynomial 24, [43, 10, 46, 50, 72, 31, 60], ⟨126, true, (331/2000)⟩⟩, ⟨.polynomial 78, [29, 0, 22, 78, 28, 76, 49], ⟨246, true, (3634/15625)⟩⟩, ⟨.polynomial 79, [15, 79, 25, 0, 76, 1, 51], ⟨268, true, (23707/125000)⟩⟩, ⟨.polynomial 114, [74, 7, 71, 78, 73, 45, 43], ⟨579, true, (99599/1000000)⟩⟩, ⟨.polynomial 25, [50, 39, 76, 18, 30, 46, 38], ⟨346, true, (61717/250000)⟩⟩]
def state28 : List Endpoint := [⟨346, true, (61717/250000)⟩, ⟨579, true, (99599/1000000)⟩, ⟨268, true, (23707/125000)⟩, ⟨246, true, (3634/15625)⟩, ⟨126, true, (331/2000)⟩, ⟨168, true, (132861/1000000)⟩, ⟨46, true, (22999/125000)⟩, ⟨69, true, (230213/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨346, true, (61717/250000)⟩, ⟨579, true, (99599/1000000)⟩, ⟨268, true, (23707/125000)⟩, ⟨246, true, (3634/15625)⟩, ⟨126, true, (331/2000)⟩, ⟨168, true, (132861/1000000)⟩, ⟨46, true, (22999/125000)⟩, ⟨139, true, (20817/100000)⟩, ⟨356, true, (37451/250000)⟩, ⟨129, true, (92479/500000)⟩, ⟨14, true, (154581/1000000)⟩, ⟨347, true, (206403/1000000)⟩, ⟨148, true, (58043/250000)⟩, ⟨234, true, (114261/1000000)⟩, ⟨239, true, (2158/15625)⟩, ⟨149, true, (370773/1000000)⟩, ⟨456, true, (298057/1000000)⟩, ⟨145, true, (311053/1000000)⟩, ⟨379, true, (98961/250000)⟩, ⟨359, true, (442177/1000000)⟩, ⟨135, true, (470611/1000000)⟩, ⟨349, true, (709633/1000000)⟩, ⟨127, true, (438483/1000000)⟩, ⟨124, true, (572521/1000000)⟩, ⟨24, true, (105243/200000)⟩, ⟨279, false, (572229/1000000)⟩, ⟨237, true, (227/2000)⟩, ⟨146, false, (299561/1000000)⟩, ⟨469, false, (510771/1000000)⟩, ⟨267, true, (13837/125000)⟩, ⟨367, true, (133139/1000000)⟩, ⟨16, true, (9977/100000)⟩, ⟨469, true, (190537/500000)⟩, ⟨345, false, (279459/500000)⟩, ⟨134, false, (86191/125000)⟩, ⟨123, true, (110469/1000000)⟩, ⟨169, true, (90389/500000)⟩, ⟨389, false, (69/100)⟩, ⟨249, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 8, 10, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 29, 30, 31, 34, 36, 37, 39, 40, 42, 44, 47, 49, 50, 51, 52, 54, 55, 56, 64, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 85] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 115, [36, 26, 46, 22, 7, 29, 25], ⟨136, true, (147389/1000000)⟩⟩, ⟨.polynomial 27, [45, 20, 44, 21, 16, 48, 34], ⟨179, true, (8543/40000)⟩⟩, ⟨.polynomial 116, [26, 1, 5, 54, 8, 37, 36], ⟨26, true, (86663/500000)⟩⟩, ⟨.polynomial 30, [26, 49, 18, 53, 12, 3, 41], ⟨136, true, (152181/1000000)⟩⟩, ⟨.polynomial 117, [1, 16, 6, 14, 55, 27, 43], ⟨146, true, (106677/500000)⟩⟩, ⟨.polynomial 118, [55, 20, 51, 28, 19, 0, 39], ⟨269, true, (169961/1000000)⟩⟩, ⟨.polynomial 83, [14, 21, 52, 23, 25, 1, 40], ⟨569, true, (64831/250000)⟩⟩, ⟨.polynomial 84, [37, 22, 25, 2, 53, 51, 41], ⟨679, true, (206617/1000000)⟩⟩]
def state29 : List Endpoint := [⟨679, true, (206617/1000000)⟩, ⟨569, true, (64831/250000)⟩, ⟨269, true, (169961/1000000)⟩, ⟨146, true, (106677/500000)⟩, ⟨136, true, (152181/1000000)⟩, ⟨26, true, (86663/500000)⟩, ⟨179, true, (8543/40000)⟩, ⟨136, true, (147389/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 32, [21, 1, 29, 57, 22, 24, 46], ⟨356, true, (78033/500000)⟩⟩, ⟨.polynomial 119, [4, 10, 45, 54, 24, 50, 37], ⟨157, true, (35507/250000)⟩⟩, ⟨.polynomial 120, [58, 46, 52, 6, 31, 15, 47], ⟨146, true, (222541/1000000)⟩⟩, ⟨.polynomial 121, [21, 3, 42, 54, 17, 9, 38], ⟨79, true, (67193/250000)⟩⟩, ⟨.polynomial 96, [15, 16, 1], ⟨124, true, (620617/1000000)⟩⟩, ⟨.polynomial 44, [42, 7, 5], ⟨279, true, (243637/500000)⟩⟩, ⟨.polynomial 45, [25, 61, 59], ⟨345, true, (392403/1000000)⟩⟩, ⟨.polynomial 46, [15, 61, 47], ⟨349, true, (360471/500000)⟩⟩]
def state30 : List Endpoint := [⟨349, true, (360471/500000)⟩, ⟨345, true, (392403/1000000)⟩, ⟨279, true, (243637/500000)⟩, ⟨124, true, (620617/1000000)⟩, ⟨79, true, (67193/250000)⟩, ⟨146, true, (222541/1000000)⟩, ⟨157, true, (35507/250000)⟩, ⟨356, true, (78033/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨349, true, (360471/500000)⟩, ⟨345, true, (392403/1000000)⟩, ⟨279, true, (243637/500000)⟩, ⟨124, true, (620617/1000000)⟩, ⟨79, true, (67193/250000)⟩, ⟨157, true, (35507/250000)⟩, ⟨356, true, (78033/500000)⟩, ⟨269, true, (169961/1000000)⟩, ⟨136, true, (152181/1000000)⟩, ⟨26, true, (86663/500000)⟩, ⟨268, true, (23707/125000)⟩, ⟨14, true, (154581/1000000)⟩, ⟨347, true, (206403/1000000)⟩, ⟨148, true, (58043/250000)⟩, ⟨234, true, (114261/1000000)⟩, ⟨279, false, (572229/1000000)⟩, ⟨267, true, (13837/125000)⟩, ⟨28, false, (31657/55000)⟩, ⟨789, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 6, 7, 10, 12, 13, 18, 26, 27, 28, 29, 41, 45, 55, 56, 60, 61, 67] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [20, 19, 5], ⟨145, true, (82007/250000)⟩⟩, ⟨.polynomial 55, [0], ⟨134, false, (167993/250000)⟩⟩, ⟨.polynomial 56, [3], ⟨135, false, (607597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [20, 13, 24, 12, 14, 6, 16], ⟨146, true, (126623/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [21, 14, 25, 13, 8, 6, 22], ⟨679, true, (107311/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [20, 0, 12, 21, 19, 17, 5], ⟨346, true, (258989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [4, 2, 14, 0, 7, 3], ⟨356, false, (152143/1000000)⟩⟩]
def state31 : List Endpoint := [⟨356, false, (152143/1000000)⟩, ⟨346, true, (258989/1000000)⟩, ⟨679, true, (107311/500000)⟩, ⟨146, true, (126623/500000)⟩, ⟨135, false, (607597/1000000)⟩, ⟨134, false, (167993/250000)⟩, ⟨145, true, (82007/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact false_of_endpoints (index := areaIndex (3,5,6))
    (l := 13) (u := 0) (low := (78033/500000)) (high := (152143/1000000))
    hstate31 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmpppmpm
