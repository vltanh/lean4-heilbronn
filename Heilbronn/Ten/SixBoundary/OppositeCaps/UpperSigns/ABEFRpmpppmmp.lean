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

/-! The scalar contradiction of the AB/EF route Rpmpppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmpppmmp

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,3,9) false, Bracket.fact (7,2,9) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf13 : SFact.Holds W (Bracket.fact (7,2,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 2) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 1) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,2,9) false
    exact h
  let tb14 := (Bracket.fact (7,2,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,3,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 3) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 2) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 3 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,4,9)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,3,9) false
    exact h
  let tb15 := (Bracket.fact (7,3,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb16 := (Bracket.fact (4,6,0) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb17 := (Bracket.fact (6,8,2) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb18 := (Bracket.fact (7,8,0) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb19 := (Bracket.fact (7,8,2) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,8,9) false
    exact h
  let tb20 := (Bracket.fact (7,8,9) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb21 := (Bracket.fact (7,8,1) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (343342967453/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨16, false, (118653633/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (19290539353/94909375000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 4 5 1 true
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (118653633/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((118653633/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (19290539353/94909375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-19290539353/94909375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [[(-1,[234, 259]), (1,[235, 249]), (-1,[239, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(1,[247, 579]), (-1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (1,[569, 24]), (-1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 3 4 5 7 9
def clause : Clause := [[(-1,[457, 239]), (-1,[579, 234]), (-1,[479, 235]), (1,[459, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (-1,[349, 256]), (1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := earSupportTerms (1,5,4,6,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (2,3,4,5,9) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := earSupportTerms (1,9,5,4,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [[(1,[134, 189]), (-1,[138, 149]), (-1,[139, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(1,[145, 379]), (-1,[159, 347]), (-1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (5,1,0,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (5,9,0,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (5,6,2,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.supportPent (1,9,5,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [[(-1,[245, 479]), (1,[247, 459]), (-1,[249, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,3,7,8,9⟩
def clause : Clause := [[(1,[137, 189]), (-1,[138, 179]), (-1,[139, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(1,[247, 789]), (-1,[278, 479]), (-1,[279, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [[(1,[137, 69]), (-1,[179, 36]), (-1,[379, 16]), (-1,[139, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 7 0 1 6 8
def clause : Clause := [[(-1,[16, 278]), (1,[168, 27]), (-1,[68, 127]), (-1,[18, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (-1,[568, 123]), (1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 8 3 5 1 9
def clause : Clause := [[(1,[135, 689]), (-1,[159, 368]), (-1,[139, 568]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (2,6,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.supportPent (5,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,0,4,5,6⟩
def clause : Clause := [[(1,[14, 156]), (-1,[15, 146]), (-1,[16, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.supportPent (1,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 1 0 5 8 9
def clause : Clause := [[(-1,[58, 139]), (-1,[589, 13]), (1,[89, 135]), (-1,[59, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (1,[257, 137]), (-1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 7 2 5 8 9
def clause : Clause := [[(-1,[258, 479]), (1,[589, 247]), (-1,[289, 457]), (-1,[259, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.supportPent (4,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(-1,[16, 258]), (1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (4,5,1,9)
def clause : Clause := [[(1,[145]), (-1,[149]), (-1,[459]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨1,0,5,6,8⟩
def clause : Clause := [[(-1,[15, 168]), (-1,[16, 158]), (1,[18, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(-1,[457, 179]), (1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C115

namespace C116
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨0,2,4,6,8⟩
def clause : Clause := [[(-1,[24, 68]), (-1,[26, 48]), (1,[28, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨4,1,7,8,9⟩
def clause : Clause := [[(1,[147, 489]), (-1,[148, 479]), (-1,[149, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(1,[134, 156]), (-1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(1,[134, 169]), (-1,[136, 149]), (-1,[139, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(1,[36, 146]), (-1,[46, 136]), (-1,[16, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(-1,[236, 167]), (1,[126, 367]), (-1,[267, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(-1,[145, 369]), (-1,[159, 346]), (1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 5 9 3 4 1 6
def clause : Clause := [[(1,[134, 569]), (-1,[146, 359]), (-1,[136, 459]), (-1,[346, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 6 8 0 2 5 1
def clause : Clause := [[(1,[25, 168]), (-1,[125, 68]), (-1,[15, 268]), (-1,[12, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    signed_clause hs C25.terms (by
      have h := p.upper_area.1
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C26.terms (by
      have h := p.upper_area.2
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C28.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C29.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 5 4 6 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 5 9 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 9 5 4 3 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,0,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    signed_clause hs C115.terms (by simpa [C115.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 43, 36], ⟨347, false, (194791/500000)⟩⟩, ⟨.polynomial 1, [1, 37, 31], ⟨579, false, (295373/1000000)⟩⟩, ⟨.polynomial 2, [65, 55, 61, 60, 15], ⟨235, true, (29603/250000)⟩⟩, ⟨.polynomial 3, [82, 48, 78, 50, 24], ⟨358, true, (17471/125000)⟩⟩, ⟨.polynomial 4, [51, 37, 50, 40, 5], ⟨347, true, (22731/200000)⟩⟩, ⟨.polynomial 5, [52, 37, 51, 39, 6], ⟨349, true, (125403/500000)⟩⟩, ⟨.polynomial 6, [52, 37, 51, 39, 5], ⟨148, true, (30879/250000)⟩⟩, ⟨.polynomial 7, [86, 43, 80, 50, 15], ⟨57, true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (22731/200000)⟩, ⟨148, true, (30879/250000)⟩, ⟨349, true, (125403/500000)⟩, ⟨347, true, (22731/200000)⟩, ⟨358, true, (17471/125000)⟩, ⟨235, true, (29603/250000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [52, 44, 51, 46, 16], ⟨157, true, (22731/200000)⟩⟩, ⟨.polynomial 9, [56, 37, 53, 43, 10], ⟨359, true, (125403/500000)⟩⟩, ⟨.polynomial 10, [51, 38, 50, 39, 16], ⟨189, true, (94301/1000000)⟩⟩, ⟨.polynomial 11, [65, 41, 59, 47, 9], ⟨247, true, (58563/500000)⟩⟩, ⟨.polynomial 12, [86, 46, 81, 6, 16], ⟨49, true, (8397/62500)⟩⟩, ⟨.polynomial 13, [7, 41, 53, 47, 17], ⟨149, true, (8397/62500)⟩⟩, ⟨.polynomial 14, [69, 1, 63, 87, 67, 85, 39], ⟨569, true, (93317/1000000)⟩⟩, ⟨.polynomial 15, [62, 83, 53, 92, 59, 86, 22], ⟨56, true, (104239/1000000)⟩⟩]
def state1 : List Endpoint := [⟨56, true, (104239/1000000)⟩, ⟨569, true, (93317/1000000)⟩, ⟨149, true, (8397/62500)⟩, ⟨49, true, (8397/62500)⟩, ⟨247, true, (58563/500000)⟩, ⟨189, true, (94301/1000000)⟩, ⟨359, true, (125403/500000)⟩, ⟨157, true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 75, 43, 79, 46, 13, 16], ⟨237, true, (47373/500000)⟩⟩, ⟨.polynomial 17, [64, 69, 55, 78, 63, 72, 23], ⟨246, true, (104239/1000000)⟩⟩, ⟨.polynomial 18, [51, 14, 49, 62, 11, 61, 26], ⟨178, true, (22223/200000)⟩⟩, ⟨.polynomial 19, [98, 49, 88, 14, 93, 55, 23], ⟨47, true, (20183/200000)⟩⟩, ⟨.polynomial 20, [64, 50, 48, 15, 60, 56, 24], ⟨147, true, (20183/200000)⟩⟩, ⟨.polynomial 21, [84, 6, 15, 76, 80, 58, 34], ⟨356, true, (62661/500000)⟩⟩, ⟨.polynomial 22, [2, 14, 58], ⟨45, true, (30757/100000)⟩⟩, ⟨.polynomial 23, [18, 66, 59], ⟨345, true, (59931/200000)⟩⟩]
def state2 : List Endpoint := [⟨345, true, (59931/200000)⟩, ⟨45, true, (30757/100000)⟩, ⟨356, true, (62661/500000)⟩, ⟨147, true, (20183/200000)⟩, ⟨47, true, (20183/200000)⟩, ⟨178, true, (22223/200000)⟩, ⟨246, true, (104239/1000000)⟩, ⟨237, true, (47373/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [60, 3, 15], ⟨145, true, (30757/100000)⟩⟩, ⟨.polynomial 25, [0], ⟨134, false, (69243/100000)⟩⟩, ⟨.polynomial 26, [2], ⟨135, false, (140069/200000)⟩⟩, ⟨.polynomial 27, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 28, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 29, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [54, 85, 14, 112, 106, 13, 73], ⟨367, true, (118333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [55, 86, 15, 113, 106, 91, 27], ⟨368, true, (124373/1000000)⟩⟩]
def state3 : List Endpoint := [⟨368, true, (124373/1000000)⟩, ⟨367, true, (118333/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (140069/200000)⟩, ⟨134, false, (69243/100000)⟩, ⟨145, true, (30757/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [55, 82, 96, 114, 104, 89, 25], ⟨146, true, (151479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [56, 83, 97, 115, 100, 84, 14], ⟨167, true, (6299/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [54, 2, 98, 111, 104, 78, 63], ⟨156, true, (164363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [55, 3, 99, 112, 100, 75, 24], ⟨169, true, (123263/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [55, 72, 28, 16, 61, 60], ⟨27, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [56, 73, 29, 17, 102, 23, 65], ⟨179, true, (99811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,7, false⟩, [54, 77, 87, 99, 26, 33, 68], ⟨467, true, (9853/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,9, false⟩, [53, 6, 91, 21, 87, 69, 1], ⟨679, true, (25191/200000)⟩⟩]
def state4 : List Endpoint := [⟨679, true, (25191/200000)⟩, ⟨467, true, (9853/100000)⟩, ⟨179, true, (99811/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨169, true, (123263/1000000)⟩, ⟨156, true, (164363/1000000)⟩, ⟨167, true, (6299/50000)⟩, ⟨146, true, (151479/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨679, true, (25191/200000)⟩, ⟨467, true, (9853/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨169, true, (123263/1000000)⟩, ⟨156, true, (164363/1000000)⟩, ⟨167, true, (6299/50000)⟩, ⟨146, true, (151479/1000000)⟩, ⟨368, true, (124373/1000000)⟩, ⟨367, true, (118333/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (140069/200000)⟩, ⟨134, false, (69243/100000)⟩, ⟨145, true, (30757/100000)⟩, ⟨345, true, (59931/200000)⟩, ⟨45, true, (30757/100000)⟩, ⟨356, true, (62661/500000)⟩, ⟨147, true, (20183/200000)⟩, ⟨47, true, (20183/200000)⟩, ⟨246, true, (104239/1000000)⟩, ⟨359, true, (125403/500000)⟩, ⟨347, true, (22731/200000)⟩, ⟨235, true, (29603/250000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (343342967453/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨16, false, (118653633/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 30, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 74, 75, 76, 79, 80, 82, 83, 84, 85, 86, 89, 92, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 114, 117, 118, 119, 120, 121, 123, 124] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [36, 4, 65, 67, 74, 15, 63], ⟨346, true, (152619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [33, 57, 61, 23, 85, 17], ⟨57, true, (118271/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [34, 58, 62, 24, 76, 41], ⟨247, false, (113/250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [35, 59, 63, 25, 75, 23, 70], ⟨267, true, (18963/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [36, 60, 64, 26, 17, 16], ⟨137, false, (146477/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [37, 61, 65, 27, 68, 32], ⟨147, false, (321007/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [38, 62, 66, 28, 67, 20], ⟨157, true, (118271/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [20, 13, 66, 6, 28, 61, 58], ⟨569, true, (152503/1000000)⟩⟩]
def state5 : List Endpoint := [⟨569, true, (152503/1000000)⟩, ⟨157, true, (118271/1000000)⟩, ⟨147, false, (321007/1000000)⟩, ⟨137, false, (146477/250000)⟩, ⟨267, true, (18963/200000)⟩, ⟨247, false, (113/250)⟩, ⟨57, true, (118271/1000000)⟩, ⟨346, true, (152619/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [20, 12, 67, 25, 20], ⟨156, false, (482023/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 14, 17, 68, 97, 96, 95], ⟨26, true, (122523/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [39, 13, 67, 69, 70, 3, 60], ⟨567, true, (48203/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [38, 4, 29, 67, 26, 74], ⟨347, true, (121113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [39, 5, 30, 68, 25, 24], ⟨137, false, (14639/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [39, 63, 65, 69, 98, 97, 94], ⟨37, true, (153547/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [40, 64, 66, 70, 88, 37, 84], ⟨237, true, (33461/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [41, 65, 67, 71, 42, 66], ⟨157, false, (335213/1000000)⟩⟩]
def state6 : List Endpoint := [⟨157, false, (335213/1000000)⟩, ⟨237, true, (33461/250000)⟩, ⟨37, true, (153547/500000)⟩, ⟨137, false, (14639/25000)⟩, ⟨347, true, (121113/1000000)⟩, ⟨567, true, (48203/500000)⟩, ⟨26, true, (122523/1000000)⟩, ⟨156, false, (482023/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [42, 66, 68, 72, 22, 20, 19], ⟨167, true, (68327/500000)⟩⟩, ⟨.polynomial 30, [8, 58], ⟨15, false, (647517/1000000)⟩⟩, ⟨.polynomial 31, [88, 53], ⟨235, true, (20677/125000)⟩⟩, ⟨.polynomial 32, [77, 32], ⟨149, true, (174551/1000000)⟩⟩, ⟨.polynomial 33, [102, 100, 19], ⟨34, true, (338619/1000000)⟩⟩, ⟨.polynomial 34, [103, 96, 28], ⟨38, true, (310373/1000000)⟩⟩, ⟨.polynomial 35, [41, 20, 78], ⟨45, true, (156093/500000)⟩⟩, ⟨.polynomial 36, [90, 87, 15], ⟨259, true, (338503/1000000)⟩⟩]
def state7 : List Endpoint := [⟨259, true, (338503/1000000)⟩, ⟨45, true, (156093/500000)⟩, ⟨38, true, (310373/1000000)⟩, ⟨34, true, (338619/1000000)⟩, ⟨149, true, (174551/1000000)⟩, ⟨235, true, (20677/125000)⟩, ⟨15, false, (647517/1000000)⟩, ⟨167, true, (68327/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [20, 88, 24], ⟨279, true, (31377/100000)⟩⟩, ⟨.polynomial 0, [13, 85, 81], ⟨345, true, (307113/1000000)⟩⟩, ⟨.polynomial 38, [85, 34, 9], ⟨137, true, (347987/1000000)⟩⟩, ⟨.polynomial 39, [86, 34, 76], ⟨138, true, (310373/1000000)⟩⟩, ⟨.polynomial 40, [87, 85, 31], ⟨139, true, (309263/1000000)⟩⟩, ⟨.polynomial 41, [85, 47, 22], ⟨145, true, (156093/500000)⟩⟩, ⟨.polynomial 42, [86, 31, 19], ⟨456, true, (4499/15625)⟩⟩, ⟨.polynomial 43, [5, 3, 93, 92, 44], ⟨358, true, (97331/500000)⟩⟩]
def state8 : List Endpoint := [⟨358, true, (97331/500000)⟩, ⟨456, true, (4499/15625)⟩, ⟨145, true, (156093/500000)⟩, ⟨139, true, (309263/1000000)⟩, ⟨138, true, (310373/1000000)⟩, ⟨137, true, (347987/1000000)⟩, ⟨345, true, (307113/1000000)⟩, ⟨279, true, (31377/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 6, [95, 85, 94, 50, 57], ⟨148, true, (62703/500000)⟩⟩, ⟨.polynomial 7, [117, 89, 10, 93, 65], ⟨57, true, (119017/1000000)⟩⟩, ⟨.polynomial 44, [11, 85, 113, 88, 61], ⟨59, true, (95521/1000000)⟩⟩, ⟨.polynomial 8, [96, 91, 95, 5, 67], ⟨157, true, (119017/1000000)⟩⟩, ⟨.polynomial 9, [10, 87, 97, 90, 63], ⟨359, true, (63837/250000)⟩⟩, ⟨.polynomial 45, [124, 17, 113, 106, 71], ⟨14, true, (19631/200000)⟩⟩, ⟨.polynomial 46, [99, 5, 10, 8, 51], ⟨158, true, (216799/1000000)⟩⟩, ⟨.polynomial 47, [102, 90, 10, 9, 51], ⟨149, true, (24277/125000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (24277/125000)⟩, ⟨158, true, (216799/1000000)⟩, ⟨14, true, (19631/200000)⟩, ⟨359, true, (63837/250000)⟩, ⟨157, true, (119017/1000000)⟩, ⟨59, true, (95521/1000000)⟩, ⟨57, true, (119017/1000000)⟩, ⟨148, true, (62703/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [12, 0, 11, 7, 53], ⟨189, true, (28613/200000)⟩⟩, ⟨.polynomial 11, [107, 93, 16, 97, 65], ⟨247, true, (64037/500000)⟩⟩, ⟨.polynomial 49, [102, 60, 15, 98, 26], ⟨347, true, (124541/1000000)⟩⟩, ⟨.polynomial 15, [17, 121, 13, 125, 104, 123, 56], ⟨56, true, (140181/1000000)⟩⟩, ⟨.polynomial 50, [95, 126, 15, 0, 7, 122, 56], ⟨69, true, (108159/1000000)⟩⟩, ⟨.polynomial 17, [19, 110, 15, 117, 108, 112, 57], ⟨246, true, (34649/250000)⟩⟩, ⟨.polynomial 51, [7, 118, 18, 113, 14, 111, 58], ⟨268, true, (95853/1000000)⟩⟩, ⟨.polynomial 52, [24, 18, 101, 130, 12, 110, 59], ⟨49, true, (232793/1000000)⟩⟩]
def state10 : List Endpoint := [⟨49, true, (232793/1000000)⟩, ⟨268, true, (95853/1000000)⟩, ⟨246, true, (34649/250000)⟩, ⟨69, true, (108159/1000000)⟩, ⟨56, true, (140181/1000000)⟩, ⟨347, true, (124541/1000000)⟩, ⟨247, true, (64037/500000)⟩, ⟨189, true, (28613/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨49, true, (232793/1000000)⟩, ⟨268, true, (95853/1000000)⟩, ⟨246, true, (34649/250000)⟩, ⟨69, true, (108159/1000000)⟩, ⟨56, true, (140181/1000000)⟩, ⟨347, true, (124541/1000000)⟩, ⟨247, true, (64037/500000)⟩, ⟨189, true, (28613/200000)⟩, ⟨149, true, (24277/125000)⟩, ⟨14, true, (19631/200000)⟩, ⟨359, true, (63837/250000)⟩, ⟨157, true, (119017/1000000)⟩, ⟨59, true, (95521/1000000)⟩, ⟨57, true, (119017/1000000)⟩, ⟨148, true, (62703/500000)⟩, ⟨358, true, (97331/500000)⟩, ⟨456, true, (4499/15625)⟩, ⟨139, true, (309263/1000000)⟩, ⟨138, true, (310373/1000000)⟩, ⟨137, true, (347987/1000000)⟩, ⟨279, true, (31377/100000)⟩, ⟨259, true, (338503/1000000)⟩, ⟨38, true, (310373/1000000)⟩, ⟨34, true, (338619/1000000)⟩, ⟨235, true, (20677/125000)⟩, ⟨15, false, (647517/1000000)⟩, ⟨157, false, (335213/1000000)⟩, ⟨237, true, (33461/250000)⟩, ⟨37, true, (153547/500000)⟩, ⟨137, false, (14639/25000)⟩, ⟨26, true, (122523/1000000)⟩, ⟨569, true, (152503/1000000)⟩, ⟨147, false, (321007/1000000)⟩, ⟨247, false, (113/250)⟩, ⟨346, true, (152619/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨169, true, (123263/1000000)⟩, ⟨146, true, (151479/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (140069/200000)⟩, ⟨147, true, (20183/200000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (343342967453/605000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 38, 40, 42, 45, 47, 50, 51, 54, 57, 58, 59, 60, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 135, 136] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [67, 5, 8, 75, 70, 19, 45], ⟨379, true, (110091/500000)⟩⟩, ⟨.polynomial 54, [68, 35, 18, 17, 11, 38, 42], ⟨469, true, (50661/250000)⟩⟩, ⟨.polynomial 19, [100, 70, 14, 7, 97, 74, 50], ⟨47, true, (25669/250000)⟩⟩, ⟨.polynomial 55, [79, 72, 21, 75, 18, 45, 46], ⟨158, true, (225831/1000000)⟩⟩, ⟨.polynomial 20, [80, 72, 71, 9, 21, 76, 52], ⟨147, true, (105997/1000000)⟩⟩, ⟨.polynomial 56, [1, 78, 23, 36, 20, 41, 46], ⟨689, true, (65917/500000)⟩⟩, ⟨.polynomial 57, [36, 100, 8], ⟨24, true, (354119/1000000)⟩⟩, ⟨.polynomial 58, [103, 10, 80], ⟨39, true, (294159/1000000)⟩⟩]
def state11 : List Endpoint := [⟨39, true, (294159/1000000)⟩, ⟨24, true, (354119/1000000)⟩, ⟨689, true, (65917/500000)⟩, ⟨147, true, (105997/1000000)⟩, ⟨158, true, (225831/1000000)⟩, ⟨47, true, (25669/250000)⟩, ⟨469, true, (50661/250000)⟩, ⟨379, true, (110091/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [5, 21, 80], ⟨45, true, (314693/1000000)⟩⟩, ⟨.polynomial 59, [15, 90, 81], ⟨245, true, (157037/500000)⟩⟩, ⟨.polynomial 60, [12, 89, 8], ⟨249, true, (1357/3125)⟩⟩, ⟨.polynomial 61, [12, 90, 5], ⟨289, true, (320687/1000000)⟩⟩, ⟨.polynomial 23, [17, 87, 84], ⟨345, true, (310541/1000000)⟩⟩, ⟨.polynomial 62, [54, 30, 52], ⟨359, false, (320041/500000)⟩⟩, ⟨.polynomial 24, [86, 9, 25], ⟨145, true, (159007/500000)⟩⟩, ⟨.polynomial 63, [55], ⟨358, true, (1/5)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (1/5)⟩, ⟨145, true, (159007/500000)⟩, ⟨359, false, (320041/500000)⟩, ⟨345, true, (310541/1000000)⟩, ⟨289, true, (320687/1000000)⟩, ⟨249, true, (1357/3125)⟩, ⟨245, true, (157037/500000)⟩, ⟨45, true, (314693/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [37, 79], ⟨59, true, (110187/1000000)⟩⟩, ⟨.polynomial 65, [2, 57], ⟨158, true, (7519/31250)⟩⟩, ⟨.polynomial 66, [88, 58], ⟨589, true, (21109/100000)⟩⟩, ⟨.polynomial 67, [9, 59], ⟨258, true, (237627/1000000)⟩⟩, ⟨.polynomial 68, [36, 60], ⟨568, true, (217851/1000000)⟩⟩, ⟨.polynomial 69, [38, 50], ⟨179, true, (66121/500000)⟩⟩, ⟨.polynomial 25, [7], ⟨134, false, (340993/500000)⟩⟩, ⟨.polynomial 26, [10], ⟨135, false, (689459/1000000)⟩⟩]
def state13 : List Endpoint := [⟨135, false, (689459/1000000)⟩, ⟨134, false, (340993/500000)⟩, ⟨179, true, (66121/500000)⟩, ⟨568, true, (217851/1000000)⟩, ⟨258, true, (237627/1000000)⟩, ⟨589, true, (21109/100000)⟩, ⟨158, true, (7519/31250)⟩, ⟨59, true, (110187/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [88, 26, 118, 54, 7, 45, 94], ⟨569, true, (21367/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [88, 107, 29, 55, 48, 114, 12], ⟨346, true, (164733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [89, 108, 30, 56, 54, 53, 101], ⟨367, true, (65077/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [90, 109, 31, 57, 49, 113, 11], ⟨368, true, (70649/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [90, 29, 118, 58, 37, 112, 42], ⟨146, true, (2448/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [89, 1, 119, 125, 122, 105, 11], ⟨156, true, (85199/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [90, 2, 120, 126, 121, 47, 37], ⟨169, true, (4251/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,7, false⟩, [88, 104, 110, 118, 37, 36, 99], ⟨467, true, (101227/1000000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (101227/1000000)⟩, ⟨169, true, (4251/31250)⟩, ⟨156, true, (85199/500000)⟩, ⟨146, true, (2448/15625)⟩, ⟨368, true, (70649/500000)⟩, ⟨367, true, (65077/500000)⟩, ⟨346, true, (164733/1000000)⟩, ⟨569, true, (21367/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 7,9, false⟩, [87, 3, 112, 34, 52, 100, 10], ⟨679, true, (138667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [87, 31, 112, 35, 132, 42, 124], ⟨16, true, (46773/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [84, 106, 109, 39, 132, 25], ⟨57, true, (59711/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [85, 107, 110, 40, 27, 35, 18], ⟨79, true, (79861/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [86, 108, 111, 41, 123, 38, 118], ⟨267, true, (100367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [87, 109, 112, 42, 113, 22], ⟨157, true, (59979/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [88, 110, 113, 43, 55, 46, 105], ⟨179, true, (18037/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 10, 113, 13, 139, 32, 138], ⟨26, true, (128607/1000000)⟩⟩]
def state15 : List Endpoint := [⟨26, true, (128607/1000000)⟩, ⟨179, true, (18037/125000)⟩, ⟨157, true, (59979/500000)⟩, ⟨267, true, (100367/1000000)⟩, ⟨79, true, (79861/500000)⟩, ⟨57, true, (59711/500000)⟩, ⟨16, true, (46773/500000)⟩, ⟨679, true, (138667/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨26, true, (128607/1000000)⟩, ⟨179, true, (18037/125000)⟩, ⟨157, true, (59979/500000)⟩, ⟨267, true, (100367/1000000)⟩, ⟨79, true, (79861/500000)⟩, ⟨57, true, (59711/500000)⟩, ⟨16, true, (46773/500000)⟩, ⟨679, true, (138667/1000000)⟩, ⟨467, true, (101227/1000000)⟩, ⟨169, true, (4251/31250)⟩, ⟨156, true, (85199/500000)⟩, ⟨146, true, (2448/15625)⟩, ⟨368, true, (70649/500000)⟩, ⟨367, true, (65077/500000)⟩, ⟨346, true, (164733/1000000)⟩, ⟨569, true, (21367/125000)⟩, ⟨135, false, (689459/1000000)⟩, ⟨134, false, (340993/500000)⟩, ⟨568, true, (217851/1000000)⟩, ⟨258, true, (237627/1000000)⟩, ⟨589, true, (21109/100000)⟩, ⟨158, true, (7519/31250)⟩, ⟨59, true, (110187/1000000)⟩, ⟨359, false, (320041/500000)⟩, ⟨345, true, (310541/1000000)⟩, ⟨289, true, (320687/1000000)⟩, ⟨249, true, (1357/3125)⟩, ⟨245, true, (157037/500000)⟩, ⟨45, true, (314693/1000000)⟩, ⟨39, true, (294159/1000000)⟩, ⟨147, true, (105997/1000000)⟩, ⟨379, true, (110091/500000)⟩, ⟨49, true, (232793/1000000)⟩, ⟨69, true, (108159/1000000)⟩, ⟨56, true, (140181/1000000)⟩, ⟨189, true, (28613/200000)⟩, ⟨14, true, (19631/200000)⟩, ⟨148, true, (62703/500000)⟩, ⟨139, true, (309263/1000000)⟩, ⟨235, true, (20677/125000)⟩, ⟨15, false, (647517/1000000)⟩, ⟨157, false, (335213/1000000)⟩, ⟨147, false, (321007/1000000)⟩, ⟨247, false, (113/250)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (343342967453/605000000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 35, 39, 40, 43, 44, 47, 49, 54, 57, 64, 65, 66, 72, 73, 75, 78, 79, 80, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [17, 11, 77, 14, 54, 50], ⟨456, false, (124273/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [53, 10, 77, 78, 79, 3, 70], ⟨567, true, (96633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, false⟩, [52, 4, 32, 77, 63, 42], ⟨17, false, (611901/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [53, 5, 33, 78, 27, 84], ⟨347, true, (125763/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [54, 6, 34, 79, 21, 20], ⟨137, false, (288251/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [4, 3, 13, 80, 41, 101, 11], ⟨17, true, (11763/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [55, 75, 77, 81, 34, 38], ⟨47, true, (26443/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [56, 76, 78, 82, 104, 41, 40], ⟨67, true, (105043/1000000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (105043/1000000)⟩, ⟨47, true, (26443/250000)⟩, ⟨17, true, (11763/125000)⟩, ⟨137, false, (288251/500000)⟩, ⟨347, true, (125763/1000000)⟩, ⟨17, false, (611901/1000000)⟩, ⟨567, true, (96633/1000000)⟩, ⟨456, false, (124273/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,3, false⟩, [57, 77, 79, 83, 100, 47, 96], ⟨237, true, (5717/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [58, 78, 80, 84, 36, 35], ⟨247, true, (36143/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [59, 79, 81, 85, 96, 29, 35], ⟨278, true, (16493/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [60, 80, 82, 86, 22, 21, 20], ⟨167, true, (146659/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [61, 81, 83, 87, 49, 33, 47], ⟨178, true, (75537/500000)⟩⟩, ⟨.polynomial 32, [51, 30], ⟨149, true, (195231/1000000)⟩⟩, ⟨.polynomial 70, [14, 6, 17], ⟨27, true, (334017/1000000)⟩⟩, ⟨.polynomial 33, [113, 112, 29], ⟨34, true, (350733/1000000)⟩⟩]
def state17 : List Endpoint := [⟨34, true, (350733/1000000)⟩, ⟨27, true, (334017/1000000)⟩, ⟨149, true, (195231/1000000)⟩, ⟨178, true, (75537/500000)⟩, ⟨167, true, (146659/1000000)⟩, ⟨278, true, (16493/100000)⟩, ⟨247, true, (36143/250000)⟩, ⟨237, true, (5717/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 71, [114, 8, 29], ⟨37, true, (328197/1000000)⟩⟩, ⟨.polynomial 34, [115, 110, 29], ⟨38, true, (163649/500000)⟩⟩, ⟨.polynomial 35, [11, 23, 93], ⟨45, true, (159097/500000)⟩⟩, ⟨.polynomial 72, [9, 103, 94], ⟨245, true, (82643/250000)⟩⟩, ⟨.polynomial 73, [105, 103, 30], ⟨125, true, (178199/500000)⟩⟩, ⟨.polynomial 36, [106, 103, 36], ⟨259, true, (44617/125000)⟩⟩, ⟨.polynomial 74, [105, 25, 10], ⟨127, true, (170013/500000)⟩⟩, ⟨.polynomial 37, [26, 105, 30], ⟨279, true, (166017/500000)⟩⟩]
def state18 : List Endpoint := [⟨279, true, (166017/500000)⟩, ⟨127, true, (170013/500000)⟩, ⟨259, true, (44617/125000)⟩, ⟨125, true, (178199/500000)⟩, ⟨245, true, (82643/250000)⟩, ⟨45, true, (159097/500000)⟩, ⟨38, true, (163649/500000)⟩, ⟨37, true, (328197/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 0, [20, 102, 99], ⟨345, true, (311763/1000000)⟩⟩, ⟨.polynomial 38, [102, 38, 13], ⟨137, true, (369813/1000000)⟩⟩, ⟨.polynomial 39, [103, 38, 94], ⟨138, true, (163649/500000)⟩⟩, ⟨.polynomial 40, [104, 103, 36], ⟨139, true, (20127/62500)⟩⟩, ⟨.polynomial 41, [103, 58, 30], ⟨145, true, (63791/200000)⟩⟩, ⟨.polynomial 42, [104, 37, 27], ⟨456, true, (14543/50000)⟩⟩, ⟨.polynomial 43, [5, 3, 110, 109, 47], ⟨358, true, (207497/1000000)⟩⟩, ⟨.polynomial 75, [11, 102, 57, 106, 80], ⟨247, true, (147759/1000000)⟩⟩]
def state19 : List Endpoint := [⟨247, true, (147759/1000000)⟩, ⟨358, true, (207497/1000000)⟩, ⟨456, true, (14543/50000)⟩, ⟨145, true, (63791/200000)⟩, ⟨139, true, (20127/62500)⟩, ⟨138, true, (163649/500000)⟩, ⟨137, true, (369813/1000000)⟩, ⟨345, true, (311763/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 5, [7, 18, 113, 105, 82], ⟨349, true, (311473/1000000)⟩⟩, ⟨.polynomial 6, [114, 105, 113, 63, 81], ⟨148, true, (126619/1000000)⟩⟩, ⟨.polynomial 7, [134, 109, 15, 112, 88], ⟨57, true, (29997/250000)⟩⟩, ⟨.polynomial 8, [114, 110, 113, 6, 89], ⟨157, true, (12011/100000)⟩⟩, ⟨.polynomial 9, [11, 106, 115, 109, 86], ⟨359, true, (2561/10000)⟩⟩, ⟨.polynomial 45, [138, 23, 131, 124, 93], ⟨14, true, (12693/125000)⟩⟩, ⟨.polynomial 47, [119, 108, 10, 9, 54], ⟨149, true, (103113/500000)⟩⟩, ⟨.polynomial 76, [12, 40, 11, 26, 34], ⟨189, true, (16631/100000)⟩⟩]
def state20 : List Endpoint := [⟨189, true, (16631/100000)⟩, ⟨149, true, (103113/500000)⟩, ⟨14, true, (12693/125000)⟩, ⟨359, true, (2561/10000)⟩, ⟨157, true, (12011/100000)⟩, ⟨57, true, (29997/250000)⟩, ⟨148, true, (126619/1000000)⟩, ⟨349, true, (311473/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨189, true, (16631/100000)⟩, ⟨149, true, (103113/500000)⟩, ⟨14, true, (12693/125000)⟩, ⟨359, true, (2561/10000)⟩, ⟨157, true, (12011/100000)⟩, ⟨57, true, (29997/250000)⟩, ⟨148, true, (126619/1000000)⟩, ⟨349, true, (311473/1000000)⟩, ⟨247, true, (147759/1000000)⟩, ⟨358, true, (207497/1000000)⟩, ⟨456, true, (14543/50000)⟩, ⟨145, true, (63791/200000)⟩, ⟨139, true, (20127/62500)⟩, ⟨138, true, (163649/500000)⟩, ⟨137, true, (369813/1000000)⟩, ⟨345, true, (311763/1000000)⟩, ⟨279, true, (166017/500000)⟩, ⟨127, true, (170013/500000)⟩, ⟨259, true, (44617/125000)⟩, ⟨125, true, (178199/500000)⟩, ⟨245, true, (82643/250000)⟩, ⟨45, true, (159097/500000)⟩, ⟨38, true, (163649/500000)⟩, ⟨37, true, (328197/1000000)⟩, ⟨34, true, (350733/1000000)⟩, ⟨27, true, (334017/1000000)⟩, ⟨178, true, (75537/500000)⟩, ⟨278, true, (16493/100000)⟩, ⟨237, true, (5717/40000)⟩, ⟨67, true, (105043/1000000)⟩, ⟨17, true, (11763/125000)⟩, ⟨137, false, (288251/500000)⟩, ⟨17, false, (611901/1000000)⟩, ⟨456, false, (124273/250000)⟩, ⟨26, true, (128607/1000000)⟩, ⟨179, true, (18037/125000)⟩, ⟨267, true, (100367/1000000)⟩, ⟨79, true, (79861/500000)⟩, ⟨16, true, (46773/500000)⟩, ⟨146, true, (2448/15625)⟩, ⟨368, true, (70649/500000)⟩, ⟨346, true, (164733/1000000)⟩, ⟨569, true, (21367/125000)⟩, ⟨135, false, (689459/1000000)⟩, ⟨134, false, (340993/500000)⟩, ⟨568, true, (217851/1000000)⟩, ⟨589, true, (21109/100000)⟩, ⟨59, true, (110187/1000000)⟩, ⟨359, false, (320041/500000)⟩, ⟨39, true, (294159/1000000)⟩, ⟨147, true, (105997/1000000)⟩, ⟨379, true, (110091/500000)⟩, ⟨235, true, (20677/125000)⟩, ⟨157, false, (335213/1000000)⟩, ⟨147, false, (321007/1000000)⟩, ⟨247, false, (113/250)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 32, 34, 35, 37, 39, 40, 41, 43, 44, 46, 51, 52, 54, 55, 56, 57, 58, 60, 62, 63, 69, 70, 71, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 77, [27, 79, 16, 80, 55], ⟨789, true, (102251/1000000)⟩⟩, ⟨.polynomial 49, [87, 51, 15, 84, 54], ⟨347, true, (66003/500000)⟩⟩, ⟨.polynomial 15, [17, 40, 13, 108, 89, 107, 46], ⟨56, true, (72067/500000)⟩⟩, ⟨.polynomial 78, [38, 109, 54, 41, 15, 32, 34], ⟨69, true, (117681/1000000)⟩⟩, ⟨.polynomial 79, [10, 56, 17, 24, 92, 23, 48], ⟨258, true, (237959/1000000)⟩⟩, ⟨.polynomial 17, [20, 96, 16, 103, 94, 98, 48], ⟨246, true, (5693/40000)⟩⟩, ⟨.polynomial 80, [44, 33, 107, 23, 109, 42, 62], ⟨168, true, (94447/1000000)⟩⟩, ⟨.polynomial 52, [28, 19, 88, 114, 54, 96, 50], ⟨49, true, (63521/250000)⟩⟩]
def state21 : List Endpoint := [⟨49, true, (63521/250000)⟩, ⟨168, true, (94447/1000000)⟩, ⟨246, true, (5693/40000)⟩, ⟨258, true, (237959/1000000)⟩, ⟨69, true, (117681/1000000)⟩, ⟨56, true, (72067/500000)⟩, ⟨347, true, (66003/500000)⟩, ⟨789, true, (102251/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 81, [101, 21, 53, 107, 3, 93, 51], ⟨268, true, (3301/31250)⟩⟩, ⟨.polynomial 53, [87, 7, 10, 95, 90, 23, 71], ⟨379, true, (58477/250000)⟩⟩, ⟨.polynomial 54, [88, 51, 22, 20, 13, 49, 53], ⟨469, true, (216271/1000000)⟩⟩, ⟨.polynomial 19, [119, 90, 58, 9, 60, 94, 59], ⟨47, true, (127129/1000000)⟩⟩, ⟨.polynomial 20, [99, 91, 90, 10, 24, 95, 60], ⟨147, true, (63817/500000)⟩⟩, ⟨.polynomial 21, [113, 55, 20, 106, 109, 23, 81], ⟨356, true, (14377/100000)⟩⟩, ⟨.polynomial 82, [92, 54, 26, 59, 17, 7, 57], ⟨689, true, (31179/200000)⟩⟩, ⟨.polynomial 58, [121, 11, 99], ⟨39, true, (303681/1000000)⟩⟩]
def state22 : List Endpoint := [⟨39, true, (303681/1000000)⟩, ⟨689, true, (31179/200000)⟩, ⟨356, true, (14377/100000)⟩, ⟨147, true, (63817/500000)⟩, ⟨47, true, (127129/1000000)⟩, ⟨469, true, (216271/1000000)⟩, ⟨379, true, (58477/250000)⟩, ⟨268, true, (3301/31250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 22, [4, 21, 99], ⟨45, true, (340117/1000000)⟩⟩, ⟨.polynomial 59, [25, 109, 100], ⟨245, true, (333759/1000000)⟩⟩, ⟨.polynomial 60, [12, 108, 7], ⟨249, true, (112899/250000)⟩⟩, ⟨.polynomial 61, [10, 109, 4], ⟨289, true, (354527/1000000)⟩⟩, ⟨.polynomial 23, [18, 106, 103], ⟨345, true, (159003/500000)⟩⟩, ⟨.polynomial 62, [64, 24, 79], ⟨139, false, (682359/1000000)⟩⟩, ⟨.polynomial 62, [65, 34, 80], ⟨359, false, (616427/1000000)⟩⟩, ⟨.polynomial 24, [106, 10, 27], ⟨145, true, (42593/125000)⟩⟩]
def state23 : List Endpoint := [⟨145, true, (42593/125000)⟩, ⟨359, false, (616427/1000000)⟩, ⟨139, false, (682359/1000000)⟩, ⟨345, true, (159003/500000)⟩, ⟨289, true, (354527/1000000)⟩, ⟨249, true, (112899/250000)⟩, ⟨245, true, (333759/1000000)⟩, ⟨45, true, (340117/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨145, true, (42593/125000)⟩, ⟨359, false, (616427/1000000)⟩, ⟨139, false, (682359/1000000)⟩, ⟨345, true, (159003/500000)⟩, ⟨289, true, (354527/1000000)⟩, ⟨249, true, (112899/250000)⟩, ⟨245, true, (333759/1000000)⟩, ⟨45, true, (340117/1000000)⟩, ⟨39, true, (303681/1000000)⟩, ⟨356, true, (14377/100000)⟩, ⟨147, true, (63817/500000)⟩, ⟨47, true, (127129/1000000)⟩, ⟨469, true, (216271/1000000)⟩, ⟨379, true, (58477/250000)⟩, ⟨268, true, (3301/31250)⟩, ⟨49, true, (63521/250000)⟩, ⟨168, true, (94447/1000000)⟩, ⟨246, true, (5693/40000)⟩, ⟨69, true, (117681/1000000)⟩, ⟨56, true, (72067/500000)⟩, ⟨347, true, (66003/500000)⟩, ⟨789, true, (102251/1000000)⟩, ⟨189, true, (16631/100000)⟩, ⟨149, true, (103113/500000)⟩, ⟨14, true, (12693/125000)⟩, ⟨148, true, (126619/1000000)⟩, ⟨247, true, (147759/1000000)⟩, ⟨358, true, (207497/1000000)⟩, ⟨139, true, (20127/62500)⟩, ⟨137, true, (369813/1000000)⟩, ⟨279, true, (166017/500000)⟩, ⟨259, true, (44617/125000)⟩, ⟨38, true, (163649/500000)⟩, ⟨37, true, (328197/1000000)⟩, ⟨34, true, (350733/1000000)⟩, ⟨27, true, (334017/1000000)⟩, ⟨178, true, (75537/500000)⟩, ⟨237, true, (5717/40000)⟩, ⟨67, true, (105043/1000000)⟩, ⟨17, true, (11763/125000)⟩, ⟨17, false, (611901/1000000)⟩, ⟨456, false, (124273/250000)⟩, ⟨26, true, (128607/1000000)⟩, ⟨267, true, (100367/1000000)⟩, ⟨79, true, (79861/500000)⟩, ⟨589, true, (21109/100000)⟩, ⟨157, false, (335213/1000000)⟩, ⟨147, false, (321007/1000000)⟩, ⟨247, false, (113/250)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 30, 32, 33, 36, 38, 40, 42, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 70, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 64, [31, 68], ⟨59, true, (116187/1000000)⟩⟩, ⟨.polynomial 83, [43, 51], ⟨126, true, (97303/1000000)⟩⟩, ⟨.polynomial 84, [2, 43], ⟨156, true, (175171/1000000)⟩⟩, ⟨.polynomial 65, [3, 55], ⟨158, true, (128903/500000)⟩⟩, ⟨.polynomial 67, [10, 56], ⟨258, true, (252521/1000000)⟩⟩, ⟨.polynomial 25, [5], ⟨134, false, (82407/125000)⟩⟩, ⟨.polynomial 26, [9], ⟨135, false, (340997/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [76, 24, 103, 49, 6, 38, 81], ⟨569, true, (178981/1000000)⟩⟩]
def state24 : List Endpoint := [⟨569, true, (178981/1000000)⟩, ⟨135, false, (340997/500000)⟩, ⟨134, false, (82407/125000)⟩, ⟨258, true, (252521/1000000)⟩, ⟨158, true, (128903/500000)⟩, ⟨156, true, (175171/1000000)⟩, ⟨126, true, (97303/1000000)⟩, ⟨59, true, (116187/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [76, 93, 27, 50, 42, 99, 11], ⟨346, true, (42419/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [77, 94, 28, 51, 42, 46, 88], ⟨367, true, (135129/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [78, 95, 29, 52, 42, 99, 37], ⟨368, true, (456/3125)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 0,1, false⟩, [60, 54, 49, 53, 61, 51], ⟨16, false, (55647/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 26, 104, 54, 36, 99, 37], ⟨146, true, (31863/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 27, 105, 55, 24, 39, 86], ⟨467, true, (108111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [81, 28, 106, 56, 58, 44, 35], ⟨679, true, (5997/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [80, 4, 107, 112, 54, 44, 51], ⟨167, true, (9241/62500)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (9241/62500)⟩, ⟨679, true, (5997/40000)⟩, ⟨467, true, (108111/1000000)⟩, ⟨146, true, (31863/200000)⟩, ⟨16, false, (55647/125000)⟩, ⟨368, true, (456/3125)⟩, ⟨367, true, (135129/1000000)⟩, ⟨346, true, (42419/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [81, 5, 108, 113, 109, 44, 38], ⟨169, true, (141851/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [78, 29, 100, 34, 117, 41, 110], ⟨16, true, (46953/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [76, 94, 97, 38, 117, 25], ⟨57, true, (12353/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [77, 95, 98, 39, 27, 34, 18], ⟨79, true, (84381/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [78, 96, 99, 40, 110, 37, 105], ⟨267, true, (100969/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [79, 97, 100, 41, 15, 14], ⟨137, false, (568127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [80, 98, 101, 42, 102, 22], ⟨157, true, (123631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [81, 99, 102, 43, 51, 46, 94], ⟨179, true, (1483/10000)⟩⟩]
def state26 : List Endpoint := [⟨179, true, (1483/10000)⟩, ⟨157, true, (123631/1000000)⟩, ⟨137, false, (568127/1000000)⟩, ⟨267, true, (100969/1000000)⟩, ⟨79, true, (84381/500000)⟩, ⟨57, true, (12353/100000)⟩, ⟨16, true, (46953/500000)⟩, ⟨169, true, (141851/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 11, 102, 15, 82, 79], ⟨456, false, (247193/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 22, 103, 34, 18], ⟨156, false, (55653/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 10, 16, 104, 127, 126, 61], ⟨26, true, (132453/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [5, 11, 17, 105, 21, 37], ⟨146, false, (186821/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [30, 11, 105, 106, 107, 5, 98], ⟨567, true, (48587/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [84, 6, 39, 105, 91, 89], ⟨127, false, (726633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [85, 7, 40, 106, 33, 112], ⟨347, true, (34773/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [86, 8, 41, 107, 25, 24], ⟨137, false, (566917/1000000)⟩⟩]
def state27 : List Endpoint := [⟨137, false, (566917/1000000)⟩, ⟨347, true, (34773/250000)⟩, ⟨127, false, (726633/1000000)⟩, ⟨567, true, (48587/500000)⟩, ⟨146, false, (186821/500000)⟩, ⟨26, true, (132453/1000000)⟩, ⟨156, false, (55653/125000)⟩, ⟨456, false, (247193/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [86, 102, 104, 108, 66, 131, 40], ⟨37, true, (336097/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [87, 103, 105, 109, 129, 52, 51], ⟨67, true, (107647/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [88, 104, 106, 110, 40, 39], ⟨247, true, (9483/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [89, 105, 107, 111, 121, 30, 39], ⟨278, true, (34869/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [90, 106, 108, 112, 23, 33, 19], ⟨167, true, (75831/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [91, 107, 109, 113, 62, 33, 59], ⟨178, true, (9977/62500)⟩⟩, ⟨.polynomial 30, [12, 26], ⟨15, false, (36647/62500)⟩⟩, ⟨.polynomial 32, [67, 33], ⟨149, true, (207249/1000000)⟩⟩]
def state28 : List Endpoint := [⟨149, true, (207249/1000000)⟩, ⟨15, false, (36647/62500)⟩, ⟨178, true, (9977/62500)⟩, ⟨167, true, (75831/500000)⟩, ⟨278, true, (34869/200000)⟩, ⟨247, true, (9483/62500)⟩, ⟨67, true, (107647/1000000)⟩, ⟨37, true, (336097/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨149, true, (207249/1000000)⟩, ⟨15, false, (36647/62500)⟩, ⟨178, true, (9977/62500)⟩, ⟨167, true, (75831/500000)⟩, ⟨278, true, (34869/200000)⟩, ⟨247, true, (9483/62500)⟩, ⟨67, true, (107647/1000000)⟩, ⟨37, true, (336097/1000000)⟩, ⟨137, false, (566917/1000000)⟩, ⟨347, true, (34773/250000)⟩, ⟨127, false, (726633/1000000)⟩, ⟨567, true, (48587/500000)⟩, ⟨146, false, (186821/500000)⟩, ⟨26, true, (132453/1000000)⟩, ⟨156, false, (55653/125000)⟩, ⟨456, false, (247193/500000)⟩, ⟨179, true, (1483/10000)⟩, ⟨157, true, (123631/1000000)⟩, ⟨267, true, (100969/1000000)⟩, ⟨79, true, (84381/500000)⟩, ⟨57, true, (12353/100000)⟩, ⟨16, true, (46953/500000)⟩, ⟨169, true, (141851/1000000)⟩, ⟨679, true, (5997/40000)⟩, ⟨467, true, (108111/1000000)⟩, ⟨146, true, (31863/200000)⟩, ⟨16, false, (55647/125000)⟩, ⟨368, true, (456/3125)⟩, ⟨367, true, (135129/1000000)⟩, ⟨346, true, (42419/250000)⟩, ⟨569, true, (178981/1000000)⟩, ⟨135, false, (340997/500000)⟩, ⟨134, false, (82407/125000)⟩, ⟨126, true, (97303/1000000)⟩, ⟨59, true, (116187/1000000)⟩, ⟨359, false, (616427/1000000)⟩, ⟨249, true, (112899/250000)⟩, ⟨39, true, (303681/1000000)⟩, ⟨147, true, (63817/500000)⟩, ⟨47, true, (127129/1000000)⟩, ⟨379, true, (58477/250000)⟩, ⟨168, true, (94447/1000000)⟩, ⟨237, true, (5717/40000)⟩, ⟨589, true, (21109/100000)⟩, ⟨157, false, (335213/1000000)⟩, ⟨147, false, (321007/1000000)⟩, ⟨247, false, (113/250)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 39, 41, 45, 48, 50, 51, 53, 56, 77, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 70, [13, 6, 18], ⟨27, true, (341069/1000000)⟩⟩, ⟨.polynomial 33, [96, 95, 30], ⟨34, true, (88919/250000)⟩⟩, ⟨.polynomial 34, [97, 92, 29], ⟨38, true, (4149/12500)⟩⟩, ⟨.polynomial 35, [42, 23, 77], ⟨45, true, (343659/1000000)⟩⟩, ⟨.polynomial 72, [9, 86, 78], ⟨245, true, (5277/15625)⟩⟩, ⟨.polynomial 36, [88, 86, 35], ⟨259, true, (364981/1000000)⟩⟩, ⟨.polynomial 74, [39, 24, 9], ⟨127, true, (174967/500000)⟩⟩, ⟨.polynomial 37, [25, 88, 30], ⟨279, true, (171947/500000)⟩⟩]
def state29 : List Endpoint := [⟨279, true, (171947/500000)⟩, ⟨127, true, (174967/500000)⟩, ⟨259, true, (364981/1000000)⟩, ⟨245, true, (5277/15625)⟩, ⟨45, true, (343659/1000000)⟩, ⟨38, true, (4149/12500)⟩, ⟨34, true, (88919/250000)⟩, ⟨27, true, (341069/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 0, [17, 85, 82], ⟨345, true, (81273/250000)⟩⟩, ⟨.polynomial 38, [85, 37, 12], ⟨137, true, (379791/1000000)⟩⟩, ⟨.polynomial 39, [86, 37, 51], ⟨138, true, (333367/1000000)⟩⟩, ⟨.polynomial 40, [87, 86, 33], ⟨139, true, (327851/1000000)⟩⟩, ⟨.polynomial 41, [86, 50, 29], ⟨145, true, (68853/200000)⟩⟩, ⟨.polynomial 42, [87, 37, 24], ⟨456, true, (59657/200000)⟩⟩, ⟨.polynomial 43, [5, 3, 93, 92, 46], ⟨358, true, (224261/1000000)⟩⟩, ⟨.polynomial 75, [10, 85, 51, 89, 67], ⟨247, true, (30499/200000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (30499/200000)⟩, ⟨358, true, (224261/1000000)⟩, ⟨456, true, (59657/200000)⟩, ⟨145, true, (68853/200000)⟩, ⟨139, true, (327851/1000000)⟩, ⟨138, true, (333367/1000000)⟩, ⟨137, true, (379791/1000000)⟩, ⟨345, true, (81273/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 5, [7, 16, 96, 88, 69], ⟨349, true, (161391/500000)⟩⟩, ⟨.polynomial 6, [97, 88, 96, 55, 68], ⟨148, true, (16473/125000)⟩⟩, ⟨.polynomial 7, [115, 92, 14, 95, 74], ⟨57, true, (62051/500000)⟩⟩, ⟨.polynomial 8, [97, 93, 96, 6, 75], ⟨157, true, (621/5000)⟩⟩, ⟨.polynomial 9, [11, 89, 98, 92, 73], ⟨359, true, (258253/1000000)⟩⟩, ⟨.polynomial 85, [114, 46, 42, 8, 35], ⟨14, true, (10589/100000)⟩⟩, ⟨.polynomial 46, [100, 4, 11, 9, 54], ⟨158, true, (10357/40000)⟩⟩, ⟨.polynomial 47, [103, 92, 11, 10, 54], ⟨149, true, (55843/250000)⟩⟩]
def state31 : List Endpoint := [⟨149, true, (55843/250000)⟩, ⟨158, true, (10357/40000)⟩, ⟨14, true, (10589/100000)⟩, ⟨359, true, (258253/1000000)⟩, ⟨157, true, (621/5000)⟩, ⟨57, true, (62051/500000)⟩, ⟨148, true, (16473/125000)⟩, ⟨349, true, (161391/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 76, [13, 40, 12, 26, 32], ⟨189, true, (179521/1000000)⟩⟩, ⟨.polynomial 77, [29, 95, 17, 96, 71], ⟨789, true, (26657/250000)⟩⟩, ⟨.polynomial 49, [103, 64, 16, 100, 70], ⟨347, true, (140777/1000000)⟩⟩, ⟨.polynomial 15, [18, 48, 14, 122, 105, 121, 59], ⟨56, true, (154743/1000000)⟩⟩, ⟨.polynomial 78, [44, 123, 68, 49, 16, 34, 36], ⟨69, true, (62663/500000)⟩⟩, ⟨.polynomial 17, [20, 62, 16, 117, 109, 112, 60], ⟨246, true, (151203/1000000)⟩⟩, ⟨.polynomial 51, [7, 118, 19, 113, 15, 63, 61], ⟨268, true, (28191/250000)⟩⟩, ⟨.polynomial 80, [52, 35, 121, 24, 123, 49, 78], ⟨168, true, (19533/200000)⟩⟩]
def state32 : List Endpoint := [⟨168, true, (19533/200000)⟩, ⟨268, true, (28191/250000)⟩, ⟨246, true, (151203/1000000)⟩, ⟨69, true, (62663/500000)⟩, ⟨56, true, (154743/1000000)⟩, ⟨347, true, (140777/1000000)⟩, ⟨789, true, (26657/250000)⟩, ⟨189, true, (179521/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 52, [28, 20, 104, 128, 66, 112, 63], ⟨49, true, (68889/250000)⟩⟩, ⟨.polynomial 53, [102, 6, 9, 110, 105, 23, 86], ⟨379, true, (60733/250000)⟩⟩, ⟨.polynomial 54, [103, 63, 22, 20, 13, 59, 65], ⟨469, true, (226859/1000000)⟩⟩, ⟨.polynomial 19, [132, 105, 69, 8, 72, 109, 70], ⟨47, true, (68191/500000)⟩⟩, ⟨.polynomial 20, [114, 106, 105, 9, 24, 110, 81], ⟨359, true, (258727/1000000)⟩⟩, ⟨.polynomial 20, [115, 107, 106, 10, 25, 111, 72], ⟨147, true, (134733/1000000)⟩⟩, ⟨.polynomial 21, [127, 68, 21, 121, 124, 24, 97], ⟨356, true, (148187/1000000)⟩⟩, ⟨.polynomial 56, [16, 114, 28, 69, 24, 61, 70], ⟨689, true, (169441/1000000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (169441/1000000)⟩, ⟨356, true, (148187/1000000)⟩, ⟨147, true, (134733/1000000)⟩, ⟨359, true, (258727/1000000)⟩, ⟨47, true, (68191/500000)⟩, ⟨469, true, (226859/1000000)⟩, ⟨379, true, (60733/250000)⟩, ⟨49, true, (68889/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨689, true, (169441/1000000)⟩, ⟨356, true, (148187/1000000)⟩, ⟨147, true, (134733/1000000)⟩, ⟨359, true, (258727/1000000)⟩, ⟨47, true, (68191/500000)⟩, ⟨469, true, (226859/1000000)⟩, ⟨379, true, (60733/250000)⟩, ⟨49, true, (68889/250000)⟩, ⟨168, true, (19533/200000)⟩, ⟨268, true, (28191/250000)⟩, ⟨246, true, (151203/1000000)⟩, ⟨69, true, (62663/500000)⟩, ⟨56, true, (154743/1000000)⟩, ⟨347, true, (140777/1000000)⟩, ⟨789, true, (26657/250000)⟩, ⟨189, true, (179521/1000000)⟩, ⟨149, true, (55843/250000)⟩, ⟨14, true, (10589/100000)⟩, ⟨157, true, (621/5000)⟩, ⟨57, true, (62051/500000)⟩, ⟨148, true, (16473/125000)⟩, ⟨247, true, (30499/200000)⟩, ⟨358, true, (224261/1000000)⟩, ⟨139, true, (327851/1000000)⟩, ⟨279, true, (171947/500000)⟩, ⟨259, true, (364981/1000000)⟩, ⟨38, true, (4149/12500)⟩, ⟨34, true, (88919/250000)⟩, ⟨27, true, (341069/1000000)⟩, ⟨15, false, (36647/62500)⟩, ⟨167, true, (75831/500000)⟩, ⟨37, true, (336097/1000000)⟩, ⟨127, false, (726633/1000000)⟩, ⟨146, false, (186821/500000)⟩, ⟨26, true, (132453/1000000)⟩, ⟨456, false, (247193/500000)⟩, ⟨267, true, (100969/1000000)⟩, ⟨79, true, (84381/500000)⟩, ⟨16, false, (55647/125000)⟩, ⟨135, false, (340997/500000)⟩, ⟨237, true, (5717/40000)⟩, ⟨589, true, (21109/100000)⟩, ⟨147, false, (321007/1000000)⟩, ⟨247, false, (113/250)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 28, 32, 34, 37, 38, 39, 41, 43, 47, 50, 52, 53, 55, 58, 59, 66, 71, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 58, [92, 11, 72], ⟨39, true, (155663/500000)⟩⟩, ⟨.polynomial 22, [5, 20, 72], ⟨45, true, (88371/250000)⟩⟩, ⟨.polynomial 59, [23, 81, 73], ⟨245, true, (67699/200000)⟩⟩, ⟨.polynomial 61, [12, 81, 3], ⟨289, true, (75041/200000)⟩⟩, ⟨.polynomial 23, [17, 78, 75], ⟨345, true, (326777/1000000)⟩⟩, ⟨.polynomial 62, [44, 8, 51], ⟨139, false, (672267/1000000)⟩⟩, ⟨.polynomial 62, [45, 29, 52], ⟨359, false, (603143/1000000)⟩⟩, ⟨.polynomial 24, [78, 9, 25], ⟨145, true, (351933/1000000)⟩⟩]
def state34 : List Endpoint := [⟨145, true, (351933/1000000)⟩, ⟨359, false, (603143/1000000)⟩, ⟨139, false, (672267/1000000)⟩, ⟨345, true, (326777/1000000)⟩, ⟨289, true, (75041/200000)⟩, ⟨245, true, (67699/200000)⟩, ⟨45, true, (88371/250000)⟩, ⟨39, true, (155663/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 64, [33, 71], ⟨59, true, (59403/500000)⟩⟩, ⟨.polynomial 83, [43, 54], ⟨126, true, (100213/1000000)⟩⟩, ⟨.polynomial 84, [2, 45], ⟨156, true, (90927/500000)⟩⟩, ⟨.polynomial 65, [3, 58], ⟨158, true, (266271/1000000)⟩⟩, ⟨.polynomial 86, [45, 50], ⟨14, false, (661509/1000000)⟩⟩, ⟨.polynomial 67, [10, 60], ⟨258, true, (32013/125000)⟩⟩, ⟨.polynomial 25, [6], ⟨134, false, (648067/1000000)⟩⟩, ⟨.polynomial 26, [10], ⟨135, false, (673223/1000000)⟩⟩]
def state35 : List Endpoint := [⟨135, false, (673223/1000000)⟩, ⟨134, false, (648067/1000000)⟩, ⟨258, true, (32013/125000)⟩, ⟨14, false, (661509/1000000)⟩, ⟨158, true, (266271/1000000)⟩, ⟨156, true, (90927/500000)⟩, ⟨126, true, (100213/1000000)⟩, ⟨59, true, (59403/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [80, 26, 107, 50, 7, 41, 85], ⟨569, true, (182737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [80, 97, 29, 51, 44, 103, 12], ⟨346, true, (1083/6250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [81, 98, 30, 52, 49, 58, 92], ⟨367, true, (136961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [82, 99, 31, 53, 45, 103, 41], ⟨368, true, (150399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 29, 107, 54, 37, 102, 40], ⟨146, true, (32663/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [83, 30, 108, 55, 58, 45, 35], ⟨679, true, (157137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [82, 2, 109, 114, 26, 35, 90], ⟨467, true, (22411/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [83, 3, 110, 115, 111, 46, 38], ⟨169, true, (5797/40000)⟩⟩]
def state36 : List Endpoint := [⟨169, true, (5797/40000)⟩, ⟨467, true, (22411/200000)⟩, ⟨679, true, (157137/1000000)⟩, ⟨146, true, (32663/200000)⟩, ⟨368, true, (150399/1000000)⟩, ⟨367, true, (136961/1000000)⟩, ⟨346, true, (1083/6250)⟩, ⟨569, true, (182737/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,1, false⟩, [83, 95, 43, 28, 11, 53], ⟨17, false, (278747/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [81, 30, 103, 35, 120, 42, 113], ⟨16, true, (94367/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [58, 56, 62, 16, 71, 1], ⟨16, false, (10391/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [80, 98, 101, 40, 121, 25], ⟨57, true, (12569/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [81, 99, 102, 41, 27, 35, 19], ⟨79, true, (175239/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [82, 100, 103, 42, 114, 39, 109], ⟨267, true, (25601/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [83, 101, 104, 43, 15, 14], ⟨137, false, (280191/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [84, 102, 105, 44, 106, 23], ⟨157, true, (125439/1000000)⟩⟩]
def state37 : List Endpoint := [⟨157, true, (125439/1000000)⟩, ⟨137, false, (280191/500000)⟩, ⟨267, true, (25601/250000)⟩, ⟨79, true, (175239/1000000)⟩, ⟨57, true, (12569/100000)⟩, ⟨16, false, (10391/25000)⟩, ⟨16, true, (94367/1000000)⟩, ⟨17, false, (278747/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [85, 103, 106, 45, 55, 48, 98], ⟨179, true, (152011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 12, 106, 15, 86, 83], ⟨456, false, (61623/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 23, 107, 35, 18], ⟨156, false, (108009/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 65, 16, 108, 131, 130, 63], ⟨26, true, (134169/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [5, 66, 17, 109, 21, 38], ⟨146, false, (89941/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [31, 13, 109, 110, 111, 5, 102], ⟨567, true, (97487/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [88, 6, 40, 109, 95, 93], ⟨127, false, (29047/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [89, 7, 41, 110, 34, 116], ⟨347, true, (36267/250000)⟩⟩]
def state38 : List Endpoint := [⟨347, true, (36267/250000)⟩, ⟨127, false, (29047/40000)⟩, ⟨567, true, (97487/1000000)⟩, ⟨146, false, (89941/250000)⟩, ⟨26, true, (134169/1000000)⟩, ⟨156, false, (108009/250000)⟩, ⟨456, false, (61623/125000)⟩, ⟨179, true, (152011/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨347, true, (36267/250000)⟩, ⟨127, false, (29047/40000)⟩, ⟨567, true, (97487/1000000)⟩, ⟨146, false, (89941/250000)⟩, ⟨26, true, (134169/1000000)⟩, ⟨156, false, (108009/250000)⟩, ⟨456, false, (61623/125000)⟩, ⟨179, true, (152011/1000000)⟩, ⟨157, true, (125439/1000000)⟩, ⟨267, true, (25601/250000)⟩, ⟨79, true, (175239/1000000)⟩, ⟨57, true, (12569/100000)⟩, ⟨16, false, (10391/25000)⟩, ⟨16, true, (94367/1000000)⟩, ⟨169, true, (5797/40000)⟩, ⟨467, true, (22411/200000)⟩, ⟨679, true, (157137/1000000)⟩, ⟨146, true, (32663/200000)⟩, ⟨368, true, (150399/1000000)⟩, ⟨367, true, (136961/1000000)⟩, ⟨346, true, (1083/6250)⟩, ⟨569, true, (182737/1000000)⟩, ⟨135, false, (673223/1000000)⟩, ⟨134, false, (648067/1000000)⟩, ⟨258, true, (32013/125000)⟩, ⟨158, true, (266271/1000000)⟩, ⟨156, true, (90927/500000)⟩, ⟨126, true, (100213/1000000)⟩, ⟨59, true, (59403/500000)⟩, ⟨359, false, (603143/1000000)⟩, ⟨289, true, (75041/200000)⟩, ⟨39, true, (155663/500000)⟩, ⟨147, true, (134733/1000000)⟩, ⟨47, true, (68191/500000)⟩, ⟨379, true, (60733/250000)⟩, ⟨168, true, (19533/200000)⟩, ⟨268, true, (28191/250000)⟩, ⟨69, true, (62663/500000)⟩, ⟨56, true, (154743/1000000)⟩, ⟨189, true, (179521/1000000)⟩, ⟨149, true, (55843/250000)⟩, ⟨148, true, (16473/125000)⟩, ⟨34, true, (88919/250000)⟩, ⟨237, true, (5717/40000)⟩, ⟨589, true, (21109/100000)⟩, ⟨147, false, (321007/1000000)⟩, ⟨247, false, (113/250)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 36, 39, 42, 44, 46, 48, 49, 51, 52, 55, 56, 60, 67, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [52, 8, 32, 71, 23, 22], ⟨137, false, (111793/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [52, 66, 68, 72, 43, 93, 32], ⟨37, true, (341743/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [53, 67, 69, 73, 91, 40, 39], ⟨67, true, (111173/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [54, 68, 70, 74, 82, 27, 33], ⟨278, true, (22379/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [55, 69, 71, 75, 21, 30, 18], ⟨167, true, (38903/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [56, 70, 72, 76, 46, 30, 44], ⟨178, true, (166989/1000000)⟩⟩, ⟨.polynomial 30, [11, 18], ⟨15, false, (34829/62500)⟩⟩, ⟨.polynomial 70, [11, 4, 16], ⟨27, true, (173873/500000)⟩⟩]
def state39 : List Endpoint := [⟨27, true, (173873/500000)⟩, ⟨15, false, (34829/62500)⟩, ⟨178, true, (166989/1000000)⟩, ⟨167, true, (38903/250000)⟩, ⟨278, true, (22379/125000)⟩, ⟨67, true, (111173/1000000)⟩, ⟨37, true, (341743/1000000)⟩, ⟨137, false, (111793/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 33, [98, 97, 28], ⟨34, true, (4491/12500)⟩⟩, ⟨.polynomial 34, [99, 94, 27], ⟨38, true, (336399/1000000)⟩⟩, ⟨.polynomial 35, [43, 21, 81], ⟨45, true, (5548/15625)⟩⟩, ⟨.polynomial 36, [89, 88, 32], ⟨259, true, (368737/1000000)⟩⟩, ⟨.polynomial 74, [39, 21, 7], ⟨127, true, (358229/1000000)⟩⟩, ⟨.polynomial 87, [40, 49, 48], ⟨128, true, (155321/500000)⟩⟩, ⟨.polynomial 37, [23, 91, 30], ⟨279, true, (352541/1000000)⟩⟩, ⟨.polynomial 0, [15, 89, 86], ⟨345, true, (82767/250000)⟩⟩]
def state40 : List Endpoint := [⟨345, true, (82767/250000)⟩, ⟨279, true, (352541/1000000)⟩, ⟨128, true, (155321/500000)⟩, ⟨127, true, (358229/1000000)⟩, ⟨259, true, (368737/1000000)⟩, ⟨45, true, (5548/15625)⟩, ⟨38, true, (336399/1000000)⟩, ⟨34, true, (4491/12500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 88, [36, 89, 33], ⟨134, true, (85919/200000)⟩⟩, ⟨.polynomial 38, [90, 36, 12], ⟨137, true, (385573/1000000)⟩⟩, ⟨.polynomial 39, [91, 36, 53], ⟨138, true, (42633/125000)⟩⟩, ⟨.polynomial 40, [92, 91, 33], ⟨139, true, (13237/40000)⟩⟩, ⟨.polynomial 41, [91, 52, 28], ⟨145, true, (88293/250000)⟩⟩, ⟨.polynomial 42, [92, 36, 23], ⟨456, true, (151271/500000)⟩⟩, ⟨.polynomial 43, [6, 3, 98, 97, 45], ⟨358, true, (235139/1000000)⟩⟩, ⟨.polynomial 89, [14, 91, 56, 99, 73], ⟨48, true, (118323/1000000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (118323/1000000)⟩, ⟨358, true, (235139/1000000)⟩, ⟨456, true, (151271/500000)⟩, ⟨145, true, (88293/250000)⟩, ⟨139, true, (13237/40000)⟩, ⟨138, true, (42633/125000)⟩, ⟨137, true, (385573/1000000)⟩, ⟨134, true, (85919/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 4, [8, 56, 7, 95, 76], ⟨347, true, (36727/250000)⟩⟩, ⟨.polynomial 5, [9, 65, 8, 94, 77], ⟨349, true, (336717/1000000)⟩⟩, ⟨.polynomial 6, [9, 94, 102, 58, 76], ⟨148, true, (67357/500000)⟩⟩, ⟨.polynomial 7, [119, 98, 16, 101, 82], ⟨57, true, (62973/500000)⟩⟩, ⟨.polynomial 8, [103, 99, 102, 7, 83], ⟨157, true, (125639/1000000)⟩⟩, ⟨.polynomial 85, [117, 46, 42, 8, 34], ⟨14, true, (14037/125000)⟩⟩, ⟨.polynomial 46, [105, 3, 11, 9, 53], ⟨158, true, (27409/100000)⟩⟩, ⟨.polynomial 47, [14, 97, 11, 10, 53], ⟨149, true, (232947/1000000)⟩⟩]
def state42 : List Endpoint := [⟨149, true, (232947/1000000)⟩, ⟨158, true, (27409/100000)⟩, ⟨14, true, (14037/125000)⟩, ⟨157, true, (125639/1000000)⟩, ⟨57, true, (62973/500000)⟩, ⟨148, true, (67357/500000)⟩, ⟨349, true, (336717/1000000)⟩, ⟨347, true, (36727/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 76, [13, 39, 12, 26, 31], ⟨189, true, (38323/200000)⟩⟩, ⟨.polynomial 77, [29, 100, 18, 101, 79], ⟨789, true, (27343/250000)⟩⟩, ⟨.polynomial 15, [18, 47, 13, 124, 109, 123, 57], ⟨56, true, (79897/500000)⟩⟩, ⟨.polynomial 90, [19, 120, 105, 125, 111, 0, 89], ⟨46, true, (94337/1000000)⟩⟩, ⟨.polynomial 78, [43, 126, 70, 49, 16, 33, 35], ⟨69, true, (66061/500000)⟩⟩, ⟨.polynomial 91, [21, 124, 16, 27, 112, 13, 60], ⟨58, true, (308323/1000000)⟩⟩, ⟨.polynomial 17, [22, 65, 17, 121, 21, 116, 60], ⟨246, true, (157413/1000000)⟩⟩, ⟨.polynomial 51, [8, 122, 20, 117, 16, 66, 61], ⟨268, true, (5999/50000)⟩⟩]
def state43 : List Endpoint := [⟨268, true, (5999/50000)⟩, ⟨246, true, (157413/1000000)⟩, ⟨58, true, (308323/1000000)⟩, ⟨69, true, (66061/500000)⟩, ⟨46, true, (94337/1000000)⟩, ⟨56, true, (79897/500000)⟩, ⟨789, true, (27343/250000)⟩, ⟨189, true, (38323/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨268, true, (5999/50000)⟩, ⟨246, true, (157413/1000000)⟩, ⟨58, true, (308323/1000000)⟩, ⟨69, true, (66061/500000)⟩, ⟨46, true, (94337/1000000)⟩, ⟨56, true, (79897/500000)⟩, ⟨789, true, (27343/250000)⟩, ⟨189, true, (38323/200000)⟩, ⟨149, true, (232947/1000000)⟩, ⟨158, true, (27409/100000)⟩, ⟨14, true, (14037/125000)⟩, ⟨157, true, (125639/1000000)⟩, ⟨57, true, (62973/500000)⟩, ⟨148, true, (67357/500000)⟩, ⟨349, true, (336717/1000000)⟩, ⟨347, true, (36727/250000)⟩, ⟨358, true, (235139/1000000)⟩, ⟨456, true, (151271/500000)⟩, ⟨145, true, (88293/250000)⟩, ⟨139, true, (13237/40000)⟩, ⟨138, true, (42633/125000)⟩, ⟨137, true, (385573/1000000)⟩, ⟨134, true, (85919/200000)⟩, ⟨345, true, (82767/250000)⟩, ⟨279, true, (352541/1000000)⟩, ⟨128, true, (155321/500000)⟩, ⟨127, true, (358229/1000000)⟩, ⟨259, true, (368737/1000000)⟩, ⟨45, true, (5548/15625)⟩, ⟨38, true, (336399/1000000)⟩, ⟨27, true, (173873/500000)⟩, ⟨15, false, (34829/62500)⟩, ⟨167, true, (38903/250000)⟩, ⟨278, true, (22379/125000)⟩, ⟨37, true, (341743/1000000)⟩, ⟨127, false, (29047/40000)⟩, ⟨146, false, (89941/250000)⟩, ⟨26, true, (134169/1000000)⟩, ⟨456, false, (61623/125000)⟩, ⟨267, true, (25601/250000)⟩, ⟨79, true, (175239/1000000)⟩, ⟨16, false, (10391/25000)⟩, ⟨16, true, (94367/1000000)⟩, ⟨169, true, (5797/40000)⟩, ⟨346, true, (1083/6250)⟩, ⟨569, true, (182737/1000000)⟩, ⟨135, false, (673223/1000000)⟩, ⟨134, false, (648067/1000000)⟩, ⟨156, true, (90927/500000)⟩, ⟨59, true, (59403/500000)⟩, ⟨359, false, (603143/1000000)⟩, ⟨39, true, (155663/500000)⟩, ⟨237, true, (5717/40000)⟩, ⟨589, true, (21109/100000)⟩, ⟨147, false, (321007/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 38, 41, 43, 44, 46, 49, 50, 52, 53, 54, 60, 61, 62, 63, 66, 68, 69, 71, 83, 84, 85, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 80, [42, 33, 91, 26, 93, 39, 55], ⟨168, true, (12507/125000)⟩⟩, ⟨.polynomial 92, [24, 26, 19, 89, 82, 86, 48], ⟨258, true, (270279/1000000)⟩⟩, ⟨.polynomial 52, [30, 21, 77, 98, 51, 24, 48], ⟨49, true, (28889/100000)⟩⟩, ⟨.polynomial 93, [5, 22, 56, 99, 52, 23, 49], ⟨89, true, (120453/500000)⟩⟩, ⟨.polynomial 53, [76, 19, 12, 84, 79, 25, 63], ⟨379, true, (15517/62500)⟩⟩, ⟨.polynomial 19, [102, 78, 54, 20, 56, 82, 55], ⟨47, true, (142383/1000000)⟩⟩, ⟨.polynomial 20, [87, 79, 78, 21, 25, 83, 60], ⟨359, true, (130697/500000)⟩⟩, ⟨.polynomial 20, [88, 80, 79, 22, 26, 84, 57], ⟨147, true, (1739/12500)⟩⟩]
def state44 : List Endpoint := [⟨147, true, (1739/12500)⟩, ⟨359, true, (130697/500000)⟩, ⟨47, true, (142383/1000000)⟩, ⟨379, true, (15517/62500)⟩, ⟨89, true, (120453/500000)⟩, ⟨49, true, (28889/100000)⟩, ⟨258, true, (270279/1000000)⟩, ⟨168, true, (12507/125000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 21, [98, 53, 22, 92, 95, 25, 71], ⟨356, true, (151419/1000000)⟩⟩, ⟨.polynomial 94, [32, 52, 27, 87, 31, 54, 55], ⟨469, true, (29583/125000)⟩⟩, ⟨.polynomial 56, [19, 88, 30, 55, 26, 53, 56], ⟨689, true, (90529/500000)⟩⟩, ⟨.polynomial 95, [106, 15, 55], ⟨34, true, (360617/1000000)⟩⟩, ⟨.polynomial 58, [107, 15, 90], ⟨39, true, (159061/500000)⟩⟩, ⟨.polynomial 22, [7, 25, 90], ⟨45, true, (361329/1000000)⟩⟩, ⟨.polynomial 61, [14, 97, 3], ⟨289, true, (197019/500000)⟩⟩, ⟨.polynomial 23, [30, 95, 92], ⟨345, true, (83227/250000)⟩⟩]
def state45 : List Endpoint := [⟨345, true, (83227/250000)⟩, ⟨289, true, (197019/500000)⟩, ⟨45, true, (361329/1000000)⟩, ⟨39, true, (159061/500000)⟩, ⟨34, true, (360617/1000000)⟩, ⟨689, true, (90529/500000)⟩, ⟨469, true, (29583/125000)⟩, ⟨356, true, (151419/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 96, [7, 95, 64], ⟨135, true, (426273/1000000)⟩⟩, ⟨.polynomial 62, [63, 10, 74], ⟨139, false, (660829/1000000)⟩⟩, ⟨.polynomial 62, [64, 37, 75], ⟨359, false, (295649/500000)⟩⟩, ⟨.polynomial 24, [96, 11, 30], ⟨145, true, (357759/1000000)⟩⟩, ⟨.polynomial 64, [47, 89], ⟨59, true, (30007/250000)⟩⟩, ⟨.polynomial 83, [58, 77], ⟨126, true, (12689/125000)⟩⟩, ⟨.polynomial 84, [2, 60], ⟨156, true, (92677/500000)⟩⟩, ⟨.polynomial 86, [59, 64], ⟨14, false, (121193/200000)⟩⟩]
def state46 : List Endpoint := [⟨14, false, (121193/200000)⟩, ⟨156, true, (92677/500000)⟩, ⟨126, true, (12689/125000)⟩, ⟨59, true, (30007/250000)⟩, ⟨145, true, (357759/1000000)⟩, ⟨359, false, (295649/500000)⟩, ⟨139, false, (660829/1000000)⟩, ⟨135, true, (426273/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨14, false, (121193/200000)⟩, ⟨156, true, (92677/500000)⟩, ⟨126, true, (12689/125000)⟩, ⟨59, true, (30007/250000)⟩, ⟨145, true, (357759/1000000)⟩, ⟨359, false, (295649/500000)⟩, ⟨139, false, (660829/1000000)⟩, ⟨135, true, (426273/1000000)⟩, ⟨345, true, (83227/250000)⟩, ⟨289, true, (197019/500000)⟩, ⟨45, true, (361329/1000000)⟩, ⟨39, true, (159061/500000)⟩, ⟨34, true, (360617/1000000)⟩, ⟨469, true, (29583/125000)⟩, ⟨356, true, (151419/1000000)⟩, ⟨147, true, (1739/12500)⟩, ⟨47, true, (142383/1000000)⟩, ⟨379, true, (15517/62500)⟩, ⟨89, true, (120453/500000)⟩, ⟨49, true, (28889/100000)⟩, ⟨258, true, (270279/1000000)⟩, ⟨168, true, (12507/125000)⟩, ⟨268, true, (5999/50000)⟩, ⟨246, true, (157413/1000000)⟩, ⟨69, true, (66061/500000)⟩, ⟨46, true, (94337/1000000)⟩, ⟨56, true, (79897/500000)⟩, ⟨789, true, (27343/250000)⟩, ⟨189, true, (38323/200000)⟩, ⟨149, true, (232947/1000000)⟩, ⟨14, true, (14037/125000)⟩, ⟨57, true, (62973/500000)⟩, ⟨148, true, (67357/500000)⟩, ⟨347, true, (36727/250000)⟩, ⟨358, true, (235139/1000000)⟩, ⟨139, true, (13237/40000)⟩, ⟨134, true, (85919/200000)⟩, ⟨279, true, (352541/1000000)⟩, ⟨259, true, (368737/1000000)⟩, ⟨38, true, (336399/1000000)⟩, ⟨27, true, (173873/500000)⟩, ⟨15, false, (34829/62500)⟩, ⟨167, true, (38903/250000)⟩, ⟨37, true, (341743/1000000)⟩, ⟨127, false, (29047/40000)⟩, ⟨26, true, (134169/1000000)⟩, ⟨267, true, (25601/250000)⟩, ⟨79, true, (175239/1000000)⟩, ⟨237, true, (5717/40000)⟩, ⟨589, true, (21109/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 36, 37, 39, 40, 43, 46, 48, 51, 53, 54, 55, 56, 58, 59, 61, 63, 64, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 25, [4], ⟨134, false, (642241/1000000)⟩⟩, ⟨.polynomial 25, [37], ⟨145, false, (114081/200000)⟩⟩, ⟨.polynomial 26, [10], ⟨135, false, (166773/250000)⟩⟩, ⟨.polynomial 26, [10], ⟨345, false, (573727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [68, 27, 29, 49, 7, 42, 73], ⟨569, true, (184943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [68, 82, 31, 50, 17, 88, 13], ⟨346, true, (175719/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [69, 83, 32, 51, 49, 54, 80], ⟨367, true, (17261/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [70, 84, 33, 52, 46, 88, 41], ⟨368, true, (38361/250000)⟩⟩]
def state47 : List Endpoint := [⟨368, true, (38361/250000)⟩, ⟨367, true, (17261/125000)⟩, ⟨346, true, (175719/1000000)⟩, ⟨569, true, (184943/1000000)⟩, ⟨345, false, (573727/1000000)⟩, ⟨135, false, (166773/250000)⟩, ⟨145, false, (114081/200000)⟩, ⟨134, false, (642241/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 30, 92, 53, 38, 87, 40], ⟨146, true, (167953/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [71, 31, 93, 54, 56, 46, 36], ⟨679, true, (20299/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [70, 2, 94, 97, 26, 43, 78], ⟨467, true, (919/8000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [71, 3, 95, 98, 96, 46, 39], ⟨169, true, (9211/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,1, false⟩, [71, 83, 43, 28, 12, 53], ⟨17, false, (257121/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [70, 26, 89, 36, 103, 43, 98], ⟨16, true, (95047/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [58, 56, 60, 16, 65, 1], ⟨16, false, (192443/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [11, 86, 89, 48, 104, 25], ⟨57, true, (15921/125000)⟩⟩]
def state48 : List Endpoint := [⟨57, true, (15921/125000)⟩, ⟨16, false, (192443/500000)⟩, ⟨16, true, (95047/1000000)⟩, ⟨17, false, (257121/500000)⟩, ⟨169, true, (9211/62500)⟩, ⟨467, true, (919/8000)⟩, ⟨679, true, (20299/125000)⟩, ⟨146, true, (167953/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [12, 87, 90, 49, 27, 35, 19], ⟨79, true, (17951/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [13, 88, 91, 50, 100, 75], ⟨247, false, (45123/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [14, 89, 92, 51, 100, 41, 95], ⟨267, true, (103441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [15, 90, 93, 52, 15], ⟨347, false, (387727/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [16, 91, 94, 53, 19, 17], ⟨137, false, (55493/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 4,1, false⟩, [17, 92, 95, 54, 57, 19], ⟨147, false, (157923/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [18, 93, 96, 55, 29, 26], ⟨157, true, (12709/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [19, 94, 97, 56, 58, 52, 89], ⟨179, true, (38563/250000)⟩⟩]
def state49 : List Endpoint := [⟨179, true, (38563/250000)⟩, ⟨157, true, (12709/100000)⟩, ⟨147, false, (157923/500000)⟩, ⟨137, false, (55493/100000)⟩, ⟨347, false, (387727/1000000)⟩, ⟨267, true, (103441/1000000)⟩, ⟨247, false, (45123/100000)⟩, ⟨79, true, (17951/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [23, 15, 97, 18, 20, 22], ⟨456, false, (24487/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [22, 26, 98, 39, 22], ⟨156, false, (422673/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [5, 68, 19, 99, 117, 116, 66], ⟨26, true, (33923/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [6, 69, 20, 100, 26, 42], ⟨146, false, (8787/25000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [34, 16, 100, 101, 102, 5, 93], ⟨567, true, (97797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [27, 6, 44, 100, 37, 65], ⟨347, true, (151237/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [28, 7, 45, 101, 29, 27], ⟨137, false, (552791/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [84, 96, 98, 102, 43, 120, 42], ⟨37, true, (86717/250000)⟩⟩]
def state50 : List Endpoint := [⟨37, true, (86717/250000)⟩, ⟨137, false, (552791/1000000)⟩, ⟨347, true, (151237/1000000)⟩, ⟨567, true, (97797/1000000)⟩, ⟨146, false, (8787/25000)⟩, ⟨26, true, (33923/250000)⟩, ⟨156, false, (422673/1000000)⟩, ⟨456, false, (24487/50000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨37, true, (86717/250000)⟩, ⟨137, false, (552791/1000000)⟩, ⟨347, true, (151237/1000000)⟩, ⟨567, true, (97797/1000000)⟩, ⟨146, false, (8787/25000)⟩, ⟨26, true, (33923/250000)⟩, ⟨156, false, (422673/1000000)⟩, ⟨456, false, (24487/50000)⟩, ⟨179, true, (38563/250000)⟩, ⟨157, true, (12709/100000)⟩, ⟨147, false, (157923/500000)⟩, ⟨347, false, (387727/1000000)⟩, ⟨267, true, (103441/1000000)⟩, ⟨247, false, (45123/100000)⟩, ⟨79, true, (17951/100000)⟩, ⟨57, true, (15921/125000)⟩, ⟨16, false, (192443/500000)⟩, ⟨16, true, (95047/1000000)⟩, ⟨169, true, (9211/62500)⟩, ⟨467, true, (919/8000)⟩, ⟨679, true, (20299/125000)⟩, ⟨146, true, (167953/1000000)⟩, ⟨368, true, (38361/250000)⟩, ⟨346, true, (175719/1000000)⟩, ⟨569, true, (184943/1000000)⟩, ⟨345, false, (573727/1000000)⟩, ⟨135, false, (166773/250000)⟩, ⟨145, false, (114081/200000)⟩, ⟨134, false, (642241/1000000)⟩, ⟨156, true, (92677/500000)⟩, ⟨126, true, (12689/125000)⟩, ⟨59, true, (30007/250000)⟩, ⟨359, false, (295649/500000)⟩, ⟨289, true, (197019/500000)⟩, ⟨39, true, (159061/500000)⟩, ⟨356, true, (151419/1000000)⟩, ⟨147, true, (1739/12500)⟩, ⟨47, true, (142383/1000000)⟩, ⟨379, true, (15517/62500)⟩, ⟨89, true, (120453/500000)⟩, ⟨258, true, (270279/1000000)⟩, ⟨168, true, (12507/125000)⟩, ⟨268, true, (5999/50000)⟩, ⟨69, true, (66061/500000)⟩, ⟨46, true, (94337/1000000)⟩, ⟨56, true, (79897/500000)⟩, ⟨149, true, (232947/1000000)⟩, ⟨237, true, (5717/40000)⟩, ⟨589, true, (21109/100000)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 41, 43, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 61, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [52, 64, 66, 70, 44, 45, 43], ⟨67, true, (114283/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [53, 65, 67, 71, 78, 41, 34], ⟨278, true, (185409/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [54, 66, 68, 72, 23, 31, 20], ⟨167, true, (4959/31250)⟩⟩, ⟨.polynomial 30, [9, 19], ⟨15, false, (26687/50000)⟩⟩, ⟨.polynomial 70, [9, 3, 16], ⟨27, true, (44177/125000)⟩⟩, ⟨.polynomial 97, [10, 87, 47], ⟨28, true, (5448/15625)⟩⟩, ⟨.polynomial 33, [91, 50, 29], ⟨34, true, (22691/62500)⟩⟩, ⟨.polynomial 34, [92, 89, 29], ⟨38, true, (84861/250000)⟩⟩]
def state51 : List Endpoint := [⟨38, true, (84861/250000)⟩, ⟨34, true, (22691/62500)⟩, ⟨28, true, (5448/15625)⟩, ⟨27, true, (44177/125000)⟩, ⟨15, false, (26687/50000)⟩, ⟨167, true, (4959/31250)⟩, ⟨278, true, (185409/1000000)⟩, ⟨67, true, (114283/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 35, [45, 23, 78], ⟨45, true, (362751/1000000)⟩⟩, ⟨.polynomial 36, [85, 84, 33], ⟨259, true, (370943/1000000)⟩⟩, ⟨.polynomial 74, [40, 22, 7], ⟨127, true, (363641/1000000)⟩⟩, ⟨.polynomial 87, [41, 53, 52], ⟨128, true, (80387/250000)⟩⟩, ⟨.polynomial 37, [24, 87, 32], ⟨279, true, (358833/1000000)⟩⟩, ⟨.polynomial 0, [15, 86, 83], ⟨345, true, (337237/1000000)⟩⟩, ⟨.polynomial 88, [37, 86, 35], ⟨134, true, (6823/15625)⟩⟩, ⟨.polynomial 98, [50, 87, 44], ⟨135, true, (429773/1000000)⟩⟩]
def state52 : List Endpoint := [⟨135, true, (429773/1000000)⟩, ⟨134, true, (6823/15625)⟩, ⟨345, true, (337237/1000000)⟩, ⟨279, true, (358833/1000000)⟩, ⟨128, true, (80387/250000)⟩, ⟨127, true, (363641/1000000)⟩, ⟨259, true, (370943/1000000)⟩, ⟨45, true, (362751/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 39, [88, 38, 57], ⟨138, true, (693/2000)⟩⟩, ⟨.polynomial 40, [89, 88, 35], ⟨139, true, (5209/15625)⟩⟩, ⟨.polynomial 41, [88, 54, 27], ⟨145, true, (35921/100000)⟩⟩, ⟨.polynomial 42, [89, 38, 22], ⟨456, true, (38209/125000)⟩⟩, ⟨.polynomial 99, [108, 59, 14, 103, 80], ⟨18, true, (95651/1000000)⟩⟩, ⟨.polynomial 43, [7, 4, 95, 5, 49], ⟨358, true, (122089/500000)⟩⟩, ⟨.polynomial 89, [15, 89, 59, 96, 33], ⟨48, true, (60617/500000)⟩⟩, ⟨.polynomial 4, [9, 59, 8, 93, 50], ⟨347, true, (76723/500000)⟩⟩]
def state53 : List Endpoint := [⟨347, true, (76723/500000)⟩, ⟨48, true, (60617/500000)⟩, ⟨358, true, (122089/500000)⟩, ⟨18, true, (95651/1000000)⟩, ⟨456, true, (38209/125000)⟩, ⟨145, true, (35921/100000)⟩, ⟨139, true, (5209/15625)⟩, ⟨138, true, (693/2000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 5, [10, 70, 9, 92, 51], ⟨349, true, (351311/1000000)⟩⟩, ⟨.polynomial 6, [10, 92, 99, 61, 36], ⟨148, true, (138109/1000000)⟩⟩, ⟨.polynomial 8, [10, 96, 99, 7, 51], ⟨157, true, (31973/250000)⟩⟩, ⟨.polynomial 85, [111, 48, 44, 8, 33], ⟨14, true, (11773/100000)⟩⟩, ⟨.polynomial 46, [12, 2, 11, 9, 56], ⟨158, true, (286219/1000000)⟩⟩, ⟨.polynomial 47, [14, 94, 11, 10, 55], ⟨149, true, (24039/100000)⟩⟩, ⟨.polynomial 48, [13, 0, 12, 4, 58], ⟨189, true, (25173/125000)⟩⟩, ⟨.polynomial 100, [78, 4, 20, 104, 32], ⟨257, true, (23561/250000)⟩⟩]
def state54 : List Endpoint := [⟨257, true, (23561/250000)⟩, ⟨189, true, (25173/125000)⟩, ⟨149, true, (24039/100000)⟩, ⟨158, true, (286219/1000000)⟩, ⟨14, true, (11773/100000)⟩, ⟨157, true, (31973/250000)⟩, ⟨148, true, (138109/1000000)⟩, ⟨349, true, (351311/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 11, [0, 98, 19, 102, 45], ⟨579, true, (4669/50000)⟩⟩, ⟨.polynomial 77, [31, 99, 20, 100, 46], ⟨789, true, (11217/100000)⟩⟩, ⟨.polynomial 15, [20, 51, 15, 119, 18, 78, 62], ⟨56, true, (41263/250000)⟩⟩, ⟨.polynomial 90, [21, 117, 104, 120, 109, 0, 89], ⟨46, true, (12023/125000)⟩⟩, ⟨.polynomial 78, [44, 121, 74, 53, 18, 35, 37], ⟨69, true, (3439/25000)⟩⟩, ⟨.polynomial 91, [23, 16, 18, 29, 21, 14, 65], ⟨58, true, (160603/500000)⟩⟩, ⟨.polynomial 17, [24, 68, 19, 118, 23, 114, 64], ⟨246, true, (5071/31250)⟩⟩, ⟨.polynomial 51, [10, 119, 22, 115, 17, 69, 65], ⟨268, true, (31341/250000)⟩⟩]
def state55 : List Endpoint := [⟨268, true, (31341/250000)⟩, ⟨246, true, (5071/31250)⟩, ⟨58, true, (160603/500000)⟩, ⟨69, true, (3439/25000)⟩, ⟨46, true, (12023/125000)⟩, ⟨56, true, (41263/250000)⟩, ⟨789, true, (11217/100000)⟩, ⟨579, true, (4669/50000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 80, [57, 38, 122, 29, 19, 52, 89], ⟨168, true, (102739/1000000)⟩⟩, ⟨.polynomial 92, [27, 29, 22, 120, 25, 118, 69], ⟨258, true, (70773/250000)⟩⟩, ⟨.polynomial 52, [33, 24, 110, 128, 73, 27, 68], ⟨49, true, (298747/1000000)⟩⟩, ⟨.polynomial 93, [5, 25, 91, 129, 74, 26, 69], ⟨89, true, (126147/500000)⟩⟩, ⟨.polynomial 19, [131, 110, 75, 20, 78, 114, 76], ⟨47, true, (29587/200000)⟩⟩, ⟨.polynomial 101, [3, 111, 78, 115, 35, 112, 58], ⟨589, true, (216011/1000000)⟩⟩, ⟨.polynomial 20, [30, 112, 111, 22, 28, 116, 56], ⟨359, true, (4217/15625)⟩⟩, ⟨.polynomial 20, [31, 113, 112, 23, 29, 117, 79], ⟨147, true, (144163/1000000)⟩⟩]
def state56 : List Endpoint := [⟨147, true, (144163/1000000)⟩, ⟨359, true, (4217/15625)⟩, ⟨589, true, (216011/1000000)⟩, ⟨47, true, (29587/200000)⟩, ⟨89, true, (126147/500000)⟩, ⟨49, true, (298747/1000000)⟩, ⟨258, true, (70773/250000)⟩, ⟨168, true, (102739/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨147, true, (144163/1000000)⟩, ⟨359, true, (4217/15625)⟩, ⟨589, true, (216011/1000000)⟩, ⟨47, true, (29587/200000)⟩, ⟨89, true, (126147/500000)⟩, ⟨49, true, (298747/1000000)⟩, ⟨258, true, (70773/250000)⟩, ⟨168, true, (102739/1000000)⟩, ⟨268, true, (31341/250000)⟩, ⟨246, true, (5071/31250)⟩, ⟨69, true, (3439/25000)⟩, ⟨46, true, (12023/125000)⟩, ⟨56, true, (41263/250000)⟩, ⟨789, true, (11217/100000)⟩, ⟨579, true, (4669/50000)⟩, ⟨189, true, (25173/125000)⟩, ⟨149, true, (24039/100000)⟩, ⟨158, true, (286219/1000000)⟩, ⟨14, true, (11773/100000)⟩, ⟨157, true, (31973/250000)⟩, ⟨148, true, (138109/1000000)⟩, ⟨349, true, (351311/1000000)⟩, ⟨347, true, (76723/500000)⟩, ⟨358, true, (122089/500000)⟩, ⟨456, true, (38209/125000)⟩, ⟨145, true, (35921/100000)⟩, ⟨139, true, (5209/15625)⟩, ⟨138, true, (693/2000)⟩, ⟨134, true, (6823/15625)⟩, ⟨345, true, (337237/1000000)⟩, ⟨279, true, (358833/1000000)⟩, ⟨259, true, (370943/1000000)⟩, ⟨38, true, (84861/250000)⟩, ⟨27, true, (44177/125000)⟩, ⟨15, false, (26687/50000)⟩, ⟨167, true, (4959/31250)⟩, ⟨37, true, (86717/250000)⟩, ⟨146, false, (8787/25000)⟩, ⟨26, true, (33923/250000)⟩, ⟨456, false, (24487/50000)⟩, ⟨79, true, (17951/100000)⟩, ⟨16, false, (192443/500000)⟩, ⟨169, true, (9211/62500)⟩, ⟨146, true, (167953/1000000)⟩, ⟨346, true, (175719/1000000)⟩, ⟨569, true, (184943/1000000)⟩, ⟨135, false, (166773/250000)⟩, ⟨156, true, (92677/500000)⟩, ⟨126, true, (12689/125000)⟩, ⟨237, true, (5717/40000)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 33, 34, 35, 38, 40, 43, 44, 45, 48, 52, 53, 55, 62, 64, 66, 69, 71, 72, 74, 77, 78, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 21, [80, 45, 21, 75, 77, 24, 57], ⟨356, true, (77099/500000)⟩⟩, ⟨.polynomial 94, [30, 43, 26, 71, 29, 46, 47], ⟨469, true, (245643/1000000)⟩⟩, ⟨.polynomial 56, [19, 72, 29, 47, 25, 44, 48], ⟨689, true, (189909/1000000)⟩⟩, ⟨.polynomial 95, [87, 14, 47], ⟨34, true, (364903/1000000)⟩⟩, ⟨.polynomial 58, [88, 14, 74], ⟨39, true, (8089/25000)⟩⟩, ⟨.polynomial 102, [14, 53, 48], ⟨124, true, (431737/1000000)⟩⟩, ⟨.polynomial 61, [14, 80, 3], ⟨289, true, (408273/1000000)⟩⟩, ⟨.polynomial 23, [29, 79, 76], ⟨345, true, (169723/500000)⟩⟩]
def state57 : List Endpoint := [⟨345, true, (169723/500000)⟩, ⟨289, true, (408273/1000000)⟩, ⟨124, true, (431737/1000000)⟩, ⟨39, true, (8089/25000)⟩, ⟨34, true, (364903/1000000)⟩, ⟨689, true, (189909/1000000)⟩, ⟨469, true, (245643/1000000)⟩, ⟨356, true, (77099/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 96, [7, 79, 55], ⟨135, true, (54069/125000)⟩⟩, ⟨.polynomial 62, [55, 10, 61], ⟨139, false, (161551/250000)⟩⟩, ⟨.polynomial 62, [56, 36, 62], ⟨359, false, (145679/250000)⟩⟩, ⟨.polynomial 24, [80, 11, 30], ⟨145, true, (73011/200000)⟩⟩, ⟨.polynomial 103, [81, 78, 26], ⟨459, true, (13969/50000)⟩⟩, ⟨.polynomial 64, [44, 76], ⟨59, true, (60373/500000)⟩⟩, ⟨.polynomial 83, [52, 65], ⟨126, true, (12833/125000)⟩⟩, ⟨.polynomial 84, [3, 54], ⟨156, true, (47573/250000)⟩⟩]
def state58 : List Endpoint := [⟨156, true, (47573/250000)⟩, ⟨126, true, (12833/125000)⟩, ⟨59, true, (60373/500000)⟩, ⟨459, true, (13969/50000)⟩, ⟨145, true, (73011/200000)⟩, ⟨359, false, (145679/250000)⟩, ⟨139, false, (161551/250000)⟩, ⟨135, true, (54069/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 86, [53, 57], ⟨14, false, (14087/25000)⟩⟩, ⟨.polynomial 25, [5], ⟨134, false, (126989/200000)⟩⟩, ⟨.polynomial 25, [46], ⟨145, false, (8802/15625)⟩⟩, ⟨.polynomial 26, [11], ⟨135, false, (330277/500000)⟩⟩, ⟨.polynomial 26, [11], ⟨345, false, (70931/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [85, 30, 32, 59, 7, 52, 8], ⟨569, true, (93409/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [85, 97, 34, 60, 18, 102, 14], ⟨346, true, (2783/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [86, 98, 35, 61, 59, 72, 95], ⟨367, true, (139159/1000000)⟩⟩]
def state59 : List Endpoint := [⟨367, true, (139159/1000000)⟩, ⟨346, true, (2783/15625)⟩, ⟨569, true, (93409/500000)⟩, ⟨345, false, (70931/125000)⟩, ⟨135, false, (330277/500000)⟩, ⟨145, false, (8802/15625)⟩, ⟨134, false, (126989/200000)⟩, ⟨14, false, (14087/25000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [87, 99, 36, 62, 56, 102, 47], ⟨368, true, (77973/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 33, 106, 63, 43, 19, 45], ⟨146, true, (17327/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [88, 34, 107, 64, 66, 56, 39], ⟨679, true, (166691/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [87, 2, 108, 111, 30, 49, 94], ⟨467, true, (2353/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [88, 3, 109, 112, 110, 54, 43], ⟨169, true, (149351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [86, 27, 103, 38, 116, 47, 111], ⟨16, true, (95623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [9, 99, 102, 52, 25, 35, 16], ⟨79, true, (91579/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [10, 100, 103, 53, 111, 89], ⟨247, false, (112147/250000)⟩⟩]
def state60 : List Endpoint := [⟨247, false, (112147/250000)⟩, ⟨79, true, (91579/500000)⟩, ⟨16, true, (95623/1000000)⟩, ⟨169, true, (149351/1000000)⟩, ⟨467, true, (2353/20000)⟩, ⟨679, true, (166691/1000000)⟩, ⟨146, true, (17327/100000)⟩, ⟨368, true, (77973/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨247, false, (112147/250000)⟩, ⟨79, true, (91579/500000)⟩, ⟨16, true, (95623/1000000)⟩, ⟨169, true, (149351/1000000)⟩, ⟨467, true, (2353/20000)⟩, ⟨679, true, (166691/1000000)⟩, ⟨146, true, (17327/100000)⟩, ⟨368, true, (77973/500000)⟩, ⟨367, true, (139159/1000000)⟩, ⟨346, true, (2783/15625)⟩, ⟨569, true, (93409/500000)⟩, ⟨345, false, (70931/125000)⟩, ⟨135, false, (330277/500000)⟩, ⟨145, false, (8802/15625)⟩, ⟨134, false, (126989/200000)⟩, ⟨14, false, (14087/25000)⟩, ⟨156, true, (47573/250000)⟩, ⟨126, true, (12833/125000)⟩, ⟨59, true, (60373/500000)⟩, ⟨459, true, (13969/50000)⟩, ⟨145, true, (73011/200000)⟩, ⟨359, false, (145679/250000)⟩, ⟨139, false, (161551/250000)⟩, ⟨135, true, (54069/125000)⟩, ⟨345, true, (169723/500000)⟩, ⟨289, true, (408273/1000000)⟩, ⟨39, true, (8089/25000)⟩, ⟨34, true, (364903/1000000)⟩, ⟨356, true, (77099/500000)⟩, ⟨147, true, (144163/1000000)⟩, ⟨589, true, (216011/1000000)⟩, ⟨47, true, (29587/200000)⟩, ⟨89, true, (126147/500000)⟩, ⟨258, true, (70773/250000)⟩, ⟨168, true, (102739/1000000)⟩, ⟨268, true, (31341/250000)⟩, ⟨246, true, (5071/31250)⟩, ⟨69, true, (3439/25000)⟩, ⟨46, true, (12023/125000)⟩, ⟨56, true, (41263/250000)⟩, ⟨579, true, (4669/50000)⟩, ⟨149, true, (24039/100000)⟩, ⟨347, true, (76723/500000)⟩, ⟨134, true, (6823/15625)⟩, ⟨27, true, (44177/125000)⟩, ⟨15, false, (26687/50000)⟩, ⟨167, true, (4959/31250)⟩, ⟨237, true, (5717/40000)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 32, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 48, 54, 60, 65, 66, 67, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [11, 67, 70, 42, 77, 36, 73], ⟨267, true, (104353/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [12, 68, 71, 43, 12], ⟨347, false, (47681/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [13, 69, 72, 44, 16, 14], ⟨137, false, (274049/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [14, 70, 73, 45, 26, 23], ⟨157, true, (130721/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 10, 73, 13, 15, 17], ⟨456, false, (483179/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 21, 74, 33, 17], ⟨156, false, (103339/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 52, 14, 75, 92, 91, 50], ⟨26, true, (68593/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [29, 10, 75, 76, 77, 3, 47], ⟨567, true, (98483/1000000)⟩⟩]
def state61 : List Endpoint := [⟨567, true, (98483/1000000)⟩, ⟨26, true, (68593/500000)⟩, ⟨156, false, (103339/250000)⟩, ⟨456, false, (483179/1000000)⟩, ⟨157, true, (130721/1000000)⟩, ⟨137, false, (274049/500000)⟩, ⟨347, false, (47681/125000)⟩, ⟨267, true, (104353/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, false⟩, [21, 4, 37, 75, 23, 53], ⟨17, false, (92569/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [22, 5, 38, 76, 33, 52], ⟨347, true, (79479/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [23, 6, 39, 77, 24, 22], ⟨137, false, (545561/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,1, false⟩, [6, 3, 15, 78, 24, 17], ⟨147, false, (76683/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [63, 52, 76, 79, 39, 96, 38], ⟨37, true, (70213/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [64, 53, 77, 80, 51, 52, 50], ⟨67, true, (58741/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [65, 54, 78, 81, 88, 47, 39], ⟨278, true, (38127/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [66, 55, 79, 82, 21, 31, 18], ⟨167, true, (1619/10000)⟩⟩]
def state62 : List Endpoint := [⟨167, true, (1619/10000)⟩, ⟨278, true, (38127/200000)⟩, ⟨67, true, (58741/500000)⟩, ⟨37, true, (70213/200000)⟩, ⟨147, false, (76683/250000)⟩, ⟨137, false, (545561/1000000)⟩, ⟨347, true, (79479/500000)⟩, ⟨17, false, (92569/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 97, [9, 95, 51], ⟨28, true, (7111/20000)⟩⟩, ⟨.polynomial 33, [99, 55, 26], ⟨34, true, (5739/15625)⟩⟩, ⟨.polynomial 34, [100, 97, 25], ⟨38, true, (170973/500000)⟩⟩, ⟨.polynomial 36, [92, 91, 29], ⟨259, true, (186409/500000)⟩⟩, ⟨.polynomial 74, [37, 19, 4], ⟨127, true, (368917/1000000)⟩⟩, ⟨.polynomial 87, [38, 56, 55], ⟨128, true, (330767/1000000)⟩⟩, ⟨.polynomial 37, [21, 94, 27], ⟨279, true, (91011/250000)⟩⟩, ⟨.polynomial 0, [13, 93, 90], ⟨345, true, (172479/500000)⟩⟩]
def state63 : List Endpoint := [⟨345, true, (172479/500000)⟩, ⟨279, true, (91011/250000)⟩, ⟨128, true, (330767/1000000)⟩, ⟨127, true, (368917/1000000)⟩, ⟨259, true, (186409/500000)⟩, ⟨38, true, (170973/500000)⟩, ⟨34, true, (5739/15625)⟩, ⟨28, true, (7111/20000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 88, [33, 93, 30], ⟨134, true, (222191/500000)⟩⟩, ⟨.polynomial 98, [53, 94, 41], ⟨135, true, (43749/100000)⟩⟩, ⟨.polynomial 39, [95, 33, 60], ⟨138, true, (70337/200000)⟩⟩, ⟨.polynomial 40, [96, 95, 30], ⟨139, true, (335351/1000000)⟩⟩, ⟨.polynomial 41, [95, 57, 24], ⟨145, true, (91971/250000)⟩⟩, ⟨.polynomial 42, [96, 33, 21], ⟨456, true, (309133/1000000)⟩⟩, ⟨.polynomial 99, [115, 62, 13, 110, 89], ⟨18, true, (19723/200000)⟩⟩, ⟨.polynomial 43, [7, 4, 102, 5, 45], ⟨358, true, (51029/200000)⟩⟩]
def state64 : List Endpoint := [⟨358, true, (51029/200000)⟩, ⟨18, true, (19723/200000)⟩, ⟨456, true, (309133/1000000)⟩, ⟨145, true, (91971/250000)⟩, ⟨139, true, (335351/1000000)⟩, ⟨138, true, (70337/200000)⟩, ⟨135, true, (43749/100000)⟩, ⟨134, true, (222191/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 89, [14, 97, 63, 103, 30], ⟨48, true, (125617/1000000)⟩⟩, ⟨.polynomial 4, [9, 62, 8, 100, 46], ⟨347, true, (80821/500000)⟩⟩, ⟨.polynomial 5, [10, 75, 9, 53, 47], ⟨349, true, (367593/1000000)⟩⟩, ⟨.polynomial 6, [10, 100, 106, 64, 33], ⟨148, true, (143491/1000000)⟩⟩, ⟨.polynomial 8, [10, 103, 106, 7, 47], ⟨157, true, (65997/500000)⟩⟩, ⟨.polynomial 85, [118, 43, 39, 8, 31], ⟨14, true, (124087/1000000)⟩⟩, ⟨.polynomial 46, [12, 2, 11, 9, 52], ⟨158, true, (37829/125000)⟩⟩, ⟨.polynomial 47, [14, 102, 11, 10, 51], ⟨149, true, (62333/250000)⟩⟩]
def state65 : List Endpoint := [⟨149, true, (62333/250000)⟩, ⟨158, true, (37829/125000)⟩, ⟨14, true, (124087/1000000)⟩, ⟨157, true, (65997/500000)⟩, ⟨148, true, (143491/1000000)⟩, ⟨349, true, (367593/1000000)⟩, ⟨347, true, (80821/500000)⟩, ⟨48, true, (125617/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨149, true, (62333/250000)⟩, ⟨158, true, (37829/125000)⟩, ⟨14, true, (124087/1000000)⟩, ⟨157, true, (65997/500000)⟩, ⟨148, true, (143491/1000000)⟩, ⟨349, true, (367593/1000000)⟩, ⟨347, true, (80821/500000)⟩, ⟨48, true, (125617/1000000)⟩, ⟨358, true, (51029/200000)⟩, ⟨18, true, (19723/200000)⟩, ⟨456, true, (309133/1000000)⟩, ⟨145, true, (91971/250000)⟩, ⟨139, true, (335351/1000000)⟩, ⟨138, true, (70337/200000)⟩, ⟨135, true, (43749/100000)⟩, ⟨134, true, (222191/500000)⟩, ⟨345, true, (172479/500000)⟩, ⟨279, true, (91011/250000)⟩, ⟨128, true, (330767/1000000)⟩, ⟨127, true, (368917/1000000)⟩, ⟨259, true, (186409/500000)⟩, ⟨38, true, (170973/500000)⟩, ⟨167, true, (1619/10000)⟩, ⟨278, true, (38127/200000)⟩, ⟨67, true, (58741/500000)⟩, ⟨37, true, (70213/200000)⟩, ⟨147, false, (76683/250000)⟩, ⟨137, false, (545561/1000000)⟩, ⟨17, false, (92569/200000)⟩, ⟨26, true, (68593/500000)⟩, ⟨456, false, (483179/1000000)⟩, ⟨267, true, (104353/1000000)⟩, ⟨247, false, (112147/250000)⟩, ⟨79, true, (91579/500000)⟩, ⟨16, true, (95623/1000000)⟩, ⟨169, true, (149351/1000000)⟩, ⟨146, true, (17327/100000)⟩, ⟨569, true, (93409/500000)⟩, ⟨135, false, (330277/500000)⟩, ⟨134, false, (126989/200000)⟩, ⟨156, true, (47573/250000)⟩, ⟨126, true, (12833/125000)⟩, ⟨59, true, (60373/500000)⟩, ⟨359, false, (145679/250000)⟩, ⟨39, true, (8089/25000)⟩, ⟨589, true, (216011/1000000)⟩, ⟨46, true, (12023/125000)⟩, ⟨237, true, (5717/40000)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 31, 33, 35, 39, 40, 41, 42, 43, 46, 50, 52, 54, 56, 57, 58, 61, 66, 70, 78, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 48, [13, 0, 12, 4, 39], ⟨189, true, (106943/500000)⟩⟩, ⟨.polynomial 100, [48, 4, 20, 71, 28], ⟨257, true, (97467/1000000)⟩⟩, ⟨.polynomial 11, [0, 66, 19, 69, 34], ⟨579, true, (95679/1000000)⟩⟩, ⟨.polynomial 77, [26, 67, 20, 68, 35], ⟨789, true, (57497/500000)⟩⟩, ⟨.polynomial 15, [20, 38, 15, 86, 18, 50, 43], ⟨56, true, (172107/1000000)⟩⟩, ⟨.polynomial 90, [21, 84, 71, 87, 76, 0, 58], ⟨46, true, (98571/1000000)⟩⟩, ⟨.polynomial 104, [6, 88, 18, 0, 11, 40, 45], ⟨69, true, (7197/50000)⟩⟩, ⟨.polynomial 91, [23, 16, 18, 28, 21, 14, 46], ⟨58, true, (1353/4000)⟩⟩]
def state66 : List Endpoint := [⟨58, true, (1353/4000)⟩, ⟨69, true, (7197/50000)⟩, ⟨46, true, (98571/1000000)⟩, ⟨56, true, (172107/1000000)⟩, ⟨789, true, (57497/500000)⟩, ⟨579, true, (95679/1000000)⟩, ⟨257, true, (97467/1000000)⟩, ⟨189, true, (106943/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 17, [24, 49, 19, 85, 23, 81, 46], ⟨246, true, (167973/1000000)⟩⟩, ⟨.polynomial 51, [10, 86, 22, 82, 17, 50, 47], ⟨268, true, (2059/15625)⟩⟩, ⟨.polynomial 80, [44, 33, 89, 29, 19, 41, 58], ⟨168, true, (105241/1000000)⟩⟩, ⟨.polynomial 92, [27, 29, 22, 87, 25, 85, 50], ⟨258, true, (4651/15625)⟩⟩, ⟨.polynomial 93, [4, 24, 57, 95, 54, 25, 50], ⟨89, true, (266421/1000000)⟩⟩, ⟨.polynomial 19, [97, 77, 55, 19, 57, 80, 56], ⟨47, true, (152869/1000000)⟩⟩, ⟨.polynomial 20, [28, 78, 77, 20, 26, 81, 40], ⟨359, true, (283331/1000000)⟩⟩, ⟨.polynomial 20, [29, 79, 78, 21, 27, 82, 58], ⟨147, true, (149141/1000000)⟩⟩]
def state67 : List Endpoint := [⟨147, true, (149141/1000000)⟩, ⟨359, true, (283331/1000000)⟩, ⟨47, true, (152869/1000000)⟩, ⟨89, true, (266421/1000000)⟩, ⟨258, true, (4651/15625)⟩, ⟨168, true, (105241/1000000)⟩, ⟨268, true, (2059/15625)⟩, ⟨246, true, (167973/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 21, [94, 53, 21, 89, 91, 26, 71], ⟨356, true, (78613/500000)⟩⟩, ⟨.polynomial 94, [33, 52, 28, 85, 32, 54, 55], ⟨469, true, (255469/1000000)⟩⟩, ⟨.polynomial 57, [47, 12, 9], ⟨24, true, (40373/100000)⟩⟩, ⟨.polynomial 58, [101, 12, 87], ⟨39, true, (16497/50000)⟩⟩, ⟨.polynomial 102, [11, 61, 56], ⟨124, true, (443907/1000000)⟩⟩, ⟨.polynomial 23, [27, 91, 88], ⟨345, true, (173821/500000)⟩⟩, ⟨.polynomial 96, [5, 91, 62], ⟨135, true, (220259/500000)⟩⟩, ⟨.polynomial 62, [61, 8, 73], ⟨139, false, (626223/1000000)⟩⟩]
def state68 : List Endpoint := [⟨139, false, (626223/1000000)⟩, ⟨135, true, (220259/500000)⟩, ⟨345, true, (173821/500000)⟩, ⟨124, true, (443907/1000000)⟩, ⟨39, true, (16497/50000)⟩, ⟨24, true, (40373/100000)⟩, ⟨469, true, (255469/1000000)⟩, ⟨356, true, (78613/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨139, false, (626223/1000000)⟩, ⟨135, true, (220259/500000)⟩, ⟨345, true, (173821/500000)⟩, ⟨124, true, (443907/1000000)⟩, ⟨39, true, (16497/50000)⟩, ⟨24, true, (40373/100000)⟩, ⟨469, true, (255469/1000000)⟩, ⟨356, true, (78613/500000)⟩, ⟨147, true, (149141/1000000)⟩, ⟨47, true, (152869/1000000)⟩, ⟨89, true, (266421/1000000)⟩, ⟨258, true, (4651/15625)⟩, ⟨168, true, (105241/1000000)⟩, ⟨268, true, (2059/15625)⟩, ⟨246, true, (167973/1000000)⟩, ⟨46, true, (98571/1000000)⟩, ⟨56, true, (172107/1000000)⟩, ⟨789, true, (57497/500000)⟩, ⟨579, true, (95679/1000000)⟩, ⟨189, true, (106943/500000)⟩, ⟨149, true, (62333/250000)⟩, ⟨14, true, (124087/1000000)⟩, ⟨157, true, (65997/500000)⟩, ⟨148, true, (143491/1000000)⟩, ⟨347, true, (80821/500000)⟩, ⟨358, true, (51029/200000)⟩, ⟨139, true, (335351/1000000)⟩, ⟨134, true, (222191/500000)⟩, ⟨279, true, (91011/250000)⟩, ⟨259, true, (186409/500000)⟩, ⟨38, true, (170973/500000)⟩, ⟨167, true, (1619/10000)⟩, ⟨67, true, (58741/500000)⟩, ⟨37, true, (70213/200000)⟩, ⟨17, false, (92569/200000)⟩, ⟨26, true, (68593/500000)⟩, ⟨456, false, (483179/1000000)⟩, ⟨267, true, (104353/1000000)⟩, ⟨79, true, (91579/500000)⟩, ⟨135, false, (330277/500000)⟩, ⟨237, true, (5717/40000)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 26, 27, 28, 30, 32, 36, 39, 41, 44, 45, 46, 48, 49, 52, 53, 54, 55, 57, 62, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 62, [39, 26, 43], ⟨359, false, (574203/1000000)⟩⟩, ⟨.polynomial 24, [61, 9, 23], ⟨145, true, (74827/200000)⟩⟩, ⟨.polynomial 103, [62, 59, 20], ⟨459, true, (281679/1000000)⟩⟩, ⟨.polynomial 64, [32, 57], ⟨59, true, (121357/1000000)⟩⟩, ⟨.polynomial 83, [39, 46], ⟨126, true, (51897/500000)⟩⟩, ⟨.polynomial 84, [3, 41], ⟨156, true, (7897/40000)⟩⟩, ⟨.polynomial 105, [8, 42], ⟨346, true, (36689/200000)⟩⟩, ⟨.polynomial 25, [5], ⟨134, false, (125173/200000)⟩⟩]
def state69 : List Endpoint := [⟨134, false, (125173/200000)⟩, ⟨346, true, (36689/200000)⟩, ⟨156, true, (7897/40000)⟩, ⟨126, true, (51897/500000)⟩, ⟨59, true, (121357/1000000)⟩, ⟨459, true, (281679/1000000)⟩, ⟨145, true, (74827/200000)⟩, ⟨359, false, (574203/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 25, [35], ⟨145, false, (277809/500000)⟩⟩, ⟨.polynomial 26, [11], ⟨135, false, (326179/500000)⟩⟩, ⟨.polynomial 26, [11], ⟨345, false, (279741/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [66, 25, 26, 46, 7, 40, 8], ⟨569, true, (37831/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [66, 78, 28, 47, 45, 52, 75], ⟨367, true, (28047/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [67, 79, 29, 48, 43, 82, 38], ⟨368, true, (158791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 0,1, false⟩, [55, 51, 46, 49, 56, 48], ⟨16, false, (16993/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 28, 87, 50, 36, 18, 38], ⟨146, true, (90193/500000)⟩⟩]
def state70 : List Endpoint := [⟨146, true, (90193/500000)⟩, ⟨16, false, (16993/50000)⟩, ⟨368, true, (158791/1000000)⟩, ⟨367, true, (28047/200000)⟩, ⟨569, true, (37831/200000)⟩, ⟨345, false, (279741/500000)⟩, ⟨135, false, (326179/500000)⟩, ⟨145, false, (277809/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [69, 29, 88, 51, 54, 44, 33], ⟨679, true, (4271/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [68, 3, 89, 92, 26, 41, 75], ⟨467, true, (120607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [69, 4, 90, 93, 91, 44, 37], ⟨169, true, (15169/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [67, 25, 84, 33, 96, 40, 92], ⟨16, true, (48149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [9, 80, 83, 44, 91, 69], ⟨247, false, (445151/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [10, 81, 84, 45, 91, 35, 87], ⟨267, true, (52731/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [11, 82, 85, 46, 11], ⟨347, false, (186741/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [12, 83, 86, 47, 15, 13], ⟨137, false, (134879/250000)⟩⟩]
def state71 : List Endpoint := [⟨137, false, (134879/250000)⟩, ⟨347, false, (186741/500000)⟩, ⟨267, true, (52731/500000)⟩, ⟨247, false, (445151/1000000)⟩, ⟨16, true, (48149/500000)⟩, ⟨169, true, (15169/100000)⟩, ⟨467, true, (120607/1000000)⟩, ⟨679, true, (4271/25000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [13, 84, 87, 48, 25, 22], ⟨157, true, (27083/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 9, 87, 18, 103, 30, 102], ⟨26, true, (34793/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 10, 88, 19, 15, 17], ⟨456, false, (237607/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 21, 89, 34, 17], ⟨156, false, (100533/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [4, 59, 15, 90, 20, 36], ⟨146, false, (329593/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [29, 10, 90, 91, 92, 4, 47], ⟨567, true, (6231/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [21, 5, 38, 90, 32, 57], ⟨347, true, (10481/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [22, 6, 39, 91, 23, 21], ⟨137, false, (536709/1000000)⟩⟩]
def state72 : List Endpoint := [⟨137, false, (536709/1000000)⟩, ⟨347, true, (10481/62500)⟩, ⟨567, true, (6231/62500)⟩, ⟨146, false, (329593/1000000)⟩, ⟨156, false, (100533/250000)⟩, ⟨456, false, (237607/500000)⟩, ⟨26, true, (34793/250000)⟩, ⟨157, true, (27083/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨137, false, (536709/1000000)⟩, ⟨347, true, (10481/62500)⟩, ⟨567, true, (6231/62500)⟩, ⟨146, false, (329593/1000000)⟩, ⟨156, false, (100533/250000)⟩, ⟨456, false, (237607/500000)⟩, ⟨26, true, (34793/250000)⟩, ⟨157, true, (27083/200000)⟩, ⟨347, false, (186741/500000)⟩, ⟨267, true, (52731/500000)⟩, ⟨247, false, (445151/1000000)⟩, ⟨16, true, (48149/500000)⟩, ⟨169, true, (15169/100000)⟩, ⟨467, true, (120607/1000000)⟩, ⟨679, true, (4271/25000)⟩, ⟨146, true, (90193/500000)⟩, ⟨16, false, (16993/50000)⟩, ⟨368, true, (158791/1000000)⟩, ⟨569, true, (37831/200000)⟩, ⟨345, false, (279741/500000)⟩, ⟨135, false, (326179/500000)⟩, ⟨145, false, (277809/500000)⟩, ⟨134, false, (125173/200000)⟩, ⟨346, true, (36689/200000)⟩, ⟨156, true, (7897/40000)⟩, ⟨126, true, (51897/500000)⟩, ⟨59, true, (121357/1000000)⟩, ⟨459, true, (281679/1000000)⟩, ⟨359, false, (574203/1000000)⟩, ⟨39, true, (16497/50000)⟩, ⟨356, true, (78613/500000)⟩, ⟨147, true, (149141/1000000)⟩, ⟨89, true, (266421/1000000)⟩, ⟨258, true, (4651/15625)⟩, ⟨168, true, (105241/1000000)⟩, ⟨268, true, (2059/15625)⟩, ⟨46, true, (98571/1000000)⟩, ⟨149, true, (62333/250000)⟩, ⟨237, true, (5717/40000)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨29, false, (143881391/251000000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 36, 39, 40, 42, 43, 44, 45, 47, 52, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 4,1, false⟩, [5, 2, 13, 57, 21, 15], ⟨147, false, (295017/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [6, 3, 14, 58, 28, 19], ⟨579, true, (96111/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [44, 0, 56, 59, 17, 26, 14], ⟨167, true, (33251/200000)⟩⟩, ⟨.polynomial 30, [7, 19], ⟨15, false, (492657/1000000)⟩⟩, ⟨.polynomial 97, [10, 73, 39], ⟨28, true, (90987/250000)⟩⟩, ⟨.polynomial 34, [77, 74, 22], ⟨38, true, (344791/1000000)⟩⟩, ⟨.polynomial 73, [69, 31, 30], ⟨125, true, (394219/1000000)⟩⟩, ⟨.polynomial 36, [70, 69, 25], ⟨259, true, (75031/200000)⟩⟩]
def state73 : List Endpoint := [⟨259, true, (75031/200000)⟩, ⟨125, true, (394219/1000000)⟩, ⟨38, true, (344791/1000000)⟩, ⟨28, true, (90987/250000)⟩, ⟨15, false, (492657/1000000)⟩, ⟨167, true, (33251/200000)⟩, ⟨579, true, (96111/1000000)⟩, ⟨147, false, (295017/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 74, [33, 17, 5], ⟨127, true, (375511/1000000)⟩⟩, ⟨.polynomial 87, [34, 44, 43], ⟨128, true, (340811/1000000)⟩⟩, ⟨.polynomial 37, [19, 72, 24], ⟨279, true, (184651/500000)⟩⟩, ⟨.polynomial 0, [12, 71, 68], ⟨345, true, (11053/31250)⟩⟩, ⟨.polynomial 88, [35, 71, 27], ⟨134, true, (456831/1000000)⟩⟩, ⟨.polynomial 98, [43, 72, 37], ⟨135, true, (447651/1000000)⟩⟩, ⟨.polynomial 39, [73, 31, 48], ⟨138, true, (44629/125000)⟩⟩, ⟨.polynomial 40, [74, 73, 27], ⟨139, true, (33769/100000)⟩⟩]
def state74 : List Endpoint := [⟨139, true, (33769/100000)⟩, ⟨138, true, (44629/125000)⟩, ⟨135, true, (447651/1000000)⟩, ⟨134, true, (456831/1000000)⟩, ⟨345, true, (11053/31250)⟩, ⟨279, true, (184651/500000)⟩, ⟨128, true, (340811/1000000)⟩, ⟨127, true, (375511/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 41, [73, 47, 23], ⟨145, true, (94389/250000)⟩⟩, ⟨.polynomial 42, [74, 30, 19], ⟨456, true, (313303/1000000)⟩⟩, ⟨.polynomial 1, [75, 72, 16], ⟨459, true, (282111/1000000)⟩⟩, ⟨.polynomial 99, [93, 51, 14, 89, 68], ⟨18, true, (102269/1000000)⟩⟩, ⟨.polynomial 43, [8, 5, 81, 6, 42], ⟨358, true, (4192/15625)⟩⟩, ⟨.polynomial 4, [9, 52, 8, 78, 42], ⟨347, true, (34281/200000)⟩⟩, ⟨.polynomial 5, [10, 59, 9, 3, 43], ⟨349, true, (24417/62500)⟩⟩, ⟨.polynomial 6, [10, 78, 84, 54, 31], ⟨148, true, (150891/1000000)⟩⟩]
def state75 : List Endpoint := [⟨148, true, (150891/1000000)⟩, ⟨349, true, (24417/62500)⟩, ⟨347, true, (34281/200000)⟩, ⟨358, true, (4192/15625)⟩, ⟨18, true, (102269/1000000)⟩, ⟨459, true, (282111/1000000)⟩, ⟨456, true, (313303/1000000)⟩, ⟨145, true, (94389/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 8, [10, 81, 84, 7, 43], ⟨157, true, (13717/100000)⟩⟩, ⟨.polynomial 85, [96, 40, 36, 8, 29], ⟨14, true, (13213/100000)⟩⟩, ⟨.polynomial 46, [12, 2, 11, 9, 48], ⟨158, true, (161653/500000)⟩⟩, ⟨.polynomial 47, [14, 80, 11, 10, 47], ⟨149, true, (52113/200000)⟩⟩, ⟨.polynomial 48, [13, 0, 12, 4, 50], ⟨189, true, (28757/125000)⟩⟩, ⟨.polynomial 100, [67, 4, 20, 89, 29], ⟨257, true, (25399/250000)⟩⟩, ⟨.polynomial 11, [0, 84, 19, 87, 40], ⟨579, true, (98379/1000000)⟩⟩, ⟨.polynomial 15, [19, 42, 14, 103, 17, 67, 53], ⟨56, true, (90513/500000)⟩⟩]
def state76 : List Endpoint := [⟨56, true, (90513/500000)⟩, ⟨579, true, (98379/1000000)⟩, ⟨257, true, (25399/250000)⟩, ⟨189, true, (28757/125000)⟩, ⟨149, true, (52113/200000)⟩, ⟨158, true, (161653/500000)⟩, ⟨14, true, (13213/100000)⟩, ⟨157, true, (13717/100000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 90, [20, 101, 88, 104, 93, 0, 76], ⟨46, true, (6339/62500)⟩⟩, ⟨.polynomial 104, [5, 105, 17, 0, 10, 44, 55], ⟨69, true, (9597/62500)⟩⟩, ⟨.polynomial 106, [45, 67, 103, 27, 14, 97, 85], ⟨168, true, (5423/50000)⟩⟩, ⟨.polynomial 17, [23, 60, 18, 102, 22, 98, 55], ⟨246, true, (7009/40000)⟩⟩, ⟨.polynomial 51, [9, 103, 21, 99, 15, 61, 56], ⟨268, true, (5587/40000)⟩⟩, ⟨.polynomial 92, [25, 27, 20, 103, 23, 101, 59], ⟨258, true, (39403/125000)⟩⟩, ⟨.polynomial 19, [111, 92, 64, 16, 67, 95, 66], ⟨47, true, (39601/250000)⟩⟩, ⟨.polynomial 20, [25, 93, 92, 17, 23, 96, 38], ⟨359, true, (377/1250)⟩⟩]
def state77 : List Endpoint := [⟨359, true, (377/1250)⟩, ⟨47, true, (39601/250000)⟩, ⟨258, true, (39403/125000)⟩, ⟨268, true, (5587/40000)⟩, ⟨246, true, (7009/40000)⟩, ⟨168, true, (5423/50000)⟩, ⟨69, true, (9597/62500)⟩, ⟨46, true, (6339/62500)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨359, true, (377/1250)⟩, ⟨47, true, (39601/250000)⟩, ⟨258, true, (39403/125000)⟩, ⟨268, true, (5587/40000)⟩, ⟨246, true, (7009/40000)⟩, ⟨168, true, (5423/50000)⟩, ⟨69, true, (9597/62500)⟩, ⟨46, true, (6339/62500)⟩, ⟨56, true, (90513/500000)⟩, ⟨579, true, (98379/1000000)⟩, ⟨189, true, (28757/125000)⟩, ⟨149, true, (52113/200000)⟩, ⟨158, true, (161653/500000)⟩, ⟨14, true, (13213/100000)⟩, ⟨157, true, (13717/100000)⟩, ⟨148, true, (150891/1000000)⟩, ⟨349, true, (24417/62500)⟩, ⟨347, true, (34281/200000)⟩, ⟨358, true, (4192/15625)⟩, ⟨459, true, (282111/1000000)⟩, ⟨456, true, (313303/1000000)⟩, ⟨145, true, (94389/250000)⟩, ⟨139, true, (33769/100000)⟩, ⟨135, true, (447651/1000000)⟩, ⟨134, true, (456831/1000000)⟩, ⟨345, true, (11053/31250)⟩, ⟨259, true, (75031/200000)⟩, ⟨38, true, (344791/1000000)⟩, ⟨15, false, (492657/1000000)⟩, ⟨146, false, (329593/1000000)⟩, ⟨456, false, (237607/500000)⟩, ⟨26, true, (34793/250000)⟩, ⟨169, true, (15169/100000)⟩, ⟨146, true, (90193/500000)⟩, ⟨16, false, (16993/50000)⟩, ⟨569, true, (37831/200000)⟩, ⟨135, false, (326179/500000)⟩, ⟨145, false, (277809/500000)⟩, ⟨346, true, (36689/200000)⟩, ⟨156, true, (7897/40000)⟩, ⟨126, true, (51897/500000)⟩, ⟨359, false, (574203/1000000)⟩, ⟨237, true, (5717/40000)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 32, 34, 36, 43, 45, 46, 52, 55, 56, 58, 60, 61, 63, 64, 65, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 20, [23, 57, 56, 17, 22, 60, 41], ⟨147, true, (77479/500000)⟩⟩, ⟨.polynomial 21, [71, 36, 17, 67, 68, 21, 51], ⟨356, true, (129/800)⟩⟩, ⟨.polynomial 94, [27, 34, 23, 63, 26, 37, 38], ⟨469, true, (16783/62500)⟩⟩, ⟨.polynomial 57, [34, 10, 7], ⟨24, true, (415821/1000000)⟩⟩, ⟨.polynomial 95, [78, 11, 42], ⟨34, true, (377869/1000000)⟩⟩, ⟨.polynomial 107, [79, 13, 3], ⟨35, true, (108819/250000)⟩⟩, ⟨.polynomial 58, [80, 12, 67], ⟨39, true, (10611/31250)⟩⟩, ⟨.polynomial 102, [11, 47, 40], ⟨124, true, (91881/200000)⟩⟩]
def state78 : List Endpoint := [⟨124, true, (91881/200000)⟩, ⟨39, true, (10611/31250)⟩, ⟨35, true, (108819/250000)⟩, ⟨34, true, (377869/1000000)⟩, ⟨24, true, (415821/1000000)⟩, ⟨469, true, (16783/62500)⟩, ⟨356, true, (129/800)⟩, ⟨147, true, (77479/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 23, [25, 71, 68], ⟨345, true, (71481/200000)⟩⟩, ⟨.polynomial 96, [7, 71, 48], ⟨135, true, (18067/40000)⟩⟩, ⟨.polynomial 62, [46, 10, 55], ⟨139, false, (299879/500000)⟩⟩, ⟨.polynomial 62, [47, 33, 56], ⟨359, false, (140917/250000)⟩⟩, ⟨.polynomial 24, [72, 11, 26], ⟨145, true, (48141/125000)⟩⟩, ⟨.polynomial 108, [50, 32, 58], ⟨149, false, (522507/1000000)⟩⟩, ⟨.polynomial 103, [74, 71, 23], ⟨459, true, (284379/1000000)⟩⟩, ⟨.polynomial 109, [82, 4], ⟨123, true, (115429/1000000)⟩⟩]
def state79 : List Endpoint := [⟨123, true, (115429/1000000)⟩, ⟨459, true, (284379/1000000)⟩, ⟨149, false, (522507/1000000)⟩, ⟨145, true, (48141/125000)⟩, ⟨359, false, (140917/250000)⟩, ⟨139, false, (299879/500000)⟩, ⟨135, true, (18067/40000)⟩, ⟨345, true, (71481/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 64, [42, 70], ⟨59, true, (122117/1000000)⟩⟩, ⟨.polynomial 83, [48, 61], ⟨126, true, (105297/1000000)⟩⟩, ⟨.polynomial 84, [5, 48], ⟨156, true, (12889/62500)⟩⟩, ⟨.polynomial 86, [48, 53], ⟨14, false, (98713/200000)⟩⟩, ⟨.polynomial 105, [11, 50], ⟨346, true, (191379/1000000)⟩⟩, ⟨.polynomial 25, [8], ⟨134, false, (76859/125000)⟩⟩, ⟨.polynomial 25, [46], ⟨145, false, (543169/1000000)⟩⟩, ⟨.polynomial 26, [14], ⟨135, false, (128519/200000)⟩⟩]
def state80 : List Endpoint := [⟨135, false, (128519/200000)⟩, ⟨145, false, (543169/1000000)⟩, ⟨134, false, (76859/125000)⟩, ⟨346, true, (191379/1000000)⟩, ⟨14, false, (98713/200000)⟩, ⟨156, true, (12889/62500)⟩, ⟨126, true, (105297/1000000)⟩, ⟨59, true, (122117/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 26, [14], ⟨345, false, (21933/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [80, 29, 32, 56, 8, 51, 10], ⟨569, true, (192039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [80, 92, 34, 57, 53, 94, 44], ⟨368, true, (40573/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 30, 98, 58, 40, 19, 42], ⟨146, true, (37909/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [80, 1, 99, 102, 29, 45, 86], ⟨467, true, (124109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [81, 2, 100, 103, 101, 51, 39], ⟨169, true, (3867/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [80, 27, 95, 34, 105, 43, 102], ⟨16, true, (97151/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [6, 91, 94, 48, 100, 35, 97], ⟨267, true, (21389/200000)⟩⟩]
def state81 : List Endpoint := [⟨267, true, (21389/200000)⟩, ⟨16, true, (97151/1000000)⟩, ⟨169, true, (3867/25000)⟩, ⟨467, true, (124109/1000000)⟩, ⟨146, true, (37909/200000)⟩, ⟨368, true, (40573/250000)⟩, ⟨569, true, (192039/1000000)⟩, ⟨345, false, (21933/40000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨267, true, (21389/200000)⟩, ⟨16, true, (97151/1000000)⟩, ⟨169, true, (3867/25000)⟩, ⟨467, true, (124109/1000000)⟩, ⟨146, true, (37909/200000)⟩, ⟨368, true, (40573/250000)⟩, ⟨569, true, (192039/1000000)⟩, ⟨345, false, (21933/40000)⟩, ⟨135, false, (128519/200000)⟩, ⟨145, false, (543169/1000000)⟩, ⟨134, false, (76859/125000)⟩, ⟨346, true, (191379/1000000)⟩, ⟨14, false, (98713/200000)⟩, ⟨156, true, (12889/62500)⟩, ⟨126, true, (105297/1000000)⟩, ⟨123, true, (115429/1000000)⟩, ⟨459, true, (284379/1000000)⟩, ⟨149, false, (522507/1000000)⟩, ⟨145, true, (48141/125000)⟩, ⟨359, false, (140917/250000)⟩, ⟨139, false, (299879/500000)⟩, ⟨135, true, (18067/40000)⟩, ⟨345, true, (71481/200000)⟩, ⟨39, true, (10611/31250)⟩, ⟨35, true, (108819/250000)⟩, ⟨34, true, (377869/1000000)⟩, ⟨24, true, (415821/1000000)⟩, ⟨356, true, (129/800)⟩, ⟨147, true, (77479/500000)⟩, ⟨359, true, (377/1250)⟩, ⟨47, true, (39601/250000)⟩, ⟨258, true, (39403/125000)⟩, ⟨246, true, (7009/40000)⟩, ⟨168, true, (5423/50000)⟩, ⟨69, true, (9597/62500)⟩, ⟨46, true, (6339/62500)⟩, ⟨56, true, (90513/500000)⟩, ⟨149, true, (52113/200000)⟩, ⟨158, true, (161653/500000)⟩, ⟨347, true, (34281/200000)⟩, ⟨139, true, (33769/100000)⟩, ⟨134, true, (456831/1000000)⟩, ⟨15, false, (492657/1000000)⟩, ⟨237, true, (5717/40000)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 43, 44, 49, 54, 56, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [7, 60, 63, 39, 7], ⟨347, false, (14493/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [8, 61, 64, 40, 22, 19], ⟨157, true, (17741/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [9, 62, 65, 41, 31, 18], ⟨579, true, (49693/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [10, 63, 66, 42, 43, 40, 59], ⟨179, true, (162921/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 8, 66, 15, 80, 30, 79], ⟨26, true, (70913/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [15, 9, 67, 16, 12, 14], ⟨456, false, (231893/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 19, 68, 33, 14], ⟨156, false, (77669/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [27, 9, 68, 69, 29, 25, 23], ⟨456, true, (63767/200000)⟩⟩]
def state82 : List Endpoint := [⟨456, true, (63767/200000)⟩, ⟨156, false, (77669/200000)⟩, ⟨456, false, (231893/500000)⟩, ⟨26, true, (70913/500000)⟩, ⟨179, true, (162921/1000000)⟩, ⟨579, true, (49693/500000)⟩, ⟨157, true, (17741/125000)⟩, ⟨347, false, (14493/40000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [28, 10, 69, 70, 71, 6, 5], ⟨567, true, (101577/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, false⟩, [18, 7, 37, 69, 21, 51], ⟨17, false, (511/1250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [19, 8, 38, 70, 32, 51], ⟨347, true, (180179/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,1, false⟩, [5, 2, 14, 71, 20, 15], ⟨147, false, (1733/6250)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [6, 3, 15, 72, 28, 18], ⟨579, true, (12599/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [60, 0, 70, 73, 38, 37, 36], ⟨37, true, (91517/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [61, 1, 71, 74, 49, 50, 48], ⟨67, true, (126873/1000000)⟩⟩, ⟨.polynomial 33, [89, 50, 26], ⟨34, true, (385803/1000000)⟩⟩]
def state83 : List Endpoint := [⟨34, true, (385803/1000000)⟩, ⟨67, true, (126873/1000000)⟩, ⟨37, true, (91517/250000)⟩, ⟨579, true, (12599/125000)⟩, ⟨147, false, (1733/6250)⟩, ⟨347, true, (180179/1000000)⟩, ⟨17, false, (511/1250)⟩, ⟨567, true, (101577/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 34, [90, 87, 21], ⟨38, true, (87073/250000)⟩⟩, ⟨.polynomial 110, [49, 31, 21], ⟨124, true, (470067/1000000)⟩⟩, ⟨.polynomial 73, [84, 32, 31], ⟨125, true, (404521/1000000)⟩⟩, ⟨.polynomial 0, [8, 82, 79], ⟨345, true, (366179/1000000)⟩⟩, ⟨.polynomial 88, [31, 82, 24], ⟨134, true, (118481/250000)⟩⟩, ⟨.polynomial 98, [48, 83, 34], ⟨135, true, (230237/500000)⟩⟩, ⟨.polynomial 39, [84, 27, 55], ⟨138, true, (45469/125000)⟩⟩, ⟨.polynomial 40, [85, 84, 25], ⟨139, true, (8517/25000)⟩⟩]
def state84 : List Endpoint := [⟨139, true, (8517/25000)⟩, ⟨138, true, (45469/125000)⟩, ⟨135, true, (230237/500000)⟩, ⟨134, true, (118481/250000)⟩, ⟨345, true, (366179/1000000)⟩, ⟨125, true, (404521/1000000)⟩, ⟨124, true, (470067/1000000)⟩, ⟨38, true, (87073/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 41, [84, 52, 22], ⟨145, true, (194943/500000)⟩⟩, ⟨.polynomial 1, [85, 82, 12], ⟨459, true, (35849/125000)⟩⟩, ⟨.polynomial 43, [6, 3, 90, 4, 36], ⟨358, true, (143137/500000)⟩⟩, ⟨.polynomial 89, [11, 85, 57, 91, 26], ⟨48, true, (34921/250000)⟩⟩, ⟨.polynomial 4, [8, 56, 7, 88, 37], ⟨347, true, (185609/1000000)⟩⟩, ⟨.polynomial 5, [9, 66, 8, 3, 38], ⟨349, true, (425891/1000000)⟩⟩, ⟨.polynomial 6, [9, 88, 94, 58, 29], ⟨148, true, (80709/500000)⟩⟩, ⟨.polynomial 8, [9, 91, 94, 6, 38], ⟨157, true, (144227/1000000)⟩⟩]
def state85 : List Endpoint := [⟨157, true, (144227/1000000)⟩, ⟨148, true, (80709/500000)⟩, ⟨349, true, (425891/1000000)⟩, ⟨347, true, (185609/1000000)⟩, ⟨48, true, (34921/250000)⟩, ⟨358, true, (143137/500000)⟩, ⟨459, true, (35849/125000)⟩, ⟨145, true, (194943/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨157, true, (144227/1000000)⟩, ⟨148, true, (80709/500000)⟩, ⟨349, true, (425891/1000000)⟩, ⟨347, true, (185609/1000000)⟩, ⟨48, true, (34921/250000)⟩, ⟨358, true, (143137/500000)⟩, ⟨459, true, (35849/125000)⟩, ⟨145, true, (194943/500000)⟩, ⟨139, true, (8517/25000)⟩, ⟨138, true, (45469/125000)⟩, ⟨135, true, (230237/500000)⟩, ⟨134, true, (118481/250000)⟩, ⟨345, true, (366179/1000000)⟩, ⟨125, true, (404521/1000000)⟩, ⟨124, true, (470067/1000000)⟩, ⟨38, true, (87073/250000)⟩, ⟨67, true, (126873/1000000)⟩, ⟨37, true, (91517/250000)⟩, ⟨147, false, (1733/6250)⟩, ⟨17, false, (511/1250)⟩, ⟨456, true, (63767/200000)⟩, ⟨156, false, (77669/200000)⟩, ⟨456, false, (231893/500000)⟩, ⟨26, true, (70913/500000)⟩, ⟨179, true, (162921/1000000)⟩, ⟨267, true, (21389/200000)⟩, ⟨16, true, (97151/1000000)⟩, ⟨146, true, (37909/200000)⟩, ⟨569, true, (192039/1000000)⟩, ⟨135, false, (128519/200000)⟩, ⟨145, false, (543169/1000000)⟩, ⟨134, false, (76859/125000)⟩, ⟨346, true, (191379/1000000)⟩, ⟨156, true, (12889/62500)⟩, ⟨123, true, (115429/1000000)⟩, ⟨149, false, (522507/1000000)⟩, ⟨359, false, (140917/250000)⟩, ⟨258, true, (39403/125000)⟩, ⟨168, true, (5423/50000)⟩, ⟨46, true, (6339/62500)⟩, ⟨158, true, (161653/500000)⟩, ⟨237, true, (5717/40000)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 24, 25, 26, 27, 28, 32, 33, 36, 38, 40, 41, 42, 43, 45, 47, 49, 51, 63, 65, 67, 70, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 9, [12, 54, 10, 6, 30], ⟨359, true, (12233/40000)⟩⟩, ⟨.polynomial 85, [72, 28, 27, 8, 22], ⟨14, true, (8933/62500)⟩⟩, ⟨.polynomial 111, [0, 56, 72, 9, 37], ⟨15, true, (47417/500000)⟩⟩, ⟨.polynomial 112, [0, 41, 29, 43, 24], ⟨18, true, (53683/500000)⟩⟩, ⟨.polynomial 113, [38, 31, 18, 64, 35], ⟨126, true, (106681/1000000)⟩⟩, ⟨.polynomial 46, [15, 6, 14, 12, 36], ⟨158, true, (351537/1000000)⟩⟩, ⟨.polynomial 47, [17, 60, 14, 13, 35], ⟨149, true, (68823/250000)⟩⟩, ⟨.polynomial 48, [16, 0, 15, 8, 38], ⟨189, true, (31537/125000)⟩⟩]
def state86 : List Endpoint := [⟨189, true, (31537/125000)⟩, ⟨149, true, (68823/250000)⟩, ⟨158, true, (351537/1000000)⟩, ⟨126, true, (106681/1000000)⟩, ⟨18, true, (53683/500000)⟩, ⟨15, true, (47417/500000)⟩, ⟨14, true, (8933/62500)⟩, ⟨359, true, (12233/40000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 114, [66, 32, 63, 8, 26], ⟨579, true, (103017/1000000)⟩⟩, ⟨.polynomial 15, [21, 35, 16, 81, 19, 48, 40], ⟨56, true, (192783/1000000)⟩⟩, ⟨.polynomial 90, [22, 79, 67, 82, 72, 0, 57], ⟨46, true, (105341/1000000)⟩⟩, ⟨.polynomial 104, [4, 83, 19, 0, 13, 37, 42], ⟨69, true, (33459/200000)⟩⟩, ⟨.polynomial 106, [38, 49, 81, 25, 8, 76, 65], ⟨168, true, (3543/31250)⟩⟩, ⟨.polynomial 17, [25, 8, 20, 80, 24, 77, 42], ⟨246, true, (185807/1000000)⟩⟩, ⟨.polynomial 51, [8, 81, 23, 78, 19, 9, 43], ⟨268, true, (75523/500000)⟩⟩, ⟨.polynomial 54, [69, 47, 23, 35, 14, 42, 44], ⟨469, true, (14347/50000)⟩⟩]
def state87 : List Endpoint := [⟨469, true, (14347/50000)⟩, ⟨268, true, (75523/500000)⟩, ⟨246, true, (185807/1000000)⟩, ⟨168, true, (3543/31250)⟩, ⟨69, true, (33459/200000)⟩, ⟨46, true, (105341/1000000)⟩, ⟨56, true, (192783/1000000)⟩, ⟨579, true, (103017/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 20, [26, 71, 70, 19, 24, 74, 34], ⟨359, true, (330961/1000000)⟩⟩, ⟨.polynomial 20, [27, 72, 71, 20, 25, 75, 53], ⟨147, true, (81403/500000)⟩⟩, ⟨.polynomial 21, [86, 46, 20, 82, 83, 38, 67], ⟨356, true, (83527/500000)⟩⟩, ⟨.polynomial 57, [42, 8, 5], ⟨24, true, (216487/500000)⟩⟩, ⟨.polynomial 102, [6, 15, 47], ⟨124, true, (482033/1000000)⟩⟩, ⟨.polynomial 60, [7, 84, 5], ⟨249, true, (565747/1000000)⟩⟩, ⟨.polynomial 23, [25, 83, 80], ⟨345, true, (371609/1000000)⟩⟩, ⟨.polynomial 96, [4, 83, 56], ⟨135, true, (233139/500000)⟩⟩]
def state88 : List Endpoint := [⟨135, true, (233139/500000)⟩, ⟨345, true, (371609/1000000)⟩, ⟨249, true, (565747/1000000)⟩, ⟨124, true, (482033/1000000)⟩, ⟨24, true, (216487/500000)⟩, ⟨356, true, (83527/500000)⟩, ⟨147, true, (81403/500000)⟩, ⟨359, true, (330961/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 62, [53, 7, 68], ⟨139, false, (280317/500000)⟩⟩, ⟨.polynomial 62, [54, 33, 69], ⟨359, false, (110183/200000)⟩⟩, ⟨.polynomial 24, [84, 8, 26], ⟨145, true, (400033/1000000)⟩⟩, ⟨.polynomial 108, [57, 33, 71], ⟨149, false, (505377/1000000)⟩⟩, ⟨.polynomial 103, [86, 83, 19], ⟨459, true, (289017/1000000)⟩⟩, ⟨.polynomial 109, [94, 4], ⟨123, true, (126099/1000000)⟩⟩, ⟨.polynomial 105, [7, 52], ⟨346, true, (3174/15625)⟩⟩, ⟨.polynomial 115, [28], ⟨13, true, (47417/500000)⟩⟩]
def state89 : List Endpoint := [⟨13, true, (47417/500000)⟩, ⟨346, true, (3174/15625)⟩, ⟨123, true, (126099/1000000)⟩, ⟨459, true, (289017/1000000)⟩, ⟨149, false, (505377/1000000)⟩, ⟨145, true, (400033/1000000)⟩, ⟨359, false, (110183/200000)⟩, ⟨139, false, (280317/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨13, true, (47417/500000)⟩, ⟨346, true, (3174/15625)⟩, ⟨123, true, (126099/1000000)⟩, ⟨459, true, (289017/1000000)⟩, ⟨149, false, (505377/1000000)⟩, ⟨145, true, (400033/1000000)⟩, ⟨359, false, (110183/200000)⟩, ⟨139, false, (280317/500000)⟩, ⟨135, true, (233139/500000)⟩, ⟨345, true, (371609/1000000)⟩, ⟨249, true, (565747/1000000)⟩, ⟨124, true, (482033/1000000)⟩, ⟨24, true, (216487/500000)⟩, ⟨356, true, (83527/500000)⟩, ⟨147, true, (81403/500000)⟩, ⟨359, true, (330961/1000000)⟩, ⟨469, true, (14347/50000)⟩, ⟨268, true, (75523/500000)⟩, ⟨246, true, (185807/1000000)⟩, ⟨168, true, (3543/31250)⟩, ⟨69, true, (33459/200000)⟩, ⟨46, true, (105341/1000000)⟩, ⟨56, true, (192783/1000000)⟩, ⟨189, true, (31537/125000)⟩, ⟨149, true, (68823/250000)⟩, ⟨14, true, (8933/62500)⟩, ⟨148, true, (80709/500000)⟩, ⟨349, true, (425891/1000000)⟩, ⟨347, true, (185609/1000000)⟩, ⟨48, true, (34921/250000)⟩, ⟨358, true, (143137/500000)⟩, ⟨139, true, (8517/25000)⟩, ⟨134, true, (118481/250000)⟩, ⟨38, true, (87073/250000)⟩, ⟨67, true, (126873/1000000)⟩, ⟨37, true, (91517/250000)⟩, ⟨17, false, (511/1250)⟩, ⟨26, true, (70913/500000)⟩, ⟨267, true, (21389/200000)⟩, ⟨237, true, (5717/40000)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 30, 33, 34, 35, 36, 37, 40, 43, 47, 48, 49, 51, 55, 57, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 25, [5], ⟨134, false, (599967/1000000)⟩⟩, ⟨.polynomial 25, [33], ⟨145, false, (131519/250000)⟩⟩, ⟨.polynomial 26, [11], ⟨135, false, (628391/1000000)⟩⟩, ⟨.polynomial 26, [11], ⟨345, false, (266861/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [55, 66, 26, 41, 39, 43, 63], ⟨367, true, (143753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [56, 67, 27, 42, 38, 69, 35], ⟨368, true, (33427/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 0,1, false⟩, [46, 44, 40, 43, 47, 42], ⟨16, false, (301609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [57, 24, 73, 44, 32, 18, 33], ⟨146, true, (8091/40000)⟩⟩]
def state90 : List Endpoint := [⟨146, true, (8091/40000)⟩, ⟨16, false, (301609/1000000)⟩, ⟨368, true, (33427/200000)⟩, ⟨367, true, (143753/1000000)⟩, ⟨345, false, (266861/500000)⟩, ⟨135, false, (628391/1000000)⟩, ⟨145, false, (131519/250000)⟩, ⟨134, false, (599967/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [57, 2, 74, 76, 75, 39, 31], ⟨169, true, (158757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [56, 25, 70, 27, 78, 34, 76], ⟨16, true, (98297/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [6, 66, 69, 38, 75, 28, 72], ⟨267, true, (109171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [7, 67, 70, 39, 7], ⟨347, false, (173861/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [8, 68, 71, 40, 20, 17], ⟨157, true, (18869/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [9, 69, 72, 41, 28, 16], ⟨579, true, (108029/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [10, 70, 73, 42, 45, 38, 66], ⟨179, true, (167921/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 7, 73, 16, 85, 27, 84], ⟨26, true, (72849/500000)⟩⟩]
def state91 : List Endpoint := [⟨26, true, (72849/500000)⟩, ⟨179, true, (167921/1000000)⟩, ⟨579, true, (108029/1000000)⟩, ⟨157, true, (18869/125000)⟩, ⟨347, false, (173861/500000)⟩, ⟨267, true, (109171/1000000)⟩, ⟨16, true, (98297/1000000)⟩, ⟨169, true, (158757/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [15, 8, 74, 17, 18, 27], ⟨126, true, (7327/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [16, 9, 75, 18, 16], ⟨346, false, (76173/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [17, 10, 76, 19, 27, 15], ⟨356, false, (10461/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [18, 11, 77, 20, 15, 17], ⟨456, false, (224201/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [19, 12, 78, 21, 28, 25], ⟨156, true, (219211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [20, 13, 79, 22, 36, 24, 73], ⟨569, true, (203611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [19, 1, 80, 35, 21, 27], ⟨146, false, (292473/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [20, 2, 81, 36, 20], ⟨156, false, (368337/1000000)⟩⟩]
def state92 : List Endpoint := [⟨156, false, (368337/1000000)⟩, ⟨146, false, (292473/1000000)⟩, ⟨569, true, (203611/1000000)⟩, ⟨156, true, (219211/1000000)⟩, ⟨456, false, (224201/500000)⟩, ⟨356, false, (10461/40000)⟩, ⟨346, false, (76173/250000)⟩, ⟨126, true, (7327/62500)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [31, 15, 81, 82, 33, 29, 27], ⟨456, true, (16541/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [32, 16, 82, 83, 84, 12, 11], ⟨567, true, (52553/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [24, 13, 40, 82, 35, 58], ⟨347, true, (198783/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, false⟩, [25, 14, 41, 83, 9, 8, 85], ⟨367, false, (221029/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [26, 15, 42, 84, 3, 20], ⟨467, true, (138137/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,1, false⟩, [9, 3, 0, 85, 27, 21], ⟨147, false, (251701/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [10, 4, 1, 86, 33, 8], ⟨579, true, (4399/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [74, 0, 84, 87, 23, 10, 22], ⟨167, true, (90189/500000)⟩⟩]
def state93 : List Endpoint := [⟨167, true, (90189/500000)⟩, ⟨579, true, (4399/40000)⟩, ⟨147, false, (251701/1000000)⟩, ⟨467, true, (138137/1000000)⟩, ⟨367, false, (221029/1000000)⟩, ⟨347, true, (198783/1000000)⟩, ⟨567, true, (52553/500000)⟩, ⟨456, true, (16541/50000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨167, true, (90189/500000)⟩, ⟨579, true, (4399/40000)⟩, ⟨147, false, (251701/1000000)⟩, ⟨467, true, (138137/1000000)⟩, ⟨367, false, (221029/1000000)⟩, ⟨347, true, (198783/1000000)⟩, ⟨567, true, (52553/500000)⟩, ⟨156, false, (368337/1000000)⟩, ⟨146, false, (292473/1000000)⟩, ⟨569, true, (203611/1000000)⟩, ⟨156, true, (219211/1000000)⟩, ⟨456, false, (224201/500000)⟩, ⟨356, false, (10461/40000)⟩, ⟨126, true, (7327/62500)⟩, ⟨26, true, (72849/500000)⟩, ⟨179, true, (167921/1000000)⟩, ⟨157, true, (18869/125000)⟩, ⟨347, false, (173861/500000)⟩, ⟨267, true, (109171/1000000)⟩, ⟨16, true, (98297/1000000)⟩, ⟨169, true, (158757/1000000)⟩, ⟨146, true, (8091/40000)⟩, ⟨16, false, (301609/1000000)⟩, ⟨368, true, (33427/200000)⟩, ⟨367, true, (143753/1000000)⟩, ⟨135, false, (628391/1000000)⟩, ⟨145, false, (131519/250000)⟩, ⟨134, false, (599967/1000000)⟩, ⟨13, true, (47417/500000)⟩, ⟨346, true, (3174/15625)⟩, ⟨149, false, (505377/1000000)⟩, ⟨359, false, (110183/200000)⟩, ⟨139, false, (280317/500000)⟩, ⟨249, true, (565747/1000000)⟩, ⟨356, true, (83527/500000)⟩, ⟨147, true, (81403/500000)⟩, ⟨246, true, (185807/1000000)⟩, ⟨168, true, (3543/31250)⟩, ⟨69, true, (33459/200000)⟩, ⟨46, true, (105341/1000000)⟩, ⟨149, true, (68823/250000)⟩, ⟨148, true, (80709/500000)⟩, ⟨349, true, (425891/1000000)⟩, ⟨48, true, (34921/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 38, 39, 42, 45, 46, 50, 51, 52, 53, 56, 58, 59, 61, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 116, [14, 39, 36], ⟨24, true, (218423/500000)⟩⟩, ⟨.polynomial 110, [37, 14, 22], ⟨124, true, (252657/500000)⟩⟩, ⟨.polynomial 73, [64, 15, 12], ⟨125, true, (429443/1000000)⟩⟩, ⟨.polynomial 0, [8, 62, 59], ⟨345, true, (384783/1000000)⟩⟩, ⟨.polynomial 88, [33, 62, 25], ⟨134, true, (498411/1000000)⟩⟩, ⟨.polynomial 98, [39, 63, 15], ⟨135, true, (95853/200000)⟩⟩, ⟨.polynomial 38, [64, 30, 6], ⟨137, true, (417131/1000000)⟩⟩, ⟨.polynomial 39, [65, 30, 44], ⟨138, true, (373511/1000000)⟩⟩]
def state94 : List Endpoint := [⟨138, true, (373511/1000000)⟩, ⟨137, true, (417131/1000000)⟩, ⟨135, true, (95853/200000)⟩, ⟨134, true, (498411/1000000)⟩, ⟨345, true, (384783/1000000)⟩, ⟨125, true, (429443/1000000)⟩, ⟨124, true, (252657/500000)⟩, ⟨24, true, (218423/500000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 40, [66, 65, 28], ⟨139, true, (344757/1000000)⟩⟩, ⟨.polynomial 41, [65, 44, 25], ⟨145, true, (203379/500000)⟩⟩, ⟨.polynomial 42, [66, 13, 16], ⟨456, true, (336243/1000000)⟩⟩, ⟨.polynomial 1, [67, 64, 12], ⟨459, true, (11839/40000)⟩⟩, ⟨.polynomial 117, [11, 78, 26, 55, 62], ⟨46, true, (52971/500000)⟩⟩, ⟨.polynomial 118, [77, 55, 76, 73, 58], ⟨234, true, (95007/1000000)⟩⟩, ⟨.polynomial 43, [10, 6, 74, 8, 41], ⟨358, true, (313837/1000000)⟩⟩, ⟨.polynomial 119, [1, 56, 13, 75, 42], ⟨248, true, (103889/1000000)⟩⟩]
def state95 : List Endpoint := [⟨248, true, (103889/1000000)⟩, ⟨358, true, (313837/1000000)⟩, ⟨234, true, (95007/1000000)⟩, ⟨46, true, (52971/500000)⟩, ⟨459, true, (11839/40000)⟩, ⟨456, true, (336243/1000000)⟩, ⟨145, true, (203379/500000)⟩, ⟨139, true, (344757/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 4, [12, 51, 11, 72, 42], ⟨347, true, (207189/1000000)⟩⟩, ⟨.polynomial 5, [13, 57, 12, 5, 43], ⟨349, true, (120441/250000)⟩⟩, ⟨.polynomial 6, [13, 72, 78, 53, 35], ⟨148, true, (35369/200000)⟩⟩, ⟨.polynomial 120, [0, 72, 59, 73, 21], ⟨489, true, (83529/500000)⟩⟩, ⟨.polynomial 9, [16, 72, 14, 8, 46], ⟨359, true, (16883/50000)⟩⟩, ⟨.polynomial 121, [49, 73, 88, 15, 53], ⟨15, true, (95233/1000000)⟩⟩, ⟨.polynomial 85, [0, 43, 41, 12, 29], ⟨14, true, (10053/62500)⟩⟩, ⟨.polynomial 111, [0, 75, 90, 13, 53], ⟨15, true, (104451/1000000)⟩⟩]
def state96 : List Endpoint := [⟨15, true, (104451/1000000)⟩, ⟨14, true, (10053/62500)⟩, ⟨15, true, (95233/1000000)⟩, ⟨359, true, (16883/50000)⟩, ⟨489, true, (83529/500000)⟩, ⟨148, true, (35369/200000)⟩, ⟨349, true, (120441/250000)⟩, ⟨347, true, (207189/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 122, [18, 45, 82, 14, 51], ⟨156, true, (28079/125000)⟩⟩, ⟨.polynomial 47, [20, 77, 16, 15, 50], ⟨149, true, (74231/250000)⟩⟩, ⟨.polynomial 123, [84, 0, 17, 47, 53], ⟨169, true, (81129/500000)⟩⟩, ⟨.polynomial 124, [14, 85, 46, 56, 35], ⟨36, true, (101959/1000000)⟩⟩, ⟨.polynomial 125, [93, 28, 46, 86, 32], ⟨126, true, (12183/100000)⟩⟩, ⟨.polynomial 49, [88, 64, 22, 85, 46], ⟨157, true, (155107/1000000)⟩⟩, ⟨.polynomial 114, [86, 45, 83, 0, 32], ⟨579, true, (59677/500000)⟩⟩, ⟨.polynomial 126, [15, 69, 11, 45, 64, 97, 78], ⟨46, true, (107627/1000000)⟩⟩]
def state97 : List Endpoint := [⟨46, true, (107627/1000000)⟩, ⟨579, true, (59677/500000)⟩, ⟨157, true, (155107/1000000)⟩, ⟨126, true, (12183/100000)⟩, ⟨36, true, (101959/1000000)⟩, ⟨169, true, (81129/500000)⟩, ⟨149, true, (74231/250000)⟩, ⟨156, true, (28079/125000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨46, true, (107627/1000000)⟩, ⟨579, true, (59677/500000)⟩, ⟨157, true, (155107/1000000)⟩, ⟨126, true, (12183/100000)⟩, ⟨36, true, (101959/1000000)⟩, ⟨169, true, (81129/500000)⟩, ⟨149, true, (74231/250000)⟩, ⟨156, true, (28079/125000)⟩, ⟨15, true, (104451/1000000)⟩, ⟨14, true, (10053/62500)⟩, ⟨359, true, (16883/50000)⟩, ⟨489, true, (83529/500000)⟩, ⟨148, true, (35369/200000)⟩, ⟨349, true, (120441/250000)⟩, ⟨347, true, (207189/1000000)⟩, ⟨358, true, (313837/1000000)⟩, ⟨234, true, (95007/1000000)⟩, ⟨459, true, (11839/40000)⟩, ⟨456, true, (336243/1000000)⟩, ⟨145, true, (203379/500000)⟩, ⟨139, true, (344757/1000000)⟩, ⟨138, true, (373511/1000000)⟩, ⟨135, true, (95853/200000)⟩, ⟨134, true, (498411/1000000)⟩, ⟨345, true, (384783/1000000)⟩, ⟨125, true, (429443/1000000)⟩, ⟨147, false, (251701/1000000)⟩, ⟨146, false, (292473/1000000)⟩, ⟨569, true, (203611/1000000)⟩, ⟨456, false, (224201/500000)⟩, ⟨356, false, (10461/40000)⟩, ⟨26, true, (72849/500000)⟩, ⟨16, true, (98297/1000000)⟩, ⟨146, true, (8091/40000)⟩, ⟨16, false, (301609/1000000)⟩, ⟨368, true, (33427/200000)⟩, ⟨135, false, (628391/1000000)⟩, ⟨145, false, (131519/250000)⟩, ⟨134, false, (599967/1000000)⟩, ⟨346, true, (3174/15625)⟩, ⟨359, false, (110183/200000)⟩, ⟨159, false, (249/1000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 34, 40, 41, 43, 44, 46, 51, 53, 54, 55, 57, 58, 59, 61, 63, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 15, [24, 32, 19, 4, 22, 0, 38], ⟨56, true, (218141/1000000)⟩⟩, ⟨.polynomial 90, [25, 62, 51, 5, 56, 0, 44], ⟨46, true, (113891/1000000)⟩⟩, ⟨.polynomial 104, [8, 6, 22, 0, 15, 34, 40], ⟨69, true, (38967/200000)⟩⟩, ⟨.polynomial 127, [58, 0, 14, 7, 16, 64, 45], ⟨46, true, (115879/1000000)⟩⟩, ⟨.polynomial 17, [28, 7, 23, 64, 27, 61, 40], ⟨246, true, (104281/500000)⟩⟩, ⟨.polynomial 128, [17, 65, 26, 0, 60, 8, 43], ⟨268, true, (176137/1000000)⟩⟩, ⟨.polynomial 129, [25, 58, 54, 45, 23, 59, 36], ⟨149, true, (80533/250000)⟩⟩, ⟨.polynomial 54, [55, 46, 27, 25, 17, 40, 43], ⟨469, true, (80807/250000)⟩⟩]
def state98 : List Endpoint := [⟨469, true, (80807/250000)⟩, ⟨149, true, (80533/250000)⟩, ⟨268, true, (176137/1000000)⟩, ⟨246, true, (104281/500000)⟩, ⟨46, true, (115879/1000000)⟩, ⟨69, true, (38967/200000)⟩, ⟨46, true, (113891/1000000)⟩, ⟨56, true, (218141/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 20, [30, 57, 56, 22, 28, 59, 34], ⟨359, true, (190509/500000)⟩⟩, ⟨.polynomial 20, [31, 58, 57, 23, 29, 60, 49], ⟨147, true, (87039/500000)⟩⟩, ⟨.polynomial 21, [26, 38, 23, 67, 68, 28, 54], ⟨356, true, (90109/500000)⟩⟩, ⟨.polynomial 130, [23, 0, 32, 29, 66, 18, 49], ⟨568, true, (297269/1000000)⟩⟩, ⟨.polynomial 131, [45, 3, 65, 29, 51, 60, 50], ⟨569, true, (3216/15625)⟩⟩, ⟨.polynomial 132, [38, 74, 21, 7, 76, 1, 60], ⟨168, true, (124611/1000000)⟩⟩, ⟨.polynomial 82, [62, 49, 34, 2, 5, 0, 50], ⟨689, true, (32923/125000)⟩⟩, ⟨.polynomial 57, [46, 11, 10], ⟨24, true, (470139/1000000)⟩⟩]
def state99 : List Endpoint := [⟨24, true, (470139/1000000)⟩, ⟨689, true, (32923/125000)⟩, ⟨168, true, (124611/1000000)⟩, ⟨569, true, (3216/15625)⟩, ⟨568, true, (297269/1000000)⟩, ⟨356, true, (90109/500000)⟩, ⟨147, true, (87039/500000)⟩, ⟨359, true, (190509/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 133, [47, 77, 10], ⟨28, true, (82967/200000)⟩⟩, ⟨.polynomial 107, [21, 16, 6], ⟨35, true, (250159/500000)⟩⟩, ⟨.polynomial 134, [22, 79, 53], ⟨38, true, (181047/500000)⟩⟩, ⟨.polynomial 102, [14, 22, 52], ⟨124, true, (532667/1000000)⟩⟩, ⟨.polynomial 60, [15, 76, 12], ⟨249, true, (62479/100000)⟩⟩, ⟨.polynomial 135, [78, 77, 8], ⟨259, true, (24489/62500)⟩⟩, ⟨.polynomial 61, [16, 78, 7], ⟨289, true, (532521/1000000)⟩⟩, ⟨.polynomial 23, [37, 77, 74], ⟨345, true, (393189/1000000)⟩⟩]
def state100 : List Endpoint := [⟨345, true, (393189/1000000)⟩, ⟨289, true, (532521/1000000)⟩, ⟨259, true, (24489/62500)⟩, ⟨249, true, (62479/100000)⟩, ⟨124, true, (532667/1000000)⟩, ⟨38, true, (181047/500000)⟩, ⟨35, true, (250159/500000)⟩, ⟨28, true, (82967/200000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨345, true, (393189/1000000)⟩, ⟨289, true, (532521/1000000)⟩, ⟨259, true, (24489/62500)⟩, ⟨249, true, (62479/100000)⟩, ⟨124, true, (532667/1000000)⟩, ⟨38, true, (181047/500000)⟩, ⟨35, true, (250159/500000)⟩, ⟨28, true, (82967/200000)⟩, ⟨24, true, (470139/1000000)⟩, ⟨356, true, (90109/500000)⟩, ⟨147, true, (87039/500000)⟩, ⟨359, true, (190509/500000)⟩, ⟨469, true, (80807/250000)⟩, ⟨149, true, (80533/250000)⟩, ⟨268, true, (176137/1000000)⟩, ⟨246, true, (104281/500000)⟩, ⟨46, true, (115879/1000000)⟩, ⟨579, true, (59677/500000)⟩, ⟨157, true, (155107/1000000)⟩, ⟨169, true, (81129/500000)⟩, ⟨156, true, (28079/125000)⟩, ⟨15, true, (104451/1000000)⟩, ⟨14, true, (10053/62500)⟩, ⟨489, true, (83529/500000)⟩, ⟨148, true, (35369/200000)⟩, ⟨347, true, (207189/1000000)⟩, ⟨358, true, (313837/1000000)⟩, ⟨139, true, (344757/1000000)⟩, ⟨134, true, (498411/1000000)⟩, ⟨146, false, (292473/1000000)⟩, ⟨456, false, (224201/500000)⟩, ⟨26, true, (72849/500000)⟩, ⟨16, false, (301609/1000000)⟩, ⟨135, false, (628391/1000000)⟩, ⟨145, false, (131519/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (31657/55000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 29, 31, 32, 33, 35, 36, 38, 39, 44, 47, 51, 53, 55, 58, 60, 61, 65, 68, 69, 70, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 96, [9, 42, 20], ⟨135, true, (9957/20000)⟩⟩, ⟨.polynomial 62, [34, 12, 36], ⟨139, false, (496373/1000000)⟩⟩, ⟨.polynomial 62, [35, 13, 29], ⟨159, true, (12173/125000)⟩⟩, ⟨.polynomial 136, [45, 44, 22], ⟨139, true, (174129/500000)⟩⟩, ⟨.polynomial 24, [44, 14, 22], ⟨145, true, (84437/200000)⟩⟩, ⟨.polynomial 108, [39, 18, 40], ⟨459, false, (28309/62500)⟩⟩, ⟨.polynomial 103, [46, 45, 23], ⟨459, true, (152677/500000)⟩⟩, ⟨.polynomial 86, [36, 39], ⟨14, false, (82951/200000)⟩⟩]
def state101 : List Endpoint := [⟨14, false, (82951/200000)⟩, ⟨459, true, (152677/500000)⟩, ⟨459, false, (28309/62500)⟩, ⟨145, true, (84437/200000)⟩, ⟨139, true, (174129/500000)⟩, ⟨159, true, (12173/125000)⟩, ⟨139, false, (496373/1000000)⟩, ⟨135, true, (9957/20000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 105, [8, 38], ⟨346, true, (110423/500000)⟩⟩, ⟨.polynomial 115, [30], ⟨13, true, (104451/1000000)⟩⟩, ⟨.polynomial 25, [5], ⟨134, false, (115563/200000)⟩⟩, ⟨.polynomial 25, [39], ⟨145, false, (501589/1000000)⟩⟩, ⟨.polynomial 26, [12], ⟨135, false, (606811/1000000)⟩⟩, ⟨.polynomial 26, [12], ⟨345, false, (10043/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [52, 28, 63, 45, 36, 18, 38], ⟨146, true, (112487/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [51, 27, 60, 30, 66, 37, 65], ⟨16, true, (50099/500000)⟩⟩]
def state102 : List Endpoint := [⟨16, true, (50099/500000)⟩, ⟨146, true, (112487/500000)⟩, ⟨345, false, (10043/20000)⟩, ⟨135, false, (606811/1000000)⟩, ⟨145, false, (501589/1000000)⟩, ⟨134, false, (115563/200000)⟩, ⟨13, true, (104451/1000000)⟩, ⟨346, true, (110423/500000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [2, 56, 59, 41, 64, 31, 62], ⟨267, true, (57201/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [3, 57, 60, 42, 16, 12], ⟨157, true, (170393/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [4, 58, 61, 43, 29, 11], ⟨579, true, (63559/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [5, 59, 62, 44, 15, 32, 16], ⟨179, true, (18547/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 5, 62, 11, 72, 28, 71], ⟨26, true, (1537/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 6, 63, 12, 21, 8], ⟨356, false, (209597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 7, 64, 13, 8, 10], ⟨456, false, (210557/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [12, 8, 65, 14, 22, 18], ⟨156, true, (26179/100000)⟩⟩]
def state103 : List Endpoint := [⟨156, true, (26179/100000)⟩, ⟨456, false, (210557/500000)⟩, ⟨356, false, (209597/1000000)⟩, ⟨26, true, (1537/10000)⟩, ⟨179, true, (18547/100000)⟩, ⟨579, true, (63559/500000)⟩, ⟨157, true, (170393/1000000)⟩, ⟨267, true, (57201/500000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [13, 9, 66, 15, 35, 17, 21], ⟨569, true, (24129/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [14, 10, 67, 16, 21, 38], ⟨169, true, (93721/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [13, 2, 68, 35, 32, 16], ⟨36, true, (107699/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [14, 3, 69, 36, 16, 22], ⟨146, false, (252949/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [15, 4, 70, 37, 15], ⟨156, false, (333593/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [27, 3, 70, 71, 29, 24, 22], ⟨456, true, (360411/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [28, 4, 71, 72, 74, 54, 53], ⟨468, true, (15323/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [29, 5, 72, 73, 74, 13, 12], ⟨567, true, (28473/250000)⟩⟩]
def state104 : List Endpoint := [⟨567, true, (28473/250000)⟩, ⟨468, true, (15323/125000)⟩, ⟨456, true, (360411/1000000)⟩, ⟨156, false, (333593/1000000)⟩, ⟨146, false, (252949/1000000)⟩, ⟨36, true, (107699/1000000)⟩, ⟨169, true, (93721/500000)⟩, ⟨569, true, (24129/100000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨567, true, (28473/250000)⟩, ⟨468, true, (15323/125000)⟩, ⟨456, true, (360411/1000000)⟩, ⟨156, false, (333593/1000000)⟩, ⟨146, false, (252949/1000000)⟩, ⟨36, true, (107699/1000000)⟩, ⟨169, true, (93721/500000)⟩, ⟨569, true, (24129/100000)⟩, ⟨156, true, (26179/100000)⟩, ⟨456, false, (210557/500000)⟩, ⟨356, false, (209597/1000000)⟩, ⟨26, true, (1537/10000)⟩, ⟨179, true, (18547/100000)⟩, ⟨157, true, (170393/1000000)⟩, ⟨267, true, (57201/500000)⟩, ⟨16, true, (50099/500000)⟩, ⟨146, true, (112487/500000)⟩, ⟨135, false, (606811/1000000)⟩, ⟨145, false, (501589/1000000)⟩, ⟨134, false, (115563/200000)⟩, ⟨346, true, (110423/500000)⟩, ⟨14, false, (82951/200000)⟩, ⟨459, true, (152677/500000)⟩, ⟨459, false, (28309/62500)⟩, ⟨139, true, (174129/500000)⟩, ⟨345, true, (393189/1000000)⟩, ⟨289, true, (532521/1000000)⟩, ⟨259, true, (24489/62500)⟩, ⟨249, true, (62479/100000)⟩, ⟨38, true, (181047/500000)⟩, ⟨28, true, (82967/200000)⟩, ⟨147, true, (87039/500000)⟩, ⟨359, true, (190509/500000)⟩, ⟨149, true, (80533/250000)⟩, ⟨246, true, (104281/500000)⟩, ⟨46, true, (115879/1000000)⟩, ⟨489, true, (83529/500000)⟩, ⟨148, true, (35369/200000)⟩, ⟨358, true, (313837/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 28, 32, 33, 34, 35, 37, 39, 42, 43, 45, 47, 48, 55, 56, 58, 69, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [18, 13, 31, 41, 2, 16], ⟨467, true, (83397/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,4, true⟩, [10, 1, 0, 42, 40, 36], ⟨47, false, (65083/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [11, 2, 1, 43, 24, 9], ⟨579, true, (135871/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [26, 0, 43, 44, 19, 11, 9], ⟨167, true, (42793/200000)⟩⟩]
def state105 : List Endpoint := [⟨167, true, (42793/200000)⟩, ⟨579, true, (135871/1000000)⟩, ⟨47, false, (65083/200000)⟩, ⟨467, true, (83397/500000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-82967/200000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-532521/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-24489/62500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-313837/1000000),[])]
def factor8 : Polynomial := [((606811/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((115563/200000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-190509/500000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((347323/500000),[]), (1,[3, 12])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-80533/250000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-15323/125000),[])]
def factor15 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-28473/250000),[])]
def factor16 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-104281/500000),[])]
def factor17 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((252949/1000000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-87039/500000),[])]
def factor19 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor30 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (2,4,5,6) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 7]), (-1,[1, 7]), (-1,[6])]
namespace CoordinateRelation32
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-181047/500000),[])]
def factor34 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-62479/100000),[])]
def factor35 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((606811/1000000),[])]
def factor36 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-174129/500000),[])]
def factor37 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-83529/500000),[])]
def factor38 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-35369/200000),[])]
def factor39 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-1537/10000),[])]
def factor40 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((639589/1000000),[]), (1,[3, 6])]
def factor41 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-50099/500000),[])]
def factor42 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-110423/500000),[])]
def factor43 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((333593/1000000),[])]
def factor44 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor45 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-135871/1000000),[])]
def factor46 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-57201/500000),[])]
def factor47 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-42793/200000),[])]
def factor48 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-112487/500000),[])]
def factor49 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor50 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-107699/1000000),[])]
def factor51 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((209597/1000000),[])]
namespace CoordinateRelation52
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation52
def factor52 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation53
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation53
def factor53 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
namespace CoordinateRelation54
def terms : SignedPoly := earSupportTerms (0,6,8,4,1) true (4626801/4000000)
end CoordinateRelation54
def factor54 : Polynomial := [((-2967781/4000000),[5, 6]), ((-82951/200000),[0, 6]), ((-4626801/4000000),[7]), ((4626801/4000000),[0]), ((4626801/4000000),[3, 6])]
namespace CoordinateRelation55
def terms : SignedPoly := earSupportTerms (4,7,9,1,0) true (6765201/6250000)
end CoordinateRelation55
def factor55 : Polynomial := [((-18925429/25000000),[5]), ((18925429/25000000),[0]), ((-6765201/6250000),[0, 8]), ((6765201/6250000),[5, 8])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (82967/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((82967/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (532521/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((532521/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (24489/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((24489/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (313837/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((313837/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (393189/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((393189/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (115563/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((115563/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (190509/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((190509/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (152677/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((152677/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (80533/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((80533/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (15323/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((15323/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (28473/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((28473/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (104281/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((104281/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, false, (252949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((252949/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (87039/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((87039/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation32.terms (by simpa [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨38, true, (181047/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((181047/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (62479/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((62479/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (606811/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((606811/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (174129/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((174129/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (83529/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((83529/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (35369/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((35369/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (1537/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((1537/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (360411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((360411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (50099/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((50099/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (110423/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((110423/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, false, (333593/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((333593/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (135871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((135871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (57201/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((57201/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (42793/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((42793/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (112487/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((112487/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (107699/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((107699/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, false, (209597/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((209597/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation52.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation52.rel.index facts true).getD [] = (CoordinateRelation52.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation52.rel.terms) hs (by decide +kernel) hr
    unfold factor52
    norm_num [CoordinateRelation52.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation53.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation53.rel.index facts true).getD [] = (CoordinateRelation53.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation53.rel.terms) hs (by decide +kernel) hr
    unfold factor53
    norm_num [CoordinateRelation53.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 0 6 8 4 1 true (3049/10000) (3501/10000) (841/2000) (4626801/4000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (0,6,8) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨68, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,8,4) true (3501/10000) (15323/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨468, true, (15323/125000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,1) true (841/2000) (35369/200000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨148, true, (35369/200000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation54.terms) hs (by decide +kernel) hr
    have hU := hb (⟨14, false, (82951/200000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((82951/200000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (0,1,6)) :=
      Bracket.read_sound (b := (0,1,6)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (0,1,6)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor54
    norm_num [CoordinateRelation54.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 4 7 9 1 0 true (3049/10000) (2153/5000) (3049/10000) (6765201/6250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (4,7,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨479, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,9,1) true (2153/5000) (18547/100000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨179, true, (18547/100000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨19, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation55.terms) hs (by decide +kernel) hr
    have hU := hb (⟨47, false, (65083/200000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,7)) ≤ (((65083/200000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor55
    norm_num [CoordinateRelation55.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((342071/1000000),(18457/50000)), ((256917/1000000),(313851/1000000)), ((142679/250000),(171479/250000)), ((500617/1000000),(135539/250000)), ((142679/250000),(171479/250000)), ((338493/500000),(140811/200000)), ((76857/250000),(455317/1000000)), ((1967/8000),(2893/8000)), ((349683/500000),(758733/1000000)), ((334057/500000),(754483/1000000)), ((868399/1000000),1), ((254693/1000000),(320413/1000000)), ((256917/1000000),(138841/500000)), ((848977/1000000),(950773/1000000))]

def box0 : Box := [((39367/200000),(31657/55000)), ((136833/1000000),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((1561/3125),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(627797/1000000)), ((31/251),(241291/500000)), ((410241/1000000),(220/251)), ((258709/500000),(220/251)), ((360361/500000),1), ((125733/1000000),(31657/55000)), ((136833/1000000),(484671/1000000)), ((308469/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(39367/200000)⟩, ⟨0,10,true,(360361/500000)⟩, ⟨1,1,true,(136833/1000000)⟩, ⟨2,12,true,(136833/1000000)⟩, ⟨3,11,true,(125733/1000000)⟩, ⟨4,13,true,(308469/500000)⟩, ⟨5,4,true,(1561/3125)⟩, ⟨5,12,false,(484671/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((39367/200000),(31657/55000)), ((136833/1000000),(31657/55000)), ((23343/55000),(438063/500000)), ((23343/55000),(27467/40000)), ((1561/3125),(854167/1000000)), ((23343/55000),(53871/62500)), ((43301/200000),(627797/1000000)), ((31/251),(241291/500000)), ((410241/1000000),(220/251)), ((258709/500000),(220/251)), ((747697/1000000),1), ((125733/1000000),(31657/55000)), ((136833/1000000),(420709/1000000)), ((308469/500000),1)]
def cutGroup1 : List Cut := [⟨6,2,false,(438063/500000)⟩, ⟨7,10,true,(747697/1000000)⟩, ⟨8,4,false,(854167/1000000)⟩, ⟨9,3,false,(785847/1000000)⟩, ⟨10,12,false,(481561/1000000)⟩, ⟨11,3,false,(27467/40000)⟩, ⟨11,12,false,(420709/1000000)⟩, ⟨12,5,false,(53871/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((39367/200000),(31657/55000)), ((136833/1000000),(31657/55000)), ((23343/55000),(438063/500000)), ((23343/55000),(27467/40000)), ((1561/3125),(854167/1000000)), ((23343/55000),(53871/62500)), ((43301/200000),(125377/200000)), ((171469/1000000),(472761/1000000)), ((18227/40000),(220/251)), ((18703/31250),(220/251)), ((747697/1000000),1), ((125733/1000000),(265109/500000)), ((136833/1000000),(420709/1000000)), ((14931/20000),1)]
def cutGroup2 : List Cut := [⟨12,13,true,(14931/20000)⟩, ⟨13,7,true,(25159/200000)⟩, ⟨14,11,false,(265109/500000)⟩, ⟨15,8,true,(18227/40000)⟩, ⟨16,6,false,(125377/200000)⟩, ⟨17,7,true,(171469/1000000)⟩, ⟨18,9,true,(18703/31250)⟩, ⟨19,7,false,(472761/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((39367/200000),(31657/55000)), ((136833/1000000),(31657/55000)), ((1561/3125),(83419/100000)), ((23343/55000),(27467/40000)), ((1561/3125),(83419/100000)), ((23343/55000),(53871/62500)), ((229833/1000000),(614287/1000000)), ((171469/1000000),(472761/1000000)), ((281183/500000),(220/251)), ((18703/31250),(220/251)), ((747697/1000000),1), ((25159/200000),(250427/500000)), ((136833/1000000),(420709/1000000)), ((14931/20000),1)]
def cutGroup3 : List Cut := [⟨20,6,false,(614287/1000000)⟩, ⟨21,6,true,(229833/1000000)⟩, ⟨22,8,true,(281183/500000)⟩, ⟨23,2,true,(1561/3125)⟩, ⟨24,11,true,(25159/200000)⟩, ⟨25,2,false,(83419/100000)⟩, ⟨25,11,false,(250427/500000)⟩, ⟨26,4,false,(83419/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((342071/1000000),(554059/1000000)), ((34957/250000),(22913/50000)), ((1561/3125),(83419/100000)), ((432471/1000000),(27467/40000)), ((1561/3125),(83419/100000)), ((432471/1000000),(53871/62500)), ((229833/1000000),(18093/31250)), ((171469/1000000),(472761/1000000)), ((281183/500000),(220/251)), ((18703/31250),(220/251)), ((747697/1000000),1), ((25159/200000),(250427/500000)), ((34957/250000),(420709/1000000)), ((14931/20000),1)]
def cutGroup4 : List Cut := [⟨27,12,true,(34957/250000)⟩, ⟨28,1,true,(34957/250000)⟩, ⟨29,1,false,(22913/50000)⟩, ⟨29,3,true,(432471/1000000)⟩, ⟨30,0,false,(554059/1000000)⟩, ⟨31,6,false,(18093/31250)⟩, ⟨32,5,true,(432471/1000000)⟩, ⟨0,0,true,(342071/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((342071/1000000),(554059/1000000)), ((44723/250000),(22913/50000)), ((1561/3125),(83419/100000)), ((432471/1000000),(27467/40000)), ((142679/250000),(83419/100000)), ((281563/500000),(53871/62500)), ((229833/1000000),(18093/31250)), ((171469/1000000),(472761/1000000)), ((281183/500000),(220/251)), ((18703/31250),(220/251)), ((762147/1000000),1), ((1061/6250),(250427/500000)), ((44723/250000),(420709/1000000)), ((76091/100000),1)]
def cutGroup5 : List Cut := [⟨0,10,true,(762147/1000000)⟩, ⟨1,1,true,(44723/250000)⟩, ⟨1,5,true,(136253/250000)⟩, ⟨33,11,true,(1061/6250)⟩, ⟨2,5,true,(281563/500000)⟩, ⟨2,12,true,(44723/250000)⟩, ⟨34,13,true,(76091/100000)⟩, ⟨5,4,true,(142679/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((342071/1000000),(554059/1000000)), ((44723/250000),(22913/50000)), ((1561/3125),(171479/250000)), ((432471/1000000),(592533/1000000)), ((142679/250000),(10782/15625)), ((281563/500000),(53871/62500)), ((229833/1000000),(18093/31250)), ((171469/1000000),(472761/1000000)), ((281183/500000),(220/251)), ((18703/31250),(220/251)), ((825443/1000000),1), ((1061/6250),(250427/500000)), ((44723/250000),(366591/1000000)), ((76091/100000),1)]
def cutGroup6 : List Cut := [⟨6,2,false,(820087/1000000)⟩, ⟨7,2,false,(401003/500000)⟩, ⟨7,10,true,(825443/1000000)⟩, ⟨8,2,false,(171479/250000)⟩, ⟨8,4,false,(747609/1000000)⟩, ⟨9,3,false,(592533/1000000)⟩, ⟨10,12,false,(366591/1000000)⟩, ⟨35,4,false,(10782/15625)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((342071/1000000),(554059/1000000)), ((44723/250000),(22913/50000)), ((1561/3125),(171479/250000)), ((432471/1000000),(135539/250000)), ((142679/250000),(10782/15625)), ((281563/500000),(140811/200000)), ((229833/1000000),(18093/31250)), ((171469/1000000),(472761/1000000)), ((281183/500000),(220/251)), ((18703/31250),(220/251)), ((825443/1000000),1), ((1061/6250),(92543/200000)), ((44723/250000),(138841/500000)), ((848977/1000000),(950773/1000000))]
def cutGroup7 : List Cut := [⟨36,13,true,(769887/1000000)⟩, ⟨37,11,false,(475701/1000000)⟩, ⟨38,11,false,(92543/200000)⟩, ⟨11,3,false,(135539/250000)⟩, ⟨11,12,false,(138841/500000)⟩, ⟨11,13,false,(950773/1000000)⟩, ⟨12,5,false,(140811/200000)⟩, ⟨12,13,true,(848977/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((342071/1000000),(261487/500000)), ((44723/250000),(22913/50000)), ((1561/3125),(171479/250000)), ((432471/1000000),(135539/250000)), ((142679/250000),(10782/15625)), ((281563/500000),(140811/200000)), ((138401/500000),(552451/1000000)), ((5953/31250),(472761/1000000)), ((281183/500000),(220/251)), ((18703/31250),(220/251)), ((825443/1000000),1), ((1061/6250),(93313/250000)), ((44723/250000),(138841/500000)), ((848977/1000000),(950773/1000000))]
def cutGroup8 : List Cut := [⟨39,6,true,(274241/1000000)⟩, ⟨13,7,true,(183423/1000000)⟩, ⟨14,11,false,(93313/250000)⟩, ⟨40,6,false,(55333/100000)⟩, ⟨41,0,false,(261487/500000)⟩, ⟨41,6,true,(138401/500000)⟩, ⟨42,6,false,(552451/1000000)⟩, ⟨43,7,true,(5953/31250)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((342071/1000000),(261487/500000)), ((44723/250000),(22913/50000)), ((1561/3125),(171479/250000)), ((432471/1000000),(135539/250000)), ((142679/250000),(10782/15625)), ((281563/500000),(140811/200000)), ((138401/500000),(504459/1000000)), ((122133/500000),(108567/250000)), ((562909/1000000),(758733/1000000)), ((18703/31250),(754483/1000000)), ((825443/1000000),1), ((1061/6250),(93313/250000)), ((44723/250000),(138841/500000)), ((848977/1000000),(950773/1000000))]
def cutGroup9 : List Cut := [⟨44,8,false,(758733/1000000)⟩, ⟨45,9,false,(754483/1000000)⟩, ⟨46,6,false,(504459/1000000)⟩, ⟨15,8,true,(562909/1000000)⟩, ⟨47,7,false,(455581/1000000)⟩, ⟨16,7,true,(50847/250000)⟩, ⟨48,7,false,(108567/250000)⟩, ⟨17,7,true,(122133/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((342071/1000000),(261487/500000)), ((44723/250000),(22913/50000)), ((142679/250000),(171479/250000)), ((432471/1000000),(135539/250000)), ((142679/250000),(10782/15625)), ((281563/500000),(140811/200000)), ((76857/250000),(455317/1000000)), ((1967/8000),(388531/1000000)), ((159487/250000),(758733/1000000)), ((334057/500000),(754483/1000000)), ((825443/1000000),1), ((1061/6250),(93313/250000)), ((44723/250000),(138841/500000)), ((848977/1000000),(950773/1000000))]
def cutGroup10 : List Cut := [⟨18,9,true,(638071/1000000)⟩, ⟨19,7,false,(388531/1000000)⟩, ⟨20,6,false,(455317/1000000)⟩, ⟨22,8,true,(159487/250000)⟩, ⟨49,9,true,(334057/500000)⟩, ⟨50,7,true,(1967/8000)⟩, ⟨51,6,true,(76857/250000)⟩, ⟨23,2,true,(142679/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((342071/1000000),(18457/50000)), ((256917/1000000),(87351/200000)), ((142679/250000),(171479/250000)), ((432471/1000000),(135539/250000)), ((142679/250000),(171479/250000)), ((338493/500000),(140811/200000)), ((76857/250000),(455317/1000000)), ((1967/8000),(388531/1000000)), ((159487/250000),(758733/1000000)), ((334057/500000),(754483/1000000)), ((825443/1000000),1), ((183423/1000000),(325517/1000000)), ((256917/1000000),(138841/500000)), ((848977/1000000),(950773/1000000))]
def cutGroup11 : List Cut := [⟨23,4,false,(171479/250000)⟩, ⟨24,1,false,(87351/200000)⟩, ⟨24,11,true,(183423/1000000)⟩, ⟨25,11,false,(325517/1000000)⟩, ⟨27,0,false,(18457/50000)⟩, ⟨27,5,true,(338493/500000)⟩, ⟨27,12,true,(256917/1000000)⟩, ⟨28,1,true,(256917/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨29,1,false,(313851/1000000)⟩, ⟨29,3,true,(500617/1000000)⟩, ⟨52,10,true,(868399/1000000)⟩, ⟨52,11,true,(254693/1000000)⟩, ⟨53,11,false,(320413/1000000)⟩, ⟨54,7,false,(2893/8000)⟩, ⟨55,8,true,(349683/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor0.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor0 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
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
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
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
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  exact coordinate_false p hbox hs hstate105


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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmpppmmp
