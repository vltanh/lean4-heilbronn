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

/-! The scalar contradiction of the AB/EF route Rpmpppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmpppmpp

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,3,9) false, Bracket.fact (7,2,9) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) true, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (19290539353/94909375000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [[(-1,[134, 478]), (1,[347, 148]), (-1,[348, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(1,[247, 579]), (-1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(1,[347, 579]), (-1,[357, 479]), (-1,[379, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (1,[178, 345]), (-1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.supportPent (4,6,0,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.supportPent (5,6,2,3,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (3,7,9) 6
def clause : Clause := [[(1,[379]), (-1,[367]), (-1,[679]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨4,3,7,8,9⟩
def clause : Clause := [[(1,[347, 489]), (-1,[348, 479]), (-1,[349, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [[(1,[345, 579]), (-1,[357, 459]), (-1,[359, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(1,[347, 789]), (-1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 7 1 6 8 9
def clause : Clause := [[(-1,[168, 379]), (1,[689, 137]), (-1,[189, 367]), (-1,[169, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (5,1,0,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (4,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,5,7,9⟩
def clause : Clause := [[(-1,[245, 479]), (1,[247, 459]), (-1,[249, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 7 0 1 6 8
def clause : Clause := [[(-1,[16, 278]), (1,[168, 27]), (-1,[68, 127]), (-1,[18, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 6 9 2 3 1 7
def clause : Clause := [[(-1,[123, 679]), (1,[137, 269]), (-1,[127, 369]), (-1,[237, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(1,[347, 178]), (-1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,0,1,7,9⟩
def clause : Clause := [[(-1,[13, 379]), (-1,[37, 139]), (1,[39, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(1,[46, 389]), (-1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 6 0 2 7 9
def clause : Clause := [[(-1,[27, 369]), (1,[279, 36]), (-1,[79, 236]), (-1,[29, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,6,0,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,3,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C16.terms (by
      have h := p.upper_area.1
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C17.terms (by
      have h := p.upper_area.2
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C18.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C19.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    signed_clause hs C82.terms (by simpa [C82.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 38, 29], ⟨347, false, (194791/500000)⟩⟩, ⟨.polynomial 1, [1, 30, 26], ⟨579, false, (295373/1000000)⟩⟩, ⟨.polynomial 2, [74, 42, 70, 44, 15], ⟨358, true, (17471/125000)⟩⟩, ⟨.polynomial 3, [44, 29, 43, 30, 2], ⟨148, true, (30879/250000)⟩⟩, ⟨.polynomial 4, [76, 33, 71, 42, 11], ⟨57, true, (22731/200000)⟩⟩, ⟨.polynomial 5, [44, 34, 43, 36, 12], ⟨157, true, (22731/200000)⟩⟩, ⟨.polynomial 6, [55, 31, 49, 35, 4], ⟨247, true, (58563/500000)⟩⟩, ⟨.polynomial 7, [45, 32, 40, 36, 5], ⟨347, true, (58563/500000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (58563/500000)⟩, ⟨247, true, (58563/500000)⟩, ⟨157, true, (22731/200000)⟩, ⟨57, true, (22731/200000)⟩, ⟨148, true, (30879/250000)⟩, ⟨358, true, (17471/125000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 70, 39, 78, 47, 73, 14], ⟨56, true, (104239/1000000)⟩⟩, ⟨.polynomial 9, [51, 57, 40, 64, 50, 59, 13], ⟨246, true, (104239/1000000)⟩⟩, ⟨.polynomial 10, [37, 7, 36, 49, 6, 48, 17], ⟨178, true, (22223/200000)⟩⟩, ⟨.polynomial 11, [75, 6, 40], ⟨45, true, (59931/200000)⟩⟩, ⟨.polynomial 12, [4, 50, 41], ⟨345, true, (151563/500000)⟩⟩, ⟨.polynomial 13, [42, 40, 7], ⟨145, true, (59931/200000)⟩⟩, ⟨.polynomial 14, [44, 14], ⟨469, true, (36929/250000)⟩⟩, ⟨.polynomial 15, [45, 22], ⟨356, true, (122023/1000000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (122023/1000000)⟩, ⟨469, true, (36929/250000)⟩, ⟨145, true, (59931/200000)⟩, ⟨345, true, (151563/500000)⟩, ⟨45, true, (59931/200000)⟩, ⟨178, true, (22223/200000)⟩, ⟨246, true, (104239/1000000)⟩, ⟨56, true, (104239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2], ⟨134, false, (140069/200000)⟩⟩, ⟨.polynomial 17, [4], ⟨135, false, (348437/500000)⟩⟩, ⟨.polynomial 18, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 19, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [35, 70, 11, 94, 89, 74, 58], ⟨367, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [36, 71, 12, 95, 89, 74, 18], ⟨368, true, (124373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [36, 67, 80, 96, 88, 74, 18], ⟨146, true, (151479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [37, 68, 81, 97, 87, 16, 49], ⟨467, true, (48449/500000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (48449/500000)⟩, ⟨146, true, (151479/1000000)⟩, ⟨368, true, (124373/1000000)⟩, ⟨367, true, (118069/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (348437/500000)⟩, ⟨134, false, (140069/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [38, 69, 82, 98, 85, 71, 13], ⟨167, true, (6299/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [37, 3, 83, 95, 88, 64, 49], ⟨156, true, (164363/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [37, 55, 21, 90, 42, 41], ⟨27, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [36, 1, 75, 77, 84, 14, 68], ⟨346, true, (38251/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [35, 57, 66, 20, 100, 16], ⟨57, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [36, 58, 67, 21, 84, 19, 79], ⟨267, true, (18963/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [37, 59, 68, 22, 13, 12], ⟨137, false, (7331/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [38, 60, 69, 23, 70, 17], ⟨157, true, (1828/15625)⟩⟩]
def state3 : List Endpoint := [⟨157, true, (1828/15625)⟩, ⟨137, false, (7331/12500)⟩, ⟨267, true, (18963/200000)⟩, ⟨57, true, (1828/15625)⟩, ⟨346, true, (38251/250000)⟩, ⟨27, false, (597/1000)⟩, ⟨156, true, (164363/1000000)⟩, ⟨167, true, (6299/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [15, 9, 68, 4, 69, 60, 55], ⟨569, true, (157929/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [16, 10, 69, 5, 66, 58, 51], ⟨679, true, (13323/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [39, 19, 68, 6, 90, 86, 80], ⟨126, true, (64861/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [38, 2, 69, 19, 42, 35], ⟨456, false, (489227/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [5, 11, 15, 72, 112, 111, 109], ⟨26, true, (61247/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [38, 5, 64, 66, 24, 78], ⟨347, true, (117553/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,9, false⟩, [38, 59, 63, 67, 48, 46], ⟨279, false, (683297/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [39, 60, 64, 68, 79, 36, 71], ⟨378, true, (13797/100000)⟩⟩]
def state4 : List Endpoint := [⟨378, true, (13797/100000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨347, true, (117553/1000000)⟩, ⟨26, true, (61247/500000)⟩, ⟨456, false, (489227/1000000)⟩, ⟨126, true, (64861/500000)⟩, ⟨679, true, (13323/100000)⟩, ⟨569, true, (157929/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨378, true, (13797/100000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨347, true, (117553/1000000)⟩, ⟨26, true, (61247/500000)⟩, ⟨456, false, (489227/1000000)⟩, ⟨126, true, (64861/500000)⟩, ⟨679, true, (13323/100000)⟩, ⟨569, true, (157929/1000000)⟩, ⟨157, true, (1828/15625)⟩, ⟨137, false, (7331/12500)⟩, ⟨267, true, (18963/200000)⟩, ⟨57, true, (1828/15625)⟩, ⟨346, true, (38251/250000)⟩, ⟨27, false, (597/1000)⟩, ⟨156, true, (164363/1000000)⟩, ⟨167, true, (6299/50000)⟩, ⟨467, true, (48449/500000)⟩, ⟨146, true, (151479/1000000)⟩, ⟨368, true, (124373/1000000)⟩, ⟨367, true, (118069/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨135, false, (348437/500000)⟩, ⟨134, false, (140069/200000)⟩, ⟨356, true, (122023/1000000)⟩, ⟨469, true, (36929/250000)⟩, ⟨148, true, (30879/250000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (19290539353/94909375000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 36, 38, 39, 40, 42, 43, 45, 47, 48, 50, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 74, 75, 76, 78, 79, 80, 81, 84, 86, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 110, 111, 112, 115, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,9, false⟩, [29, 44, 48, 52, 32, 31], ⟨379, false, (660493/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [30, 45, 49, 53, 27, 48, 42], ⟨178, true, (30049/250000)⟩⟩, ⟨.polynomial 20, [78, 71, 20], ⟨38, true, (310373/1000000)⟩⟩, ⟨.polynomial 21, [77, 14, 55], ⟨45, true, (18937/62500)⟩⟩, ⟨.polynomial 22, [67, 9, 18], ⟨125, true, (77417/200000)⟩⟩, ⟨.polynomial 23, [68, 65, 12], ⟨259, true, (343929/1000000)⟩⟩, ⟨.polynomial 24, [11, 16, 21], ⟨127, true, (350517/1000000)⟩⟩, ⟨.polynomial 25, [17, 67, 13], ⟨279, true, (64209/200000)⟩⟩]
def state5 : List Endpoint := [⟨279, true, (64209/200000)⟩, ⟨127, true, (350517/1000000)⟩, ⟨259, true, (343929/1000000)⟩, ⟨125, true, (77417/200000)⟩, ⟨45, true, (18937/62500)⟩, ⟨38, true, (310373/1000000)⟩, ⟨178, true, (30049/250000)⟩, ⟨379, false, (660493/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 0, [10, 64, 60], ⟨345, true, (303553/1000000)⟩⟩, ⟨.polynomial 26, [21, 62, 34], ⟨349, true, (9843/25000)⟩⟩, ⟨.polynomial 27, [34, 63, 17], ⟨359, true, (46619/125000)⟩⟩, ⟨.polynomial 28, [66, 29, 54], ⟨138, true, (310373/1000000)⟩⟩, ⟨.polynomial 29, [31, 65, 18], ⟨379, true, (344299/1000000)⟩⟩, ⟨.polynomial 30, [65, 63, 21], ⟨145, true, (18937/62500)⟩⟩, ⟨.polynomial 31, [66, 30, 59], ⟨456, true, (141449/500000)⟩⟩, ⟨.polynomial 32, [83, 72, 82, 6, 38], ⟨235, true, (24167/250000)⟩⟩]
def state6 : List Endpoint := [⟨235, true, (24167/250000)⟩, ⟨456, true, (141449/500000)⟩, ⟨145, true, (18937/62500)⟩, ⟨379, true, (344299/1000000)⟩, ⟨138, true, (310373/1000000)⟩, ⟨359, true, (46619/125000)⟩, ⟨349, true, (9843/25000)⟩, ⟨345, true, (303553/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [7, 4, 74, 73, 39], ⟨358, true, (38177/200000)⟩⟩, ⟨.polynomial 34, [75, 65, 7, 66, 45], ⟨489, true, (29047/250000)⟩⟩, ⟨.polynomial 4, [96, 70, 14, 74, 51], ⟨57, true, (117531/1000000)⟩⟩, ⟨.polynomial 5, [76, 71, 75, 5, 52], ⟨157, true, (117531/1000000)⟩⟩, ⟨.polynomial 35, [76, 71, 9, 72, 53], ⟨579, true, (105339/1000000)⟩⟩, ⟨.polynomial 36, [98, 7, 94, 80, 43], ⟨14, true, (3883/40000)⟩⟩, ⟨.polynomial 37, [79, 48, 10, 8, 45], ⟨158, true, (209129/1000000)⟩⟩, ⟨.polynomial 38, [82, 69, 77, 9, 45], ⟨149, true, (3883/40000)⟩⟩]
def state7 : List Endpoint := [⟨149, true, (3883/40000)⟩, ⟨158, true, (209129/1000000)⟩, ⟨14, true, (3883/40000)⟩, ⟨579, true, (105339/1000000)⟩, ⟨157, true, (117531/1000000)⟩, ⟨57, true, (117531/1000000)⟩, ⟨489, true, (29047/250000)⟩, ⟨358, true, (38177/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 6, [86, 72, 16, 76, 51], ⟨247, true, (32591/250000)⟩⟩, ⟨.polynomial 7, [81, 73, 12, 77, 52], ⟨347, true, (68843/500000)⟩⟩, ⟨.polynomial 39, [26, 74, 13, 75, 54], ⟨789, true, (921/8000)⟩⟩, ⟨.polynomial 9, [18, 32, 13, 93, 86, 90, 49], ⟨246, true, (153581/1000000)⟩⟩, ⟨.polynomial 40, [5, 94, 16, 91, 11, 33, 50], ⟨268, true, (52431/500000)⟩⟩, ⟨.polynomial 41, [72, 16, 70, 48, 71, 29, 38], ⟨689, true, (95197/1000000)⟩⟩, ⟨.polynomial 42, [33, 105, 2], ⟨24, true, (14763/40000)⟩⟩, ⟨.polynomial 11, [105, 12, 83], ⟨45, true, (303531/1000000)⟩⟩]
def state8 : List Endpoint := [⟨45, true, (303531/1000000)⟩, ⟨24, true, (14763/40000)⟩, ⟨689, true, (95197/1000000)⟩, ⟨268, true, (52431/500000)⟩, ⟨246, true, (153581/1000000)⟩, ⟨789, true, (921/8000)⟩, ⟨347, true, (68843/500000)⟩, ⟨247, true, (32591/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [7, 94, 84], ⟨245, true, (79091/250000)⟩⟩, ⟨.polynomial 44, [5, 38, 50], ⟨124, true, (217391/500000)⟩⟩, ⟨.polynomial 45, [6, 94, 59], ⟨249, true, (394297/1000000)⟩⟩, ⟨.polynomial 46, [6, 95, 5], ⟨289, true, (293059/1000000)⟩⟩, ⟨.polynomial 12, [10, 92, 88], ⟨345, true, (161843/500000)⟩⟩, ⟨.polynomial 47, [55, 90, 7], ⟨389, true, (31257/100000)⟩⟩, ⟨.polynomial 13, [90, 88, 18], ⟨145, true, (303531/1000000)⟩⟩, ⟨.polynomial 48, [91, 87, 18], ⟨459, true, (291339/1000000)⟩⟩]
def state9 : List Endpoint := [⟨459, true, (291339/1000000)⟩, ⟨145, true, (303531/1000000)⟩, ⟨389, true, (31257/100000)⟩, ⟨345, true, (161843/500000)⟩, ⟨289, true, (293059/1000000)⟩, ⟨249, true, (394297/1000000)⟩, ⟨124, true, (217391/500000)⟩, ⟨245, true, (79091/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨459, true, (291339/1000000)⟩, ⟨145, true, (303531/1000000)⟩, ⟨389, true, (31257/100000)⟩, ⟨345, true, (161843/500000)⟩, ⟨289, true, (293059/1000000)⟩, ⟨249, true, (394297/1000000)⟩, ⟨124, true, (217391/500000)⟩, ⟨245, true, (79091/250000)⟩, ⟨45, true, (303531/1000000)⟩, ⟨24, true, (14763/40000)⟩, ⟨268, true, (52431/500000)⟩, ⟨246, true, (153581/1000000)⟩, ⟨789, true, (921/8000)⟩, ⟨347, true, (68843/500000)⟩, ⟨149, true, (3883/40000)⟩, ⟨14, true, (3883/40000)⟩, ⟨57, true, (117531/1000000)⟩, ⟨489, true, (29047/250000)⟩, ⟨235, true, (24167/250000)⟩, ⟨456, true, (141449/500000)⟩, ⟨379, true, (344299/1000000)⟩, ⟨359, true, (46619/125000)⟩, ⟨349, true, (9843/25000)⟩, ⟨279, true, (64209/200000)⟩, ⟨127, true, (350517/1000000)⟩, ⟨259, true, (343929/1000000)⟩, ⟨125, true, (77417/200000)⟩, ⟨38, true, (310373/1000000)⟩, ⟨178, true, (30049/250000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨26, true, (61247/500000)⟩, ⟨456, false, (489227/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 21, 22, 24, 25, 27, 29, 30, 32, 33, 34, 35, 37, 38, 39, 41, 43, 44, 53, 60, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [35], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 50, [26, 50], ⟨59, true, (111953/1000000)⟩⟩, ⟨.polynomial 51, [25, 35], ⟨79, true, (13369/100000)⟩⟩, ⟨.polynomial 52, [4, 38], ⟨158, true, (229651/1000000)⟩⟩, ⟨.polynomial 53, [12, 43], ⟨49, true, (2511/15625)⟩⟩, ⟨.polynomial 15, [24, 48], ⟨356, true, (123727/1000000)⟩⟩, ⟨.polynomial 54, [9, 38], ⟨346, true, (16889/100000)⟩⟩, ⟨.polynomial 55, [14, 42], ⟨258, true, (748/3125)⟩⟩]
def state10 : List Endpoint := [⟨258, true, (748/3125)⟩, ⟨346, true, (16889/100000)⟩, ⟨356, true, (123727/1000000)⟩, ⟨49, true, (2511/15625)⟩, ⟨158, true, (229651/1000000)⟩, ⟨79, true, (13369/100000)⟩, ⟨59, true, (111953/1000000)⟩, ⟨358, true, (1/5)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [9], ⟨134, false, (696469/1000000)⟩⟩, ⟨.polynomial 17, [12], ⟨135, false, (338157/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [60, 21, 91, 41, 37, 81, 74], ⟨368, true, (141383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [61, 22, 92, 42, 90, 37, 12], ⟨156, true, (42503/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [62, 23, 93, 43, 10, 37, 12], ⟨569, true, (35013/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [63, 24, 94, 44, 89, 80, 27], ⟨169, true, (93723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 24, 89, 45, 29, 20, 50], ⟨146, true, (157267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [63, 25, 90, 46, 93, 39, 43], ⟨167, true, (35099/250000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (35099/250000)⟩, ⟨146, true, (157267/1000000)⟩, ⟨169, true, (93723/1000000)⟩, ⟨569, true, (35013/200000)⟩, ⟨156, true, (42503/250000)⟩, ⟨368, true, (141383/1000000)⟩, ⟨135, false, (338157/500000)⟩, ⟨134, false, (696469/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [63, 5, 91, 98, 96, 29, 72], ⟨467, true, (5011/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [64, 6, 92, 99, 12, 39, 34], ⟨469, true, (34393/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [65, 7, 93, 100, 15, 38, 30], ⟨679, true, (78357/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [65, 77, 35, 99, 105, 93, 37], ⟨237, true, (46747/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [64, 7, 86, 89, 0, 82, 40], ⟨367, true, (15519/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [64, 79, 83, 34, 105, 29], ⟨57, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [65, 80, 84, 35, 94, 33, 91], ⟨267, true, (25697/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [66, 81, 85, 36, 14, 13], ⟨137, false, (144779/250000)⟩⟩]
def state12 : List Endpoint := [⟨137, false, (144779/250000)⟩, ⟨267, true, (25697/250000)⟩, ⟨57, true, (58809/500000)⟩, ⟨367, true, (15519/125000)⟩, ⟨237, true, (46747/500000)⟩, ⟨679, true, (78357/500000)⟩, ⟨469, true, (34393/200000)⟩, ⟨467, true, (5011/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [67, 82, 86, 37, 87, 25], ⟨157, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [68, 83, 87, 38, 46, 25], ⟨579, true, (107333/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 11, 87, 19, 112, 35, 111], ⟨26, true, (16233/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [18, 12, 88, 20, 48, 27, 81], ⟨569, true, (182699/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [70, 10, 87, 21, 111, 43, 104], ⟨16, true, (93451/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [71, 11, 88, 22, 102, 35, 96], ⟨126, true, (13087/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [71, 2, 89, 24, 73, 69], ⟨456, false, (489013/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [0, 84, 14, 89, 105, 49, 103], ⟨237, true, (93751/1000000)⟩⟩]
def state13 : List Endpoint := [⟨237, true, (93751/1000000)⟩, ⟨456, false, (489013/1000000)⟩, ⟨126, true, (13087/100000)⟩, ⟨16, true, (93451/1000000)⟩, ⟨569, true, (182699/1000000)⟩, ⟨26, true, (16233/125000)⟩, ⟨579, true, (107333/1000000)⟩, ⟨157, true, (58809/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [71, 6, 87, 90, 47, 111, 108], ⟨17, true, (23477/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [72, 7, 88, 91, 40, 38], ⟨247, true, (137297/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [73, 8, 89, 92, 104, 26, 38], ⟨278, true, (159927/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [74, 9, 90, 93, 38, 57], ⟨347, true, (138601/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [75, 10, 91, 94, 100, 35, 38], ⟨378, true, (39023/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [76, 11, 92, 95, 73, 33, 88], ⟨178, true, (31551/250000)⟩⟩, ⟨.polynomial 20, [120, 113, 27], ⟨38, true, (327383/1000000)⟩⟩, ⟨.polynomial 21, [119, 17, 97], ⟨45, true, (151809/500000)⟩⟩]
def state14 : List Endpoint := [⟨45, true, (151809/500000)⟩, ⟨38, true, (327383/1000000)⟩, ⟨178, true, (31551/250000)⟩, ⟨378, true, (39023/250000)⟩, ⟨347, true, (138601/1000000)⟩, ⟨278, true, (159927/1000000)⟩, ⟨247, true, (137297/1000000)⟩, ⟨17, true, (23477/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨45, true, (151809/500000)⟩, ⟨38, true, (327383/1000000)⟩, ⟨178, true, (31551/250000)⟩, ⟨378, true, (39023/250000)⟩, ⟨347, true, (138601/1000000)⟩, ⟨278, true, (159927/1000000)⟩, ⟨247, true, (137297/1000000)⟩, ⟨17, true, (23477/250000)⟩, ⟨237, true, (93751/1000000)⟩, ⟨456, false, (489013/1000000)⟩, ⟨126, true, (13087/100000)⟩, ⟨16, true, (93451/1000000)⟩, ⟨569, true, (182699/1000000)⟩, ⟨26, true, (16233/125000)⟩, ⟨579, true, (107333/1000000)⟩, ⟨157, true, (58809/500000)⟩, ⟨137, false, (144779/250000)⟩, ⟨267, true, (25697/250000)⟩, ⟨367, true, (15519/125000)⟩, ⟨679, true, (78357/500000)⟩, ⟨469, true, (34393/200000)⟩, ⟨467, true, (5011/50000)⟩, ⟨167, true, (35099/250000)⟩, ⟨146, true, (157267/1000000)⟩, ⟨169, true, (93723/1000000)⟩, ⟨156, true, (42503/250000)⟩, ⟨368, true, (141383/1000000)⟩, ⟨135, false, (338157/500000)⟩, ⟨134, false, (696469/1000000)⟩, ⟨346, true, (16889/100000)⟩, ⟨356, true, (123727/1000000)⟩, ⟨158, true, (229651/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨268, true, (52431/500000)⟩, ⟨246, true, (153581/1000000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 36, 39, 50, 51, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 56, [6, 72, 62], ⟨245, true, (323297/1000000)⟩⟩, ⟨.polynomial 57, [35, 71, 21], ⟨249, true, (209273/500000)⟩⟩, ⟨.polynomial 22, [75, 12, 27], ⟨125, true, (196941/500000)⟩⟩, ⟨.polynomial 24, [13, 20, 25], ⟨127, true, (187027/500000)⟩⟩, ⟨.polynomial 58, [14, 37, 60], ⟨128, true, (82183/250000)⟩⟩, ⟨.polynomial 0, [9, 71, 67], ⟨345, true, (324601/1000000)⟩⟩, ⟨.polynomial 26, [35, 69, 26], ⟨349, true, (86771/200000)⟩⟩, ⟨.polynomial 27, [37, 70, 19], ⟨359, true, (199713/500000)⟩⟩]
def state15 : List Endpoint := [⟨359, true, (199713/500000)⟩, ⟨349, true, (86771/200000)⟩, ⟨345, true, (324601/1000000)⟩, ⟨128, true, (82183/250000)⟩, ⟨127, true, (187027/500000)⟩, ⟨125, true, (196941/500000)⟩, ⟨249, true, (209273/500000)⟩, ⟨245, true, (323297/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [73, 34, 64], ⟨138, true, (327383/1000000)⟩⟩, ⟨.polynomial 29, [27, 72, 28], ⟨379, true, (186933/500000)⟩⟩, ⟨.polynomial 30, [72, 71, 25], ⟨145, true, (151809/500000)⟩⟩, ⟨.polynomial 31, [73, 32, 68], ⟨456, true, (14311/50000)⟩⟩, ⟨.polynomial 1, [74, 71, 26], ⟨459, true, (293333/1000000)⟩⟩, ⟨.polynomial 59, [102, 45, 100, 88, 64], ⟨235, true, (10089/100000)⟩⟩, ⟨.polynomial 33, [8, 5, 82, 81, 42], ⟨358, true, (41851/200000)⟩⟩, ⟨.polynomial 60, [14, 74, 13, 77, 58], ⟨247, true, (71661/500000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (71661/500000)⟩, ⟨358, true, (41851/200000)⟩, ⟨235, true, (10089/100000)⟩, ⟨459, true, (293333/1000000)⟩, ⟨456, true, (14311/50000)⟩, ⟨145, true, (151809/500000)⟩, ⟨379, true, (186933/500000)⟩, ⟨138, true, (327383/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 34, [84, 75, 9, 76, 58], ⟨489, true, (125769/1000000)⟩⟩, ⟨.polynomial 4, [104, 79, 17, 83, 64], ⟨57, true, (1838/15625)⟩⟩, ⟨.polynomial 5, [85, 80, 84, 7, 65], ⟨157, true, (1838/15625)⟩⟩, ⟨.polynomial 35, [85, 6, 11, 81, 66], ⟨579, true, (27983/250000)⟩⟩, ⟨.polynomial 36, [106, 9, 102, 89, 47], ⟨14, true, (6257/62500)⟩⟩, ⟨.polynomial 38, [90, 79, 85, 10, 48], ⟨149, true, (6257/62500)⟩⟩, ⟨.polynomial 7, [88, 81, 12, 84, 63], ⟨347, true, (29399/200000)⟩⟩, ⟨.polynomial 39, [26, 82, 13, 83, 65], ⟨789, true, (12651/100000)⟩⟩]
def state17 : List Endpoint := [⟨789, true, (12651/100000)⟩, ⟨347, true, (29399/200000)⟩, ⟨149, true, (6257/62500)⟩, ⟨14, true, (6257/62500)⟩, ⟨579, true, (27983/250000)⟩, ⟨157, true, (1838/15625)⟩, ⟨57, true, (1838/15625)⟩, ⟨489, true, (125769/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 9, [18, 34, 13, 100, 93, 97, 51], ⟨246, true, (40731/250000)⟩⟩, ⟨.polynomial 40, [56, 101, 16, 98, 10, 35, 52], ⟨268, true, (117089/1000000)⟩⟩, ⟨.polynomial 61, [37, 31, 105, 22, 107, 43, 63], ⟨168, true, (19863/200000)⟩⟩, ⟨.polynomial 62, [21, 22, 16, 102, 94, 101, 55], ⟨258, true, (125213/500000)⟩⟩, ⟨.polynomial 63, [7, 20, 6, 115, 108, 22, 55], ⟨49, true, (83293/500000)⟩⟩, ⟨.polynomial 41, [2, 19, 84, 47, 53, 32, 45], ⟨689, true, (54657/500000)⟩⟩, ⟨.polynomial 64, [107, 49, 26, 93, 38, 54, 46], ⟨269, true, (12551/125000)⟩⟩, ⟨.polynomial 42, [44, 115, 6], ⟨24, true, (96447/250000)⟩⟩]
def state18 : List Endpoint := [⟨24, true, (96447/250000)⟩, ⟨269, true, (12551/125000)⟩, ⟨689, true, (54657/500000)⟩, ⟨49, true, (83293/500000)⟩, ⟨258, true, (125213/500000)⟩, ⟨168, true, (19863/200000)⟩, ⟨268, true, (117089/1000000)⟩, ⟨246, true, (40731/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨24, true, (96447/250000)⟩, ⟨269, true, (12551/125000)⟩, ⟨689, true, (54657/500000)⟩, ⟨49, true, (83293/500000)⟩, ⟨258, true, (125213/500000)⟩, ⟨168, true, (19863/200000)⟩, ⟨268, true, (117089/1000000)⟩, ⟨246, true, (40731/250000)⟩, ⟨789, true, (12651/100000)⟩, ⟨347, true, (29399/200000)⟩, ⟨149, true, (6257/62500)⟩, ⟨14, true, (6257/62500)⟩, ⟨579, true, (27983/250000)⟩, ⟨157, true, (1838/15625)⟩, ⟨57, true, (1838/15625)⟩, ⟨489, true, (125769/1000000)⟩, ⟨247, true, (71661/500000)⟩, ⟨358, true, (41851/200000)⟩, ⟨235, true, (10089/100000)⟩, ⟨456, true, (14311/50000)⟩, ⟨379, true, (186933/500000)⟩, ⟨359, true, (199713/500000)⟩, ⟨349, true, (86771/200000)⟩, ⟨127, true, (187027/500000)⟩, ⟨125, true, (196941/500000)⟩, ⟨38, true, (327383/1000000)⟩, ⟨178, true, (31551/250000)⟩, ⟨17, true, (23477/250000)⟩, ⟨456, false, (489013/1000000)⟩, ⟨126, true, (13087/100000)⟩, ⟨569, true, (182699/1000000)⟩, ⟨26, true, (16233/125000)⟩, ⟨267, true, (25697/250000)⟩, ⟨679, true, (78357/500000)⟩, ⟨469, true, (34393/200000)⟩, ⟨146, true, (157267/1000000)⟩, ⟨368, true, (141383/1000000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨148, true, (30879/250000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 28, 29, 33, 34, 39, 41, 42, 44, 45, 49, 51, 52, 55, 58, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [16, 71, 63], ⟨245, true, (164661/500000)⟩⟩, ⟨.polynomial 44, [8, 30, 36], ⟨124, true, (451061/1000000)⟩⟩, ⟨.polynomial 45, [9, 3, 36], ⟨249, true, (435297/1000000)⟩⟩, ⟨.polynomial 65, [75, 4, 33], ⟨259, true, (376107/1000000)⟩⟩, ⟨.polynomial 66, [36, 5, 37], ⟨279, true, (35991/100000)⟩⟩, ⟨.polynomial 46, [11, 6, 7], ⟨289, true, (326811/1000000)⟩⟩, ⟨.polynomial 12, [15, 73, 69], ⟨345, true, (66599/200000)⟩⟩, ⟨.polynomial 47, [43, 71, 9], ⟨389, true, (343697/1000000)⟩⟩]
def state19 : List Endpoint := [⟨389, true, (343697/1000000)⟩, ⟨345, true, (66599/200000)⟩, ⟨289, true, (326811/1000000)⟩, ⟨279, true, (35991/100000)⟩, ⟨259, true, (376107/1000000)⟩, ⟨249, true, (435297/1000000)⟩, ⟨124, true, (451061/1000000)⟩, ⟨245, true, (164661/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 13, [71, 70, 21], ⟨145, true, (18977/62500)⟩⟩, ⟨.polynomial 48, [72, 69, 21], ⟨459, true, (74483/250000)⟩⟩, ⟨.polynomial 50, [6, 65], ⟨59, true, (122427/1000000)⟩⟩, ⟨.polynomial 51, [6, 50], ⟨79, true, (74937/500000)⟩⟩, ⟨.polynomial 52, [3, 53], ⟨158, true, (229727/1000000)⟩⟩, ⟨.polynomial 15, [32, 62], ⟨356, true, (6259/50000)⟩⟩, ⟨.polynomial 54, [7, 42], ⟨346, true, (173817/1000000)⟩⟩, ⟨.polynomial 16, [6], ⟨134, false, (43523/62500)⟩⟩]
def state20 : List Endpoint := [⟨134, false, (43523/62500)⟩, ⟨346, true, (173817/1000000)⟩, ⟨356, true, (6259/50000)⟩, ⟨158, true, (229727/1000000)⟩, ⟨79, true, (74937/500000)⟩, ⟨59, true, (122427/1000000)⟩, ⟨459, true, (74483/250000)⟩, ⟨145, true, (18977/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 17, [9], ⟨135, false, (133401/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 24, 100, 48, 42, 91, 86], ⟨368, true, (74171/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [74, 25, 101, 49, 99, 42, 9], ⟨156, true, (43299/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [75, 26, 102, 50, 8, 15, 9], ⟨569, true, (3793/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [76, 27, 103, 51, 99, 90, 30], ⟨169, true, (47169/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 27, 99, 52, 32, 19, 63], ⟨146, true, (162097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [76, 28, 100, 53, 49, 45, 48], ⟨167, true, (146459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [76, 5, 101, 107, 105, 32, 84], ⟨467, true, (25431/250000)⟩⟩]
def state21 : List Endpoint := [⟨467, true, (25431/250000)⟩, ⟨167, true, (146459/1000000)⟩, ⟨146, true, (162097/1000000)⟩, ⟨169, true, (47169/500000)⟩, ⟨569, true, (3793/20000)⟩, ⟨156, true, (43299/250000)⟩, ⟨368, true, (74171/500000)⟩, ⟨135, false, (133401/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [77, 6, 102, 108, 27, 46, 39], ⟨469, true, (186067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [78, 7, 103, 109, 13, 45, 33], ⟨679, true, (86249/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [78, 89, 40, 108, 114, 103, 44], ⟨237, true, (94063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [78, 2, 28, 34, 114, 38, 106], ⟨16, true, (46907/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [78, 8, 29, 100, 1, 95, 48], ⟨367, true, (31989/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [78, 92, 96, 38, 104, 36, 101], ⟨267, true, (52149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [79, 93, 97, 39, 14, 13], ⟨137, false, (288177/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [80, 94, 98, 40, 99, 22], ⟨157, true, (23527/200000)⟩⟩]
def state22 : List Endpoint := [⟨157, true, (23527/200000)⟩, ⟨137, false, (288177/500000)⟩, ⟨267, true, (52149/500000)⟩, ⟨367, true, (31989/250000)⟩, ⟨16, true, (46907/500000)⟩, ⟨237, true, (94063/1000000)⟩, ⟨679, true, (86249/500000)⟩, ⟨469, true, (186067/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨157, true, (23527/200000)⟩, ⟨137, false, (288177/500000)⟩, ⟨267, true, (52149/500000)⟩, ⟨367, true, (31989/250000)⟩, ⟨16, true, (46907/500000)⟩, ⟨679, true, (86249/500000)⟩, ⟨469, true, (186067/1000000)⟩, ⟨467, true, (25431/250000)⟩, ⟨167, true, (146459/1000000)⟩, ⟨146, true, (162097/1000000)⟩, ⟨169, true, (47169/500000)⟩, ⟨156, true, (43299/250000)⟩, ⟨368, true, (74171/500000)⟩, ⟨135, false, (133401/200000)⟩, ⟨134, false, (43523/62500)⟩, ⟨346, true, (173817/1000000)⟩, ⟨356, true, (6259/50000)⟩, ⟨158, true, (229727/1000000)⟩, ⟨59, true, (122427/1000000)⟩, ⟨459, true, (74483/250000)⟩, ⟨389, true, (343697/1000000)⟩, ⟨345, true, (66599/200000)⟩, ⟨289, true, (326811/1000000)⟩, ⟨249, true, (435297/1000000)⟩, ⟨124, true, (451061/1000000)⟩, ⟨245, true, (164661/500000)⟩, ⟨24, true, (96447/250000)⟩, ⟨269, true, (12551/125000)⟩, ⟨258, true, (125213/500000)⟩, ⟨168, true, (19863/200000)⟩, ⟨268, true, (117089/1000000)⟩, ⟨246, true, (40731/250000)⟩, ⟨347, true, (29399/200000)⟩, ⟨14, true, (6257/62500)⟩, ⟨358, true, (41851/200000)⟩, ⟨235, true, (10089/100000)⟩, ⟨359, true, (199713/500000)⟩, ⟨349, true, (86771/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 29, 30, 31, 32, 33, 36, 37, 38, 39, 41, 43, 49, 50, 53, 54, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,9, false⟩, [48, 61, 65, 32, 36, 19], ⟨579, true, (28169/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 10, 65, 16, 86, 27, 85], ⟨26, true, (132101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [16, 11, 66, 17, 38, 21, 59], ⟨569, true, (11981/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [50, 9, 65, 18, 77, 27, 71], ⟨126, true, (66337/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [50, 1, 66, 20, 52, 48], ⟨456, false, (7638/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [0, 61, 12, 66, 80, 40, 78], ⟨237, true, (94641/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [50, 5, 64, 67, 39, 85, 83], ⟨17, true, (11833/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [51, 6, 65, 68, 32, 30], ⟨247, true, (73861/500000)⟩⟩]
def state23 : List Endpoint := [⟨247, true, (73861/500000)⟩, ⟨17, true, (11833/125000)⟩, ⟨237, true, (94641/1000000)⟩, ⟨456, false, (7638/15625)⟩, ⟨126, true, (66337/500000)⟩, ⟨569, true, (11981/62500)⟩, ⟨26, true, (132101/1000000)⟩, ⟨579, true, (28169/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [52, 7, 66, 69, 79, 36, 30], ⟨278, true, (84293/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,4, false⟩, [53, 8, 67, 70, 30, 46], ⟨347, true, (148153/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [54, 9, 68, 71, 77, 44, 30], ⟨378, true, (81947/500000)⟩⟩, ⟨.polynomial 20, [92, 87, 23], ⟨38, true, (167171/500000)⟩⟩, ⟨.polynomial 56, [4, 81, 73], ⟨245, true, (166861/500000)⟩⟩, ⟨.polynomial 57, [44, 40, 19], ⟨249, true, (449399/1000000)⟩⟩, ⟨.polynomial 22, [84, 10, 25], ⟨125, true, (39887/100000)⟩⟩, ⟨.polynomial 24, [11, 17, 23], ⟨127, true, (383431/1000000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (383431/1000000)⟩, ⟨125, true, (39887/100000)⟩, ⟨249, true, (449399/1000000)⟩, ⟨245, true, (166861/500000)⟩, ⟨38, true, (167171/500000)⟩, ⟨378, true, (81947/500000)⟩, ⟨347, true, (148153/1000000)⟩, ⟨278, true, (84293/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 58, [12, 46, 45], ⟨128, true, (174539/500000)⟩⟩, ⟨.polynomial 0, [7, 82, 78], ⟨345, true, (334153/1000000)⟩⟩, ⟨.polynomial 67, [33, 82, 27], ⟨134, true, (214457/500000)⟩⟩, ⟨.polynomial 26, [34, 81, 25], ⟨349, true, (113221/250000)⟩⟩, ⟨.polynomial 27, [36, 82, 17], ⟨359, true, (102469/250000)⟩⟩, ⟨.polynomial 68, [85, 24, 29], ⟨137, true, (73483/200000)⟩⟩, ⟨.polynomial 28, [86, 34, 51], ⟨138, true, (340657/1000000)⟩⟩, ⟨.polynomial 29, [26, 85, 28], ⟨379, true, (196727/500000)⟩⟩]
def state25 : List Endpoint := [⟨379, true, (196727/500000)⟩, ⟨138, true, (340657/1000000)⟩, ⟨137, true, (73483/200000)⟩, ⟨359, true, (102469/250000)⟩, ⟨349, true, (113221/250000)⟩, ⟨134, true, (214457/500000)⟩, ⟨345, true, (334153/1000000)⟩, ⟨128, true, (174539/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 30, [85, 84, 24], ⟨145, true, (60727/200000)⟩⟩, ⟨.polynomial 31, [86, 32, 81], ⟨456, true, (71931/250000)⟩⟩, ⟨.polynomial 59, [111, 60, 109, 98, 77], ⟨235, true, (51193/500000)⟩⟩, ⟨.polynomial 69, [110, 90, 109, 6, 40], ⟨39, true, (4653/40000)⟩⟩, ⟨.polynomial 33, [10, 5, 95, 94, 42], ⟨358, true, (44029/200000)⟩⟩, ⟨.polynomial 60, [16, 87, 15, 90, 73], ⟨247, true, (151297/1000000)⟩⟩, ⟨.polynomial 3, [11, 89, 97, 90, 73], ⟨148, true, (124589/1000000)⟩⟩, ⟨.polynomial 34, [98, 89, 11, 90, 74], ⟨489, true, (16289/125000)⟩⟩]
def state26 : List Endpoint := [⟨489, true, (16289/125000)⟩, ⟨148, true, (124589/1000000)⟩, ⟨247, true, (151297/1000000)⟩, ⟨358, true, (44029/200000)⟩, ⟨39, true, (4653/40000)⟩, ⟨235, true, (51193/500000)⟩, ⟨456, true, (71931/250000)⟩, ⟨145, true, (60727/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [114, 7, 111, 13, 45], ⟨14, true, (51069/500000)⟩⟩, ⟨.polynomial 38, [14, 90, 96, 8, 46], ⟨149, true, (51069/500000)⟩⟩, ⟨.polynomial 7, [99, 92, 10, 95, 76], ⟨347, true, (153163/1000000)⟩⟩, ⟨.polynomial 7, [100, 93, 11, 96, 78], ⟨579, true, (929/8000)⟩⟩, ⟨.polynomial 70, [14, 95, 25, 96, 79], ⟨178, true, (7927/62500)⟩⟩, ⟨.polynomial 39, [26, 95, 13, 96, 80], ⟨789, true, (16631/125000)⟩⟩, ⟨.polynomial 8, [20, 42, 13, 119, 104, 118, 52], ⟨56, true, (17781/125000)⟩⟩, ⟨.polynomial 71, [21, 116, 14, 11, 20, 57, 52], ⟨49, true, (17827/100000)⟩⟩]
def state27 : List Endpoint := [⟨49, true, (17827/100000)⟩, ⟨56, true, (17781/125000)⟩, ⟨789, true, (16631/125000)⟩, ⟨178, true, (7927/62500)⟩, ⟨579, true, (929/8000)⟩, ⟨347, true, (153163/1000000)⟩, ⟨149, true, (51069/500000)⟩, ⟨14, true, (51069/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨49, true, (17827/100000)⟩, ⟨56, true, (17781/125000)⟩, ⟨789, true, (16631/125000)⟩, ⟨178, true, (7927/62500)⟩, ⟨579, true, (929/8000)⟩, ⟨347, true, (153163/1000000)⟩, ⟨149, true, (51069/500000)⟩, ⟨14, true, (51069/500000)⟩, ⟨489, true, (16289/125000)⟩, ⟨148, true, (124589/1000000)⟩, ⟨247, true, (151297/1000000)⟩, ⟨358, true, (44029/200000)⟩, ⟨235, true, (51193/500000)⟩, ⟨456, true, (71931/250000)⟩, ⟨145, true, (60727/200000)⟩, ⟨379, true, (196727/500000)⟩, ⟨138, true, (340657/1000000)⟩, ⟨359, true, (102469/250000)⟩, ⟨349, true, (113221/250000)⟩, ⟨134, true, (214457/500000)⟩, ⟨345, true, (334153/1000000)⟩, ⟨128, true, (174539/500000)⟩, ⟨127, true, (383431/1000000)⟩, ⟨125, true, (39887/100000)⟩, ⟨38, true, (167171/500000)⟩, ⟨378, true, (81947/500000)⟩, ⟨278, true, (84293/500000)⟩, ⟨17, true, (11833/125000)⟩, ⟨237, true, (94641/1000000)⟩, ⟨456, false, (7638/15625)⟩, ⟨126, true, (66337/500000)⟩, ⟨569, true, (11981/62500)⟩, ⟨26, true, (132101/1000000)⟩, ⟨157, true, (23527/200000)⟩, ⟨137, false, (288177/500000)⟩, ⟨267, true, (52149/500000)⟩, ⟨367, true, (31989/250000)⟩, ⟨16, true, (46907/500000)⟩, ⟨679, true, (86249/500000)⟩, ⟨469, true, (186067/1000000)⟩, ⟨146, true, (162097/1000000)⟩, ⟨169, true, (47169/500000)⟩, ⟨368, true, (74171/500000)⟩, ⟨135, false, (133401/200000)⟩, ⟨134, false, (43523/62500)⟩, ⟨158, true, (229727/1000000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 29, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 49, 50, 52, 53, 54, 57, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 9, [20, 30, 14, 81, 19, 78, 43], ⟨246, true, (33721/200000)⟩⟩, ⟨.polynomial 40, [46, 82, 17, 79, 12, 31, 44], ⟨268, true, (123317/1000000)⟩⟩, ⟨.polynomial 61, [39, 28, 86, 24, 88, 37, 50], ⟨168, true, (102469/1000000)⟩⟩, ⟨.polynomial 62, [23, 24, 17, 83, 77, 82, 47], ⟨258, true, (264737/1000000)⟩⟩, ⟨.polynomial 41, [1, 19, 67, 40, 45, 29, 38], ⟨689, true, (7339/62500)⟩⟩, ⟨.polynomial 72, [96, 73, 92, 10, 95, 74, 48], ⟨47, true, (46749/500000)⟩⟩, ⟨.polynomial 73, [80, 73, 22, 75, 17, 74, 57], ⟨158, true, (235189/1000000)⟩⟩, ⟨.polynomial 74, [98, 48, 94, 77, 97, 38, 50], ⟨69, true, (49861/500000)⟩⟩]
def state28 : List Endpoint := [⟨69, true, (49861/500000)⟩, ⟨158, true, (235189/1000000)⟩, ⟨47, true, (46749/500000)⟩, ⟨689, true, (7339/62500)⟩, ⟨258, true, (264737/1000000)⟩, ⟨168, true, (102469/1000000)⟩, ⟨268, true, (123317/1000000)⟩, ⟨246, true, (33721/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 64, [90, 46, 30, 78, 36, 49, 42], ⟨269, true, (21039/200000)⟩⟩, ⟨.polynomial 42, [41, 97, 8], ⟨24, true, (196853/500000)⟩⟩, ⟨.polynomial 43, [20, 87, 79], ⟨245, true, (337297/1000000)⟩⟩, ⟨.polynomial 44, [10, 41, 51], ⟨124, true, (28961/62500)⟩⟩, ⟨.polynomial 45, [11, 3, 51], ⟨249, true, (459867/1000000)⟩⟩, ⟨.polynomial 65, [91, 4, 44], ⟨259, true, (389891/1000000)⟩⟩, ⟨.polynomial 66, [49, 5, 52], ⟨279, true, (381991/1000000)⟩⟩, ⟨.polynomial 46, [13, 6, 10], ⟨289, true, (21621/62500)⟩⟩]
def state29 : List Endpoint := [⟨289, true, (21621/62500)⟩, ⟨279, true, (381991/1000000)⟩, ⟨259, true, (389891/1000000)⟩, ⟨249, true, (459867/1000000)⟩, ⟨124, true, (28961/62500)⟩, ⟨245, true, (337297/1000000)⟩, ⟨24, true, (196853/500000)⟩, ⟨269, true, (21039/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 12, [21, 89, 85], ⟨345, true, (339163/1000000)⟩⟩, ⟨.polynomial 75, [60, 34, 66], ⟨139, false, (506129/1000000)⟩⟩, ⟨.polynomial 47, [60, 88, 13], ⟨389, true, (179383/500000)⟩⟩, ⟨.polynomial 48, [88, 85, 23], ⟨459, true, (2417/8000)⟩⟩, ⟨.polynomial 50, [6, 81], ⟨59, true, (63457/500000)⟩⟩, ⟨.polynomial 51, [6, 69], ⟨79, true, (159069/1000000)⟩⟩, ⟨.polynomial 15, [35, 78], ⟨356, true, (62919/500000)⟩⟩, ⟨.polynomial 54, [6, 52], ⟨346, true, (22137/125000)⟩⟩]
def state30 : List Endpoint := [⟨346, true, (22137/125000)⟩, ⟨356, true, (62919/500000)⟩, ⟨79, true, (159069/1000000)⟩, ⟨59, true, (63457/500000)⟩, ⟨459, true, (2417/8000)⟩, ⟨389, true, (179383/500000)⟩, ⟨139, false, (506129/1000000)⟩, ⟨345, true, (339163/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 16, [38], ⟨134, false, (139273/200000)⟩⟩, ⟨.polynomial 17, [8], ⟨135, false, (660837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [88, 25, 114, 58, 50, 106, 101], ⟨368, true, (151973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [89, 26, 115, 59, 6, 13, 7], ⟨569, true, (97951/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [90, 27, 116, 60, 113, 104, 34], ⟨169, true, (94749/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 27, 113, 61, 36, 17, 38], ⟨146, true, (165657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [90, 28, 114, 62, 117, 53, 23], ⟨156, true, (87527/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [91, 29, 115, 63, 58, 53, 34], ⟨167, true, (4647/31250)⟩⟩]
def state31 : List Endpoint := [⟨167, true, (4647/31250)⟩, ⟨156, true, (87527/500000)⟩, ⟨146, true, (165657/1000000)⟩, ⟨169, true, (94749/1000000)⟩, ⟨569, true, (97951/500000)⟩, ⟨368, true, (151973/1000000)⟩, ⟨135, false, (660837/1000000)⟩, ⟨134, false, (139273/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨167, true, (4647/31250)⟩, ⟨156, true, (87527/500000)⟩, ⟨146, true, (165657/1000000)⟩, ⟨169, true, (94749/1000000)⟩, ⟨569, true, (97951/500000)⟩, ⟨368, true, (151973/1000000)⟩, ⟨135, false, (660837/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨346, true, (22137/125000)⟩, ⟨356, true, (62919/500000)⟩, ⟨79, true, (159069/1000000)⟩, ⟨59, true, (63457/500000)⟩, ⟨459, true, (2417/8000)⟩, ⟨389, true, (179383/500000)⟩, ⟨139, false, (506129/1000000)⟩, ⟨345, true, (339163/1000000)⟩, ⟨289, true, (21621/62500)⟩, ⟨249, true, (459867/1000000)⟩, ⟨124, true, (28961/62500)⟩, ⟨245, true, (337297/1000000)⟩, ⟨24, true, (196853/500000)⟩, ⟨269, true, (21039/200000)⟩, ⟨69, true, (49861/500000)⟩, ⟨158, true, (235189/1000000)⟩, ⟨47, true, (46749/500000)⟩, ⟨689, true, (7339/62500)⟩, ⟨258, true, (264737/1000000)⟩, ⟨168, true, (102469/1000000)⟩, ⟨268, true, (123317/1000000)⟩, ⟨246, true, (33721/200000)⟩, ⟨49, true, (17827/100000)⟩, ⟨56, true, (17781/125000)⟩, ⟨789, true, (16631/125000)⟩, ⟨579, true, (929/8000)⟩, ⟨347, true, (153163/1000000)⟩, ⟨14, true, (51069/500000)⟩, ⟨489, true, (16289/125000)⟩, ⟨358, true, (44029/200000)⟩, ⟨235, true, (51193/500000)⟩, ⟨145, true, (60727/200000)⟩, ⟨379, true, (196727/500000)⟩, ⟨359, true, (102469/250000)⟩, ⟨349, true, (113221/250000)⟩, ⟨237, true, (94641/1000000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 43, 44, 46, 47, 49, 50, 60, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [58, 5, 83, 88, 30, 42, 36], ⟨469, true, (97547/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [59, 6, 84, 89, 11, 41, 33], ⟨679, true, (181993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [59, 1, 23, 31, 93, 37, 86], ⟨16, true, (5881/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [59, 7, 24, 80, 46, 75, 43], ⟨367, true, (26107/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [59, 72, 76, 38, 84, 33, 81], ⟨267, true, (21043/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [60, 73, 77, 39, 12, 11], ⟨137, false, (143599/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 8, 77, 14, 98, 26, 97], ⟨26, true, (133159/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [14, 9, 78, 15, 48, 19, 71], ⟨569, true, (196309/1000000)⟩⟩]
def state32 : List Endpoint := [⟨569, true, (196309/1000000)⟩, ⟨26, true, (133159/1000000)⟩, ⟨137, false, (143599/250000)⟩, ⟨267, true, (21043/200000)⟩, ⟨367, true, (26107/200000)⟩, ⟨16, true, (5881/62500)⟩, ⟨679, true, (181993/1000000)⟩, ⟨469, true, (97547/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [62, 7, 77, 16, 89, 26, 83], ⟨126, true, (67019/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [62, 1, 78, 18, 64, 60], ⟨456, false, (488749/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [55, 8, 79, 6, 84, 76, 46], ⟨468, true, (50187/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [63, 36, 80, 16, 45, 77, 76], ⟨467, true, (51619/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [2, 75, 0, 80, 94, 50, 92], ⟨237, true, (47491/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [64, 46, 78, 81, 48, 99, 97], ⟨17, true, (23801/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [65, 47, 79, 82, 101, 45, 36], ⟨67, true, (103813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [66, 48, 80, 83, 34, 32], ⟨247, true, (15401/100000)⟩⟩]
def state33 : List Endpoint := [⟨247, true, (15401/100000)⟩, ⟨67, true, (103813/1000000)⟩, ⟨17, true, (23801/250000)⟩, ⟨237, true, (47491/500000)⟩, ⟨467, true, (51619/500000)⟩, ⟨468, true, (50187/500000)⟩, ⟨456, false, (488749/1000000)⟩, ⟨126, true, (67019/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [67, 49, 81, 84, 94, 42, 32], ⟨278, true, (35009/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [68, 50, 82, 85, 91, 54, 30], ⟨378, true, (168909/1000000)⟩⟩, ⟨.polynomial 76, [106, 105, 26], ⟨34, true, (45387/125000)⟩⟩, ⟨.polynomial 77, [107, 4, 15], ⟨37, true, (81837/250000)⟩⟩, ⟨.polynomial 20, [108, 103, 25], ⟨38, true, (337973/1000000)⟩⟩, ⟨.polynomial 56, [5, 97, 89], ⟨245, true, (34001/100000)⟩⟩, ⟨.polynomial 57, [51, 43, 21], ⟨249, true, (234447/500000)⟩⟩, ⟨.polynomial 22, [100, 14, 24], ⟨125, true, (100523/250000)⟩⟩]
def state34 : List Endpoint := [⟨125, true, (100523/250000)⟩, ⟨249, true, (234447/500000)⟩, ⟨245, true, (34001/100000)⟩, ⟨38, true, (337973/1000000)⟩, ⟨37, true, (81837/250000)⟩, ⟨34, true, (45387/125000)⟩, ⟨378, true, (168909/1000000)⟩, ⟨278, true, (35009/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 24, [15, 19, 24], ⟨127, true, (387957/1000000)⟩⟩, ⟨.polynomial 58, [16, 53, 52], ⟨128, true, (22489/62500)⟩⟩, ⟨.polynomial 67, [34, 97, 28], ⟨134, true, (435753/1000000)⟩⟩, ⟨.polynomial 26, [35, 96, 26], ⟨349, true, (46519/100000)⟩⟩, ⟨.polynomial 27, [37, 97, 20], ⟨359, true, (415147/1000000)⟩⟩, ⟨.polynomial 68, [100, 25, 29], ⟨137, true, (372239/1000000)⟩⟩, ⟨.polynomial 28, [101, 35, 57], ⟨138, true, (173721/500000)⟩⟩, ⟨.polynomial 29, [27, 100, 29], ⟨379, true, (50691/125000)⟩⟩]
def state35 : List Endpoint := [⟨379, true, (50691/125000)⟩, ⟨138, true, (173721/500000)⟩, ⟨137, true, (372239/1000000)⟩, ⟨359, true, (415147/1000000)⟩, ⟨349, true, (46519/100000)⟩, ⟨134, true, (435753/1000000)⟩, ⟨128, true, (22489/62500)⟩, ⟨127, true, (387957/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨379, true, (50691/125000)⟩, ⟨138, true, (173721/500000)⟩, ⟨137, true, (372239/1000000)⟩, ⟨359, true, (415147/1000000)⟩, ⟨349, true, (46519/100000)⟩, ⟨134, true, (435753/1000000)⟩, ⟨128, true, (22489/62500)⟩, ⟨127, true, (387957/1000000)⟩, ⟨125, true, (100523/250000)⟩, ⟨249, true, (234447/500000)⟩, ⟨245, true, (34001/100000)⟩, ⟨38, true, (337973/1000000)⟩, ⟨37, true, (81837/250000)⟩, ⟨34, true, (45387/125000)⟩, ⟨378, true, (168909/1000000)⟩, ⟨278, true, (35009/200000)⟩, ⟨17, true, (23801/250000)⟩, ⟨237, true, (47491/500000)⟩, ⟨467, true, (51619/500000)⟩, ⟨468, true, (50187/500000)⟩, ⟨456, false, (488749/1000000)⟩, ⟨126, true, (67019/500000)⟩, ⟨569, true, (196309/1000000)⟩, ⟨26, true, (133159/1000000)⟩, ⟨137, false, (143599/250000)⟩, ⟨267, true, (21043/200000)⟩, ⟨367, true, (26107/200000)⟩, ⟨16, true, (5881/62500)⟩, ⟨679, true, (181993/1000000)⟩, ⟨469, true, (97547/500000)⟩, ⟨146, true, (165657/1000000)⟩, ⟨169, true, (94749/1000000)⟩, ⟨368, true, (151973/1000000)⟩, ⟨135, false, (660837/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨59, true, (63457/500000)⟩, ⟨139, false, (506129/1000000)⟩, ⟨345, true, (339163/1000000)⟩, ⟨158, true, (235189/1000000)⟩, ⟨47, true, (46749/500000)⟩, ⟨358, true, (44029/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 37, 38, 39, 43, 46, 47, 55, 56, 69, 71, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 31, [65, 18, 60], ⟨456, true, (144619/500000)⟩⟩, ⟨.polynomial 59, [90, 41, 88, 77, 56], ⟨235, true, (20829/200000)⟩⟩, ⟨.polynomial 78, [88, 2, 14, 69, 26], ⟨39, true, (118659/1000000)⟩⟩, ⟨.polynomial 33, [40, 4, 74, 73, 37], ⟨358, true, (112951/500000)⟩⟩, ⟨.polynomial 79, [17, 67, 43, 75, 52], ⟨48, true, (27249/250000)⟩⟩, ⟨.polynomial 60, [15, 67, 14, 70, 54], ⟨247, true, (78139/500000)⟩⟩, ⟨.polynomial 3, [11, 69, 77, 70, 54], ⟨148, true, (63111/500000)⟩⟩, ⟨.polynomial 34, [78, 69, 11, 70, 55], ⟨489, true, (133249/1000000)⟩⟩]
def state36 : List Endpoint := [⟨489, true, (133249/1000000)⟩, ⟨148, true, (63111/500000)⟩, ⟨247, true, (78139/500000)⟩, ⟨48, true, (27249/250000)⟩, ⟨358, true, (112951/500000)⟩, ⟨39, true, (118659/1000000)⟩, ⟨235, true, (20829/200000)⟩, ⟨456, true, (144619/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 36, [94, 49, 91, 13, 41], ⟨14, true, (52027/500000)⟩⟩, ⟨.polynomial 80, [95, 70, 90, 79, 45], ⟨15, true, (47537/500000)⟩⟩, ⟨.polynomial 38, [15, 71, 77, 51, 43], ⟨149, true, (52027/500000)⟩⟩, ⟨.polynomial 7, [80, 73, 11, 76, 58], ⟨347, true, (39241/250000)⟩⟩, ⟨.polynomial 7, [81, 74, 12, 77, 60], ⟨579, true, (119007/1000000)⟩⟩, ⟨.polynomial 70, [15, 76, 27, 77, 61], ⟨178, true, (129181/1000000)⟩⟩, ⟨.polynomial 39, [28, 76, 14, 77, 62], ⟨789, true, (17141/125000)⟩⟩, ⟨.polynomial 8, [52, 42, 56, 100, 85, 99, 49], ⟨56, true, (143061/1000000)⟩⟩]
def state37 : List Endpoint := [⟨56, true, (143061/1000000)⟩, ⟨789, true, (17141/125000)⟩, ⟨178, true, (129181/1000000)⟩, ⟨579, true, (119007/1000000)⟩, ⟨347, true, (39241/250000)⟩, ⟨149, true, (52027/500000)⟩, ⟨15, true, (47537/500000)⟩, ⟨14, true, (52027/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 71, [53, 97, 57, 13, 21, 51, 49], ⟨49, true, (185937/1000000)⟩⟩, ⟨.polynomial 9, [54, 38, 58, 94, 22, 91, 50], ⟨246, true, (172847/1000000)⟩⟩, ⟨.polynomial 40, [56, 95, 19, 92, 14, 39, 51], ⟨268, true, (127813/1000000)⟩⟩, ⟨.polynomial 61, [46, 34, 99, 26, 101, 44, 64], ⟨168, true, (20883/200000)⟩⟩, ⟨.polynomial 62, [57, 26, 61, 96, 90, 95, 54], ⟨258, true, (272483/1000000)⟩⟩, ⟨.polynomial 41, [1, 21, 80, 47, 52, 35, 45], ⟨689, true, (61357/500000)⟩⟩, ⟨.polynomial 81, [41, 19, 102, 26, 17, 88, 72], ⟨46, true, (94651/1000000)⟩⟩, ⟨.polynomial 72, [110, 87, 13, 11, 109, 88, 56], ⟨47, true, (47699/500000)⟩⟩]
def state38 : List Endpoint := [⟨47, true, (47699/500000)⟩, ⟨46, true, (94651/1000000)⟩, ⟨689, true, (61357/500000)⟩, ⟨258, true, (272483/1000000)⟩, ⟨168, true, (20883/200000)⟩, ⟨268, true, (127813/1000000)⟩, ⟨246, true, (172847/1000000)⟩, ⟨49, true, (185937/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 73, [94, 87, 25, 89, 20, 88, 72], ⟨158, true, (238183/1000000)⟩⟩, ⟨.polynomial 74, [112, 56, 15, 91, 111, 47, 58], ⟨69, true, (50929/500000)⟩⟩, ⟨.polynomial 64, [104, 54, 33, 92, 43, 57, 50], ⟨269, true, (107947/1000000)⟩⟩, ⟨.polynomial 42, [50, 4, 9], ⟨24, true, (400657/1000000)⟩⟩, ⟨.polynomial 43, [22, 101, 93], ⟨245, true, (171139/500000)⟩⟩, ⟨.polynomial 44, [11, 50, 59], ⟨124, true, (236271/500000)⟩⟩, ⟨.polynomial 45, [12, 3, 59], ⟨249, true, (29743/62500)⟩⟩, ⟨.polynomial 65, [105, 4, 53], ⟨259, true, (49657/125000)⟩⟩]
def state39 : List Endpoint := [⟨259, true, (49657/125000)⟩, ⟨249, true, (29743/62500)⟩, ⟨124, true, (236271/500000)⟩, ⟨245, true, (171139/500000)⟩, ⟨24, true, (400657/1000000)⟩, ⟨269, true, (107947/1000000)⟩, ⟨69, true, (50929/500000)⟩, ⟨158, true, (238183/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨259, true, (49657/125000)⟩, ⟨249, true, (29743/62500)⟩, ⟨124, true, (236271/500000)⟩, ⟨245, true, (171139/500000)⟩, ⟨24, true, (400657/1000000)⟩, ⟨269, true, (107947/1000000)⟩, ⟨69, true, (50929/500000)⟩, ⟨158, true, (238183/1000000)⟩, ⟨47, true, (47699/500000)⟩, ⟨46, true, (94651/1000000)⟩, ⟨689, true, (61357/500000)⟩, ⟨258, true, (272483/1000000)⟩, ⟨168, true, (20883/200000)⟩, ⟨268, true, (127813/1000000)⟩, ⟨246, true, (172847/1000000)⟩, ⟨49, true, (185937/1000000)⟩, ⟨56, true, (143061/1000000)⟩, ⟨789, true, (17141/125000)⟩, ⟨178, true, (129181/1000000)⟩, ⟨579, true, (119007/1000000)⟩, ⟨347, true, (39241/250000)⟩, ⟨149, true, (52027/500000)⟩, ⟨15, true, (47537/500000)⟩, ⟨14, true, (52027/500000)⟩, ⟨489, true, (133249/1000000)⟩, ⟨148, true, (63111/500000)⟩, ⟨358, true, (112951/500000)⟩, ⟨235, true, (20829/200000)⟩, ⟨456, true, (144619/500000)⟩, ⟨379, true, (50691/125000)⟩, ⟨359, true, (415147/1000000)⟩, ⟨349, true, (46519/100000)⟩, ⟨127, true, (387957/1000000)⟩, ⟨125, true, (100523/250000)⟩, ⟨38, true, (337973/1000000)⟩, ⟨17, true, (23801/250000)⟩, ⟨237, true, (47491/500000)⟩, ⟨456, false, (488749/1000000)⟩, ⟨26, true, (133159/1000000)⟩, ⟨267, true, (21043/200000)⟩, ⟨679, true, (181993/1000000)⟩, ⟨368, true, (151973/1000000)⟩, ⟨135, false, (660837/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 31, 32, 35, 36, 39, 40, 43, 48, 49, 52, 55, 57, 60, 64, 65, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 117, 119, 120, 121] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 66, [39, 5, 40], ⟨279, true, (79031/200000)⟩⟩, ⟨.polynomial 46, [14, 6, 11], ⟨289, true, (179237/500000)⟩⟩, ⟨.polynomial 12, [22, 74, 70], ⟨345, true, (85741/250000)⟩⟩, ⟨.polynomial 75, [45, 33, 52], ⟨139, false, (49469/100000)⟩⟩, ⟨.polynomial 47, [45, 73, 14], ⟨389, true, (367687/1000000)⟩⟩, ⟨.polynomial 48, [73, 70, 24], ⟨459, true, (305007/1000000)⟩⟩, ⟨.polynomial 50, [6, 66], ⟨59, true, (4041/31250)⟩⟩, ⟨.polynomial 51, [6, 55], ⟨79, true, (164551/1000000)⟩⟩]
def state40 : List Endpoint := [⟨79, true, (164551/1000000)⟩, ⟨59, true, (4041/31250)⟩, ⟨459, true, (305007/1000000)⟩, ⟨389, true, (367687/1000000)⟩, ⟨139, false, (49469/100000)⟩, ⟨345, true, (85741/250000)⟩, ⟨289, true, (179237/500000)⟩, ⟨279, true, (79031/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 15, [36, 64], ⟨356, true, (253/2000)⟩⟩, ⟨.polynomial 54, [6, 46], ⟨346, true, (179109/1000000)⟩⟩, ⟨.polynomial 82, [32], ⟨13, true, (47537/500000)⟩⟩, ⟨.polynomial 17, [8], ⟨135, false, (164259/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 26, 21, 50, 46, 91, 86], ⟨368, true, (77183/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [74, 27, 22, 51, 6, 13, 7], ⟨569, true, (199973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [75, 28, 23, 52, 98, 89, 35], ⟨169, true, (95133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 28, 98, 53, 38, 17, 40], ⟨146, true, (168721/1000000)⟩⟩]
def state41 : List Endpoint := [⟨146, true, (168721/1000000)⟩, ⟨169, true, (95133/1000000)⟩, ⟨569, true, (199973/1000000)⟩, ⟨368, true, (77183/500000)⟩, ⟨135, false, (164259/250000)⟩, ⟨13, true, (47537/500000)⟩, ⟨346, true, (179109/1000000)⟩, ⟨356, true, (253/2000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,1, false⟩, [75, 29, 99, 54, 38, 49, 23], ⟨156, true, (44447/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [76, 30, 100, 55, 52, 49, 35], ⟨167, true, (75183/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [76, 5, 101, 104, 33, 49, 42], ⟨469, true, (201013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [77, 6, 102, 105, 11, 48, 36], ⟨679, true, (187849/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [77, 6, 25, 97, 56, 92, 49], ⟨367, true, (66063/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [77, 89, 93, 41, 101, 35, 98], ⟨267, true, (105901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [78, 90, 94, 42, 65, 10], ⟨137, false, (917/1600)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [66, 7, 94, 13, 112, 27, 111], ⟨26, true, (134087/1000000)⟩⟩]
def state42 : List Endpoint := [⟨26, true, (134087/1000000)⟩, ⟨137, false, (917/1600)⟩, ⟨267, true, (105901/1000000)⟩, ⟨367, true, (66063/500000)⟩, ⟨679, true, (187849/1000000)⟩, ⟨469, true, (201013/1000000)⟩, ⟨167, true, (75183/500000)⟩, ⟨156, true, (44447/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [79, 5, 93, 14, 13, 47, 108], ⟨16, true, (94721/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [80, 6, 94, 15, 106, 27, 100], ⟨126, true, (67527/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [80, 12, 95, 17, 82, 78], ⟨456, false, (244333/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [73, 7, 96, 6, 101, 93, 51], ⟨468, true, (101051/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [81, 38, 97, 15, 48, 94, 93], ⟨467, true, (167/1600)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 92, 0, 97, 52, 51, 4], ⟨17, true, (24143/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [3, 93, 1, 98, 112, 57, 110], ⟨237, true, (4769/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [83, 50, 96, 99, 40, 47, 37], ⟨67, true, (26349/250000)⟩⟩]
def state43 : List Endpoint := [⟨67, true, (26349/250000)⟩, ⟨237, true, (4769/50000)⟩, ⟨17, true, (24143/250000)⟩, ⟨467, true, (167/1600)⟩, ⟨468, true, (101051/1000000)⟩, ⟨456, false, (244333/500000)⟩, ⟨126, true, (67527/500000)⟩, ⟨16, true, (94721/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨67, true, (26349/250000)⟩, ⟨237, true, (4769/50000)⟩, ⟨17, true, (24143/250000)⟩, ⟨467, true, (167/1600)⟩, ⟨468, true, (101051/1000000)⟩, ⟨456, false, (244333/500000)⟩, ⟨126, true, (67527/500000)⟩, ⟨16, true, (94721/1000000)⟩, ⟨26, true, (134087/1000000)⟩, ⟨137, false, (917/1600)⟩, ⟨267, true, (105901/1000000)⟩, ⟨367, true, (66063/500000)⟩, ⟨679, true, (187849/1000000)⟩, ⟨469, true, (201013/1000000)⟩, ⟨167, true, (75183/500000)⟩, ⟨156, true, (44447/250000)⟩, ⟨146, true, (168721/1000000)⟩, ⟨169, true, (95133/1000000)⟩, ⟨569, true, (199973/1000000)⟩, ⟨368, true, (77183/500000)⟩, ⟨135, false, (164259/250000)⟩, ⟨13, true, (47537/500000)⟩, ⟨346, true, (179109/1000000)⟩, ⟨356, true, (253/2000)⟩, ⟨59, true, (4041/31250)⟩, ⟨389, true, (367687/1000000)⟩, ⟨139, false, (49469/100000)⟩, ⟨345, true, (85741/250000)⟩, ⟨289, true, (179237/500000)⟩, ⟨249, true, (29743/62500)⟩, ⟨245, true, (171139/500000)⟩, ⟨269, true, (107947/1000000)⟩, ⟨158, true, (238183/1000000)⟩, ⟨47, true, (47699/500000)⟩, ⟨46, true, (94651/1000000)⟩, ⟨258, true, (272483/1000000)⟩, ⟨168, true, (20883/200000)⟩, ⟨268, true, (127813/1000000)⟩, ⟨246, true, (172847/1000000)⟩, ⟨579, true, (119007/1000000)⟩, ⟨15, true, (47537/500000)⟩, ⟨358, true, (112951/500000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 33, 35, 37, 39, 40, 41, 43, 44, 45, 46, 51, 54, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [51, 39, 64, 67, 30, 29], ⟨247, true, (158067/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [52, 40, 65, 68, 78, 36, 29], ⟨278, true, (44741/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [53, 41, 66, 69, 75, 43, 27], ⟨378, true, (34349/200000)⟩⟩, ⟨.polynomial 76, [88, 37, 25], ⟨34, true, (9169/25000)⟩⟩, ⟨.polynomial 77, [89, 4, 15], ⟨37, true, (165261/500000)⟩⟩, ⟨.polynomial 20, [90, 87, 24], ⟨38, true, (170183/500000)⟩⟩, ⟨.polynomial 56, [5, 81, 73], ⟨245, true, (344067/1000000)⟩⟩, ⟨.polynomial 57, [45, 38, 20], ⟨249, true, (481807/1000000)⟩⟩]
def state44 : List Endpoint := [⟨249, true, (481807/1000000)⟩, ⟨245, true, (344067/1000000)⟩, ⟨38, true, (170183/500000)⟩, ⟨37, true, (165261/500000)⟩, ⟨34, true, (9169/25000)⟩, ⟨378, true, (34349/200000)⟩, ⟨278, true, (44741/250000)⟩, ⟨247, true, (158067/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 22, [84, 14, 23], ⟨125, true, (202921/500000)⟩⟩, ⟨.polynomial 24, [15, 19, 23], ⟨127, true, (391321/1000000)⟩⟩, ⟨.polynomial 58, [16, 47, 46], ⟨128, true, (183641/500000)⟩⟩, ⟨.polynomial 67, [33, 81, 27], ⟨134, true, (44083/100000)⟩⟩, ⟨.polynomial 26, [34, 80, 25], ⟨349, true, (236561/500000)⟩⟩, ⟨.polynomial 27, [36, 81, 31], ⟨359, true, (419473/1000000)⟩⟩, ⟨.polynomial 68, [84, 25, 28], ⟨137, true, (93873/250000)⟩⟩, ⟨.polynomial 28, [85, 34, 51], ⟨138, true, (351781/1000000)⟩⟩]
def state45 : List Endpoint := [⟨138, true, (351781/1000000)⟩, ⟨137, true, (93873/250000)⟩, ⟨359, true, (419473/1000000)⟩, ⟨349, true, (236561/500000)⟩, ⟨134, true, (44083/100000)⟩, ⟨128, true, (183641/500000)⟩, ⟨127, true, (391321/1000000)⟩, ⟨125, true, (202921/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 29, [27, 84, 28], ⟨379, true, (16519/40000)⟩⟩, ⟨.polynomial 31, [84, 20, 79], ⟨456, true, (2323/8000)⟩⟩, ⟨.polynomial 59, [106, 59, 104, 96, 75], ⟨235, true, (4203/40000)⟩⟩, ⟨.polynomial 78, [40, 2, 14, 88, 28], ⟨39, true, (6107/50000)⟩⟩, ⟨.polynomial 33, [47, 4, 93, 92, 62], ⟨358, true, (45987/200000)⟩⟩, ⟨.polynomial 79, [17, 86, 54, 94, 71], ⟨48, true, (4413/40000)⟩⟩, ⟨.polynomial 60, [15, 86, 14, 89, 73], ⟨247, true, (39889/250000)⟩⟩, ⟨.polynomial 3, [11, 88, 96, 89, 73], ⟨148, true, (63717/500000)⟩⟩]
def state46 : List Endpoint := [⟨148, true, (63717/500000)⟩, ⟨247, true, (39889/250000)⟩, ⟨48, true, (4413/40000)⟩, ⟨358, true, (45987/200000)⟩, ⟨39, true, (6107/50000)⟩, ⟨235, true, (4203/40000)⟩, ⟨456, true, (2323/8000)⟩, ⟨379, true, (16519/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 34, [97, 88, 11, 89, 74], ⟨489, true, (135143/1000000)⟩⟩, ⟨.polynomial 36, [46, 68, 65, 13, 45], ⟨14, true, (4309/40000)⟩⟩, ⟨.polynomial 80, [47, 89, 109, 98, 52], ⟨15, true, (48831/500000)⟩⟩, ⟨.polynomial 38, [15, 90, 96, 70, 47], ⟨149, true, (843/8000)⟩⟩, ⟨.polynomial 7, [99, 92, 11, 95, 77], ⟨347, true, (159309/1000000)⟩⟩, ⟨.polynomial 7, [100, 93, 12, 96, 79], ⟨579, true, (24157/200000)⟩⟩, ⟨.polynomial 70, [15, 95, 27, 96, 80], ⟨178, true, (65317/500000)⟩⟩, ⟨.polynomial 39, [28, 95, 14, 96, 81], ⟨789, true, (69791/500000)⟩⟩]
def state47 : List Endpoint := [⟨789, true, (69791/500000)⟩, ⟨178, true, (65317/500000)⟩, ⟨579, true, (24157/200000)⟩, ⟨347, true, (159309/1000000)⟩, ⟨149, true, (843/8000)⟩, ⟨15, true, (48831/500000)⟩, ⟨14, true, (4309/40000)⟩, ⟨489, true, (135143/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 8, [59, 39, 75, 117, 104, 66, 74], ⟨56, true, (18111/125000)⟩⟩, ⟨.polynomial 71, [60, 116, 76, 13, 21, 57, 53], ⟨49, true, (191749/1000000)⟩⟩, ⟨.polynomial 9, [61, 40, 77, 113, 22, 110, 54], ⟨246, true, (175871/1000000)⟩⟩, ⟨.polynomial 40, [67, 114, 19, 111, 14, 41, 55], ⟨268, true, (130769/1000000)⟩⟩, ⟨.polynomial 61, [43, 34, 118, 26, 120, 46, 83], ⟨168, true, (105851/1000000)⟩⟩, ⟨.polynomial 62, [64, 26, 80, 115, 109, 114, 79], ⟨258, true, (6953/25000)⟩⟩, ⟨.polynomial 41, [1, 21, 99, 49, 55, 35, 47], ⟨689, true, (6311/50000)⟩⟩, ⟨.polynomial 81, [43, 19, 121, 26, 17, 107, 91], ⟨46, true, (48263/500000)⟩⟩]
def state48 : List Endpoint := [⟨46, true, (48263/500000)⟩, ⟨689, true, (6311/50000)⟩, ⟨258, true, (6953/25000)⟩, ⟨168, true, (105851/1000000)⟩, ⟨268, true, (130769/1000000)⟩, ⟨246, true, (175871/1000000)⟩, ⟨49, true, (191749/1000000)⟩, ⟨56, true, (18111/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨46, true, (48263/500000)⟩, ⟨689, true, (6311/50000)⟩, ⟨258, true, (6953/25000)⟩, ⟨168, true, (105851/1000000)⟩, ⟨268, true, (130769/1000000)⟩, ⟨246, true, (175871/1000000)⟩, ⟨49, true, (191749/1000000)⟩, ⟨56, true, (18111/125000)⟩, ⟨789, true, (69791/500000)⟩, ⟨178, true, (65317/500000)⟩, ⟨579, true, (24157/200000)⟩, ⟨347, true, (159309/1000000)⟩, ⟨149, true, (843/8000)⟩, ⟨15, true, (48831/500000)⟩, ⟨14, true, (4309/40000)⟩, ⟨489, true, (135143/1000000)⟩, ⟨148, true, (63717/500000)⟩, ⟨247, true, (39889/250000)⟩, ⟨358, true, (45987/200000)⟩, ⟨235, true, (4203/40000)⟩, ⟨456, true, (2323/8000)⟩, ⟨379, true, (16519/40000)⟩, ⟨138, true, (351781/1000000)⟩, ⟨359, true, (419473/1000000)⟩, ⟨349, true, (236561/500000)⟩, ⟨127, true, (391321/1000000)⟩, ⟨125, true, (202921/500000)⟩, ⟨38, true, (170183/500000)⟩, ⟨237, true, (4769/50000)⟩, ⟨17, true, (24143/250000)⟩, ⟨456, false, (244333/500000)⟩, ⟨126, true, (67527/500000)⟩, ⟨26, true, (134087/1000000)⟩, ⟨137, false, (917/1600)⟩, ⟨267, true, (105901/1000000)⟩, ⟨679, true, (187849/1000000)⟩, ⟨469, true, (201013/1000000)⟩, ⟨146, true, (168721/1000000)⟩, ⟨169, true, (95133/1000000)⟩, ⟨569, true, (199973/1000000)⟩, ⟨368, true, (77183/500000)⟩, ⟨135, false, (164259/250000)⟩, ⟨13, true, (47537/500000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 26, 27, 30, 31, 34, 41, 42, 45, 46, 48, 49, 50, 52, 53, 56, 57, 58, 59, 60, 61, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 72, [87, 67, 13, 11, 42, 68, 41], ⟨47, true, (97211/1000000)⟩⟩, ⟨.polynomial 73, [74, 67, 23, 69, 19, 68, 52], ⟨158, true, (240181/1000000)⟩⟩, ⟨.polynomial 74, [89, 40, 15, 71, 44, 41, 43], ⟨69, true, (104211/1000000)⟩⟩, ⟨.polynomial 64, [84, 38, 28, 72, 31, 41, 36], ⟨269, true, (109813/1000000)⟩⟩, ⟨.polynomial 42, [36, 4, 9], ⟨24, true, (101621/250000)⟩⟩, ⟨.polynomial 43, [22, 81, 73], ⟨245, true, (86389/250000)⟩⟩, ⟨.polynomial 44, [11, 37, 43], ⟨124, true, (239823/500000)⟩⟩, ⟨.polynomial 45, [12, 3, 43], ⟨249, true, (486697/1000000)⟩⟩]
def state49 : List Endpoint := [⟨249, true, (486697/1000000)⟩, ⟨124, true, (239823/500000)⟩, ⟨245, true, (86389/250000)⟩, ⟨24, true, (101621/250000)⟩, ⟨269, true, (109813/1000000)⟩, ⟨69, true, (104211/1000000)⟩, ⟨158, true, (240181/1000000)⟩, ⟨47, true, (97211/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 65, [85, 4, 47], ⟨259, true, (201393/500000)⟩⟩, ⟨.polynomial 66, [43, 5, 44], ⟨279, true, (403563/1000000)⟩⟩, ⟨.polynomial 46, [14, 6, 11], ⟨289, true, (183401/500000)⟩⟩, ⟨.polynomial 12, [22, 83, 79], ⟨345, true, (345309/1000000)⟩⟩, ⟨.polynomial 75, [53, 35, 61], ⟨139, false, (486563/1000000)⟩⟩, ⟨.polynomial 47, [53, 82, 14], ⟨389, true, (186793/500000)⟩⟩, ⟨.polynomial 48, [82, 79, 24], ⟨459, true, (61357/200000)⟩⟩, ⟨.polynomial 50, [6, 75], ⟨59, true, (16389/125000)⟩⟩]
def state50 : List Endpoint := [⟨59, true, (16389/125000)⟩, ⟨459, true, (61357/200000)⟩, ⟨389, true, (186793/500000)⟩, ⟨139, false, (486563/1000000)⟩, ⟨345, true, (345309/1000000)⟩, ⟨289, true, (183401/500000)⟩, ⟨279, true, (403563/1000000)⟩, ⟨259, true, (201393/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 51, [6, 64], ⟨79, true, (42013/250000)⟩⟩, ⟨.polynomial 15, [37, 73], ⟨356, true, (63499/500000)⟩⟩, ⟨.polynomial 54, [6, 48], ⟨346, true, (90181/500000)⟩⟩, ⟨.polynomial 82, [32], ⟨13, true, (48831/500000)⟩⟩, ⟨.polynomial 17, [8], ⟨135, false, (654691/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 26, 21, 53, 48, 100, 95], ⟨368, true, (3121/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [83, 27, 22, 54, 35, 48, 66], ⟨156, true, (113/625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [84, 28, 23, 55, 7, 14, 8], ⟨569, true, (40651/200000)⟩⟩]
def state51 : List Endpoint := [⟨569, true, (40651/200000)⟩, ⟨156, true, (113/625)⟩, ⟨368, true, (3121/20000)⟩, ⟨135, false, (654691/1000000)⟩, ⟨13, true, (48831/500000)⟩, ⟨346, true, (90181/500000)⟩, ⟨356, true, (63499/500000)⟩, ⟨79, true, (42013/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [85, 29, 24, 56, 108, 99, 36], ⟨169, true, (23851/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 29, 108, 57, 39, 18, 41], ⟨146, true, (172409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 30, 109, 58, 55, 51, 35], ⟨167, true, (152131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [85, 5, 110, 113, 33, 51, 42], ⟨469, true, (205099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [86, 6, 111, 114, 11, 49, 36], ⟨679, true, (95737/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [86, 5, 25, 106, 57, 101, 50], ⟨367, true, (133161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [86, 98, 102, 41, 10, 44, 43], ⟨17, true, (99287/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [87, 99, 103, 42, 111, 36, 108], ⟨267, true, (106389/1000000)⟩⟩]
def state52 : List Endpoint := [⟨267, true, (106389/1000000)⟩, ⟨17, true, (99287/1000000)⟩, ⟨367, true, (133161/1000000)⟩, ⟨679, true, (95737/500000)⟩, ⟨469, true, (205099/1000000)⟩, ⟨167, true, (152131/1000000)⟩, ⟨146, true, (172409/1000000)⟩, ⟨169, true, (23851/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨267, true, (106389/1000000)⟩, ⟨17, true, (99287/1000000)⟩, ⟨367, true, (133161/1000000)⟩, ⟨679, true, (95737/500000)⟩, ⟨469, true, (205099/1000000)⟩, ⟨167, true, (152131/1000000)⟩, ⟨146, true, (172409/1000000)⟩, ⟨169, true, (23851/250000)⟩, ⟨569, true, (40651/200000)⟩, ⟨156, true, (113/625)⟩, ⟨368, true, (3121/20000)⟩, ⟨135, false, (654691/1000000)⟩, ⟨13, true, (48831/500000)⟩, ⟨346, true, (90181/500000)⟩, ⟨356, true, (63499/500000)⟩, ⟨59, true, (16389/125000)⟩, ⟨389, true, (186793/500000)⟩, ⟨139, false, (486563/1000000)⟩, ⟨345, true, (345309/1000000)⟩, ⟨289, true, (183401/500000)⟩, ⟨249, true, (486697/1000000)⟩, ⟨124, true, (239823/500000)⟩, ⟨245, true, (86389/250000)⟩, ⟨24, true, (101621/250000)⟩, ⟨269, true, (109813/1000000)⟩, ⟨69, true, (104211/1000000)⟩, ⟨158, true, (240181/1000000)⟩, ⟨47, true, (97211/1000000)⟩, ⟨46, true, (48263/500000)⟩, ⟨689, true, (6311/50000)⟩, ⟨258, true, (6953/25000)⟩, ⟨168, true, (105851/1000000)⟩, ⟨268, true, (130769/1000000)⟩, ⟨246, true, (175871/1000000)⟩, ⟨56, true, (18111/125000)⟩, ⟨579, true, (24157/200000)⟩, ⟨347, true, (159309/1000000)⟩, ⟨15, true, (48831/500000)⟩, ⟨14, true, (4309/40000)⟩, ⟨489, true, (135143/1000000)⟩, ⟨358, true, (45987/200000)⟩, ⟨235, true, (4203/40000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 42, 43, 45, 46, 47, 50, 51, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [55, 67, 71, 36, 42, 11], ⟨137, false, (114463/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [43, 7, 71, 14, 89, 24, 88], ⟨26, true, (26973/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [56, 6, 70, 15, 14, 40, 85], ⟨16, true, (9577/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [57, 7, 71, 16, 83, 24, 77], ⟨126, true, (135841/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [57, 12, 72, 18, 59, 55], ⟨456, false, (122151/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [50, 8, 73, 7, 78, 70, 44], ⟨468, true, (12687/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [58, 35, 74, 16, 42, 71, 70], ⟨467, true, (105129/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [2, 69, 0, 74, 88, 48, 86], ⟨237, true, (47799/500000)⟩⟩]
def state53 : List Endpoint := [⟨237, true, (47799/500000)⟩, ⟨467, true, (105129/1000000)⟩, ⟨468, true, (12687/125000)⟩, ⟨456, false, (122151/250000)⟩, ⟨126, true, (135841/1000000)⟩, ⟨16, true, (9577/100000)⟩, ⟨26, true, (26973/200000)⟩, ⟨137, false, (114463/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [59, 43, 72, 75, 36, 42, 33], ⟨67, true, (53677/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [60, 44, 73, 76, 31, 29], ⟨247, true, (160789/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [61, 45, 74, 77, 87, 40, 29], ⟨278, true, (90831/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [62, 46, 75, 78, 84, 51, 27], ⟨378, true, (5427/31250)⟩⟩, ⟨.polynomial 83, [10, 3, 12], ⟨27, true, (5447/15625)⟩⟩, ⟨.polynomial 76, [98, 41, 26], ⟨34, true, (11559/31250)⟩⟩, ⟨.polynomial 77, [99, 5, 16], ⟨37, true, (66703/200000)⟩⟩, ⟨.polynomial 20, [100, 97, 25], ⟨38, true, (6841/20000)⟩⟩]
def state54 : List Endpoint := [⟨38, true, (6841/20000)⟩, ⟨37, true, (66703/200000)⟩, ⟨34, true, (11559/31250)⟩, ⟨27, true, (5447/15625)⟩, ⟨378, true, (5427/31250)⟩, ⟨278, true, (90831/500000)⟩, ⟨247, true, (160789/1000000)⟩, ⟨67, true, (53677/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 56, [6, 91, 83], ⟨245, true, (346789/1000000)⟩⟩, ⟨.polynomial 57, [50, 41, 21], ⟨249, true, (490783/1000000)⟩⟩, ⟨.polynomial 22, [94, 14, 27], ⟨125, true, (409641/1000000)⟩⟩, ⟨.polynomial 24, [15, 19, 24], ⟨127, true, (394361/1000000)⟩⟩, ⟨.polynomial 58, [16, 52, 51], ⟨128, true, (372461/1000000)⟩⟩, ⟨.polynomial 67, [34, 91, 27], ⟨134, true, (445771/1000000)⟩⟩, ⟨.polynomial 26, [35, 90, 26], ⟨349, true, (478461/1000000)⟩⟩, ⟨.polynomial 27, [37, 91, 31], ⟨359, true, (423253/1000000)⟩⟩]
def state55 : List Endpoint := [⟨359, true, (423253/1000000)⟩, ⟨349, true, (478461/1000000)⟩, ⟨134, true, (445771/1000000)⟩, ⟨128, true, (372461/1000000)⟩, ⟨127, true, (394361/1000000)⟩, ⟨125, true, (409641/1000000)⟩, ⟨249, true, (490783/1000000)⟩, ⟨245, true, (346789/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 68, [94, 26, 29], ⟨137, true, (94573/250000)⟩⟩, ⟨.polynomial 28, [95, 35, 56], ⟨138, true, (354901/1000000)⟩⟩, ⟨.polynomial 29, [28, 94, 29], ⟨379, true, (83527/200000)⟩⟩, ⟨.polynomial 31, [94, 20, 89], ⟨456, true, (291129/1000000)⟩⟩, ⟨.polynomial 59, [116, 68, 114, 106, 85], ⟨235, true, (105727/1000000)⟩⟩, ⟨.polynomial 78, [41, 2, 14, 98, 28], ⟨39, true, (62731/500000)⟩⟩, ⟨.polynomial 33, [48, 4, 103, 102, 72], ⟨358, true, (232667/1000000)⟩⟩, ⟨.polynomial 79, [17, 96, 58, 104, 81], ⟨48, true, (6969/62500)⟩⟩]
def state56 : List Endpoint := [⟨48, true, (6969/62500)⟩, ⟨358, true, (232667/1000000)⟩, ⟨39, true, (62731/500000)⟩, ⟨235, true, (105727/1000000)⟩, ⟨456, true, (291129/1000000)⟩, ⟨379, true, (83527/200000)⟩, ⟨138, true, (354901/1000000)⟩, ⟨137, true, (94573/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 60, [15, 96, 14, 99, 83], ⟨247, true, (20227/125000)⟩⟩, ⟨.polynomial 3, [11, 98, 106, 99, 83], ⟨148, true, (64307/500000)⟩⟩, ⟨.polynomial 34, [107, 98, 11, 99, 84], ⟨489, true, (136417/1000000)⟩⟩, ⟨.polynomial 36, [47, 78, 72, 13, 46], ⟨14, true, (11179/100000)⟩⟩, ⟨.polynomial 80, [48, 99, 119, 108, 53], ⟨15, true, (24947/250000)⟩⟩, ⟨.polynomial 38, [15, 100, 106, 80, 48], ⟨149, true, (53227/500000)⟩⟩, ⟨.polynomial 7, [109, 102, 11, 105, 87], ⟨347, true, (20097/125000)⟩⟩, ⟨.polynomial 7, [110, 103, 12, 106, 89], ⟨579, true, (121897/1000000)⟩⟩]
def state57 : List Endpoint := [⟨579, true, (121897/1000000)⟩, ⟨347, true, (20097/125000)⟩, ⟨149, true, (53227/500000)⟩, ⟨15, true, (24947/250000)⟩, ⟨14, true, (11179/100000)⟩, ⟨489, true, (136417/1000000)⟩, ⟨148, true, (64307/500000)⟩, ⟨247, true, (20227/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨579, true, (121897/1000000)⟩, ⟨347, true, (20097/125000)⟩, ⟨149, true, (53227/500000)⟩, ⟨15, true, (24947/250000)⟩, ⟨14, true, (11179/100000)⟩, ⟨489, true, (136417/1000000)⟩, ⟨148, true, (64307/500000)⟩, ⟨247, true, (20227/125000)⟩, ⟨48, true, (6969/62500)⟩, ⟨358, true, (232667/1000000)⟩, ⟨39, true, (62731/500000)⟩, ⟨235, true, (105727/1000000)⟩, ⟨456, true, (291129/1000000)⟩, ⟨379, true, (83527/200000)⟩, ⟨138, true, (354901/1000000)⟩, ⟨137, true, (94573/250000)⟩, ⟨359, true, (423253/1000000)⟩, ⟨349, true, (478461/1000000)⟩, ⟨134, true, (445771/1000000)⟩, ⟨128, true, (372461/1000000)⟩, ⟨127, true, (394361/1000000)⟩, ⟨125, true, (409641/1000000)⟩, ⟨38, true, (6841/20000)⟩, ⟨27, true, (5447/15625)⟩, ⟨378, true, (5427/31250)⟩, ⟨278, true, (90831/500000)⟩, ⟨237, true, (47799/500000)⟩, ⟨468, true, (12687/125000)⟩, ⟨456, false, (122151/250000)⟩, ⟨126, true, (135841/1000000)⟩, ⟨16, true, (9577/100000)⟩, ⟨26, true, (26973/200000)⟩, ⟨137, false, (114463/200000)⟩, ⟨267, true, (106389/1000000)⟩, ⟨17, true, (99287/1000000)⟩, ⟨367, true, (133161/1000000)⟩, ⟨679, true, (95737/500000)⟩, ⟨469, true, (205099/1000000)⟩, ⟨146, true, (172409/1000000)⟩, ⟨169, true, (23851/250000)⟩, ⟨569, true, (40651/200000)⟩, ⟨368, true, (3121/20000)⟩, ⟨135, false, (654691/1000000)⟩, ⟨13, true, (48831/500000)⟩, ⟨59, true, (16389/125000)⟩, ⟨345, true, (345309/1000000)⟩, ⟨158, true, (240181/1000000)⟩, ⟨46, true, (48263/500000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 27, 28, 29, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 52, 55, 58, 66, 68, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 70, [15, 71, 24, 72, 56], ⟨178, true, (131761/1000000)⟩⟩, ⟨.polynomial 39, [25, 71, 14, 72, 57], ⟨789, true, (141153/1000000)⟩⟩, ⟨.polynomial 8, [47, 32, 51, 93, 80, 49, 50], ⟨56, true, (14687/100000)⟩⟩, ⟨.polynomial 71, [48, 92, 52, 13, 21, 47, 45], ⟨49, true, (196511/1000000)⟩⟩, ⟨.polynomial 9, [49, 33, 53, 89, 22, 86, 46], ⟨246, true, (89051/500000)⟩⟩, ⟨.polynomial 40, [51, 90, 19, 87, 14, 34, 47], ⟨268, true, (16601/125000)⟩⟩, ⟨.polynomial 61, [36, 31, 94, 26, 96, 39, 59], ⟨168, true, (26787/250000)⟩⟩, ⟨.polynomial 62, [52, 26, 56, 91, 85, 90, 55], ⟨258, true, (11277/40000)⟩⟩]
def state58 : List Endpoint := [⟨258, true, (11277/40000)⟩, ⟨168, true, (26787/250000)⟩, ⟨268, true, (16601/125000)⟩, ⟨246, true, (89051/500000)⟩, ⟨49, true, (196511/1000000)⟩, ⟨56, true, (14687/100000)⟩, ⟨789, true, (141153/1000000)⟩, ⟨178, true, (131761/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 41, [1, 21, 75, 43, 47, 32, 40], ⟨689, true, (16097/125000)⟩⟩, ⟨.polynomial 81, [36, 19, 97, 26, 17, 83, 67], ⟨46, true, (97971/1000000)⟩⟩, ⟨.polynomial 72, [102, 82, 13, 11, 53, 83, 52], ⟨47, true, (98667/1000000)⟩⟩, ⟨.polynomial 73, [89, 82, 25, 84, 20, 83, 67], ⟨158, true, (120789/500000)⟩⟩, ⟨.polynomial 74, [104, 51, 15, 86, 55, 52, 54], ⟨69, true, (53171/500000)⟩⟩, ⟨.polynomial 64, [99, 49, 33, 87, 39, 52, 45], ⟨269, true, (111133/1000000)⟩⟩, ⟨.polynomial 42, [45, 4, 9], ⟨24, true, (205469/500000)⟩⟩, ⟨.polynomial 43, [22, 96, 88], ⟨245, true, (43477/125000)⟩⟩]
def state59 : List Endpoint := [⟨245, true, (43477/125000)⟩, ⟨24, true, (205469/500000)⟩, ⟨269, true, (111133/1000000)⟩, ⟨69, true, (53171/500000)⟩, ⟨158, true, (120789/500000)⟩, ⟨47, true, (98667/1000000)⟩, ⟨46, true, (97971/1000000)⟩, ⟨689, true, (16097/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 44, [11, 45, 54], ⟨124, true, (30397/62500)⟩⟩, ⟨.polynomial 45, [12, 3, 54], ⟨249, true, (247167/500000)⟩⟩, ⟨.polynomial 65, [100, 4, 58], ⟨259, true, (101847/250000)⟩⟩, ⟨.polynomial 66, [52, 5, 55], ⟨279, true, (102249/250000)⟩⟩, ⟨.polynomial 46, [14, 6, 11], ⟨289, true, (372717/1000000)⟩⟩, ⟨.polynomial 12, [22, 98, 94], ⟨345, true, (43347/125000)⟩⟩, ⟨.polynomial 75, [64, 38, 76], ⟨139, false, (240219/500000)⟩⟩, ⟨.polynomial 47, [64, 97, 14], ⟨389, true, (188913/500000)⟩⟩]
def state60 : List Endpoint := [⟨389, true, (188913/500000)⟩, ⟨139, false, (240219/500000)⟩, ⟨345, true, (43347/125000)⟩, ⟨289, true, (372717/1000000)⟩, ⟨279, true, (102249/250000)⟩, ⟨259, true, (101847/250000)⟩, ⟨249, true, (247167/500000)⟩, ⟨124, true, (30397/62500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 48, [97, 94, 24], ⟨459, true, (307897/1000000)⟩⟩, ⟨.polynomial 50, [6, 90], ⟨59, true, (13261/100000)⟩⟩, ⟨.polynomial 51, [6, 79], ⟨79, true, (34063/200000)⟩⟩, ⟨.polynomial 84, [50, 79], ⟨29, true, (1447/12500)⟩⟩, ⟨.polynomial 15, [40, 89], ⟨356, true, (127327/1000000)⟩⟩, ⟨.polynomial 54, [7, 57], ⟨346, true, (181149/1000000)⟩⟩, ⟨.polynomial 82, [33], ⟨13, true, (24947/250000)⟩⟩, ⟨.polynomial 17, [9], ⟨135, false, (81653/125000)⟩⟩]
def state61 : List Endpoint := [⟨135, false, (81653/125000)⟩, ⟨13, true, (24947/250000)⟩, ⟨346, true, (181149/1000000)⟩, ⟨356, true, (127327/1000000)⟩, ⟨29, true, (1447/12500)⟩, ⟨79, true, (34063/200000)⟩, ⟨59, true, (13261/100000)⟩, ⟨459, true, (307897/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨135, false, (81653/125000)⟩, ⟨13, true, (24947/250000)⟩, ⟨346, true, (181149/1000000)⟩, ⟨356, true, (127327/1000000)⟩, ⟨29, true, (1447/12500)⟩, ⟨79, true, (34063/200000)⟩, ⟨59, true, (13261/100000)⟩, ⟨459, true, (307897/1000000)⟩, ⟨389, true, (188913/500000)⟩, ⟨139, false, (240219/500000)⟩, ⟨345, true, (43347/125000)⟩, ⟨289, true, (372717/1000000)⟩, ⟨259, true, (101847/250000)⟩, ⟨249, true, (247167/500000)⟩, ⟨124, true, (30397/62500)⟩, ⟨245, true, (43477/125000)⟩, ⟨24, true, (205469/500000)⟩, ⟨269, true, (111133/1000000)⟩, ⟨69, true, (53171/500000)⟩, ⟨158, true, (120789/500000)⟩, ⟨47, true, (98667/1000000)⟩, ⟨46, true, (97971/1000000)⟩, ⟨689, true, (16097/125000)⟩, ⟨258, true, (11277/40000)⟩, ⟨168, true, (26787/250000)⟩, ⟨268, true, (16601/125000)⟩, ⟨246, true, (89051/500000)⟩, ⟨49, true, (196511/1000000)⟩, ⟨56, true, (14687/100000)⟩, ⟨789, true, (141153/1000000)⟩, ⟨178, true, (131761/1000000)⟩, ⟨579, true, (121897/1000000)⟩, ⟨347, true, (20097/125000)⟩, ⟨149, true, (53227/500000)⟩, ⟨15, true, (24947/250000)⟩, ⟨14, true, (11179/100000)⟩, ⟨489, true, (136417/1000000)⟩, ⟨148, true, (64307/500000)⟩, ⟨358, true, (232667/1000000)⟩, ⟨235, true, (105727/1000000)⟩, ⟨379, true, (83527/200000)⟩, ⟨127, true, (394361/1000000)⟩, ⟨125, true, (409641/1000000)⟩, ⟨38, true, (6841/20000)⟩, ⟨237, true, (47799/500000)⟩, ⟨26, true, (26973/200000)⟩, ⟨17, true, (99287/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 43, 45, 52, 53, 54, 58, 63, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 26, 21, 45, 43, 83, 78], ⟨368, true, (39321/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [66, 27, 22, 46, 35, 43, 49], ⟨156, true, (91813/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [67, 28, 23, 47, 8, 14, 9], ⟨569, true, (41177/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [68, 29, 24, 48, 91, 82, 36], ⟨169, true, (95629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 29, 91, 49, 39, 18, 41], ⟨146, true, (44063/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [68, 30, 92, 50, 32, 18, 41], ⟨469, true, (208113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [69, 31, 93, 51, 52, 47, 36], ⟨167, true, (38643/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [69, 6, 94, 97, 12, 47, 36], ⟨679, true, (96897/500000)⟩⟩]
def state62 : List Endpoint := [⟨679, true, (96897/500000)⟩, ⟨167, true, (38643/250000)⟩, ⟨469, true, (208113/1000000)⟩, ⟨146, true, (44063/250000)⟩, ⟨169, true, (95629/1000000)⟩, ⟨569, true, (41177/200000)⟩, ⟨156, true, (91813/500000)⟩, ⟨368, true, (39321/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [69, 5, 25, 89, 52, 84, 48], ⟨367, true, (26761/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [69, 81, 85, 41, 10, 44, 43], ⟨17, true, (101727/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [70, 82, 86, 42, 94, 36, 91], ⟨267, true, (427/4000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [71, 83, 87, 43, 58, 11], ⟨137, false, (571799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [59, 7, 87, 14, 105, 28, 104], ⟨26, true, (6773/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [72, 7, 86, 15, 14, 48, 101], ⟨16, true, (19353/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [73, 8, 87, 16, 99, 28, 93], ⟨126, true, (17073/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [73, 12, 88, 18, 75, 71], ⟨456, false, (488563/1000000)⟩⟩]
def state63 : List Endpoint := [⟨456, false, (488563/1000000)⟩, ⟨126, true, (17073/125000)⟩, ⟨16, true, (19353/200000)⟩, ⟨26, true, (6773/50000)⟩, ⟨137, false, (571799/1000000)⟩, ⟨267, true, (427/4000)⟩, ⟨17, true, (101727/1000000)⟩, ⟨367, true, (26761/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [66, 8, 89, 7, 94, 86, 52], ⟨468, true, (20359/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [74, 39, 90, 16, 49, 87, 86], ⟨467, true, (105649/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [2, 85, 0, 90, 104, 57, 102], ⟨237, true, (11969/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [75, 50, 88, 91, 40, 47, 37], ⟨67, true, (21807/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [76, 51, 89, 92, 35, 33], ⟨247, true, (162701/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [77, 52, 90, 93, 103, 44, 32], ⟨278, true, (9177/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [78, 53, 91, 94, 100, 60, 30], ⟨378, true, (17501/100000)⟩⟩, ⟨.polynomial 85, [10, 51, 104], ⟨25, true, (37533/100000)⟩⟩]
def state64 : List Endpoint := [⟨25, true, (37533/100000)⟩, ⟨378, true, (17501/100000)⟩, ⟨278, true, (9177/50000)⟩, ⟨247, true, (162701/1000000)⟩, ⟨67, true, (21807/200000)⟩, ⟨237, true, (11969/125000)⟩, ⟨467, true, (105649/1000000)⟩, ⟨468, true, (20359/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 83, [11, 4, 13], ⟨27, true, (70249/200000)⟩⟩, ⟨.polynomial 76, [115, 46, 27], ⟨34, true, (9303/25000)⟩⟩, ⟨.polynomial 77, [116, 6, 17], ⟨37, true, (2099/6250)⟩⟩, ⟨.polynomial 56, [6, 107, 99], ⟨245, true, (348701/1000000)⟩⟩, ⟨.polynomial 86, [54, 13, 23], ⟨124, true, (245469/500000)⟩⟩, ⟨.polynomial 57, [55, 46, 23], ⟨249, true, (124337/250000)⟩⟩, ⟨.polynomial 22, [111, 15, 28], ⟨125, true, (41321/100000)⟩⟩, ⟨.polynomial 24, [16, 20, 24], ⟨127, true, (198953/500000)⟩⟩]
def state65 : List Endpoint := [⟨127, true, (198953/500000)⟩, ⟨125, true, (41321/100000)⟩, ⟨249, true, (124337/250000)⟩, ⟨124, true, (245469/500000)⟩, ⟨245, true, (348701/1000000)⟩, ⟨37, true, (2099/6250)⟩, ⟨34, true, (9303/25000)⟩, ⟨27, true, (70249/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨127, true, (198953/500000)⟩, ⟨125, true, (41321/100000)⟩, ⟨249, true, (124337/250000)⟩, ⟨124, true, (245469/500000)⟩, ⟨245, true, (348701/1000000)⟩, ⟨37, true, (2099/6250)⟩, ⟨34, true, (9303/25000)⟩, ⟨27, true, (70249/200000)⟩, ⟨25, true, (37533/100000)⟩, ⟨378, true, (17501/100000)⟩, ⟨278, true, (9177/50000)⟩, ⟨237, true, (11969/125000)⟩, ⟨467, true, (105649/1000000)⟩, ⟨468, true, (20359/200000)⟩, ⟨456, false, (488563/1000000)⟩, ⟨126, true, (17073/125000)⟩, ⟨16, true, (19353/200000)⟩, ⟨26, true, (6773/50000)⟩, ⟨137, false, (571799/1000000)⟩, ⟨267, true, (427/4000)⟩, ⟨17, true, (101727/1000000)⟩, ⟨367, true, (26761/200000)⟩, ⟨679, true, (96897/500000)⟩, ⟨167, true, (38643/250000)⟩, ⟨469, true, (208113/1000000)⟩, ⟨146, true, (44063/250000)⟩, ⟨169, true, (95629/1000000)⟩, ⟨569, true, (41177/200000)⟩, ⟨368, true, (39321/250000)⟩, ⟨135, false, (81653/125000)⟩, ⟨13, true, (24947/250000)⟩, ⟨346, true, (181149/1000000)⟩, ⟨356, true, (127327/1000000)⟩, ⟨29, true, (1447/12500)⟩, ⟨79, true, (34063/200000)⟩, ⟨59, true, (13261/100000)⟩, ⟨139, false, (240219/500000)⟩, ⟨345, true, (43347/125000)⟩, ⟨158, true, (120789/500000)⟩, ⟨47, true, (98667/1000000)⟩, ⟨46, true, (97971/1000000)⟩, ⟨258, true, (11277/40000)⟩, ⟨168, true, (26787/250000)⟩, ⟨268, true, (16601/125000)⟩, ⟨15, true, (24947/250000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 51, 52, 53, 55, 56, 57, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 58, [15, 43, 42], ⟨128, true, (18827/50000)⟩⟩, ⟨.polynomial 67, [32, 73, 26], ⟨134, true, (450401/1000000)⟩⟩, ⟨.polynomial 26, [33, 72, 26], ⟨349, true, (241131/500000)⟩⟩, ⟨.polynomial 27, [35, 73, 30], ⟨359, true, (106553/250000)⟩⟩, ⟨.polynomial 68, [76, 25, 27], ⟨137, true, (381377/1000000)⟩⟩, ⟨.polynomial 28, [77, 33, 47], ⟨138, true, (44679/125000)⟩⟩, ⟨.polynomial 29, [27, 76, 28], ⟨379, true, (420599/1000000)⟩⟩, ⟨.polynomial 31, [76, 19, 71], ⟨456, true, (291649/1000000)⟩⟩]
def state66 : List Endpoint := [⟨456, true, (291649/1000000)⟩, ⟨379, true, (420599/1000000)⟩, ⟨138, true, (44679/125000)⟩, ⟨137, true, (381377/1000000)⟩, ⟨359, true, (106553/250000)⟩, ⟨349, true, (241131/500000)⟩, ⟨134, true, (450401/1000000)⟩, ⟨128, true, (18827/50000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 87, [97, 49, 16, 87, 68], ⟨235, true, (26549/250000)⟩⟩, ⟨.polynomial 78, [39, 2, 14, 80, 27], ⟨39, true, (128023/1000000)⟩⟩, ⟨.polynomial 33, [47, 4, 85, 84, 55], ⟨358, true, (9387/40000)⟩⟩, ⟨.polynomial 79, [17, 78, 50, 86, 64], ⟨48, true, (22477/200000)⟩⟩, ⟨.polynomial 60, [16, 78, 14, 81, 66], ⟨247, true, (81727/500000)⟩⟩, ⟨.polynomial 3, [11, 80, 88, 81, 66], ⟨148, true, (129719/1000000)⟩⟩, ⟨.polynomial 34, [89, 80, 11, 81, 67], ⟨489, true, (5493/40000)⟩⟩, ⟨.polynomial 36, [45, 61, 59, 13, 44], ⟨14, true, (28797/250000)⟩⟩]
def state67 : List Endpoint := [⟨14, true, (28797/250000)⟩, ⟨489, true, (5493/40000)⟩, ⟨148, true, (129719/1000000)⟩, ⟨247, true, (81727/500000)⟩, ⟨48, true, (22477/200000)⟩, ⟨358, true, (9387/40000)⟩, ⟨39, true, (128023/1000000)⟩, ⟨235, true, (26549/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 80, [46, 81, 100, 90, 52], ⟨15, true, (3171/31250)⟩⟩, ⟨.polynomial 38, [15, 82, 88, 63, 46], ⟨149, true, (13419/125000)⟩⟩, ⟨.polynomial 7, [91, 84, 11, 87, 70], ⟨347, true, (161709/1000000)⟩⟩, ⟨.polynomial 7, [92, 85, 12, 88, 72], ⟨579, true, (24521/200000)⟩⟩, ⟨.polynomial 70, [15, 87, 29, 88, 73], ⟨178, true, (132819/1000000)⟩⟩, ⟨.polynomial 39, [30, 87, 14, 88, 74], ⟨789, true, (71091/500000)⟩⟩, ⟨.polynomial 8, [59, 38, 68, 108, 96, 62, 67], ⟨56, true, (4639/31250)⟩⟩, ⟨.polynomial 71, [60, 107, 69, 13, 21, 58, 52], ⟨49, true, (100157/500000)⟩⟩]
def state68 : List Endpoint := [⟨49, true, (100157/500000)⟩, ⟨56, true, (4639/31250)⟩, ⟨789, true, (71091/500000)⟩, ⟨178, true, (132819/1000000)⟩, ⟨579, true, (24521/200000)⟩, ⟨347, true, (161709/1000000)⟩, ⟨149, true, (13419/125000)⟩, ⟨15, true, (3171/31250)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 9, [61, 39, 70, 104, 22, 101, 53], ⟨246, true, (8993/50000)⟩⟩, ⟨.polynomial 40, [63, 105, 19, 102, 14, 40, 54], ⟨268, true, (2687/20000)⟩⟩, ⟨.polynomial 61, [42, 36, 109, 26, 111, 45, 76], ⟨168, true, (108363/1000000)⟩⟩, ⟨.polynomial 62, [64, 26, 73, 106, 101, 105, 72], ⟨258, true, (284741/1000000)⟩⟩, ⟨.polynomial 88, [35, 98, 62, 108, 61, 49, 77], ⟨36, true, (18731/200000)⟩⟩, ⟨.polynomial 41, [2, 22, 92, 50, 55, 38, 47], ⟨689, true, (6537/50000)⟩⟩, ⟨.polynomial 81, [43, 20, 113, 27, 18, 100, 85], ⟨46, true, (19807/200000)⟩⟩, ⟨.polynomial 72, [118, 99, 14, 12, 61, 100, 60], ⟨47, true, (99751/1000000)⟩⟩]
def state69 : List Endpoint := [⟨47, true, (99751/1000000)⟩, ⟨46, true, (19807/200000)⟩, ⟨689, true, (6537/50000)⟩, ⟨36, true, (18731/200000)⟩, ⟨258, true, (284741/1000000)⟩, ⟨168, true, (108363/1000000)⟩, ⟨268, true, (2687/20000)⟩, ⟨246, true, (8993/50000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨47, true, (99751/1000000)⟩, ⟨46, true, (19807/200000)⟩, ⟨689, true, (6537/50000)⟩, ⟨36, true, (18731/200000)⟩, ⟨258, true, (284741/1000000)⟩, ⟨168, true, (108363/1000000)⟩, ⟨268, true, (2687/20000)⟩, ⟨246, true, (8993/50000)⟩, ⟨49, true, (100157/500000)⟩, ⟨56, true, (4639/31250)⟩, ⟨789, true, (71091/500000)⟩, ⟨178, true, (132819/1000000)⟩, ⟨579, true, (24521/200000)⟩, ⟨347, true, (161709/1000000)⟩, ⟨149, true, (13419/125000)⟩, ⟨15, true, (3171/31250)⟩, ⟨14, true, (28797/250000)⟩, ⟨489, true, (5493/40000)⟩, ⟨148, true, (129719/1000000)⟩, ⟨247, true, (81727/500000)⟩, ⟨358, true, (9387/40000)⟩, ⟨235, true, (26549/250000)⟩, ⟨456, true, (291649/1000000)⟩, ⟨379, true, (420599/1000000)⟩, ⟨138, true, (44679/125000)⟩, ⟨359, true, (106553/250000)⟩, ⟨134, true, (450401/1000000)⟩, ⟨127, true, (198953/500000)⟩, ⟨125, true, (41321/100000)⟩, ⟨124, true, (245469/500000)⟩, ⟨27, true, (70249/200000)⟩, ⟨237, true, (11969/125000)⟩, ⟨456, false, (488563/1000000)⟩, ⟨126, true, (17073/125000)⟩, ⟨26, true, (6773/50000)⟩, ⟨137, false, (571799/1000000)⟩, ⟨267, true, (427/4000)⟩, ⟨17, true, (101727/1000000)⟩, ⟨679, true, (96897/500000)⟩, ⟨469, true, (208113/1000000)⟩, ⟨146, true, (44063/250000)⟩, ⟨169, true, (95629/1000000)⟩, ⟨569, true, (41177/200000)⟩, ⟨368, true, (39321/250000)⟩, ⟨135, false, (81653/125000)⟩, ⟨13, true, (24947/250000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 28, 30, 32, 33, 35, 39, 43, 46, 47, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 119, 120, 121] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 73, [75, 68, 24, 70, 20, 69, 54], ⟨158, true, (121331/500000)⟩⟩, ⟨.polynomial 89, [84, 49, 30, 75, 83, 71, 47], ⟨257, true, (18739/200000)⟩⟩, ⟨.polynomial 74, [88, 43, 17, 73, 47, 44, 46], ⟨69, true, (10803/100000)⟩⟩, ⟨.polynomial 64, [85, 41, 30, 74, 34, 44, 38], ⟨269, true, (449/4000)⟩⟩, ⟨.polynomial 42, [38, 5, 11], ⟨24, true, (82871/200000)⟩⟩, ⟨.polynomial 90, [8, 89, 48], ⟨38, true, (343939/1000000)⟩⟩, ⟨.polynomial 43, [25, 4, 76], ⟨245, true, (350149/1000000)⟩⟩, ⟨.polynomial 44, [14, 40, 47], ⟨124, true, (61587/125000)⟩⟩]
def state70 : List Endpoint := [⟨124, true, (61587/125000)⟩, ⟨245, true, (350149/1000000)⟩, ⟨38, true, (343939/1000000)⟩, ⟨24, true, (82871/200000)⟩, ⟨269, true, (449/4000)⟩, ⟨69, true, (10803/100000)⟩, ⟨257, true, (18739/200000)⟩, ⟨158, true, (121331/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 45, [15, 4, 47], ⟨249, true, (500223/1000000)⟩⟩, ⟨.polynomial 65, [87, 5, 51], ⟨259, true, (82227/200000)⟩⟩, ⟨.polynomial 66, [46, 6, 48], ⟨279, true, (206397/500000)⟩⟩, ⟨.polynomial 46, [17, 7, 13], ⟨289, true, (18867/50000)⟩⟩, ⟨.polynomial 12, [25, 86, 82], ⟨345, true, (347709/1000000)⟩⟩, ⟨.polynomial 75, [57, 38, 65], ⟨139, false, (119003/250000)⟩⟩, ⟨.polynomial 47, [57, 85, 16], ⟨389, true, (11907/31250)⟩⟩, ⟨.polynomial 48, [85, 82, 27], ⟨459, true, (61721/200000)⟩⟩]
def state71 : List Endpoint := [⟨459, true, (61721/200000)⟩, ⟨389, true, (11907/31250)⟩, ⟨139, false, (119003/250000)⟩, ⟨345, true, (347709/1000000)⟩, ⟨289, true, (18867/50000)⟩, ⟨279, true, (206397/500000)⟩, ⟨259, true, (82227/200000)⟩, ⟨249, true, (500223/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 50, [6, 78], ⟨59, true, (133829/1000000)⟩⟩, ⟨.polynomial 51, [6, 68], ⟨79, true, (21487/125000)⟩⟩, ⟨.polynomial 84, [48, 68], ⟨29, true, (29159/250000)⟩⟩, ⟨.polynomial 15, [41, 77], ⟨356, true, (25511/200000)⟩⟩, ⟨.polynomial 54, [7, 52], ⟨346, true, (3633/20000)⟩⟩, ⟨.polynomial 82, [36], ⟨13, true, (3171/31250)⟩⟩, ⟨.polynomial 16, [48], ⟨145, false, (549599/1000000)⟩⟩, ⟨.polynomial 17, [10], ⟨135, false, (652291/1000000)⟩⟩]
def state72 : List Endpoint := [⟨135, false, (652291/1000000)⟩, ⟨145, false, (549599/1000000)⟩, ⟨13, true, (3171/31250)⟩, ⟨346, true, (3633/20000)⟩, ⟨356, true, (25511/200000)⟩, ⟨29, true, (29159/250000)⟩, ⟨79, true, (21487/125000)⟩, ⟨59, true, (133829/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 31, 25, 58, 18, 104, 100], ⟨368, true, (158411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [88, 32, 26, 59, 40, 53, 72], ⟨156, true, (185903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [89, 33, 27, 60, 9, 16, 10], ⟨569, true, (103971/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [90, 34, 28, 61, 112, 104, 41], ⟨169, true, (95817/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 34, 112, 62, 44, 20, 46], ⟨146, true, (179603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [90, 35, 113, 63, 37, 20, 46], ⟨469, true, (210663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [91, 36, 114, 64, 67, 57, 41], ⟨167, true, (156899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [91, 6, 115, 34, 13, 54, 41], ⟨679, true, (39069/200000)⟩⟩]
def state73 : List Endpoint := [⟨679, true, (39069/200000)⟩, ⟨167, true, (156899/1000000)⟩, ⟨469, true, (210663/1000000)⟩, ⟨146, true, (179603/1000000)⟩, ⟨169, true, (95817/1000000)⟩, ⟨569, true, (103971/500000)⟩, ⟨156, true, (185903/1000000)⟩, ⟨368, true, (158411/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨679, true, (39069/200000)⟩, ⟨167, true, (156899/1000000)⟩, ⟨469, true, (210663/1000000)⟩, ⟨146, true, (179603/1000000)⟩, ⟨169, true, (95817/1000000)⟩, ⟨569, true, (103971/500000)⟩, ⟨156, true, (185903/1000000)⟩, ⟨368, true, (158411/1000000)⟩, ⟨135, false, (652291/1000000)⟩, ⟨145, false, (549599/1000000)⟩, ⟨13, true, (3171/31250)⟩, ⟨346, true, (3633/20000)⟩, ⟨356, true, (25511/200000)⟩, ⟨29, true, (29159/250000)⟩, ⟨79, true, (21487/125000)⟩, ⟨59, true, (133829/1000000)⟩, ⟨389, true, (11907/31250)⟩, ⟨139, false, (119003/250000)⟩, ⟨345, true, (347709/1000000)⟩, ⟨289, true, (18867/50000)⟩, ⟨249, true, (500223/1000000)⟩, ⟨124, true, (61587/125000)⟩, ⟨245, true, (350149/1000000)⟩, ⟨24, true, (82871/200000)⟩, ⟨269, true, (449/4000)⟩, ⟨69, true, (10803/100000)⟩, ⟨257, true, (18739/200000)⟩, ⟨158, true, (121331/500000)⟩, ⟨47, true, (99751/1000000)⟩, ⟨46, true, (19807/200000)⟩, ⟨689, true, (6537/50000)⟩, ⟨36, true, (18731/200000)⟩, ⟨258, true, (284741/1000000)⟩, ⟨168, true, (108363/1000000)⟩, ⟨246, true, (8993/50000)⟩, ⟨56, true, (4639/31250)⟩, ⟨579, true, (24521/200000)⟩, ⟨347, true, (161709/1000000)⟩, ⟨15, true, (3171/31250)⟩, ⟨14, true, (28797/250000)⟩, ⟨489, true, (5493/40000)⟩, ⟨358, true, (9387/40000)⟩, ⟨235, true, (26549/250000)⟩, ⟨379, true, (420599/1000000)⟩, ⟨237, true, (11969/125000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 44, 45, 47, 48, 49, 52, 53, 55, 63, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [57, 5, 24, 76, 44, 72, 43], ⟨367, true, (134221/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [57, 69, 73, 38, 11, 40, 39], ⟨17, true, (12961/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [58, 70, 74, 39, 81, 36, 78], ⟨267, true, (53517/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [48, 6, 74, 14, 89, 26, 88], ⟨26, true, (135917/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [59, 6, 73, 15, 14, 43, 87], ⟨16, true, (6099/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [60, 7, 74, 16, 85, 26, 80], ⟨126, true, (137287/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 12, 77, 18, 62, 15], ⟨456, false, (244219/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [55, 7, 76, 6, 81, 73, 47], ⟨468, true, (102007/1000000)⟩⟩]
def state74 : List Endpoint := [⟨468, true, (102007/1000000)⟩, ⟨456, false, (244219/500000)⟩, ⟨126, true, (137287/1000000)⟩, ⟨16, true, (6099/62500)⟩, ⟨26, true, (135917/1000000)⟩, ⟨267, true, (53517/500000)⟩, ⟨17, true, (12961/125000)⟩, ⟨367, true, (134221/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [62, 38, 77, 15, 45, 74, 73], ⟨467, true, (53009/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [18, 56, 76, 77, 54, 17], ⟨137, false, (571073/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [3, 73, 1, 78, 91, 52, 89], ⟨237, true, (11983/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [64, 47, 76, 79, 40, 46, 36], ⟨67, true, (110319/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, false⟩, [65, 48, 77, 80, 34, 32], ⟨247, true, (164289/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,8, false⟩, [66, 49, 78, 81, 90, 45, 32], ⟨278, true, (184977/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [67, 50, 79, 82, 88, 55, 30], ⟨378, true, (11001/62500)⟩⟩, ⟨.polynomial 85, [11, 50, 91], ⟨25, true, (75473/200000)⟩⟩]
def state75 : List Endpoint := [⟨25, true, (75473/200000)⟩, ⟨378, true, (11001/62500)⟩, ⟨278, true, (184977/1000000)⟩, ⟨247, true, (164289/1000000)⟩, ⟨67, true, (110319/1000000)⟩, ⟨237, true, (11983/125000)⟩, ⟨137, false, (571073/1000000)⟩, ⟨467, true, (53009/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 83, [12, 4, 13], ⟨27, true, (35327/100000)⟩⟩, ⟨.polynomial 76, [48, 46, 28], ⟨34, true, (18717/50000)⟩⟩, ⟨.polynomial 77, [49, 6, 17], ⟨37, true, (67639/200000)⟩⟩, ⟨.polynomial 56, [6, 45, 87], ⟨245, true, (43873/125000)⟩⟩, ⟨.polynomial 57, [54, 44, 22], ⟨249, true, (502773/1000000)⟩⟩, ⟨.polynomial 22, [97, 15, 27], ⟨125, true, (41619/100000)⟩⟩, ⟨.polynomial 24, [16, 19, 23], ⟨127, true, (20061/50000)⟩⟩, ⟨.polynomial 67, [34, 94, 26], ⟨134, true, (454253/1000000)⟩⟩]
def state76 : List Endpoint := [⟨134, true, (454253/1000000)⟩, ⟨127, true, (20061/50000)⟩, ⟨125, true, (41619/100000)⟩, ⟨249, true, (502773/1000000)⟩, ⟨245, true, (43873/125000)⟩, ⟨37, true, (67639/200000)⟩, ⟨34, true, (18717/50000)⟩, ⟨27, true, (35327/100000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 26, [35, 93, 26], ⟨349, true, (485313/1000000)⟩⟩, ⟨.polynomial 27, [37, 94, 30], ⟨359, true, (428497/1000000)⟩⟩, ⟨.polynomial 68, [97, 25, 27], ⟨137, true, (9603/25000)⟩⟩, ⟨.polynomial 28, [98, 34, 60], ⟨138, true, (179887/500000)⟩⟩, ⟨.polynomial 29, [27, 97, 28], ⟨379, true, (211283/500000)⟩⟩, ⟨.polynomial 31, [97, 20, 92], ⟨456, true, (146009/500000)⟩⟩, ⟨.polynomial 87, [116, 62, 14, 108, 89], ⟨235, true, (5349/50000)⟩⟩, ⟨.polynomial 78, [41, 2, 12, 101, 21], ⟨39, true, (130159/1000000)⟩⟩]
def state77 : List Endpoint := [⟨39, true, (130159/1000000)⟩, ⟨235, true, (5349/50000)⟩, ⟨456, true, (146009/500000)⟩, ⟨379, true, (211283/500000)⟩, ⟨138, true, (179887/500000)⟩, ⟨137, true, (9603/25000)⟩, ⟨359, true, (428497/1000000)⟩, ⟨349, true, (485313/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨39, true, (130159/1000000)⟩, ⟨235, true, (5349/50000)⟩, ⟨456, true, (146009/500000)⟩, ⟨379, true, (211283/500000)⟩, ⟨138, true, (179887/500000)⟩, ⟨137, true, (9603/25000)⟩, ⟨359, true, (428497/1000000)⟩, ⟨349, true, (485313/1000000)⟩, ⟨134, true, (454253/1000000)⟩, ⟨127, true, (20061/50000)⟩, ⟨125, true, (41619/100000)⟩, ⟨249, true, (502773/1000000)⟩, ⟨245, true, (43873/125000)⟩, ⟨34, true, (18717/50000)⟩, ⟨27, true, (35327/100000)⟩, ⟨378, true, (11001/62500)⟩, ⟨278, true, (184977/1000000)⟩, ⟨237, true, (11983/125000)⟩, ⟨137, false, (571073/1000000)⟩, ⟨468, true, (102007/1000000)⟩, ⟨456, false, (244219/500000)⟩, ⟨126, true, (137287/1000000)⟩, ⟨16, true, (6099/62500)⟩, ⟨26, true, (135917/1000000)⟩, ⟨267, true, (53517/500000)⟩, ⟨17, true, (12961/125000)⟩, ⟨367, true, (134221/1000000)⟩, ⟨679, true, (39069/200000)⟩, ⟨469, true, (210663/1000000)⟩, ⟨146, true, (179603/1000000)⟩, ⟨169, true, (95817/1000000)⟩, ⟨569, true, (103971/500000)⟩, ⟨368, true, (158411/1000000)⟩, ⟨135, false, (652291/1000000)⟩, ⟨13, true, (3171/31250)⟩, ⟨29, true, (29159/250000)⟩, ⟨79, true, (21487/125000)⟩, ⟨59, true, (133829/1000000)⟩, ⟨139, false, (119003/250000)⟩, ⟨345, true, (347709/1000000)⟩, ⟨158, true, (121331/500000)⟩, ⟨47, true, (99751/1000000)⟩, ⟨46, true, (19807/200000)⟩, ⟨36, true, (18731/200000)⟩, ⟨15, true, (3171/31250)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39, 40, 42, 45, 46, 47, 49, 50, 59, 60, 61, 63, 70, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 33, [39, 4, 74, 73, 45], ⟨358, true, (236323/1000000)⟩⟩, ⟨.polynomial 79, [14, 67, 42, 75, 53], ⟨48, true, (113173/1000000)⟩⟩, ⟨.polynomial 60, [14, 67, 13, 70, 55], ⟨247, true, (164943/1000000)⟩⟩, ⟨.polynomial 3, [11, 69, 77, 70, 55], ⟨148, true, (65319/500000)⟩⟩, ⟨.polynomial 34, [78, 69, 11, 70, 56], ⟨489, true, (138053/1000000)⟩⟩, ⟨.polynomial 36, [39, 51, 49, 13, 38], ⟨14, true, (58949/500000)⟩⟩, ⟨.polynomial 91, [40, 46, 50, 10, 39], ⟨18, true, (23429/250000)⟩⟩, ⟨.polynomial 80, [41, 71, 89, 80, 45], ⟨15, true, (12843/125000)⟩⟩]
def state78 : List Endpoint := [⟨15, true, (12843/125000)⟩, ⟨18, true, (23429/250000)⟩, ⟨14, true, (58949/500000)⟩, ⟨489, true, (138053/1000000)⟩, ⟨148, true, (65319/500000)⟩, ⟨247, true, (164943/1000000)⟩, ⟨48, true, (113173/1000000)⟩, ⟨358, true, (236323/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 38, [16, 72, 78, 54, 41], ⟨149, true, (21611/200000)⟩⟩, ⟨.polynomial 7, [81, 74, 12, 77, 60], ⟨347, true, (162329/1000000)⟩⟩, ⟨.polynomial 7, [82, 75, 13, 78, 62], ⟨579, true, (61537/500000)⟩⟩, ⟨.polynomial 70, [16, 77, 26, 78, 63], ⟨178, true, (66857/500000)⟩⟩, ⟨.polynomial 39, [27, 77, 15, 78, 64], ⟨789, true, (142891/1000000)⟩⟩, ⟨.polynomial 8, [52, 35, 59, 56, 86, 55, 58], ⟨56, true, (149921/1000000)⟩⟩, ⟨.polynomial 71, [53, 96, 60, 14, 22, 51, 47], ⟨49, true, (1271/6250)⟩⟩, ⟨.polynomial 9, [54, 36, 61, 93, 23, 91, 48], ⟨246, true, (181237/1000000)⟩⟩]
def state79 : List Endpoint := [⟨246, true, (181237/1000000)⟩, ⟨49, true, (1271/6250)⟩, ⟨56, true, (149921/1000000)⟩, ⟨789, true, (142891/1000000)⟩, ⟨178, true, (66857/500000)⟩, ⟨579, true, (61537/500000)⟩, ⟨347, true, (162329/1000000)⟩, ⟨149, true, (21611/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 40, [56, 94, 20, 92, 15, 37, 49], ⟨268, true, (13563/100000)⟩⟩, ⟨.polynomial 61, [39, 33, 98, 26, 10, 41, 67], ⟨168, true, (109539/1000000)⟩⟩, ⟨.polynomial 88, [32, 87, 54, 96, 53, 44, 67], ⟨36, true, (23597/250000)⟩⟩, ⟨.polynomial 41, [1, 22, 81, 45, 49, 34, 37], ⟨689, true, (33111/250000)⟩⟩, ⟨.polynomial 81, [39, 20, 101, 27, 18, 89, 74], ⟨46, true, (99907/1000000)⟩⟩, ⟨.polynomial 72, [104, 88, 13, 11, 55, 89, 54], ⟨47, true, (100547/1000000)⟩⟩, ⟨.polynomial 73, [95, 88, 26, 90, 21, 89, 74], ⟨158, true, (121807/500000)⟩⟩, ⟨.polynomial 74, [106, 53, 15, 92, 57, 54, 56], ⟨69, true, (5467/50000)⟩⟩]
def state80 : List Endpoint := [⟨69, true, (5467/50000)⟩, ⟨158, true, (121807/500000)⟩, ⟨47, true, (100547/1000000)⟩, ⟨46, true, (99907/1000000)⟩, ⟨689, true, (33111/250000)⟩, ⟨36, true, (23597/250000)⟩, ⟨168, true, (109539/1000000)⟩, ⟨268, true, (13563/100000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 64, [103, 51, 33, 93, 41, 54, 42], ⟨269, true, (22647/200000)⟩⟩, ⟨.polynomial 42, [48, 4, 9], ⟨24, true, (417061/1000000)⟩⟩, ⟨.polynomial 90, [7, 107, 58], ⟨38, true, (345799/1000000)⟩⟩, ⟨.polynomial 44, [11, 48, 56], ⟨124, true, (498127/1000000)⟩⟩, ⟨.polynomial 45, [12, 3, 56], ⟨249, true, (101027/200000)⟩⟩, ⟨.polynomial 65, [105, 4, 60], ⟨259, true, (414177/1000000)⟩⟩, ⟨.polynomial 66, [54, 5, 57], ⟨279, true, (207807/500000)⟩⟩, ⟨.polynomial 12, [21, 103, 99], ⟨345, true, (348329/1000000)⟩⟩]
def state81 : List Endpoint := [⟨345, true, (348329/1000000)⟩, ⟨279, true, (207807/500000)⟩, ⟨259, true, (414177/1000000)⟩, ⟨249, true, (101027/200000)⟩, ⟨124, true, (498127/1000000)⟩, ⟨38, true, (345799/1000000)⟩, ⟨24, true, (417061/1000000)⟩, ⟨269, true, (22647/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨345, true, (348329/1000000)⟩, ⟨279, true, (207807/500000)⟩, ⟨259, true, (414177/1000000)⟩, ⟨249, true, (101027/200000)⟩, ⟨124, true, (498127/1000000)⟩, ⟨38, true, (345799/1000000)⟩, ⟨24, true, (417061/1000000)⟩, ⟨269, true, (22647/200000)⟩, ⟨69, true, (5467/50000)⟩, ⟨158, true, (121807/500000)⟩, ⟨47, true, (100547/1000000)⟩, ⟨46, true, (99907/1000000)⟩, ⟨689, true, (33111/250000)⟩, ⟨36, true, (23597/250000)⟩, ⟨168, true, (109539/1000000)⟩, ⟨268, true, (13563/100000)⟩, ⟨246, true, (181237/1000000)⟩, ⟨49, true, (1271/6250)⟩, ⟨56, true, (149921/1000000)⟩, ⟨789, true, (142891/1000000)⟩, ⟨178, true, (66857/500000)⟩, ⟨579, true, (61537/500000)⟩, ⟨347, true, (162329/1000000)⟩, ⟨149, true, (21611/200000)⟩, ⟨15, true, (12843/125000)⟩, ⟨14, true, (58949/500000)⟩, ⟨489, true, (138053/1000000)⟩, ⟨148, true, (65319/500000)⟩, ⟨247, true, (164943/1000000)⟩, ⟨358, true, (236323/1000000)⟩, ⟨235, true, (5349/50000)⟩, ⟨456, true, (146009/500000)⟩, ⟨379, true, (211283/500000)⟩, ⟨359, true, (428497/1000000)⟩, ⟨134, true, (454253/1000000)⟩, ⟨127, true, (20061/50000)⟩, ⟨125, true, (41619/100000)⟩, ⟨27, true, (35327/100000)⟩, ⟨237, true, (11983/125000)⟩, ⟨456, false, (244219/500000)⟩, ⟨26, true, (135917/1000000)⟩, ⟨17, true, (12961/125000)⟩, ⟨368, true, (158411/1000000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 33, 34, 35, 38, 40, 41, 42, 46, 49, 52, 55, 57, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 47, [42, 66, 12], ⟨389, true, (76771/200000)⟩⟩, ⟨.polynomial 48, [66, 63, 22], ⟨459, true, (154537/500000)⟩⟩, ⟨.polynomial 50, [4, 60], ⟨59, true, (6741/50000)⟩⟩, ⟨.polynomial 51, [4, 51], ⟨79, true, (17307/100000)⟩⟩, ⟨.polynomial 84, [41, 51], ⟨29, true, (29327/250000)⟩⟩, ⟨.polynomial 15, [36, 59], ⟨356, true, (31929/250000)⟩⟩, ⟨.polynomial 54, [6, 45], ⟨346, true, (182017/1000000)⟩⟩, ⟨.polynomial 82, [31], ⟨13, true, (12843/125000)⟩⟩]
def state82 : List Endpoint := [⟨13, true, (12843/125000)⟩, ⟨346, true, (182017/1000000)⟩, ⟨356, true, (31929/250000)⟩, ⟨29, true, (29327/250000)⟩, ⟨79, true, (17307/100000)⟩, ⟨59, true, (6741/50000)⟩, ⟨459, true, (154537/500000)⟩, ⟨389, true, (76771/200000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 16, [42], ⟨145, false, (545747/1000000)⟩⟩, ⟨.polynomial 17, [9], ⟨135, false, (651671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [69, 26, 21, 50, 15, 84, 81], ⟨368, true, (797/5000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [70, 27, 22, 51, 35, 47, 55], ⟨156, true, (1877/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [71, 28, 23, 52, 9, 14, 10], ⟨569, true, (209593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [72, 29, 24, 53, 92, 85, 36], ⟨169, true, (19193/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 29, 92, 54, 39, 18, 41], ⟨146, true, (91171/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 30, 93, 55, 25, 43, 78], ⟨467, true, (53201/500000)⟩⟩]
def state83 : List Endpoint := [⟨467, true, (53201/500000)⟩, ⟨146, true, (91171/500000)⟩, ⟨169, true, (19193/200000)⟩, ⟨569, true, (209593/1000000)⟩, ⟨156, true, (1877/10000)⟩, ⟨368, true, (797/5000)⟩, ⟨135, false, (651671/1000000)⟩, ⟨145, false, (545747/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [73, 31, 94, 56, 33, 19, 42], ⟨469, true, (212753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [74, 32, 95, 57, 58, 52, 37], ⟨167, true, (39713/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [74, 7, 96, 31, 14, 50, 37], ⟨679, true, (196437/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [74, 6, 26, 92, 57, 88, 51], ⟨367, true, (134501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [74, 85, 89, 42, 95, 36, 93], ⟨267, true, (13407/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [64, 6, 89, 14, 102, 27, 101], ⟨26, true, (68139/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [65, 7, 90, 15, 55, 20, 83], ⟨569, true, (104853/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [76, 6, 89, 16, 99, 27, 95], ⟨126, true, (137889/1000000)⟩⟩]
def state84 : List Endpoint := [⟨126, true, (137889/1000000)⟩, ⟨569, true, (104853/500000)⟩, ⟨26, true, (68139/500000)⟩, ⟨267, true, (13407/125000)⟩, ⟨367, true, (134501/1000000)⟩, ⟨679, true, (196437/1000000)⟩, ⟨167, true, (39713/250000)⟩, ⟨469, true, (212753/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨126, true, (137889/1000000)⟩, ⟨569, true, (104853/500000)⟩, ⟨26, true, (68139/500000)⟩, ⟨267, true, (13407/125000)⟩, ⟨367, true, (134501/1000000)⟩, ⟨679, true, (196437/1000000)⟩, ⟨167, true, (39713/250000)⟩, ⟨469, true, (212753/1000000)⟩, ⟨467, true, (53201/500000)⟩, ⟨146, true, (91171/500000)⟩, ⟨169, true, (19193/200000)⟩, ⟨156, true, (1877/10000)⟩, ⟨368, true, (797/5000)⟩, ⟨135, false, (651671/1000000)⟩, ⟨145, false, (545747/1000000)⟩, ⟨13, true, (12843/125000)⟩, ⟨346, true, (182017/1000000)⟩, ⟨356, true, (31929/250000)⟩, ⟨29, true, (29327/250000)⟩, ⟨79, true, (17307/100000)⟩, ⟨389, true, (76771/200000)⟩, ⟨345, true, (348329/1000000)⟩, ⟨69, true, (5467/50000)⟩, ⟨158, true, (121807/500000)⟩, ⟨47, true, (100547/1000000)⟩, ⟨46, true, (99907/1000000)⟩, ⟨36, true, (23597/250000)⟩, ⟨168, true, (109539/1000000)⟩, ⟨56, true, (149921/1000000)⟩, ⟨579, true, (61537/500000)⟩, ⟨489, true, (138053/1000000)⟩, ⟨358, true, (236323/1000000)⟩, ⟨235, true, (5349/50000)⟩, ⟨134, false, (139273/200000)⟩, ⟨145, true, (60727/200000)⟩, ⟨157, true, (23527/200000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨579, false, (295373/1000000)⟩, ⟨347, false, (194791/500000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨389, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 32, 33, 34, 35, 37, 38, 42, 45, 50, 53, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 11, 56, 17, 43, 14], ⟨456, false, (243797/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [37, 6, 55, 5, 60, 52, 31], ⟨468, true, (51087/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [16, 37, 54, 55, 35, 15], ⟨137, false, (570083/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [2, 51, 11, 56, 67, 35, 65], ⟨237, true, (1921/20000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [45, 33, 54, 57, 29, 32, 26], ⟨67, true, (3481/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [46, 34, 55, 58, 64, 36, 25], ⟨378, true, (88441/500000)⟩⟩, ⟨.polynomial 83, [8, 1, 9], ⟨27, true, (177463/500000)⟩⟩, ⟨.polynomial 76, [33, 32, 23], ⟨34, true, (47039/125000)⟩⟩]
def state85 : List Endpoint := [⟨34, true, (47039/125000)⟩, ⟨27, true, (177463/500000)⟩, ⟨378, true, (88441/500000)⟩, ⟨67, true, (3481/31250)⟩, ⟨237, true, (1921/20000)⟩, ⟨137, false, (570083/1000000)⟩, ⟨468, true, (51087/500000)⟩, ⟨456, false, (243797/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 77, [34, 3, 12], ⟨37, true, (340281/1000000)⟩⟩, ⟨.polynomial 24, [9, 12, 15], ⟨127, true, (403997/1000000)⟩⟩, ⟨.polynomial 67, [26, 66, 19], ⟨134, true, (457359/1000000)⟩⟩, ⟨.polynomial 26, [27, 65, 18], ⟨349, true, (48777/100000)⟩⟩, ⟨.polynomial 27, [29, 66, 13], ⟨359, true, (215211/500000)⟩⟩, ⟨.polynomial 28, [69, 25, 40], ⟨138, true, (361939/1000000)⟩⟩, ⟨.polynomial 29, [18, 68, 19], ⟨379, true, (211969/500000)⟩⟩, ⟨.polynomial 78, [30, 0, 6, 70, 12], ⟨39, true, (32979/250000)⟩⟩]
def state86 : List Endpoint := [⟨39, true, (32979/250000)⟩, ⟨379, true, (211969/500000)⟩, ⟨138, true, (361939/1000000)⟩, ⟨359, true, (215211/500000)⟩, ⟨349, true, (48777/100000)⟩, ⟨134, true, (457359/1000000)⟩, ⟨127, true, (403997/1000000)⟩, ⟨37, true, (340281/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 33, [37, 2, 75, 74, 49], ⟨358, true, (118863/500000)⟩⟩, ⟨.polynomial 79, [9, 68, 41, 76, 57], ⟨48, true, (56917/500000)⟩⟩, ⟨.polynomial 34, [77, 68, 6, 69, 58], ⟨489, true, (138639/1000000)⟩⟩, ⟨.polynomial 7, [76, 69, 4, 72, 58], ⟨347, true, (162761/1000000)⟩⟩, ⟨.polynomial 7, [77, 70, 5, 73, 60], ⟨579, true, (61701/500000)⟩⟩, ⟨.polynomial 39, [15, 71, 6, 72, 61], ⟨789, true, (71713/500000)⟩⟩, ⟨.polynomial 9, [43, 22, 56, 84, 11, 82, 35], ⟨246, true, (36461/200000)⟩⟩, ⟨.polynomial 40, [46, 85, 9, 83, 6, 23, 36], ⟨268, true, (136719/1000000)⟩⟩]
def state87 : List Endpoint := [⟨268, true, (136719/1000000)⟩, ⟨246, true, (36461/200000)⟩, ⟨789, true, (71713/500000)⟩, ⟨579, true, (61701/500000)⟩, ⟨347, true, (162761/1000000)⟩, ⟨489, true, (138639/1000000)⟩, ⟨48, true, (56917/500000)⟩, ⟨358, true, (118863/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨268, true, (136719/1000000)⟩, ⟨246, true, (36461/200000)⟩, ⟨789, true, (71713/500000)⟩, ⟨579, true, (61701/500000)⟩, ⟨347, true, (162761/1000000)⟩, ⟨489, true, (138639/1000000)⟩, ⟨48, true, (56917/500000)⟩, ⟨358, true, (118863/500000)⟩, ⟨39, true, (32979/250000)⟩, ⟨379, true, (211969/500000)⟩, ⟨359, true, (215211/500000)⟩, ⟨349, true, (48777/100000)⟩, ⟨127, true, (403997/1000000)⟩, ⟨27, true, (177463/500000)⟩, ⟨237, true, (1921/20000)⟩, ⟨137, false, (570083/1000000)⟩, ⟨468, true, (51087/500000)⟩, ⟨569, true, (104853/500000)⟩, ⟨26, true, (68139/500000)⟩, ⟨267, true, (13407/125000)⟩, ⟨367, true, (134501/1000000)⟩, ⟨679, true, (196437/1000000)⟩, ⟨169, true, (19193/200000)⟩, ⟨368, true, (797/5000)⟩, ⟨29, true, (29327/250000)⟩, ⟨79, true, (17307/100000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨279, false, (683297/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨389, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 20, 21, 22, 25, 26, 27, 28, 29, 34, 36, 42, 43, 60, 61, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 88, [13, 40, 25, 45, 24, 20, 27], ⟨36, true, (94953/1000000)⟩⟩, ⟨.polynomial 81, [17, 9, 48, 12, 7, 41, 30], ⟨46, true, (100619/1000000)⟩⟩, ⟨.polynomial 64, [48, 23, 14, 42, 16, 24, 17], ⟨269, true, (114119/1000000)⟩⟩, ⟨.polynomial 92, [21, 50, 3], ⟨28, true, (365997/1000000)⟩⟩, ⟨.polynomial 90, [3, 51, 27], ⟨38, true, (347353/1000000)⟩⟩, ⟨.polynomial 65, [48, 2, 22], ⟨259, true, (16673/40000)⟩⟩, ⟨.polynomial 66, [25, 3, 27], ⟨279, true, (104453/250000)⟩⟩, ⟨.polynomial 12, [11, 48, 46], ⟨345, true, (348761/1000000)⟩⟩]
def state88 : List Endpoint := [⟨345, true, (348761/1000000)⟩, ⟨279, true, (104453/250000)⟩, ⟨259, true, (16673/40000)⟩, ⟨38, true, (347353/1000000)⟩, ⟨28, true, (365997/1000000)⟩, ⟨269, true, (114119/1000000)⟩, ⟨46, true, (100619/1000000)⟩, ⟨36, true, (94953/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 48, [47, 45, 11], ⟨459, true, (154701/500000)⟩⟩, ⟨.polynomial 50, [3, 42], ⟨59, true, (67841/500000)⟩⟩, ⟨.polynomial 51, [3, 38], ⟨79, true, (86993/500000)⟩⟩, ⟨.polynomial 17, [3], ⟨135, false, (651239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [46, 13, 10, 30, 7, 56, 54], ⟨368, true, (80101/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [47, 14, 11, 31, 3, 7, 4], ⟨569, true, (21099/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [46, 1, 61, 13, 3, 23, 16], ⟨679, true, (39451/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,7, false⟩, [46, 1, 12, 58, 29, 56, 24], ⟨367, true, (16841/125000)⟩⟩]
def state89 : List Endpoint := [⟨367, true, (16841/125000)⟩, ⟨679, true, (39451/200000)⟩, ⟨569, true, (21099/100000)⟩, ⟨368, true, (80101/500000)⟩, ⟨135, false, (651239/1000000)⟩, ⟨79, true, (86993/500000)⟩, ⟨59, true, (67841/500000)⟩, ⟨459, true, (154701/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨367, true, (16841/125000)⟩, ⟨679, true, (39451/200000)⟩, ⟨135, false, (651239/1000000)⟩, ⟨459, true, (154701/500000)⟩, ⟨345, true, (348761/1000000)⟩, ⟨259, true, (16673/40000)⟩, ⟨38, true, (347353/1000000)⟩, ⟨28, true, (365997/1000000)⟩, ⟨269, true, (114119/1000000)⟩, ⟨246, true, (36461/200000)⟩, ⟨579, true, (61701/500000)⟩, ⟨347, true, (162761/1000000)⟩, ⟨489, true, (138639/1000000)⟩, ⟨358, true, (118863/500000)⟩, ⟨359, true, (215211/500000)⟩, ⟨379, false, (660493/1000000)⟩, ⟨345, false, (31657/55000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 4, 7, 8, 10, 11, 12, 13, 17, 19, 20, 21, 23, 26, 42, 46, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 63, 64, 65, 66] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [16, 21, 23, 11, 26, 9, 25], ⟨267, true, (107429/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [16, 2, 23, 1, 25, 21, 13], ⟨468, true, (102309/1000000)⟩⟩]
def state90 : List Endpoint := [⟨468, true, (102309/1000000)⟩, ⟨267, true, (107429/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-365997/1000000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-16673/40000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-118863/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-215211/500000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((345299/500000),[]), (1,[3, 12])]
def factor5 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-102309/1000000),[])]
def factor6 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-114119/1000000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor20 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (2,4,5,6) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 7]), (-1,[1, 7]), (-1,[6])]
namespace CoordinateRelation22
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-347353/1000000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [((651239/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor29 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((651239/1000000),[])]
def factor30 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor33 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-36461/200000),[])]
def factor34 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-61701/500000),[])]
def factor35 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-107429/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state90, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (365997/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((365997/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (16673/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((16673/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (118863/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((118863/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (215211/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((215211/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (154701/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((154701/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (102309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((102309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (114119/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((114119/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation22.terms (by simpa [CoordinateRelation22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (347353/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((347353/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (348761/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((348761/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (651239/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((651239/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (36461/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((36461/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (61701/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((61701/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (107429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((107429/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((372927/1000000),(266689/500000)), ((38479/100000),(10917/25000)), ((11357/20000),(779121/1000000)), ((54989/125000),(74231/125000)), ((9762/15625),(176287/250000)), ((607361/1000000),(49183/62500)), ((104367/250000),(224501/500000)), ((75843/250000),(24519/62500)), ((693797/1000000),(393163/500000)), ((289427/500000),(159047/200000)), ((168669/200000),1), ((102891/500000),(20911/50000)), ((42161/250000),(63157/250000)), ((13018/15625),(969773/1000000))]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(690231/1000000)), ((517947/1000000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(627797/1000000)), ((31/251),(241291/500000)), ((410241/1000000),(220/251)), ((258709/500000),(220/251)), ((134739/200000),1), ((31/251),(559651/1000000)), ((31/251),(422283/1000000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(635873/1000000)⟩, ⟨1,4,true,(517947/1000000)⟩, ⟨1,12,false,(45967/100000)⟩, ⟨2,10,true,(134739/200000)⟩, ⟨3,12,false,(446073/1000000)⟩, ⟨4,3,false,(690231/1000000)⟩, ⟨4,12,false,(422283/1000000)⟩, ⟨5,11,false,(559651/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((517947/1000000),(220/251)), ((23343/55000),(690231/1000000)), ((517947/1000000),(220/251)), ((23343/55000),(220/251)), ((42593/125000),(626759/1000000)), ((31/251),(479133/1000000)), ((565811/1000000),(220/251)), ((278451/500000),(220/251)), ((134739/200000),1), ((31/251),(559651/1000000)), ((31/251),(422283/1000000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨6,8,true,(208269/500000)⟩, ⟨7,7,false,(479133/1000000)⟩, ⟨8,6,false,(626759/1000000)⟩, ⟨9,6,true,(29703/125000)⟩, ⟨10,8,true,(565811/1000000)⟩, ⟨11,6,true,(42593/125000)⟩, ⟨12,9,true,(278451/500000)⟩, ⟨13,2,true,(517947/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((124673/1000000),(9221/20000)), ((517947/1000000),(8359/10000)), ((53123/125000),(690231/1000000)), ((517947/1000000),(8359/10000)), ((23343/55000),(173891/200000)), ((42593/125000),(626759/1000000)), ((31/251),(479133/1000000)), ((565811/1000000),(220/251)), ((278451/500000),(220/251)), ((134739/200000),1), ((31/251),(497307/1000000)), ((124673/1000000),(422283/1000000)), ((611627/1000000),1)]
def cutGroup2 : List Cut := [⟨14,2,false,(8359/10000)⟩, ⟨14,11,false,(497307/1000000)⟩, ⟨15,4,false,(8359/10000)⟩, ⟨16,5,false,(173891/200000)⟩, ⟨17,12,true,(124673/1000000)⟩, ⟨18,1,true,(124673/1000000)⟩, ⟨19,1,false,(9221/20000)⟩, ⟨19,3,true,(53123/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((126833/500000),(554971/1000000)), ((6041/40000),(9221/20000)), ((517947/1000000),(8359/10000)), ((53123/125000),(690231/1000000)), ((517947/1000000),(8359/10000)), ((455379/1000000),(173891/200000)), ((42593/125000),(589513/1000000)), ((31/251),(479133/1000000)), ((565811/1000000),(220/251)), ((278451/500000),(220/251)), ((134739/200000),1), ((154123/1000000),(497307/1000000)), ((124673/1000000),(422283/1000000)), ((611627/1000000),1)]
def cutGroup3 : List Cut := [⟨20,0,false,(554971/1000000)⟩, ⟨21,6,false,(589513/1000000)⟩, ⟨22,5,true,(53123/125000)⟩, ⟨23,0,true,(130759/1000000)⟩, ⟨0,0,true,(126833/500000)⟩, ⟨24,1,true,(6041/40000)⟩, ⟨24,5,true,(455379/1000000)⟩, ⟨25,11,true,(154123/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126833/500000),(554971/1000000)), ((6041/40000),(9221/20000)), ((517947/1000000),(25829/31250)), ((53123/125000),(690231/1000000)), ((11357/20000),(207897/250000)), ((473897/1000000),(173891/200000)), ((42593/125000),(589513/1000000)), ((31/251),(479133/1000000)), ((565811/1000000),(220/251)), ((278451/500000),(220/251)), ((190841/250000),1), ((154123/1000000),(497307/1000000)), ((6041/40000),(16763/40000)), ((611627/1000000),1)]
def cutGroup4 : List Cut := [⟨26,5,true,(473897/1000000)⟩, ⟨26,12,true,(6041/40000)⟩, ⟨1,4,true,(11357/20000)⟩, ⟨1,12,false,(16763/40000)⟩, ⟨27,2,false,(25829/31250)⟩, ⟨27,10,true,(760323/1000000)⟩, ⟨2,10,true,(190841/250000)⟩, ⟨28,4,false,(207897/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126833/500000),(554971/1000000)), ((6041/40000),(9221/20000)), ((517947/1000000),(25829/31250)), ((53123/125000),(66037/100000)), ((11357/20000),(159843/200000)), ((473897/1000000),(214131/250000)), ((42593/125000),(589513/1000000)), ((5507/40000),(479133/1000000)), ((565811/1000000),(857827/1000000)), ((278451/500000),(220/251)), ((190841/250000),1), ((154123/1000000),(497307/1000000)), ((6041/40000),(396753/1000000)), ((689677/1000000),1)]
def cutGroup5 : List Cut := [⟨3,12,false,(200583/500000)⟩, ⟨29,4,false,(159843/200000)⟩, ⟨4,3,false,(66037/100000)⟩, ⟨4,12,false,(396753/1000000)⟩, ⟨30,5,false,(214131/250000)⟩, ⟨30,13,true,(689677/1000000)⟩, ⟨31,7,true,(5507/40000)⟩, ⟨32,8,false,(857827/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126833/500000),(554971/1000000)), ((6041/40000),(9221/20000)), ((517947/1000000),(398609/500000)), ((53123/125000),(66037/100000)), ((11357/20000),(159843/200000)), ((473897/1000000),(214131/250000)), ((104367/250000),(517629/1000000)), ((254057/1000000),(442323/1000000)), ((319369/500000),(857827/1000000)), ((278451/500000),(220/251)), ((190841/250000),1), ((154123/1000000),(497307/1000000)), ((6041/40000),(153599/500000)), ((689677/1000000),1)]
def cutGroup6 : List Cut := [⟨33,7,true,(190849/1000000)⟩, ⟨7,7,false,(442323/1000000)⟩, ⟨8,6,false,(517629/1000000)⟩, ⟨10,8,true,(319369/500000)⟩, ⟨11,2,false,(398609/500000)⟩, ⟨11,6,true,(104367/250000)⟩, ⟨11,7,true,(254057/1000000)⟩, ⟨11,12,false,(153599/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126833/500000),(110669/200000)), ((6041/40000),(9221/20000)), ((11357/20000),(398609/500000)), ((53123/125000),(66037/100000)), ((11357/20000),(398609/500000)), ((278201/500000),(856081/1000000)), ((104367/250000),(517629/1000000)), ((254057/1000000),(442323/1000000)), ((319369/500000),(857827/1000000)), ((289427/500000),(220/251)), ((190841/250000),1), ((154123/1000000),(445167/1000000)), ((77189/500000),(153599/500000)), ((689677/1000000),1)]
def cutGroup7 : List Cut := [⟨12,9,true,(289427/500000)⟩, ⟨13,2,true,(11357/20000)⟩, ⟨13,4,false,(398609/500000)⟩, ⟨14,11,false,(445167/1000000)⟩, ⟨16,5,false,(856081/1000000)⟩, ⟨17,0,false,(110669/200000)⟩, ⟨17,5,true,(278201/500000)⟩, ⟨17,12,true,(77189/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((2437/8000),(266689/500000)), ((42161/250000),(10917/25000)), ((11357/20000),(398609/500000)), ((54989/125000),(66037/100000)), ((11357/20000),(398609/500000)), ((607361/1000000),(856081/1000000)), ((104367/250000),(517629/1000000)), ((254057/1000000),(442323/1000000)), ((319369/500000),(857827/1000000)), ((289427/500000),(220/251)), ((190841/250000),1), ((102891/500000),(445167/1000000)), ((77189/500000),(153599/500000)), ((689677/1000000),1)]
def cutGroup8 : List Cut := [⟨18,1,true,(77189/500000)⟩, ⟨19,1,false,(10917/25000)⟩, ⟨19,3,true,(54989/125000)⟩, ⟨20,0,false,(266689/500000)⟩, ⟨0,0,true,(2437/8000)⟩, ⟨24,1,true,(42161/250000)⟩, ⟨25,11,true,(102891/500000)⟩, ⟨26,5,true,(607361/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((2437/8000),(266689/500000)), ((42161/250000),(10917/25000)), ((11357/20000),(779121/1000000)), ((54989/125000),(74231/125000)), ((585469/1000000),(176287/250000)), ((607361/1000000),(856081/1000000)), ((104367/250000),(517629/1000000)), ((254057/1000000),(442323/1000000)), ((319369/500000),(857827/1000000)), ((289427/500000),(220/251)), ((168669/200000),1), ((102891/500000),(445167/1000000)), ((42161/250000),(153599/500000)), ((689677/1000000),1)]
def cutGroup9 : List Cut := [⟨26,12,true,(42161/250000)⟩, ⟨1,4,true,(585469/1000000)⟩, ⟨27,2,false,(39771/50000)⟩, ⟨27,10,true,(168669/200000)⟩, ⟨28,2,false,(779121/1000000)⟩, ⟨28,4,false,(757409/1000000)⟩, ⟨29,4,false,(176287/250000)⟩, ⟨4,3,false,(74231/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((2437/8000),(266689/500000)), ((42161/250000),(10917/25000)), ((11357/20000),(779121/1000000)), ((54989/125000),(74231/125000)), ((585469/1000000),(176287/250000)), ((607361/1000000),(49183/62500)), ((104367/250000),(517629/1000000)), ((131777/500000),(442323/1000000)), ((319369/500000),(393163/500000)), ((289427/500000),(159047/200000)), ((168669/200000),1), ((102891/500000),(20911/50000)), ((42161/250000),(153599/500000)), ((13018/15625),(969773/1000000))]
def cutGroup10 : List Cut := [⟨4,13,false,(969773/1000000)⟩, ⟨30,5,false,(49183/62500)⟩, ⟨30,13,true,(13018/15625)⟩, ⟨5,11,false,(20911/50000)⟩, ⟨32,8,false,(393163/500000)⟩, ⟨32,9,false,(405369/500000)⟩, ⟨34,9,false,(159047/200000)⟩, ⟨35,7,true,(131777/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((372927/1000000),(266689/500000)), ((38479/100000),(10917/25000)), ((11357/20000),(779121/1000000)), ((54989/125000),(74231/125000)), ((9762/15625),(176287/250000)), ((607361/1000000),(49183/62500)), ((104367/250000),(224501/500000)), ((75843/250000),(24519/62500)), ((322507/500000),(393163/500000)), ((289427/500000),(159047/200000)), ((168669/200000),1), ((102891/500000),(20911/50000)), ((42161/250000),(63157/250000)), ((13018/15625),(969773/1000000))]
def cutGroup11 : List Cut := [⟨35,8,true,(322507/500000)⟩, ⟨33,7,true,(75843/250000)⟩, ⟨7,0,true,(372927/1000000)⟩, ⟨7,7,false,(24519/62500)⟩, ⟨8,1,true,(38479/100000)⟩, ⟨8,4,true,(9762/15625)⟩, ⟨8,6,false,(224501/500000)⟩, ⟨9,12,false,(63157/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨10,8,true,(693797/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state90, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state90, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor11.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor11 (by simp [coordinateFactors])) (by decide +kernel)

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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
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
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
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
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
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
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  exact coordinate_false p hbox hs hstate90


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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmpppmpp
