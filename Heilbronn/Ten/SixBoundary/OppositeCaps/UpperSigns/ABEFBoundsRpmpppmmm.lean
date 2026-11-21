module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmppp

/-! The scalar contradiction of the AB/EF route BoundsRpmpppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRpmpppmmm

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

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,8,9), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (343342967453/605000000000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,9), false, (189/251)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (143881391/251000000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (19290539353/94909375000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,8), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 4 9 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 2 7 0 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 38, 33], ⟨areaIndex (3,4,7), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [81, 49, 80, 55, 11], ⟨areaIndex (0,2,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [64, 54, 60, 59, 11], ⟨areaIndex (2,3,5), true, (29603/250000)⟩⟩, ⟨.polynomial 3, [62, 57, 61, 58, 8], ⟨areaIndex (2,3,4), true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [61, 49, 58, 57, 11], ⟨areaIndex (2,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [81, 46, 78, 48, 20], ⟨areaIndex (3,5,8), true, (17471/125000)⟩⟩, ⟨.polynomial 6, [48, 41, 46, 43, 7], ⟨areaIndex (3,4,6), true, (11851/125000)⟩⟩, ⟨.polynomial 7, [3, 38, 61, 50, 18], ⟨areaIndex (3,4,9), true, (73633/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,9), true, (73633/250000)⟩, ⟨areaIndex (3,4,6), true, (11851/125000)⟩, ⟨areaIndex (3,5,8), true, (17471/125000)⟩, ⟨areaIndex (2,4,6), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (103239/1000000)⟩, ⟨areaIndex (2,3,5), true, (29603/250000)⟩, ⟨areaIndex (0,2,9), true, (103239/1000000)⟩, ⟨areaIndex (3,4,7), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 39, 62, 40, 19], ⟨areaIndex (4,8,9), true, (106073/1000000)⟩⟩, ⟨.polynomial 9, [65, 34, 63, 39, 9], ⟨areaIndex (2,4,7), true, (180709/1000000)⟩⟩, ⟨.polynomial 10, [52, 36, 51, 40, 9], ⟨areaIndex (4,1,8), true, (30879/250000)⟩⟩, ⟨.polynomial 11, [53, 36, 3, 41, 11], ⟨areaIndex (3,4,7), true, (29041/250000)⟩⟩, ⟨.polynomial 12, [9, 43, 64, 55, 23], ⟨areaIndex (3,5,9), true, (32193/250000)⟩⟩, ⟨.polynomial 13, [52, 46, 51, 47, 17], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 14, [93, 43, 78, 70, 20], ⟨areaIndex (0,4,1), true, (115271/1000000)⟩⟩, ⟨.polynomial 15, [13, 44, 79, 69, 28], ⟨areaIndex (2,1,9), true, (55607/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,1,9), true, (55607/500000)⟩, ⟨areaIndex (0,4,1), true, (115271/1000000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (3,5,9), true, (32193/250000)⟩, ⟨areaIndex (3,4,7), true, (29041/250000)⟩, ⟨areaIndex (4,1,8), true, (30879/250000)⟩, ⟨areaIndex (2,4,7), true, (180709/1000000)⟩, ⟨areaIndex (4,8,9), true, (106073/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [69, 85, 61, 88, 68, 87, 35], ⟨areaIndex (5,6,9), true, (112813/1000000)⟩⟩, ⟨.polynomial 17, [46, 95, 1, 88, 71, 84, 27], ⟨areaIndex (0,6,9), true, (719/6250)⟩⟩, ⟨.polynomial 18, [73, 0, 9, 96, 72, 81, 23], ⟨areaIndex (0,4,6), true, (97097/1000000)⟩⟩, ⟨.polynomial 19, [62, 86, 53, 94, 58, 0, 22], ⟨areaIndex (0,5,6), true, (53111/500000)⟩⟩, ⟨.polynomial 20, [50, 14, 46, 59, 9, 58, 24], ⟨areaIndex (1,7,8), true, (22223/200000)⟩⟩, ⟨.polynomial 21, [51, 8, 46, 60, 50, 59, 25], ⟨areaIndex (1,7,9), true, (134461/1000000)⟩⟩, ⟨.polynomial 22, [53, 82, 74, 10, 76, 60, 33], ⟨areaIndex (3,7,9), true, (38261/250000)⟩⟩, ⟨.polynomial 23, [19, 45, 77, 61, 81, 56, 25], ⟨areaIndex (2,5,7), true, (477/4000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,7), true, (477/4000)⟩, ⟨areaIndex (3,7,9), true, (38261/250000)⟩, ⟨areaIndex (1,7,9), true, (134461/1000000)⟩, ⟨areaIndex (1,7,8), true, (22223/200000)⟩, ⟨areaIndex (0,5,6), true, (53111/500000)⟩, ⟨areaIndex (0,4,6), true, (97097/1000000)⟩, ⟨areaIndex (0,6,9), true, (719/6250)⟩, ⟨areaIndex (5,6,9), true, (112813/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78, 87, 93, 70, 22, 52, 43], ⟨areaIndex (6,8,9), true, (72529/500000)⟩⟩, ⟨.polynomial 25, [100, 6, 18], ⟨areaIndex (0,3,4), true, (56981/200000)⟩⟩, ⟨.polynomial 26, [16, 2, 59], ⟨areaIndex (2,4,5), true, (392959/1000000)⟩⟩, ⟨.polynomial 27, [17, 36, 52], ⟨areaIndex (2,7,9), false, (301393/500000)⟩⟩, ⟨.polynomial 28, [81, 73, 11], ⟨areaIndex (2,5,9), true, (298813/1000000)⟩⟩, ⟨.polynomial 29, [75, 74, 4], ⟨areaIndex (2,8,9), true, (165529/500000)⟩⟩, ⟨.polynomial 30, [18, 68, 63], ⟨areaIndex (3,4,5), true, (75541/250000)⟩⟩, ⟨.polynomial 31, [19, 8, 56], ⟨areaIndex (3,4,9), true, (11319/31250)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,9), true, (11319/31250)⟩, ⟨areaIndex (3,4,5), true, (75541/250000)⟩, ⟨areaIndex (2,8,9), true, (165529/500000)⟩, ⟨areaIndex (2,5,9), true, (298813/1000000)⟩, ⟨areaIndex (2,7,9), false, (301393/500000)⟩, ⟨areaIndex (2,4,5), true, (392959/1000000)⟩, ⟨areaIndex (0,3,4), true, (56981/200000)⟩, ⟨areaIndex (6,8,9), true, (72529/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [65, 62, 18], ⟨areaIndex (4,5,1), true, (59931/200000)⟩⟩, ⟨.polynomial 33, [63, 58, 11], ⟨areaIndex (4,1,9), true, (320461/1000000)⟩⟩, ⟨.polynomial 34, [30], ⟨areaIndex (2,3,1), true, (103239/1000000)⟩⟩, ⟨.polynomial 35, [2], ⟨areaIndex (3,4,1), false, (140069/200000)⟩⟩, ⟨.polynomial 36, [5], ⟨areaIndex (3,5,1), false, (174459/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [56, 32, 18, 115, 110, 96, 78], ⟨areaIndex (3,6,8), true, (62697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [56, 91, 18, 116, 12, 34, 7], ⟨areaIndex (3,4,6), true, (19317/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [57, 92, 19, 117, 113, 99, 77], ⟨areaIndex (3,6,7), true, (118069/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,4,6), true, (19317/125000)⟩, ⟨areaIndex (3,6,8), true, (62697/500000)⟩, ⟨areaIndex (3,5,1), false, (174459/250000)⟩, ⟨areaIndex (3,4,1), false, (140069/200000)⟩, ⟨areaIndex (2,3,1), true, (103239/1000000)⟩, ⟨areaIndex (4,1,9), true, (320461/1000000)⟩, ⟨areaIndex (4,5,1), true, (59931/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [57, 86, 103, 118, 25, 96, 29], ⟨areaIndex (4,1,6), true, (166553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [58, 87, 104, 119, 111, 31, 67], ⟨areaIndex (4,6,7), true, (107171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [59, 88, 105, 120, 108, 92, 21], ⟨areaIndex (1,6,7), true, (6299/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [58, 4, 24, 118, 107, 79, 9], ⟨areaIndex (1,6,9), true, (3493/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,4, true⟩, [58, 6, 107, 119, 63, 40, 99], ⟨areaIndex (2,4,6), false, (435319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [59, 7, 108, 120, 113, 84, 69], ⟨areaIndex (5,1,6), true, (164363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,7, true⟩, [58, 81, 91, 107, 22, 84, 68], ⟨areaIndex (5,6,7), true, (48121/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [57, 6, 98, 42, 18, 78, 70], ⟨areaIndex (5,6,9), true, (33027/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,6,9), true, (33027/250000)⟩, ⟨areaIndex (5,6,7), true, (48121/500000)⟩, ⟨areaIndex (5,1,6), true, (164363/1000000)⟩, ⟨areaIndex (2,4,6), false, (435319/1000000)⟩, ⟨areaIndex (1,6,9), true, (3493/25000)⟩, ⟨areaIndex (1,6,7), true, (6299/50000)⟩, ⟨areaIndex (4,6,7), true, (107171/1000000)⟩, ⟨areaIndex (4,1,6), true, (166553/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [57, 75, 93, 43, 127, 33, 112], ⟨areaIndex (0,1,6), true, (95363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [58, 74, 93, 39, 68, 65], ⟨areaIndex (0,2,7), false, (296357/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [59, 75, 94, 40, 129, 35, 114], ⟨areaIndex (0,1,7), true, (100089/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [59, 5, 102, 104, 47, 20, 93], ⟨areaIndex (3,4,6), true, (160867/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [24, 72, 97, 99, 42, 106], ⟨areaIndex (2,4,6), true, (134953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [57, 86, 91, 41, 114, 0, 106], ⟨areaIndex (2,6,7), true, (49889/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [58, 87, 92, 42, 112, 108, 25], ⟨areaIndex (2,7,9), true, (87513/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [59, 88, 93, 43, 19, 18], ⟨areaIndex (3,1,7), false, (14667/25000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,1,7), false, (14667/25000)⟩, ⟨areaIndex (2,7,9), true, (87513/250000)⟩, ⟨areaIndex (2,6,7), true, (49889/500000)⟩, ⟨areaIndex (2,4,6), true, (134953/1000000)⟩, ⟨areaIndex (3,4,6), true, (160867/1000000)⟩, ⟨areaIndex (0,1,7), true, (100089/1000000)⟩, ⟨areaIndex (0,2,7), false, (296357/500000)⟩, ⟨areaIndex (0,1,6), true, (95363/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [60, 89, 94, 44, 95, 23], ⟨areaIndex (5,1,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [61, 90, 95, 45, 93, 23, 80], ⟨areaIndex (1,7,9), true, (31961/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [62, 91, 96, 46, 93, 85, 10], ⟨areaIndex (6,7,9), true, (26189/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 16, 19, 96, 140, 138, 136], ⟨areaIndex (0,2,6), true, (30621/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 17, 20, 97, 101, 49, 86], ⟨areaIndex (4,6,8), true, (99141/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [61, 3, 86, 91, 42, 12, 43], ⟨areaIndex (0,6,7), true, (99023/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [62, 4, 87, 92, 58, 27, 120], ⟨areaIndex (2,3,7), true, (131637/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, false⟩, [63, 5, 88, 93, 73, 69], ⟨areaIndex (2,1,7), false, (13699/20000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,1,7), false, (13699/20000)⟩, ⟨areaIndex (2,3,7), true, (131637/1000000)⟩, ⟨areaIndex (0,6,7), true, (99023/1000000)⟩, ⟨areaIndex (4,6,8), true, (99141/1000000)⟩, ⟨areaIndex (0,2,6), true, (30621/250000)⟩, ⟨areaIndex (6,7,9), true, (26189/200000)⟩, ⟨areaIndex (1,7,9), true, (31961/200000)⟩, ⟨areaIndex (5,1,7), true, (1828/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [64, 6, 89, 94, 119, 113, 34], ⟨areaIndex (2,7,8), true, (161517/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [65, 7, 90, 95, 74, 49], ⟨areaIndex (2,7,9), false, (115057/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [66, 8, 91, 96, 108, 34], ⟨areaIndex (3,4,7), true, (127099/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [67, 9, 92, 97, 31, 68], ⟨areaIndex (3,1,7), false, (117103/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [68, 10, 93, 98, 7, 89, 43], ⟨areaIndex (6,7,8), true, (25779/250000)⟩⟩, ⟨.polynomial 37, [9, 50, 16], ⟨areaIndex (0,2,4), true, (177267/500000)⟩⟩, ⟨.polynomial 38, [10, 8, 16], ⟨areaIndex (0,2,7), true, (64257/200000)⟩⟩, ⟨.polynomial 39, [146, 52, 19], ⟨areaIndex (0,3,4), true, (87741/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,4), true, (87741/250000)⟩, ⟨areaIndex (0,2,7), true, (64257/200000)⟩, ⟨areaIndex (0,2,4), true, (177267/500000)⟩, ⟨areaIndex (6,7,8), true, (25779/250000)⟩, ⟨areaIndex (3,1,7), false, (117103/200000)⟩, ⟨areaIndex (3,4,7), true, (127099/1000000)⟩, ⟨areaIndex (2,7,9), false, (115057/200000)⟩, ⟨areaIndex (2,7,8), true, (161517/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 40, [147, 10, 32], ⟨areaIndex (0,3,7), true, (77523/250000)⟩⟩, ⟨.polynomial 41, [148, 136, 35], ⟨areaIndex (0,3,8), true, (155697/500000)⟩⟩, ⟨.polynomial 42, [127, 125, 28], ⟨areaIndex (2,5,1), true, (350363/1000000)⟩⟩, ⟨.polynomial 43, [128, 120, 27], ⟨areaIndex (2,5,9), true, (79527/250000)⟩⟩, ⟨.polynomial 0, [9, 114, 109], ⟨areaIndex (3,4,5), true, (313099/1000000)⟩⟩, ⟨.polynomial 44, [10, 54, 102], ⟨areaIndex (3,4,9), true, (373143/1000000)⟩⟩, ⟨.polynomial 45, [115, 38, 35], ⟨areaIndex (3,1,7), true, (337049/1000000)⟩⟩, ⟨.polynomial 46, [116, 41, 100], ⟨areaIndex (3,1,8), true, (155697/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,1,8), true, (155697/500000)⟩, ⟨areaIndex (3,1,7), true, (337049/1000000)⟩, ⟨areaIndex (3,4,9), true, (373143/1000000)⟩, ⟨areaIndex (3,4,5), true, (313099/1000000)⟩, ⟨areaIndex (2,5,9), true, (79527/250000)⟩, ⟨areaIndex (2,5,1), true, (350363/1000000)⟩, ⟨areaIndex (0,3,8), true, (155697/500000)⟩, ⟨areaIndex (0,3,7), true, (77523/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [117, 115, 36], ⟨areaIndex (3,1,9), true, (8143/25000)⟩⟩, ⟨.polynomial 48, [114, 111, 24], ⟨areaIndex (4,5,1), true, (18937/62500)⟩⟩, ⟨.polynomial 49, [115, 40, 35], ⟨areaIndex (4,5,6), true, (296413/1000000)⟩⟩, ⟨.polynomial 50, [113, 108, 25], ⟨areaIndex (4,1,9), true, (69161/200000)⟩⟩, ⟨.polynomial 51, [42, 109, 25], ⟨areaIndex (4,6,9), true, (82779/250000)⟩⟩, ⟨.polynomial 1, [15, 69, 164, 139, 95], ⟨areaIndex (0,2,9), true, (118621/1000000)⟩⟩, ⟨.polynomial 52, [9, 6, 127, 125, 50], ⟨areaIndex (3,5,8), true, (48893/250000)⟩⟩, ⟨.polynomial 53, [15, 113, 157, 128, 86], ⟨areaIndex (0,4,8), true, (105981/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,4,8), true, (105981/1000000)⟩, ⟨areaIndex (3,5,8), true, (48893/250000)⟩, ⟨areaIndex (0,2,9), true, (118621/1000000)⟩, ⟨areaIndex (4,6,9), true, (82779/250000)⟩, ⟨areaIndex (4,1,9), true, (69161/200000)⟩, ⟨areaIndex (4,5,6), true, (296413/1000000)⟩, ⟨areaIndex (4,5,1), true, (18937/62500)⟩, ⟨areaIndex (3,1,9), true, (8143/25000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [130, 113, 10, 118, 88], ⟨areaIndex (3,4,7), true, (64433/500000)⟩⟩, ⟨.polynomial 14, [168, 5, 153, 145, 95], ⟨areaIndex (0,4,1), true, (126219/1000000)⟩⟩, ⟨.polynomial 54, [10, 6, 9, 79, 54], ⟨areaIndex (1,8,9), true, (132/625)⟩⟩, ⟨.polynomial 55, [144, 6, 136, 8, 46], ⟨areaIndex (5,6,9), true, (134063/1000000)⟩⟩, ⟨.polynomial 15, [6, 8, 156, 146, 105], ⟨areaIndex (2,1,9), true, (125769/1000000)⟩⟩, ⟨.polynomial 17, [9, 33, 0, 74, 147, 44, 103], ⟨areaIndex (0,6,9), true, (137763/1000000)⟩⟩, ⟨.polynomial 18, [149, 0, 85, 34, 148, 157, 99], ⟨areaIndex (0,4,6), true, (25769/250000)⟩⟩, ⟨.polynomial 19, [18, 46, 13, 170, 134, 0, 59], ⟨areaIndex (0,5,6), true, (145333/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,6), true, (145333/1000000)⟩, ⟨areaIndex (0,4,6), true, (25769/250000)⟩, ⟨areaIndex (0,6,9), true, (137763/1000000)⟩, ⟨areaIndex (2,1,9), true, (125769/1000000)⟩, ⟨areaIndex (5,6,9), true, (134063/1000000)⟩, ⟨areaIndex (1,8,9), true, (132/625)⟩, ⟨areaIndex (0,4,1), true, (126219/1000000)⟩, ⟨areaIndex (3,4,7), true, (64433/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [12, 171, 15, 1, 18, 47, 60], ⟨areaIndex (0,6,9), true, (36167/250000)⟩⟩, ⟨.polynomial 57, [13, 23, 16, 9, 19, 162, 61], ⟨areaIndex (0,8,9), true, (50519/200000)⟩⟩, ⟨.polynomial 58, [87, 156, 18, 152, 139, 5, 62], ⟨areaIndex (2,8,9), true, (374479/1000000)⟩⟩, ⟨.polynomial 20, [129, 12, 125, 138, 88, 137, 103], ⟨areaIndex (1,7,8), true, (30033/250000)⟩⟩, ⟨.polynomial 59, [73, 137, 17, 65, 153, 142, 63], ⟨areaIndex (2,4,6), true, (76391/500000)⟩⟩, ⟨.polynomial 60, [47, 21, 32, 66, 36, 138, 33], ⟨areaIndex (2,6,8), true, (969/10000)⟩⟩, ⟨.polynomial 22, [133, 39, 26, 13, 156, 140, 113], ⟨areaIndex (3,7,9), true, (42673/250000)⟩⟩, ⟨.polynomial 61, [142, 128, 24, 134, 141, 19, 105], ⟨areaIndex (5,1,7), true, (1917/15625)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,1,7), true, (1917/15625)⟩, ⟨areaIndex (3,7,9), true, (42673/250000)⟩, ⟨areaIndex (2,6,8), true, (969/10000)⟩, ⟨areaIndex (2,4,6), true, (76391/500000)⟩, ⟨areaIndex (1,7,8), true, (30033/250000)⟩, ⟨areaIndex (2,8,9), true, (374479/1000000)⟩, ⟨areaIndex (0,8,9), true, (50519/200000)⟩, ⟨areaIndex (0,6,9), true, (36167/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [100, 12, 26, 157, 162, 21, 113], ⟨areaIndex (3,5,6), true, (29947/200000)⟩⟩, ⟨.polynomial 63, [94, 0, 25, 22, 146, 59, 69], ⟨areaIndex (5,6,8), true, (180027/1000000)⟩⟩, ⟨.polynomial 64, [46, 11, 5], ⟨areaIndex (0,2,4), true, (189171/500000)⟩⟩, ⟨.polynomial 25, [182, 12, 55], ⟨areaIndex (0,3,4), true, (356943/1000000)⟩⟩, ⟨.polynomial 28, [161, 153, 16], ⟨areaIndex (2,5,9), true, (320063/1000000)⟩⟩, ⟨.polynomial 65, [160, 7, 130], ⟨areaIndex (2,1,8), true, (2829/10000)⟩⟩, ⟨.polynomial 30, [21, 148, 143], ⟨areaIndex (3,4,5), true, (157433/500000)⟩⟩, ⟨.polynomial 31, [22, 8, 136], ⟨areaIndex (3,4,9), true, (196279/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,4,9), true, (196279/500000)⟩, ⟨areaIndex (3,4,5), true, (157433/500000)⟩, ⟨areaIndex (2,1,8), true, (2829/10000)⟩, ⟨areaIndex (2,5,9), true, (320063/1000000)⟩, ⟨areaIndex (0,3,4), true, (356943/1000000)⟩, ⟨areaIndex (0,2,4), true, (189171/500000)⟩, ⟨areaIndex (5,6,8), true, (180027/1000000)⟩, ⟨areaIndex (3,5,6), true, (29947/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [145, 142, 8], ⟨areaIndex (4,5,1), true, (19293/62500)⟩⟩, ⟨.polynomial 66, [42, 47], ⟨areaIndex (0,2,9), true, (14061/100000)⟩⟩, ⟨.polynomial 35, [1], ⟨areaIndex (3,4,1), false, (43207/62500)⟩⟩, ⟨.polynomial 36, [4], ⟨areaIndex (3,5,1), false, (342567/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [135, 15, 21, 56, 42, 175, 157], ⟨areaIndex (3,6,8), true, (141357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [136, 16, 22, 57, 185, 42, 4], ⟨areaIndex (5,1,6), true, (169733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [136, 171, 22, 58, 10, 114, 7], ⟨areaIndex (3,4,6), true, (7/40)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [137, 172, 23, 59, 46, 56, 157], ⟨areaIndex (3,6,7), true, (65199/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,6,7), true, (65199/500000)⟩, ⟨areaIndex (3,4,6), true, (7/40)⟩, ⟨areaIndex (5,1,6), true, (169733/1000000)⟩, ⟨areaIndex (3,6,8), true, (141357/1000000)⟩, ⟨areaIndex (3,5,1), false, (342567/500000)⟩, ⟨areaIndex (3,4,1), false, (43207/62500)⟩, ⟨areaIndex (0,2,9), true, (14061/100000)⟩, ⟨areaIndex (4,5,1), true, (19293/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [137, 18, 183, 60, 139, 175], ⟨areaIndex (2,4,6), false, (411891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [135, 4, 184, 196, 31, 163, 110], ⟨areaIndex (4,1,6), true, (86399/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [136, 5, 185, 197, 71, 43, 22], ⟨areaIndex (1,6,7), true, (70807/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [137, 6, 186, 198, 187, 42, 32], ⟨areaIndex (1,6,9), true, (1497/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [133, 39, 169, 23, 203, 34, 188], ⟨areaIndex (0,1,6), true, (24131/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [134, 150, 70, 115, 204, 35, 189], ⟨areaIndex (0,1,7), true, (53133/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [62, 3, 72, 177, 17, 149, 148], ⟨areaIndex (5,6,9), true, (27989/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [131, 160, 165, 38, 188, 26, 180], ⟨areaIndex (2,6,7), true, (102659/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,6,7), true, (102659/1000000)⟩, ⟨areaIndex (5,6,9), true, (27989/200000)⟩, ⟨areaIndex (0,1,7), true, (53133/500000)⟩, ⟨areaIndex (0,1,6), true, (24131/250000)⟩, ⟨areaIndex (1,6,9), true, (1497/10000)⟩, ⟨areaIndex (1,6,7), true, (70807/500000)⟩, ⟨areaIndex (4,1,6), true, (86399/500000)⟩, ⟨areaIndex (2,4,6), false, (411891/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [132, 161, 166, 39, 186, 182, 19], ⟨areaIndex (2,7,9), true, (355247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [133, 162, 167, 40, 48, 45, 152], ⟨areaIndex (1,7,9), true, (171449/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [134, 163, 168, 41, 165, 45, 3], ⟨areaIndex (6,7,9), true, (4437/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 9, 168, 12, 212, 24, 210], ⟨areaIndex (0,2,6), true, (65693/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [133, 8, 167, 169, 170, 28, 154], ⟨areaIndex (5,6,7), true, (97001/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [133, 3, 158, 163, 38, 8, 36], ⟨areaIndex (0,6,7), true, (53127/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [134, 4, 159, 164, 189, 24, 35], ⟨areaIndex (2,7,8), true, (169163/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [135, 5, 160, 165, 177, 23], ⟨areaIndex (3,4,7), true, (132003/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,4,7), true, (132003/1000000)⟩, ⟨areaIndex (2,7,8), true, (169163/1000000)⟩, ⟨areaIndex (0,6,7), true, (53127/500000)⟩, ⟨areaIndex (5,6,7), true, (97001/1000000)⟩, ⟨areaIndex (0,2,6), true, (65693/500000)⟩, ⟨areaIndex (6,7,9), true, (4437/31250)⟩, ⟨areaIndex (1,7,9), true, (171449/1000000)⟩, ⟨areaIndex (2,7,9), true, (355247/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 67, [4, 199, 34], ⟨areaIndex (0,2,8), true, (160643/500000)⟩⟩, ⟨.polynomial 39, [212, 42, 18], ⟨areaIndex (0,3,4), true, (92769/250000)⟩⟩, ⟨.polynomial 40, [213, 4, 18], ⟨areaIndex (0,3,7), true, (82413/250000)⟩⟩, ⟨.polynomial 41, [214, 202, 22], ⟨areaIndex (0,3,8), true, (327357/1000000)⟩⟩, ⟨.polynomial 42, [193, 191, 22], ⟨areaIndex (2,5,1), true, (355733/1000000)⟩⟩, ⟨.polynomial 43, [194, 186, 14], ⟨areaIndex (2,5,9), true, (65189/200000)⟩⟩, ⟨.polynomial 68, [193, 14, 19], ⟨areaIndex (2,1,7), true, (337273/1000000)⟩⟩, ⟨.polynomial 0, [7, 181, 176], ⟨areaIndex (3,4,5), true, (318003/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,4,5), true, (318003/1000000)⟩, ⟨areaIndex (2,1,7), true, (337273/1000000)⟩, ⟨areaIndex (2,5,9), true, (65189/200000)⟩, ⟨areaIndex (2,5,1), true, (355733/1000000)⟩, ⟨areaIndex (0,3,8), true, (327357/1000000)⟩, ⟨areaIndex (0,3,7), true, (82413/250000)⟩, ⟨areaIndex (0,3,4), true, (92769/250000)⟩, ⟨areaIndex (0,2,8), true, (160643/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 69, [25, 181, 22], ⟨areaIndex (3,4,1), true, (220399/500000)⟩⟩, ⟨.polynomial 44, [9, 42, 170], ⟨areaIndex (3,4,9), true, (79139/200000)⟩⟩, ⟨.polynomial 45, [183, 26, 23], ⟨areaIndex (3,1,7), true, (91253/250000)⟩⟩, ⟨.polynomial 46, [184, 30, 168], ⟨areaIndex (3,1,8), true, (327357/1000000)⟩⟩, ⟨.polynomial 47, [185, 183, 24], ⟨areaIndex (3,1,9), true, (3357/10000)⟩⟩, ⟨.polynomial 49, [182, 107, 16], ⟨areaIndex (4,5,6), true, (74293/250000)⟩⟩, ⟨.polynomial 50, [180, 175, 20], ⟨areaIndex (4,1,9), true, (357449/1000000)⟩⟩, ⟨.polynomial 51, [109, 176, 20], ⟨areaIndex (4,6,9), true, (68431/200000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,6,9), true, (68431/200000)⟩, ⟨areaIndex (4,1,9), true, (357449/1000000)⟩, ⟨areaIndex (4,5,6), true, (74293/250000)⟩, ⟨areaIndex (3,1,9), true, (3357/10000)⟩, ⟨areaIndex (3,1,8), true, (327357/1000000)⟩, ⟨areaIndex (3,1,7), true, (91253/250000)⟩, ⟨areaIndex (3,4,9), true, (79139/200000)⟩, ⟨areaIndex (3,4,1), true, (220399/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 70, [231, 54, 15, 216, 168], ⟨areaIndex (0,1,8), true, (18621/200000)⟩⟩, ⟨.polynomial 2, [149, 11, 211, 126, 162], ⟨areaIndex (2,3,5), true, (40869/250000)⟩⟩, ⟨.polynomial 52, [10, 6, 195, 193, 39], ⟨areaIndex (3,5,8), true, (207679/1000000)⟩⟩, ⟨.polynomial 71, [196, 6, 9, 7, 40], ⟨areaIndex (3,8,9), true, (116267/500000)⟩⟩, ⟨.polynomial 53, [18, 182, 226, 197, 155], ⟨areaIndex (0,4,8), true, (110783/1000000)⟩⟩, ⟨.polynomial 10, [12, 183, 198, 187, 156], ⟨areaIndex (4,1,8), true, (63713/500000)⟩⟩, ⟨.polynomial 11, [13, 183, 12, 188, 158], ⟨areaIndex (3,4,7), true, (33789/250000)⟩⟩, ⟨.polynomial 14, [238, 8, 223, 215, 165], ⟨areaIndex (0,4,1), true, (128127/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,4,1), true, (128127/1000000)⟩, ⟨areaIndex (3,4,7), true, (33789/250000)⟩, ⟨areaIndex (4,1,8), true, (63713/500000)⟩, ⟨areaIndex (0,4,8), true, (110783/1000000)⟩, ⟨areaIndex (3,8,9), true, (116267/500000)⟩, ⟨areaIndex (3,5,8), true, (207679/1000000)⟩, ⟨areaIndex (2,3,5), true, (40869/250000)⟩, ⟨areaIndex (0,1,8), true, (18621/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [12, 9, 11, 2, 45], ⟨areaIndex (1,8,9), true, (11557/50000)⟩⟩, ⟨.polynomial 55, [214, 9, 206, 11, 40], ⟨areaIndex (5,6,9), true, (4511/31250)⟩⟩, ⟨.polynomial 15, [48, 11, 226, 216, 175], ⟨areaIndex (2,1,9), true, (136779/1000000)⟩⟩, ⟨.polynomial 17, [12, 31, 0, 68, 217, 38, 173], ⟨areaIndex (0,6,9), true, (146093/1000000)⟩⟩, ⟨.polynomial 18, [219, 0, 155, 32, 218, 227, 169], ⟨areaIndex (0,4,6), true, (105037/1000000)⟩⟩, ⟨.polynomial 19, [21, 40, 52, 240, 204, 0, 50], ⟨areaIndex (0,5,6), true, (150413/1000000)⟩⟩, ⟨.polynomial 56, [15, 241, 17, 1, 20, 41, 51], ⟨areaIndex (0,6,9), true, (7717/50000)⟩⟩, ⟨.polynomial 57, [16, 27, 18, 10, 21, 14, 52], ⟨areaIndex (0,8,9), true, (5527/20000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,8,9), true, (5527/20000)⟩, ⟨areaIndex (0,6,9), true, (7717/50000)⟩, ⟨areaIndex (0,5,6), true, (150413/1000000)⟩, ⟨areaIndex (0,4,6), true, (105037/1000000)⟩, ⟨areaIndex (0,6,9), true, (146093/1000000)⟩, ⟨areaIndex (2,1,9), true, (136779/1000000)⟩, ⟨areaIndex (5,6,9), true, (4511/31250)⟩, ⟨areaIndex (1,8,9), true, (11557/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 72, [10, 14, 20, 141, 209, 27, 53], ⟨areaIndex (2,5,8), true, (132033/500000)⟩⟩, ⟨.polynomial 73, [44, 34, 232, 26, 16, 41, 119], ⟨areaIndex (1,6,8), true, (48297/500000)⟩⟩, ⟨.polynomial 20, [200, 15, 196, 209, 12, 208, 174], ⟨areaIndex (1,7,8), true, (767/6250)⟩⟩, ⟨.polynomial 59, [144, 208, 21, 136, 224, 26, 55], ⟨areaIndex (2,4,6), true, (157953/1000000)⟩⟩, ⟨.polynomial 74, [225, 24, 66, 137, 3, 209, 56], ⟨areaIndex (2,6,8), true, (53703/500000)⟩⟩, ⟨.polynomial 22, [204, 110, 31, 14, 227, 211, 184], ⟨areaIndex (3,7,9), true, (175127/1000000)⟩⟩, ⟨.polynomial 61, [213, 199, 27, 205, 212, 23, 176], ⟨areaIndex (5,1,7), true, (127077/1000000)⟩⟩, ⟨.polynomial 62, [171, 13, 29, 228, 233, 25, 184], ⟨areaIndex (3,5,6), true, (153581/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,5,6), true, (153581/1000000)⟩, ⟨areaIndex (5,1,7), true, (127077/1000000)⟩, ⟨areaIndex (3,7,9), true, (175127/1000000)⟩, ⟨areaIndex (2,6,8), true, (53703/500000)⟩, ⟨areaIndex (2,4,6), true, (157953/1000000)⟩, ⟨areaIndex (1,7,8), true, (767/6250)⟩, ⟨areaIndex (1,6,8), true, (48297/500000)⟩, ⟨areaIndex (2,5,8), true, (132033/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [18, 0, 28, 26, 217, 58, 61], ⟨areaIndex (5,6,8), true, (95931/500000)⟩⟩, ⟨.polynomial 75, [19, 212, 29, 25, 218, 53, 62], ⟨areaIndex (6,8,9), true, (199301/1000000)⟩⟩, ⟨.polynomial 64, [46, 13, 6], ⟨areaIndex (0,2,4), true, (49297/125000)⟩⟩, ⟨.polynomial 25, [254, 14, 60], ⟨areaIndex (0,3,4), true, (373037/1000000)⟩⟩, ⟨.polynomial 28, [233, 225, 18], ⟨areaIndex (2,5,9), true, (20647/62500)⟩⟩, ⟨.polynomial 65, [232, 8, 11], ⟨areaIndex (2,1,8), true, (297/1000)⟩⟩, ⟨.polynomial 29, [9, 227, 4], ⟨areaIndex (2,8,9), true, (399707/1000000)⟩⟩, ⟨.polynomial 30, [24, 221, 216], ⟨areaIndex (3,4,5), true, (80289/250000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,5), true, (80289/250000)⟩, ⟨areaIndex (2,8,9), true, (399707/1000000)⟩, ⟨areaIndex (2,1,8), true, (297/1000)⟩, ⟨areaIndex (2,5,9), true, (20647/62500)⟩, ⟨areaIndex (0,3,4), true, (373037/1000000)⟩, ⟨areaIndex (0,2,4), true, (49297/125000)⟩, ⟨areaIndex (6,8,9), true, (199301/1000000)⟩, ⟨areaIndex (5,6,8), true, (95931/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [25, 10, 209], ⟨areaIndex (3,4,9), true, (403283/1000000)⟩⟩, ⟨.polynomial 76, [222, 68, 15], ⟨areaIndex (3,1,8), true, (330951/1000000)⟩⟩, ⟨.polynomial 32, [219, 216, 11], ⟨areaIndex (4,5,1), true, (313077/1000000)⟩⟩, ⟨.polynomial 35, [0], ⟨areaIndex (3,4,1), false, (686923/1000000)⟩⟩, ⟨.polynomial 36, [4], ⟨areaIndex (3,5,1), false, (169711/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [208, 17, 24, 57, 49, 248, 230], ⟨areaIndex (3,6,8), true, (18331/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [209, 18, 25, 58, 258, 49, 3], ⟨areaIndex (5,1,6), true, (174901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [209, 244, 25, 59, 11, 187, 7], ⟨areaIndex (3,4,6), true, (181097/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,4,6), true, (181097/1000000)⟩, ⟨areaIndex (5,1,6), true, (174901/1000000)⟩, ⟨areaIndex (3,6,8), true, (18331/125000)⟩, ⟨areaIndex (3,5,1), false, (169711/250000)⟩, ⟨areaIndex (3,4,1), false, (686923/1000000)⟩, ⟨areaIndex (4,5,1), true, (313077/1000000)⟩, ⟨areaIndex (3,1,8), true, (330951/1000000)⟩, ⟨areaIndex (3,4,9), true, (403283/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [210, 245, 26, 60, 53, 129, 230], ⟨areaIndex (3,6,7), true, (133319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [210, 20, 256, 61, 212, 248], ⟨areaIndex (2,4,6), false, (399781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [208, 4, 257, 269, 34, 49, 36], ⟨areaIndex (4,1,6), true, (178237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [209, 5, 258, 270, 69, 48, 24], ⟨areaIndex (1,6,7), true, (150731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [210, 6, 259, 271, 260, 47, 35], ⟨areaIndex (1,6,9), true, (77267/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [206, 45, 242, 25, 276, 37, 261], ⟨areaIndex (0,1,6), true, (96727/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [207, 223, 69, 188, 277, 38, 262], ⟨areaIndex (0,1,7), true, (107237/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [135, 3, 71, 250, 18, 222, 221], ⟨areaIndex (5,6,9), true, (145231/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,6,9), true, (145231/1000000)⟩, ⟨areaIndex (0,1,7), true, (107237/1000000)⟩, ⟨areaIndex (0,1,6), true, (96727/1000000)⟩, ⟨areaIndex (1,6,9), true, (77267/500000)⟩, ⟨areaIndex (1,6,7), true, (150731/1000000)⟩, ⟨areaIndex (4,1,6), true, (178237/1000000)⟩, ⟨areaIndex (2,4,6), false, (399781/1000000)⟩, ⟨areaIndex (3,6,7), true, (133319/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [204, 233, 238, 41, 261, 28, 253], ⟨areaIndex (2,6,7), true, (51747/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [205, 234, 239, 42, 259, 255, 20], ⟨areaIndex (2,7,9), true, (11191/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [206, 235, 240, 43, 53, 51, 225], ⟨areaIndex (1,7,9), true, (87471/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [207, 236, 241, 44, 238, 51, 3], ⟨areaIndex (6,7,9), true, (72761/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 9, 241, 12, 285, 25, 283], ⟨areaIndex (0,2,6), true, (66901/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [206, 8, 240, 242, 243, 30, 227], ⟨areaIndex (5,6,7), true, (12199/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [206, 3, 231, 236, 41, 8, 39], ⟨areaIndex (0,6,7), true, (108561/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [207, 4, 232, 237, 262, 25, 24], ⟨areaIndex (2,7,8), true, (175517/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,7,8), true, (175517/1000000)⟩, ⟨areaIndex (0,6,7), true, (108561/1000000)⟩, ⟨areaIndex (5,6,7), true, (12199/125000)⟩, ⟨areaIndex (0,2,6), true, (66901/500000)⟩, ⟨areaIndex (6,7,9), true, (72761/500000)⟩, ⟨areaIndex (1,7,9), true, (87471/500000)⟩, ⟨areaIndex (2,7,9), true, (11191/31250)⟩, ⟨areaIndex (2,6,7), true, (51747/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [208, 5, 233, 238, 63, 23], ⟨areaIndex (3,4,7), true, (68191/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [209, 6, 234, 239, 250, 23, 53], ⟨areaIndex (3,7,8), true, (19249/125000)⟩⟩, ⟨.polynomial 67, [5, 273, 37], ⟨areaIndex (0,2,8), true, (5222/15625)⟩⟩, ⟨.polynomial 39, [286, 46, 19], ⟨areaIndex (0,3,4), true, (189567/500000)⟩⟩, ⟨.polynomial 40, [287, 5, 19], ⟨areaIndex (0,3,7), true, (2093/6250)⟩⟩, ⟨.polynomial 41, [288, 276, 23], ⟨areaIndex (0,3,8), true, (41581/125000)⟩⟩, ⟨.polynomial 77, [42, 265, 19], ⟨areaIndex (2,4,1), true, (42919/100000)⟩⟩, ⟨.polynomial 42, [268, 266, 24], ⟨areaIndex (2,5,1), true, (360901/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,5,1), true, (360901/1000000)⟩, ⟨areaIndex (2,4,1), true, (42919/100000)⟩, ⟨areaIndex (0,3,8), true, (41581/125000)⟩, ⟨areaIndex (0,3,7), true, (2093/6250)⟩, ⟨areaIndex (0,3,4), true, (189567/500000)⟩, ⟨areaIndex (0,2,8), true, (5222/15625)⟩, ⟨areaIndex (3,7,8), true, (19249/125000)⟩, ⟨areaIndex (3,4,7), true, (68191/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 43, [269, 261, 16], ⟨areaIndex (2,5,9), true, (331231/1000000)⟩⟩, ⟨.polynomial 68, [268, 16, 21], ⟨areaIndex (2,1,7), true, (13889/40000)⟩⟩, ⟨.polynomial 0, [9, 256, 251], ⟨areaIndex (3,4,5), true, (161191/500000)⟩⟩, ⟨.polynomial 69, [27, 256, 24], ⟨areaIndex (3,4,1), true, (226167/500000)⟩⟩, ⟨.polynomial 44, [11, 46, 245], ⟨areaIndex (3,4,9), true, (404509/1000000)⟩⟩, ⟨.polynomial 45, [258, 28, 25], ⟨areaIndex (3,1,7), true, (7541/20000)⟩⟩, ⟨.polynomial 46, [259, 32, 52], ⟨areaIndex (3,1,8), true, (168121/500000)⟩⟩, ⟨.polynomial 47, [260, 258, 26], ⟨areaIndex (3,1,9), true, (170267/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,1,9), true, (170267/500000)⟩, ⟨areaIndex (3,1,8), true, (168121/500000)⟩, ⟨areaIndex (3,1,7), true, (7541/20000)⟩, ⟨areaIndex (3,4,9), true, (404509/1000000)⟩, ⟨areaIndex (3,4,1), true, (226167/500000)⟩, ⟨areaIndex (3,4,5), true, (161191/500000)⟩, ⟨areaIndex (2,1,7), true, (13889/40000)⟩, ⟨areaIndex (2,5,9), true, (331231/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [257, 182, 18], ⟨areaIndex (4,5,6), true, (297763/1000000)⟩⟩, ⟨.polynomial 50, [255, 250, 22], ⟨areaIndex (4,1,9), true, (180471/500000)⟩⟩, ⟨.polynomial 51, [184, 251, 22], ⟨areaIndex (4,6,9), true, (345693/1000000)⟩⟩, ⟨.polynomial 70, [306, 59, 16, 291, 243], ⟨areaIndex (0,1,8), true, (19811/200000)⟩⟩, ⟨.polynomial 2, [224, 11, 286, 201, 237], ⟨areaIndex (2,3,5), true, (82049/500000)⟩⟩, ⟨.polynomial 52, [10, 6, 270, 268, 41], ⟨areaIndex (3,5,8), true, (215263/1000000)⟩⟩, ⟨.polynomial 71, [271, 6, 9, 7, 42], ⟨areaIndex (3,8,9), true, (122053/500000)⟩⟩, ⟨.polynomial 53, [19, 257, 301, 272, 230], ⟨areaIndex (0,4,8), true, (56353/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,4,8), true, (56353/500000)⟩, ⟨areaIndex (3,8,9), true, (122053/500000)⟩, ⟨areaIndex (3,5,8), true, (215263/1000000)⟩, ⟨areaIndex (2,3,5), true, (82049/500000)⟩, ⟨areaIndex (0,1,8), true, (19811/200000)⟩, ⟨areaIndex (4,6,9), true, (345693/1000000)⟩, ⟨areaIndex (4,1,9), true, (180471/500000)⟩, ⟨areaIndex (4,5,6), true, (297763/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 9, [17, 257, 286, 262, 232], ⟨areaIndex (2,4,7), true, (4537/25000)⟩⟩, ⟨.polynomial 10, [13, 259, 274, 263, 232], ⟨areaIndex (4,1,8), true, (6509/50000)⟩⟩, ⟨.polynomial 11, [14, 259, 13, 264, 234], ⟨areaIndex (3,4,7), true, (34611/250000)⟩⟩, ⟨.polynomial 14, [314, 9, 299, 20, 241], ⟨areaIndex (0,4,1), true, (64741/500000)⟩⟩, ⟨.polynomial 54, [13, 10, 12, 2, 48], ⟨areaIndex (1,8,9), true, (60303/250000)⟩⟩, ⟨.polynomial 55, [290, 10, 282, 12, 43], ⟨areaIndex (5,6,9), true, (29937/200000)⟩⟩, ⟨.polynomial 78, [16, 264, 28, 268, 237], ⟨areaIndex (1,7,8), true, (7923/62500)⟩⟩, ⟨.polynomial 18, [294, 72, 230, 34, 293, 302, 244], ⟨areaIndex (0,4,6), true, (21241/200000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,4,6), true, (21241/200000)⟩, ⟨areaIndex (1,7,8), true, (7923/62500)⟩, ⟨areaIndex (5,6,9), true, (29937/200000)⟩, ⟨areaIndex (1,8,9), true, (60303/250000)⟩, ⟨areaIndex (0,4,1), true, (64741/500000)⟩, ⟨areaIndex (3,4,7), true, (34611/250000)⟩, ⟨areaIndex (4,1,8), true, (6509/50000)⟩, ⟨areaIndex (2,4,7), true, (4537/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 19, [21, 42, 53, 315, 279, 0, 52], ⟨areaIndex (0,5,6), true, (767/5000)⟩⟩, ⟨.polynomial 56, [15, 316, 17, 1, 20, 43, 53], ⟨areaIndex (0,6,9), true, (39619/250000)⟩⟩, ⟨.polynomial 57, [16, 28, 18, 10, 21, 14, 54], ⟨areaIndex (0,8,9), true, (9031/31250)⟩⟩, ⟨.polynomial 72, [9, 14, 20, 216, 284, 27, 55], ⟨areaIndex (2,5,8), true, (272309/1000000)⟩⟩, ⟨.polynomial 73, [46, 36, 307, 26, 16, 43, 194], ⟨areaIndex (1,6,8), true, (5021/50000)⟩⟩, ⟨.polynomial 59, [218, 282, 20, 210, 298, 25, 56], ⟨areaIndex (2,4,6), true, (161087/1000000)⟩⟩, ⟨.polynomial 74, [299, 23, 69, 211, 2, 283, 57], ⟨areaIndex (2,6,8), true, (28137/250000)⟩⟩, ⟨.polynomial 22, [278, 184, 30, 12, 301, 285, 258], ⟨areaIndex (3,7,9), true, (8887/50000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,7,9), true, (8887/50000)⟩, ⟨areaIndex (2,6,8), true, (28137/250000)⟩, ⟨areaIndex (2,4,6), true, (161087/1000000)⟩, ⟨areaIndex (1,6,8), true, (5021/50000)⟩, ⟨areaIndex (2,5,8), true, (272309/1000000)⟩, ⟨areaIndex (0,8,9), true, (9031/31250)⟩, ⟨areaIndex (0,6,9), true, (39619/250000)⟩, ⟨areaIndex (0,5,6), true, (767/5000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 61, [287, 273, 26, 279, 286, 22, 250], ⟨areaIndex (5,1,7), true, (64399/500000)⟩⟩, ⟨.polynomial 62, [245, 11, 28, 302, 307, 24, 258], ⟨areaIndex (3,5,6), true, (155333/1000000)⟩⟩, ⟨.polynomial 63, [16, 0, 27, 25, 291, 59, 62], ⟨areaIndex (5,6,8), true, (49717/250000)⟩⟩, ⟨.polynomial 75, [17, 286, 28, 24, 292, 54, 63], ⟨areaIndex (6,8,9), true, (207759/1000000)⟩⟩, ⟨.polynomial 64, [47, 12, 6], ⟨areaIndex (0,2,4), true, (200547/500000)⟩⟩, ⟨.polynomial 25, [328, 13, 61], ⟨areaIndex (0,3,4), true, (190151/500000)⟩⟩, ⟨.polynomial 79, [8, 305, 59], ⟨areaIndex (2,4,1), true, (108081/250000)⟩⟩, ⟨.polynomial 28, [308, 300, 17], ⟨areaIndex (2,5,9), true, (67137/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,5,9), true, (67137/200000)⟩, ⟨areaIndex (2,4,1), true, (108081/250000)⟩, ⟨areaIndex (0,3,4), true, (190151/500000)⟩, ⟨areaIndex (0,2,4), true, (200547/500000)⟩, ⟨areaIndex (6,8,9), true, (207759/1000000)⟩, ⟨areaIndex (5,6,8), true, (49717/250000)⟩, ⟨areaIndex (3,5,6), true, (155333/1000000)⟩, ⟨areaIndex (5,1,7), true, (64399/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 65, [307, 9, 11], ⟨areaIndex (2,1,8), true, (19123/62500)⟩⟩, ⟨.polynomial 29, [10, 302, 5], ⟨areaIndex (2,8,9), true, (413307/1000000)⟩⟩, ⟨.polynomial 30, [23, 296, 291], ⟨areaIndex (3,4,5), true, (81111/250000)⟩⟩, ⟨.polynomial 31, [24, 11, 284], ⟨areaIndex (3,4,9), true, (12787/31250)⟩⟩, ⟨.polynomial 76, [297, 70, 15], ⟨areaIndex (3,1,8), true, (85017/250000)⟩⟩, ⟨.polynomial 32, [294, 291, 12], ⟨areaIndex (4,5,1), true, (157399/500000)⟩⟩, ⟨.polynomial 35, [0], ⟨areaIndex (3,4,1), false, (342601/500000)⟩⟩, ⟨.polynomial 36, [4], ⟨areaIndex (3,5,1), false, (168889/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,5,1), false, (168889/250000)⟩, ⟨areaIndex (3,4,1), false, (342601/500000)⟩, ⟨areaIndex (4,5,1), true, (157399/500000)⟩, ⟨areaIndex (3,1,8), true, (85017/250000)⟩, ⟨areaIndex (3,4,9), true, (12787/31250)⟩, ⟨areaIndex (3,4,5), true, (81111/250000)⟩, ⟨areaIndex (2,8,9), true, (413307/1000000)⟩, ⟨areaIndex (2,1,8), true, (19123/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [283, 18, 24, 59, 332, 48, 2], ⟨areaIndex (5,1,6), true, (35449/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [283, 318, 24, 60, 11, 261, 6], ⟨areaIndex (3,4,6), true, (183477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [284, 319, 25, 61, 53, 203, 304], ⟨areaIndex (3,6,7), true, (13419/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [285, 320, 26, 62, 53, 326, 37], ⟨areaIndex (3,6,8), true, (149009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [285, 21, 331, 63, 287, 323], ⟨areaIndex (2,4,6), false, (198247/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [286, 22, 332, 64, 339, 36, 295], ⟨areaIndex (4,6,7), true, (3353/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [284, 2, 333, 345, 34, 50, 36], ⟨areaIndex (4,1,6), true, (181759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [285, 3, 334, 346, 72, 49, 32], ⟨areaIndex (1,6,7), true, (153987/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,6,7), true, (153987/1000000)⟩, ⟨areaIndex (4,1,6), true, (181759/1000000)⟩, ⟨areaIndex (4,6,7), true, (3353/31250)⟩, ⟨areaIndex (2,4,6), false, (198247/500000)⟩, ⟨areaIndex (3,6,8), true, (149009/1000000)⟩, ⟨areaIndex (3,6,7), true, (13419/100000)⟩, ⟨areaIndex (3,4,6), true, (183477/1000000)⟩, ⟨areaIndex (5,1,6), true, (35449/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [286, 4, 335, 347, 336, 48, 35], ⟨areaIndex (1,6,9), true, (78471/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [282, 46, 318, 27, 352, 37, 337], ⟨areaIndex (0,1,6), true, (9687/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [283, 299, 72, 41, 293, 290], ⟨areaIndex (0,2,7), false, (592611/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [284, 300, 73, 42, 354, 39, 339], ⟨areaIndex (0,1,7), true, (21581/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [280, 309, 314, 41, 337, 30, 329], ⟨areaIndex (2,6,7), true, (104001/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [281, 310, 315, 42, 335, 331, 21], ⟨areaIndex (2,7,9), true, (44961/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [282, 311, 316, 43, 54, 52, 301], ⟨areaIndex (1,7,9), true, (5509/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [283, 312, 317, 44, 314, 52, 41], ⟨areaIndex (6,7,9), true, (147463/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (6,7,9), true, (147463/1000000)⟩, ⟨areaIndex (1,7,9), true, (5509/31250)⟩, ⟨areaIndex (2,7,9), true, (44961/125000)⟩, ⟨areaIndex (2,6,7), true, (104001/1000000)⟩, ⟨areaIndex (0,1,7), true, (21581/200000)⟩, ⟨areaIndex (0,2,7), false, (592611/1000000)⟩, ⟨areaIndex (0,1,6), true, (9687/100000)⟩, ⟨areaIndex (1,6,9), true, (78471/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 9, 317, 14, 361, 27, 359], ⟨areaIndex (0,2,6), true, (4213/31250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [282, 8, 316, 318, 319, 32, 303], ⟨areaIndex (5,6,7), true, (3057/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [282, 3, 307, 312, 42, 8, 40], ⟨areaIndex (0,6,7), true, (109683/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [283, 4, 308, 313, 28, 337], ⟨areaIndex (2,4,7), true, (90993/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [284, 5, 309, 314, 339, 27, 26], ⟨areaIndex (2,7,8), true, (44791/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [285, 6, 310, 315, 65, 25], ⟨areaIndex (3,4,7), true, (87/625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [286, 7, 311, 316, 327, 25, 55], ⟨areaIndex (3,7,8), true, (31467/200000)⟩⟩, ⟨.polynomial 67, [6, 350, 40], ⟨areaIndex (0,2,8), true, (85091/250000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,2,8), true, (85091/250000)⟩, ⟨areaIndex (3,7,8), true, (31467/200000)⟩, ⟨areaIndex (3,4,7), true, (87/625)⟩, ⟨areaIndex (2,7,8), true, (44791/250000)⟩, ⟨areaIndex (2,4,7), true, (90993/500000)⟩, ⟨areaIndex (0,6,7), true, (109683/1000000)⟩, ⟨areaIndex (5,6,7), true, (3057/31250)⟩, ⟨areaIndex (0,2,6), true, (4213/31250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 39, [363, 48, 22], ⟨areaIndex (0,3,4), true, (191341/500000)⟩⟩, ⟨.polynomial 40, [364, 6, 22], ⟨areaIndex (0,3,7), true, (336873/1000000)⟩⟩, ⟨.polynomial 41, [365, 353, 22], ⟨areaIndex (0,3,8), true, (335009/1000000)⟩⟩, ⟨.polynomial 80, [7, 267, 324], ⟨areaIndex (2,4,5), true, (98559/250000)⟩⟩, ⟨.polynomial 77, [46, 343, 21], ⟨areaIndex (2,4,1), true, (217923/500000)⟩⟩, ⟨.polynomial 42, [346, 344, 28], ⟨areaIndex (2,5,1), true, (72649/200000)⟩⟩, ⟨.polynomial 68, [345, 17, 22], ⟨areaIndex (2,1,7), true, (87747/250000)⟩⟩, ⟨.polynomial 0, [9, 333, 328], ⟨areaIndex (3,4,5), true, (813/2500)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,4,5), true, (813/2500)⟩, ⟨areaIndex (2,1,7), true, (87747/250000)⟩, ⟨areaIndex (2,5,1), true, (72649/200000)⟩, ⟨areaIndex (2,4,1), true, (217923/500000)⟩, ⟨areaIndex (2,4,5), true, (98559/250000)⟩, ⟨areaIndex (0,3,8), true, (335009/1000000)⟩, ⟨areaIndex (0,3,7), true, (336873/1000000)⟩, ⟨areaIndex (0,3,4), true, (191341/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 69, [30, 333, 25], ⟨areaIndex (3,4,1), true, (114559/250000)⟩⟩, ⟨.polynomial 44, [11, 49, 322], ⟨areaIndex (3,4,9), true, (20497/50000)⟩⟩, ⟨.polynomial 81, [48, 335, 33], ⟨areaIndex (3,5,1), true, (212789/500000)⟩⟩, ⟨.polynomial 45, [336, 32, 27], ⟨areaIndex (3,1,7), true, (381177/1000000)⟩⟩, ⟨.polynomial 46, [337, 32, 55], ⟨areaIndex (3,1,8), true, (342429/1000000)⟩⟩, ⟨.polynomial 47, [338, 336, 28], ⟨areaIndex (3,1,9), true, (171471/500000)⟩⟩, ⟨.polynomial 49, [335, 32, 20], ⟨areaIndex (4,5,6), true, (7453/25000)⟩⟩, ⟨.polynomial 50, [333, 328, 24], ⟨areaIndex (4,1,9), true, (22643/62500)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (4,1,9), true, (22643/62500)⟩, ⟨areaIndex (4,5,6), true, (7453/25000)⟩, ⟨areaIndex (3,1,9), true, (171471/500000)⟩, ⟨areaIndex (3,1,8), true, (342429/1000000)⟩, ⟨areaIndex (3,1,7), true, (381177/1000000)⟩, ⟨areaIndex (3,5,1), true, (212789/500000)⟩, ⟨areaIndex (3,4,9), true, (20497/50000)⟩, ⟨areaIndex (3,4,1), true, (114559/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [34, 329, 24], ⟨areaIndex (4,6,9), true, (347759/1000000)⟩⟩, ⟨.polynomial 70, [384, 62, 17, 369, 321], ⟨areaIndex (0,1,8), true, (20421/200000)⟩⟩, ⟨.polynomial 2, [302, 50, 364, 14, 315], ⟨areaIndex (2,3,5), true, (165029/1000000)⟩⟩, ⟨.polynomial 52, [11, 6, 348, 8, 44], ⟨areaIndex (3,5,8), true, (5507/25000)⟩⟩, ⟨.polynomial 71, [349, 6, 10, 7, 45], ⟨areaIndex (3,8,9), true, (251413/1000000)⟩⟩, ⟨.polynomial 53, [20, 335, 379, 350, 308], ⟨areaIndex (0,4,8), true, (113553/1000000)⟩⟩, ⟨.polynomial 9, [17, 335, 364, 340, 310], ⟨areaIndex (2,4,7), true, (36511/200000)⟩⟩, ⟨.polynomial 10, [14, 337, 352, 341, 310], ⟨areaIndex (4,1,8), true, (131589/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (4,1,8), true, (131589/1000000)⟩, ⟨areaIndex (2,4,7), true, (36511/200000)⟩, ⟨areaIndex (0,4,8), true, (113553/1000000)⟩, ⟨areaIndex (3,8,9), true, (251413/1000000)⟩, ⟨areaIndex (3,5,8), true, (5507/25000)⟩, ⟨areaIndex (2,3,5), true, (165029/1000000)⟩, ⟨areaIndex (0,1,8), true, (20421/200000)⟩, ⟨areaIndex (4,6,9), true, (347759/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 11, [15, 337, 14, 342, 312], ⟨areaIndex (3,4,7), true, (35069/250000)⟩⟩, ⟨.polynomial 14, [392, 9, 377, 20, 319], ⟨areaIndex (0,4,1), true, (130793/1000000)⟩⟩, ⟨.polynomial 54, [13, 10, 12, 2, 51], ⟨areaIndex (1,8,9), true, (246913/1000000)⟩⟩, ⟨.polynomial 55, [368, 10, 360, 12, 46], ⟨areaIndex (5,6,9), true, (75747/500000)⟩⟩, ⟨.polynomial 78, [16, 342, 29, 346, 315], ⟨areaIndex (1,7,8), true, (16069/125000)⟩⟩, ⟨.polynomial 18, [372, 75, 308, 36, 371, 380, 322], ⟨areaIndex (0,4,6), true, (53383/500000)⟩⟩, ⟨.polynomial 19, [22, 44, 56, 393, 19, 0, 55], ⟨areaIndex (0,5,6), true, (155013/1000000)⟩⟩, ⟨.polynomial 56, [15, 394, 17, 1, 21, 45, 56], ⟨areaIndex (0,6,9), true, (160563/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,6,9), true, (160563/1000000)⟩, ⟨areaIndex (0,5,6), true, (155013/1000000)⟩, ⟨areaIndex (0,4,6), true, (53383/500000)⟩, ⟨areaIndex (1,7,8), true, (16069/125000)⟩, ⟨areaIndex (5,6,9), true, (75747/500000)⟩, ⟨areaIndex (1,8,9), true, (246913/1000000)⟩, ⟨areaIndex (0,4,1), true, (130793/1000000)⟩, ⟨areaIndex (3,4,7), true, (35069/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 57, [16, 29, 18, 10, 22, 14, 57], ⟨areaIndex (0,8,9), true, (295049/1000000)⟩⟩, ⟨.polynomial 72, [9, 14, 20, 29, 362, 27, 58], ⟨areaIndex (2,5,8), true, (278013/1000000)⟩⟩, ⟨.polynomial 73, [48, 37, 385, 27, 16, 45, 47], ⟨areaIndex (1,6,8), true, (102287/1000000)⟩⟩, ⟨.polynomial 59, [31, 360, 20, 288, 376, 26, 59], ⟨areaIndex (2,4,6), true, (162913/1000000)⟩⟩, ⟨.polynomial 74, [377, 23, 73, 289, 2, 361, 60], ⟨areaIndex (2,6,8), true, (115803/1000000)⟩⟩, ⟨.polynomial 22, [356, 262, 69, 12, 379, 363, 336], ⟨areaIndex (3,7,9), true, (7181/40000)⟩⟩, ⟨.polynomial 61, [27, 351, 26, 357, 364, 22, 328], ⟨areaIndex (5,1,7), true, (129533/1000000)⟩⟩, ⟨.polynomial 62, [323, 11, 29, 380, 385, 24, 336], ⟨areaIndex (3,5,6), true, (39059/250000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,5,6), true, (39059/250000)⟩, ⟨areaIndex (5,1,7), true, (129533/1000000)⟩, ⟨areaIndex (3,7,9), true, (7181/40000)⟩, ⟨areaIndex (2,6,8), true, (115803/1000000)⟩, ⟨areaIndex (2,4,6), true, (162913/1000000)⟩, ⟨areaIndex (1,6,8), true, (102287/1000000)⟩, ⟨areaIndex (2,5,8), true, (278013/1000000)⟩, ⟨areaIndex (0,8,9), true, (295049/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [16, 0, 27, 25, 369, 63, 65], ⟨areaIndex (5,6,8), true, (101523/500000)⟩⟩, ⟨.polynomial 75, [17, 364, 28, 24, 370, 56, 66], ⟨areaIndex (6,8,9), true, (212953/1000000)⟩⟩, ⟨.polynomial 64, [49, 12, 6], ⟨areaIndex (0,2,4), true, (80899/200000)⟩⟩, ⟨.polynomial 25, [406, 13, 65], ⟨areaIndex (0,3,4), true, (383243/1000000)⟩⟩, ⟨.polynomial 79, [8, 383, 61], ⟨areaIndex (2,4,1), true, (54709/125000)⟩⟩, ⟨.polynomial 28, [386, 378, 17], ⟨areaIndex (2,5,9), true, (168747/500000)⟩⟩, ⟨.polynomial 65, [385, 9, 11], ⟨areaIndex (2,1,8), true, (31109/100000)⟩⟩, ⟨.polynomial 29, [10, 380, 5], ⟨areaIndex (2,8,9), true, (105439/250000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,8,9), true, (105439/250000)⟩, ⟨areaIndex (2,1,8), true, (31109/100000)⟩, ⟨areaIndex (2,5,9), true, (168747/500000)⟩, ⟨areaIndex (2,4,1), true, (54709/125000)⟩, ⟨areaIndex (0,3,4), true, (383243/1000000)⟩, ⟨areaIndex (0,2,4), true, (80899/200000)⟩, ⟨areaIndex (6,8,9), true, (212953/1000000)⟩, ⟨areaIndex (5,6,8), true, (101523/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 30, [23, 374, 369], ⟨areaIndex (3,4,5), true, (81569/250000)⟩⟩, ⟨.polynomial 31, [24, 11, 362], ⟨areaIndex (3,4,9), true, (412801/1000000)⟩⟩, ⟨.polynomial 82, [10, 375, 73], ⟨areaIndex (3,5,1), true, (426481/1000000)⟩⟩, ⟨.polynomial 76, [376, 71, 16], ⟨areaIndex (3,1,8), true, (43037/125000)⟩⟩, ⟨.polynomial 32, [373, 370, 13], ⟨areaIndex (4,5,1), true, (315533/1000000)⟩⟩, ⟨.polynomial 35, [0], ⟨areaIndex (3,4,1), false, (684467/1000000)⟩⟩, ⟨.polynomial 36, [5], ⟨areaIndex (3,5,1), false, (168431/250000)⟩⟩, ⟨.polynomial 36, [4], ⟨areaIndex (3,4,5), false, (573519/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,4,5), false, (573519/1000000)⟩, ⟨areaIndex (3,5,1), false, (168431/250000)⟩, ⟨areaIndex (3,4,1), false, (684467/1000000)⟩, ⟨areaIndex (4,5,1), true, (315533/1000000)⟩, ⟨areaIndex (3,1,8), true, (43037/125000)⟩, ⟨areaIndex (3,5,1), true, (426481/1000000)⟩, ⟨areaIndex (3,4,9), true, (412801/1000000)⟩, ⟨areaIndex (3,4,5), true, (81569/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [363, 20, 26, 63, 412, 50, 3], ⟨areaIndex (5,1,6), true, (35659/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [363, 398, 26, 64, 13, 341, 8], ⟨areaIndex (3,4,6), true, (46139/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [364, 399, 27, 65, 56, 283, 384], ⟨areaIndex (3,6,7), true, (134549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [365, 400, 28, 66, 56, 406, 39], ⟨areaIndex (3,6,8), true, (150487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [365, 23, 411, 67, 367, 403], ⟨areaIndex (2,4,6), false, (79023/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [366, 24, 412, 68, 419, 38, 375], ⟨areaIndex (4,6,7), true, (107469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [364, 2, 413, 425, 36, 53, 38], ⟨areaIndex (4,1,6), true, (45957/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [365, 3, 414, 426, 75, 51, 34], ⟨areaIndex (1,6,7), true, (31079/200000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (1,6,7), true, (31079/200000)⟩, ⟨areaIndex (4,1,6), true, (45957/250000)⟩, ⟨areaIndex (4,6,7), true, (107469/1000000)⟩, ⟨areaIndex (2,4,6), false, (79023/200000)⟩, ⟨areaIndex (3,6,8), true, (150487/1000000)⟩, ⟨areaIndex (3,6,7), true, (134549/1000000)⟩, ⟨areaIndex (3,4,6), true, (46139/250000)⟩, ⟨areaIndex (5,1,6), true, (35659/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [366, 4, 415, 427, 416, 50, 37], ⟨areaIndex (1,6,9), true, (158253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [362, 48, 398, 29, 432, 39, 417], ⟨areaIndex (0,1,6), true, (9701/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [363, 379, 76, 43, 373, 370], ⟨areaIndex (0,2,7), false, (148117/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [364, 380, 77, 44, 434, 41, 419], ⟨areaIndex (0,1,7), true, (108509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [12, 389, 394, 43, 417, 32, 409], ⟨areaIndex (2,6,7), true, (6521/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [13, 390, 395, 44, 415, 411, 23], ⟨areaIndex (2,7,9), true, (180301/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [14, 391, 396, 45, 14], ⟨areaIndex (3,4,7), false, (387519/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [15, 392, 397, 46, 57, 55, 382], ⟨areaIndex (1,7,9), true, (44299/250000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (1,7,9), true, (44299/250000)⟩, ⟨areaIndex (3,4,7), false, (387519/1000000)⟩, ⟨areaIndex (2,7,9), true, (180301/500000)⟩, ⟨areaIndex (2,6,7), true, (6521/62500)⟩, ⟨areaIndex (0,1,7), true, (108509/1000000)⟩, ⟨areaIndex (0,2,7), false, (148117/250000)⟩, ⟨areaIndex (0,1,6), true, (9701/100000)⟩, ⟨areaIndex (1,6,9), true, (158253/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [16, 393, 398, 47, 395, 55, 44], ⟨areaIndex (6,7,9), true, (148617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 10, 398, 15, 442, 30, 440], ⟨areaIndex (0,2,6), true, (135323/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [363, 9, 397, 399, 400, 35, 384], ⟨areaIndex (5,6,7), true, (24481/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [363, 3, 388, 393, 45, 9, 43], ⟨areaIndex (0,6,7), true, (55141/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [364, 4, 389, 394, 31, 418], ⟨areaIndex (2,4,7), true, (3657/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [365, 5, 390, 395, 420, 30, 29], ⟨areaIndex (2,7,8), true, (45339/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [366, 6, 391, 396, 69, 28], ⟨areaIndex (3,4,7), true, (70369/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [367, 7, 392, 397, 408, 27, 58], ⟨areaIndex (3,7,8), true, (79599/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,7,8), true, (79599/500000)⟩, ⟨areaIndex (3,4,7), true, (70369/500000)⟩, ⟨areaIndex (2,7,8), true, (45339/250000)⟩, ⟨areaIndex (2,4,7), true, (3657/20000)⟩, ⟨areaIndex (0,6,7), true, (55141/500000)⟩, ⟨areaIndex (5,6,7), true, (24481/250000)⟩, ⟨areaIndex (0,2,6), true, (135323/1000000)⟩, ⟨areaIndex (6,7,9), true, (148617/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 67, [6, 431, 43], ⟨areaIndex (0,2,8), true, (172063/500000)⟩⟩, ⟨.polynomial 39, [444, 51, 23], ⟨areaIndex (0,3,4), true, (192161/500000)⟩⟩, ⟨.polynomial 40, [445, 6, 23], ⟨areaIndex (0,3,7), true, (337831/1000000)⟩⟩, ⟨.polynomial 41, [446, 434, 23], ⟨areaIndex (0,3,8), true, (336487/1000000)⟩⟩, ⟨.polynomial 80, [7, 348, 405], ⟨areaIndex (2,4,5), true, (3951/10000)⟩⟩, ⟨.polynomial 77, [49, 424, 22], ⟨areaIndex (2,4,1), true, (439741/1000000)⟩⟩, ⟨.polynomial 42, [427, 425, 29], ⟨areaIndex (2,5,1), true, (72859/200000)⟩⟩, ⟨.polynomial 68, [426, 18, 23], ⟨areaIndex (2,1,7), true, (352731/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,1,7), true, (352731/1000000)⟩, ⟨areaIndex (2,5,1), true, (72859/200000)⟩, ⟨areaIndex (2,4,1), true, (439741/1000000)⟩, ⟨areaIndex (2,4,5), true, (3951/10000)⟩, ⟨areaIndex (0,3,8), true, (336487/1000000)⟩, ⟨areaIndex (0,3,7), true, (337831/1000000)⟩, ⟨areaIndex (0,3,4), true, (192161/500000)⟩, ⟨areaIndex (0,2,8), true, (172063/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 0, [9, 414, 409], ⟨areaIndex (3,4,5), true, (163369/500000)⟩⟩, ⟨.polynomial 69, [31, 414, 26], ⟨areaIndex (3,4,1), true, (57673/125000)⟩⟩, ⟨.polynomial 44, [11, 52, 403], ⟨areaIndex (3,4,9), true, (413263/1000000)⟩⟩, ⟨.polynomial 81, [51, 416, 34], ⟨areaIndex (3,5,1), true, (427531/1000000)⟩⟩, ⟨.polynomial 45, [417, 33, 28], ⟨areaIndex (3,1,7), true, (11967/31250)⟩⟩, ⟨.polynomial 46, [418, 33, 58], ⟨areaIndex (3,1,8), true, (172887/500000)⟩⟩, ⟨.polynomial 47, [419, 417, 29], ⟨areaIndex (3,1,9), true, (344253/1000000)⟩⟩, ⟨.polynomial 49, [416, 33, 20], ⟨areaIndex (4,5,6), true, (298393/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (4,5,6), true, (298393/1000000)⟩, ⟨areaIndex (3,1,9), true, (344253/1000000)⟩, ⟨areaIndex (3,1,8), true, (172887/500000)⟩, ⟨areaIndex (3,1,7), true, (11967/31250)⟩, ⟨areaIndex (3,5,1), true, (427531/1000000)⟩, ⟨areaIndex (3,4,9), true, (413263/1000000)⟩, ⟨areaIndex (3,4,1), true, (57673/125000)⟩, ⟨areaIndex (3,4,5), true, (163369/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 50, [414, 409, 24], ⟨areaIndex (4,1,9), true, (90799/250000)⟩⟩, ⟨.polynomial 51, [35, 410, 24], ⟨areaIndex (4,6,9), true, (174543/500000)⟩⟩, ⟨.polynomial 70, [465, 65, 17, 450, 402], ⟨areaIndex (0,1,8), true, (51849/500000)⟩⟩, ⟨.polynomial 2, [383, 53, 445, 14, 396], ⟨areaIndex (2,3,5), true, (165517/1000000)⟩⟩, ⟨.polynomial 52, [11, 6, 429, 8, 46], ⟨areaIndex (3,5,8), true, (55787/250000)⟩⟩, ⟨.polynomial 71, [430, 6, 10, 7, 47], ⟨areaIndex (3,8,9), true, (255543/1000000)⟩⟩, ⟨.polynomial 53, [20, 416, 460, 431, 31], ⟨areaIndex (0,4,8), true, (114551/1000000)⟩⟩, ⟨.polynomial 9, [17, 416, 445, 421, 391], ⟨areaIndex (2,4,7), true, (11449/62500)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,4,7), true, (11449/62500)⟩, ⟨areaIndex (0,4,8), true, (114551/1000000)⟩, ⟨areaIndex (3,8,9), true, (255543/1000000)⟩, ⟨areaIndex (3,5,8), true, (55787/250000)⟩, ⟨areaIndex (2,3,5), true, (165517/1000000)⟩, ⟨areaIndex (0,1,8), true, (51849/500000)⟩, ⟨areaIndex (4,6,9), true, (174543/500000)⟩, ⟨areaIndex (4,1,9), true, (90799/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 10, [14, 418, 433, 422, 33], ⟨areaIndex (4,1,8), true, (26609/200000)⟩⟩, ⟨.polynomial 11, [15, 418, 14, 423, 393], ⟨areaIndex (3,4,7), true, (141321/1000000)⟩⟩, ⟨.polynomial 14, [473, 9, 458, 20, 400], ⟨areaIndex (0,4,1), true, (6579/50000)⟩⟩, ⟨.polynomial 54, [13, 10, 12, 2, 53], ⟨areaIndex (1,8,9), true, (250391/1000000)⟩⟩, ⟨.polynomial 55, [449, 10, 441, 12, 47], ⟨areaIndex (5,6,9), true, (381/2500)⟩⟩, ⟨.polynomial 78, [16, 423, 29, 427, 38], ⟨areaIndex (1,7,8), true, (130107/1000000)⟩⟩, ⟨.polynomial 18, [453, 78, 389, 36, 452, 461, 403], ⟨areaIndex (0,4,6), true, (107049/1000000)⟩⟩, ⟨.polynomial 19, [22, 45, 58, 474, 19, 0, 57], ⟨areaIndex (0,5,6), true, (31209/200000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,5,6), true, (31209/200000)⟩, ⟨areaIndex (0,4,6), true, (107049/1000000)⟩, ⟨areaIndex (1,7,8), true, (130107/1000000)⟩, ⟨areaIndex (5,6,9), true, (381/2500)⟩, ⟨areaIndex (1,8,9), true, (250391/1000000)⟩, ⟨areaIndex (0,4,1), true, (6579/50000)⟩, ⟨areaIndex (3,4,7), true, (141321/1000000)⟩, ⟨areaIndex (4,1,8), true, (26609/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 56, [15, 475, 17, 1, 21, 46, 58], ⟨areaIndex (0,6,9), true, (1011/6250)⟩⟩, ⟨.polynomial 57, [16, 29, 18, 10, 22, 14, 59], ⟨areaIndex (0,8,9), true, (74693/250000)⟩⟩, ⟨.polynomial 72, [9, 14, 20, 29, 443, 27, 60], ⟨areaIndex (2,5,8), true, (17579/62500)⟩⟩, ⟨.polynomial 73, [49, 37, 466, 27, 16, 46, 48], ⟨areaIndex (1,6,8), true, (4133/40000)⟩⟩, ⟨.polynomial 59, [31, 441, 20, 369, 457, 26, 61], ⟨areaIndex (2,4,6), true, (10247/62500)⟩⟩, ⟨.polynomial 74, [458, 23, 76, 370, 2, 442, 62], ⟨areaIndex (2,6,8), true, (117669/1000000)⟩⟩, ⟨.polynomial 22, [437, 343, 72, 12, 460, 444, 417], ⟨areaIndex (3,7,9), true, (45101/250000)⟩⟩, ⟨.polynomial 61, [27, 432, 26, 438, 445, 22, 409], ⟨areaIndex (5,1,7), true, (26009/200000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (5,1,7), true, (26009/200000)⟩, ⟨areaIndex (3,7,9), true, (45101/250000)⟩, ⟨areaIndex (2,6,8), true, (117669/1000000)⟩, ⟨areaIndex (2,4,6), true, (10247/62500)⟩, ⟨areaIndex (1,6,8), true, (4133/40000)⟩, ⟨areaIndex (2,5,8), true, (17579/62500)⟩, ⟨areaIndex (0,8,9), true, (74693/250000)⟩, ⟨areaIndex (0,6,9), true, (1011/6250)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 62, [404, 11, 29, 461, 466, 24, 417], ⟨areaIndex (3,5,6), true, (78391/500000)⟩⟩, ⟨.polynomial 63, [16, 0, 27, 25, 450, 64, 67], ⟨areaIndex (5,6,8), true, (642/3125)⟩⟩, ⟨.polynomial 75, [17, 445, 28, 24, 451, 57, 68], ⟨areaIndex (6,8,9), true, (215927/1000000)⟩⟩, ⟨.polynomial 64, [49, 12, 6], ⟨areaIndex (0,2,4), true, (101581/250000)⟩⟩, ⟨.polynomial 25, [487, 13, 66], ⟨areaIndex (0,3,4), true, (76921/200000)⟩⟩, ⟨.polynomial 79, [8, 464, 62], ⟨areaIndex (2,4,1), true, (22039/50000)⟩⟩, ⟨.polynomial 28, [467, 459, 17], ⟨areaIndex (2,5,9), true, (423/1250)⟩⟩, ⟨.polynomial 65, [466, 9, 11], ⟨areaIndex (2,1,8), true, (156997/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,1,8), true, (156997/500000)⟩, ⟨areaIndex (2,5,9), true, (423/1250)⟩, ⟨areaIndex (2,4,1), true, (22039/50000)⟩, ⟨areaIndex (0,3,4), true, (76921/200000)⟩, ⟨areaIndex (0,2,4), true, (101581/250000)⟩, ⟨areaIndex (6,8,9), true, (215927/1000000)⟩, ⟨areaIndex (5,6,8), true, (642/3125)⟩, ⟨areaIndex (3,5,6), true, (78391/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 29, [10, 461, 5], ⟨areaIndex (2,8,9), true, (106649/250000)⟩⟩, ⟨.polynomial 30, [23, 455, 450], ⟨areaIndex (3,4,5), true, (327321/1000000)⟩⟩, ⟨.polynomial 31, [24, 11, 443], ⟨areaIndex (3,4,9), true, (16589/40000)⟩⟩, ⟨.polynomial 82, [10, 456, 74], ⟨areaIndex (3,5,1), true, (428077/1000000)⟩⟩, ⟨.polynomial 76, [457, 72, 16], ⟨areaIndex (3,1,8), true, (86703/250000)⟩⟩, ⟨.polynomial 32, [454, 451, 13], ⟨areaIndex (4,5,1), true, (63209/200000)⟩⟩, ⟨.polynomial 35, [0], ⟨areaIndex (3,4,1), false, (136791/200000)⟩⟩, ⟨.polynomial 36, [5], ⟨areaIndex (3,5,1), false, (672679/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,5,1), false, (672679/1000000)⟩, ⟨areaIndex (3,4,1), false, (136791/200000)⟩, ⟨areaIndex (4,5,1), true, (63209/200000)⟩, ⟨areaIndex (3,1,8), true, (86703/250000)⟩, ⟨areaIndex (3,5,1), true, (428077/1000000)⟩, ⟨areaIndex (3,4,9), true, (16589/40000)⟩, ⟨areaIndex (3,4,5), true, (327321/1000000)⟩, ⟨areaIndex (2,8,9), true, (106649/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 36, [4], ⟨areaIndex (3,4,5), false, (571923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [444, 20, 26, 63, 493, 50, 3], ⟨areaIndex (5,1,6), true, (178833/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [444, 479, 26, 64, 13, 422, 8], ⟨areaIndex (3,4,6), true, (185109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [445, 480, 27, 65, 56, 364, 465], ⟨areaIndex (3,6,7), true, (8421/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [446, 481, 28, 66, 56, 487, 39], ⟨areaIndex (3,6,8), true, (75671/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [446, 23, 492, 67, 448, 484], ⟨areaIndex (2,4,6), false, (15777/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [447, 24, 493, 68, 500, 38, 456], ⟨areaIndex (4,6,7), true, (107571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [445, 2, 494, 506, 36, 53, 38], ⟨areaIndex (4,1,6), true, (37021/200000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,1,6), true, (37021/200000)⟩, ⟨areaIndex (4,6,7), true, (107571/1000000)⟩, ⟨areaIndex (2,4,6), false, (15777/40000)⟩, ⟨areaIndex (3,6,8), true, (75671/500000)⟩, ⟨areaIndex (3,6,7), true, (8421/62500)⟩, ⟨areaIndex (3,4,6), true, (185109/1000000)⟩, ⟨areaIndex (5,1,6), true, (178833/1000000)⟩, ⟨areaIndex (3,4,5), false, (571923/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [446, 3, 495, 507, 76, 51, 34], ⟨areaIndex (1,6,7), true, (7817/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [447, 4, 496, 508, 497, 50, 37], ⟨areaIndex (1,6,9), true, (79513/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [443, 48, 479, 29, 513, 39, 498], ⟨areaIndex (0,1,6), true, (97093/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [444, 460, 77, 43, 454, 451], ⟨areaIndex (0,2,7), false, (9256/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [445, 461, 78, 44, 515, 41, 500], ⟨areaIndex (0,1,7), true, (13609/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [12, 470, 475, 43, 498, 32, 490], ⟨areaIndex (2,6,7), true, (104537/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [13, 471, 476, 44, 496, 492, 23], ⟨areaIndex (2,7,9), true, (9029/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [14, 472, 477, 45, 14], ⟨areaIndex (3,4,7), false, (385923/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (3,4,7), false, (385923/1000000)⟩, ⟨areaIndex (2,7,9), true, (9029/25000)⟩, ⟨areaIndex (2,6,7), true, (104537/1000000)⟩, ⟨areaIndex (0,1,7), true, (13609/125000)⟩, ⟨areaIndex (0,2,7), false, (9256/15625)⟩, ⟨areaIndex (0,1,6), true, (97093/1000000)⟩, ⟨areaIndex (1,6,9), true, (79513/500000)⟩, ⟨areaIndex (1,6,7), true, (7817/50000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [15, 473, 478, 46, 57, 55, 463], ⟨areaIndex (1,7,9), true, (2778/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [16, 474, 479, 47, 476, 55, 44], ⟨areaIndex (6,7,9), true, (149319/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 10, 479, 15, 523, 30, 521], ⟨areaIndex (0,2,6), true, (135603/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [444, 9, 478, 480, 481, 35, 465], ⟨areaIndex (5,6,7), true, (97993/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [444, 3, 469, 474, 45, 9, 43], ⟨areaIndex (0,6,7), true, (13827/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [445, 4, 470, 475, 31, 499], ⟨areaIndex (2,4,7), true, (22919/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [446, 5, 471, 476, 501, 30, 29], ⟨areaIndex (2,7,8), true, (11413/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [447, 6, 472, 477, 69, 28], ⟨areaIndex (3,4,7), true, (141557/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (3,4,7), true, (141557/1000000)⟩, ⟨areaIndex (2,7,8), true, (11413/62500)⟩, ⟨areaIndex (2,4,7), true, (22919/125000)⟩, ⟨areaIndex (0,6,7), true, (13827/125000)⟩, ⟨areaIndex (5,6,7), true, (97993/1000000)⟩, ⟨areaIndex (0,2,6), true, (135603/1000000)⟩, ⟨areaIndex (6,7,9), true, (149319/1000000)⟩, ⟨areaIndex (1,7,9), true, (2778/15625)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [448, 7, 473, 478, 489, 27, 58], ⟨areaIndex (3,7,8), true, (10017/62500)⟩⟩, ⟨.polynomial 67, [6, 512, 43], ⟨areaIndex (0,2,8), true, (10821/31250)⟩⟩, ⟨.polynomial 39, [525, 51, 23], ⟨areaIndex (0,3,4), true, (192579/500000)⟩⟩, ⟨.polynomial 40, [526, 6, 23], ⟨areaIndex (0,3,7), true, (21147/62500)⟩⟩, ⟨.polynomial 41, [527, 515, 23], ⟨areaIndex (0,3,8), true, (168671/500000)⟩⟩, ⟨.polynomial 80, [7, 429, 486], ⟨areaIndex (2,4,5), true, (197801/500000)⟩⟩, ⟨.polynomial 77, [49, 505, 22], ⟨areaIndex (2,4,1), true, (442057/1000000)⟩⟩, ⟨.polynomial 42, [508, 506, 29], ⟨areaIndex (2,5,1), true, (364833/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (2,5,1), true, (364833/1000000)⟩, ⟨areaIndex (2,4,1), true, (442057/1000000)⟩, ⟨areaIndex (2,4,5), true, (197801/500000)⟩, ⟨areaIndex (0,3,8), true, (168671/500000)⟩, ⟨areaIndex (0,3,7), true, (21147/62500)⟩, ⟨areaIndex (0,3,4), true, (192579/500000)⟩, ⟨areaIndex (0,2,8), true, (10821/31250)⟩, ⟨areaIndex (3,7,8), true, (10017/62500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 68, [507, 18, 23], ⟨areaIndex (2,1,7), true, (353877/1000000)⟩⟩, ⟨.polynomial 0, [9, 495, 490], ⟨areaIndex (3,4,5), true, (327557/1000000)⟩⟩, ⟨.polynomial 69, [31, 495, 26], ⟨areaIndex (3,4,1), true, (231607/500000)⟩⟩, ⟨.polynomial 44, [11, 52, 484], ⟨areaIndex (3,4,9), true, (414961/1000000)⟩⟩, ⟨.polynomial 81, [51, 497, 34], ⟨areaIndex (3,5,1), true, (85723/200000)⟩⟩, ⟨.polynomial 45, [498, 33, 28], ⟨areaIndex (3,1,7), true, (96019/250000)⟩⟩, ⟨.polynomial 46, [499, 33, 58], ⟨areaIndex (3,1,8), true, (347667/1000000)⟩⟩, ⟨.polynomial 47, [500, 498, 29], ⟨areaIndex (3,1,9), true, (172513/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,1,9), true, (172513/500000)⟩, ⟨areaIndex (3,1,8), true, (347667/1000000)⟩, ⟨areaIndex (3,1,7), true, (96019/250000)⟩, ⟨areaIndex (3,5,1), true, (85723/200000)⟩, ⟨areaIndex (3,4,9), true, (414961/1000000)⟩, ⟨areaIndex (3,4,1), true, (231607/500000)⟩, ⟨areaIndex (3,4,5), true, (327557/1000000)⟩, ⟨areaIndex (2,1,7), true, (353877/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 49, [497, 33, 20], ⟨areaIndex (4,5,6), true, (74641/250000)⟩⟩, ⟨.polynomial 50, [495, 490, 24], ⟨areaIndex (4,1,9), true, (22737/62500)⟩⟩, ⟨.polynomial 51, [35, 491, 24], ⟨areaIndex (4,6,9), true, (34989/100000)⟩⟩, ⟨.polynomial 70, [546, 65, 17, 531, 483], ⟨areaIndex (0,1,8), true, (2093/20000)⟩⟩, ⟨.polynomial 2, [464, 53, 526, 14, 477], ⟨areaIndex (2,3,5), true, (20723/125000)⟩⟩, ⟨.polynomial 52, [11, 6, 510, 8, 46], ⟨areaIndex (3,5,8), true, (224783/1000000)⟩⟩, ⟨.polynomial 71, [511, 6, 10, 7, 47], ⟨areaIndex (3,8,9), true, (128923/500000)⟩⟩, ⟨.polynomial 53, [20, 497, 541, 512, 31], ⟨areaIndex (0,4,8), true, (57613/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,4,8), true, (57613/500000)⟩, ⟨areaIndex (3,8,9), true, (128923/500000)⟩, ⟨areaIndex (3,5,8), true, (224783/1000000)⟩, ⟨areaIndex (2,3,5), true, (20723/125000)⟩, ⟨areaIndex (0,1,8), true, (2093/20000)⟩, ⟨areaIndex (4,6,9), true, (34989/100000)⟩, ⟨areaIndex (4,1,9), true, (22737/62500)⟩, ⟨areaIndex (4,5,6), true, (74641/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 9, [17, 497, 526, 502, 472], ⟨areaIndex (2,4,7), true, (183559/1000000)⟩⟩, ⟨.polynomial 10, [14, 499, 514, 503, 33], ⟨areaIndex (4,1,8), true, (33509/250000)⟩⟩, ⟨.polynomial 11, [15, 499, 14, 504, 474], ⟨areaIndex (3,4,7), true, (141891/1000000)⟩⟩, ⟨.polynomial 14, [554, 9, 539, 20, 481], ⟨areaIndex (0,4,1), true, (132057/1000000)⟩⟩, ⟨.polynomial 54, [13, 10, 12, 2, 53], ⟨areaIndex (1,8,9), true, (252537/1000000)⟩⟩, ⟨.polynomial 55, [530, 10, 522, 12, 47], ⟨areaIndex (5,6,9), true, (2389/15625)⟩⟩, ⟨.polynomial 78, [16, 504, 29, 508, 38], ⟨areaIndex (1,7,8), true, (131177/1000000)⟩⟩, ⟨.polynomial 18, [534, 78, 470, 36, 533, 542, 484], ⟨areaIndex (0,4,6), true, (10721/100000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,4,6), true, (10721/100000)⟩, ⟨areaIndex (1,7,8), true, (131177/1000000)⟩, ⟨areaIndex (5,6,9), true, (2389/15625)⟩, ⟨areaIndex (1,8,9), true, (252537/1000000)⟩, ⟨areaIndex (0,4,1), true, (132057/1000000)⟩, ⟨areaIndex (3,4,7), true, (141891/1000000)⟩, ⟨areaIndex (4,1,8), true, (33509/250000)⟩, ⟨areaIndex (2,4,7), true, (183559/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 19, [22, 45, 58, 555, 19, 0, 57], ⟨areaIndex (0,5,6), true, (78329/500000)⟩⟩, ⟨.polynomial 56, [15, 556, 17, 1, 21, 46, 58], ⟨areaIndex (0,6,9), true, (20307/125000)⟩⟩, ⟨.polynomial 57, [16, 29, 18, 10, 22, 14, 59], ⟨areaIndex (0,8,9), true, (37631/125000)⟩⟩, ⟨.polynomial 72, [9, 14, 20, 29, 524, 27, 60], ⟨areaIndex (2,5,8), true, (70797/250000)⟩⟩, ⟨.polynomial 73, [49, 37, 547, 27, 16, 46, 48], ⟨areaIndex (1,6,8), true, (103953/1000000)⟩⟩, ⟨.polynomial 59, [31, 522, 20, 450, 538, 26, 61], ⟨areaIndex (2,4,6), true, (32911/200000)⟩⟩, ⟨.polynomial 74, [539, 23, 76, 451, 2, 523, 62], ⟨areaIndex (2,6,8), true, (118747/1000000)⟩⟩, ⟨.polynomial 22, [518, 424, 72, 12, 541, 525, 498], ⟨areaIndex (3,7,9), true, (180869/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,7,9), true, (180869/1000000)⟩, ⟨areaIndex (2,6,8), true, (118747/1000000)⟩, ⟨areaIndex (2,4,6), true, (32911/200000)⟩, ⟨areaIndex (1,6,8), true, (103953/1000000)⟩, ⟨areaIndex (2,5,8), true, (70797/250000)⟩, ⟨areaIndex (0,8,9), true, (37631/125000)⟩, ⟨areaIndex (0,6,9), true, (20307/125000)⟩, ⟨areaIndex (0,5,6), true, (78329/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 61, [27, 513, 26, 519, 526, 22, 490], ⟨areaIndex (5,1,7), true, (130357/1000000)⟩⟩, ⟨.polynomial 62, [485, 11, 29, 542, 547, 24, 498], ⟨areaIndex (3,5,6), true, (6283/40000)⟩⟩, ⟨.polynomial 63, [16, 0, 27, 25, 531, 64, 67], ⟨areaIndex (5,6,8), true, (12929/62500)⟩⟩, ⟨.polynomial 75, [17, 526, 28, 24, 532, 57, 68], ⟨areaIndex (6,8,9), true, (27213/125000)⟩⟩, ⟨.polynomial 64, [49, 12, 6], ⟨areaIndex (0,2,4), true, (50921/125000)⟩⟩, ⟨.polynomial 25, [568, 13, 66], ⟨areaIndex (0,3,4), true, (385319/1000000)⟩⟩, ⟨.polynomial 79, [8, 545, 62], ⟨areaIndex (2,4,1), true, (22133/50000)⟩⟩, ⟨.polynomial 28, [548, 540, 17], ⟨areaIndex (2,5,9), true, (21181/62500)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,5,9), true, (21181/62500)⟩, ⟨areaIndex (2,4,1), true, (22133/50000)⟩, ⟨areaIndex (0,3,4), true, (385319/1000000)⟩, ⟨areaIndex (0,2,4), true, (50921/125000)⟩, ⟨areaIndex (6,8,9), true, (27213/125000)⟩, ⟨areaIndex (5,6,8), true, (12929/62500)⟩, ⟨areaIndex (3,5,6), true, (6283/40000)⟩, ⟨areaIndex (5,1,7), true, (130357/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 65, [547, 9, 11], ⟨areaIndex (2,1,8), true, (3157/10000)⟩⟩, ⟨.polynomial 29, [10, 542, 5], ⟨areaIndex (2,8,9), true, (429451/1000000)⟩⟩, ⟨.polynomial 30, [23, 536, 531], ⟨areaIndex (3,4,5), true, (327891/1000000)⟩⟩, ⟨.polynomial 31, [24, 11, 524], ⟨areaIndex (3,4,9), true, (5197/12500)⟩⟩, ⟨.polynomial 82, [10, 537, 74], ⟨areaIndex (3,5,1), true, (107227/250000)⟩⟩, ⟨.polynomial 76, [538, 72, 16], ⟨areaIndex (3,1,8), true, (69659/200000)⟩⟩, ⟨.polynomial 32, [535, 532, 13], ⟨areaIndex (4,5,1), true, (316357/1000000)⟩⟩, ⟨.polynomial 35, [0], ⟨areaIndex (3,4,1), false, (683643/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (3,4,1), false, (683643/1000000)⟩, ⟨areaIndex (4,5,1), true, (316357/1000000)⟩, ⟨areaIndex (3,1,8), true, (69659/200000)⟩, ⟨areaIndex (3,5,1), true, (107227/250000)⟩, ⟨areaIndex (3,4,9), true, (5197/12500)⟩, ⟨areaIndex (3,4,5), true, (327891/1000000)⟩, ⟨areaIndex (2,8,9), true, (429451/1000000)⟩, ⟨areaIndex (2,1,8), true, (3157/10000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 36, [5], ⟨areaIndex (3,5,1), false, (672109/1000000)⟩⟩, ⟨.polynomial 36, [4], ⟨areaIndex (3,4,5), false, (142773/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [525, 20, 26, 63, 574, 50, 3], ⟨areaIndex (5,1,6), true, (44783/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [525, 560, 26, 64, 13, 503, 8], ⟨areaIndex (3,4,6), true, (2897/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [526, 561, 27, 65, 56, 445, 546], ⟨areaIndex (3,6,7), true, (134841/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [527, 562, 28, 66, 56, 568, 39], ⟨areaIndex (3,6,8), true, (151831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [527, 23, 573, 67, 529, 565], ⟨areaIndex (2,4,6), false, (98511/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [528, 24, 574, 68, 581, 38, 537], ⟨areaIndex (4,6,7), true, (6727/62500)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (4,6,7), true, (6727/62500)⟩, ⟨areaIndex (2,4,6), false, (98511/250000)⟩, ⟨areaIndex (3,6,8), true, (151831/1000000)⟩, ⟨areaIndex (3,6,7), true, (134841/1000000)⟩, ⟨areaIndex (3,4,6), true, (2897/15625)⟩, ⟨areaIndex (5,1,6), true, (44783/250000)⟩, ⟨areaIndex (3,4,5), false, (142773/250000)⟩, ⟨areaIndex (3,5,1), false, (672109/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [526, 2, 575, 587, 36, 53, 38], ⟨areaIndex (4,1,6), true, (185883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [527, 3, 576, 588, 76, 51, 34], ⟨areaIndex (1,6,7), true, (78471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [528, 4, 577, 589, 578, 50, 37], ⟨areaIndex (1,6,9), true, (79749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [524, 48, 560, 29, 594, 39, 579], ⟨areaIndex (0,1,6), true, (12143/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [525, 541, 77, 43, 535, 532], ⟨areaIndex (0,2,7), false, (296167/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [526, 542, 78, 44, 596, 41, 581], ⟨areaIndex (0,1,7), true, (109093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [12, 551, 556, 43, 579, 32, 571], ⟨areaIndex (2,6,7), true, (26163/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [13, 552, 557, 44, 577, 573, 23], ⟨areaIndex (2,7,9), true, (180731/500000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,7,9), true, (180731/500000)⟩, ⟨areaIndex (2,6,7), true, (26163/250000)⟩, ⟨areaIndex (0,1,7), true, (109093/1000000)⟩, ⟨areaIndex (0,2,7), false, (296167/500000)⟩, ⟨areaIndex (0,1,6), true, (12143/125000)⟩, ⟨areaIndex (1,6,9), true, (79749/500000)⟩, ⟨areaIndex (1,6,7), true, (78471/500000)⟩, ⟨areaIndex (4,1,6), true, (185883/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [14, 553, 558, 45, 14], ⟨areaIndex (3,4,7), false, (96273/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [15, 554, 559, 46, 57, 55, 544], ⟨areaIndex (1,7,9), true, (89069/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [16, 555, 560, 47, 557, 55, 44], ⟨areaIndex (6,7,9), true, (74857/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 10, 560, 15, 604, 30, 602], ⟨areaIndex (0,2,6), true, (27153/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [525, 9, 559, 561, 562, 35, 546], ⟨areaIndex (5,6,7), true, (19607/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [525, 3, 550, 555, 45, 9, 43], ⟨areaIndex (0,6,7), true, (27703/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [526, 4, 551, 556, 31, 580], ⟨areaIndex (2,4,7), true, (22957/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [527, 5, 552, 557, 582, 30, 29], ⟨areaIndex (2,7,8), true, (36669/200000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (2,7,8), true, (36669/200000)⟩, ⟨areaIndex (2,4,7), true, (22957/125000)⟩, ⟨areaIndex (0,6,7), true, (27703/250000)⟩, ⟨areaIndex (5,6,7), true, (19607/200000)⟩, ⟨areaIndex (0,2,6), true, (27153/200000)⟩, ⟨areaIndex (6,7,9), true, (74857/500000)⟩, ⟨areaIndex (1,7,9), true, (89069/500000)⟩, ⟨areaIndex (3,4,7), false, (96273/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [528, 6, 553, 558, 69, 28], ⟨areaIndex (3,4,7), true, (7101/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [529, 7, 554, 559, 570, 27, 58], ⟨areaIndex (3,7,8), true, (40221/250000)⟩⟩, ⟨.polynomial 67, [6, 593, 43], ⟨areaIndex (0,2,8), true, (43439/125000)⟩⟩, ⟨.polynomial 39, [606, 51, 23], ⟨areaIndex (0,3,4), true, (192809/500000)⟩⟩, ⟨.polynomial 40, [607, 6, 23], ⟨areaIndex (0,3,7), true, (338653/1000000)⟩⟩, ⟨.polynomial 41, [608, 596, 23], ⟨areaIndex (0,3,8), true, (337831/1000000)⟩⟩, ⟨.polynomial 80, [7, 510, 567], ⟨areaIndex (2,4,5), true, (197953/500000)⟩⟩, ⟨.polynomial 77, [49, 586, 22], ⟨areaIndex (2,4,1), true, (221719/500000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (2,4,1), true, (221719/500000)⟩, ⟨areaIndex (2,4,5), true, (197953/500000)⟩, ⟨areaIndex (0,3,8), true, (337831/1000000)⟩, ⟨areaIndex (0,3,7), true, (338653/1000000)⟩, ⟨areaIndex (0,3,4), true, (192809/500000)⟩, ⟨areaIndex (0,2,8), true, (43439/125000)⟩, ⟨areaIndex (3,7,8), true, (40221/250000)⟩, ⟨areaIndex (3,4,7), true, (7101/50000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 42, [589, 587, 29], ⟨areaIndex (2,5,1), true, (91283/250000)⟩⟩, ⟨.polynomial 68, [588, 18, 23], ⟨areaIndex (2,1,7), true, (177297/500000)⟩⟩, ⟨.polynomial 0, [9, 576, 571], ⟨areaIndex (3,4,5), true, (16401/50000)⟩⟩, ⟨.polynomial 69, [31, 576, 26], ⟨areaIndex (3,4,1), true, (464291/1000000)⟩⟩, ⟨.polynomial 44, [11, 52, 565], ⟨areaIndex (3,4,9), true, (415889/1000000)⟩⟩, ⟨.polynomial 81, [51, 578, 34], ⟨areaIndex (3,5,1), true, (429207/1000000)⟩⟩, ⟨.polynomial 45, [579, 33, 28], ⟨areaIndex (3,1,7), true, (384783/1000000)⟩⟩, ⟨.polynomial 46, [580, 33, 58], ⟨areaIndex (3,1,8), true, (21799/62500)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (3,1,8), true, (21799/62500)⟩, ⟨areaIndex (3,1,7), true, (384783/1000000)⟩, ⟨areaIndex (3,5,1), true, (429207/1000000)⟩, ⟨areaIndex (3,4,9), true, (415889/1000000)⟩, ⟨areaIndex (3,4,1), true, (464291/1000000)⟩, ⟨areaIndex (3,4,5), true, (16401/50000)⟩, ⟨areaIndex (2,1,7), true, (177297/500000)⟩, ⟨areaIndex (2,5,1), true, (91283/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 47, [581, 579, 29], ⟨areaIndex (3,1,9), true, (172749/500000)⟩⟩, ⟨.polynomial 49, [578, 33, 20], ⟨areaIndex (4,5,6), true, (298667/1000000)⟩⟩, ⟨.polynomial 50, [576, 571, 24], ⟨areaIndex (4,1,9), true, (182069/500000)⟩⟩, ⟨.polynomial 51, [35, 572, 24], ⟨areaIndex (4,6,9), true, (175173/500000)⟩⟩, ⟨.polynomial 70, [627, 65, 17, 612, 564], ⟨areaIndex (0,1,8), true, (5261/50000)⟩⟩, ⟨.polynomial 2, [545, 53, 607, 14, 558], ⟨areaIndex (2,3,5), true, (165939/1000000)⟩⟩, ⟨.polynomial 52, [11, 6, 591, 8, 46], ⟨areaIndex (3,5,8), true, (112869/500000)⟩⟩, ⟨.polynomial 71, [592, 6, 10, 7, 47], ⟨areaIndex (3,8,9), true, (12959/50000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (3,8,9), true, (12959/50000)⟩, ⟨areaIndex (3,5,8), true, (112869/500000)⟩, ⟨areaIndex (2,3,5), true, (165939/1000000)⟩, ⟨areaIndex (0,1,8), true, (5261/50000)⟩, ⟨areaIndex (4,6,9), true, (175173/500000)⟩, ⟨areaIndex (4,1,9), true, (182069/500000)⟩, ⟨areaIndex (4,5,6), true, (298667/1000000)⟩, ⟨areaIndex (3,1,9), true, (172749/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 53, [20, 578, 622, 593, 31], ⟨areaIndex (0,4,8), true, (57793/500000)⟩⟩, ⟨.polynomial 9, [17, 578, 607, 583, 553], ⟨areaIndex (2,4,7), true, (91891/500000)⟩⟩, ⟨.polynomial 10, [14, 580, 595, 584, 33], ⟨areaIndex (4,1,8), true, (67293/500000)⟩⟩, ⟨.polynomial 11, [15, 580, 14, 585, 555], ⟨areaIndex (3,4,7), true, (28443/200000)⟩⟩, ⟨.polynomial 14, [635, 9, 620, 20, 562], ⟨areaIndex (0,4,1), true, (6617/50000)⟩⟩, ⟨.polynomial 54, [13, 10, 12, 2, 53], ⟨areaIndex (1,8,9), true, (126897/500000)⟩⟩, ⟨.polynomial 55, [611, 10, 603, 12, 47], ⟨areaIndex (5,6,9), true, (19147/125000)⟩⟩, ⟨.polynomial 78, [16, 585, 29, 589, 38], ⟨areaIndex (1,7,8), true, (65889/500000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (1,7,8), true, (65889/500000)⟩, ⟨areaIndex (5,6,9), true, (19147/125000)⟩, ⟨areaIndex (1,8,9), true, (126897/500000)⟩, ⟨areaIndex (0,4,1), true, (6617/50000)⟩, ⟨areaIndex (3,4,7), true, (28443/200000)⟩, ⟨areaIndex (4,1,8), true, (67293/500000)⟩, ⟨areaIndex (2,4,7), true, (91891/500000)⟩, ⟨areaIndex (0,4,8), true, (57793/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 18, [615, 78, 551, 36, 614, 623, 565], ⟨areaIndex (0,4,6), true, (13413/125000)⟩⟩, ⟨.polynomial 19, [22, 45, 58, 636, 19, 0, 57], ⟨areaIndex (0,5,6), true, (78507/500000)⟩⟩, ⟨.polynomial 56, [15, 637, 17, 1, 21, 46, 58], ⟨areaIndex (0,6,9), true, (162861/1000000)⟩⟩, ⟨.polynomial 57, [16, 29, 18, 10, 22, 14, 59], ⟨areaIndex (0,8,9), true, (302367/1000000)⟩⟩, ⟨.polynomial 72, [9, 14, 20, 29, 605, 27, 60], ⟨areaIndex (2,5,8), true, (284323/1000000)⟩⟩, ⟨.polynomial 73, [49, 37, 628, 27, 16, 46, 48], ⟨areaIndex (1,6,8), true, (26083/250000)⟩⟩, ⟨.polynomial 59, [31, 603, 20, 531, 619, 26, 61], ⟨areaIndex (2,4,6), true, (82451/500000)⟩⟩, ⟨.polynomial 74, [620, 23, 76, 532, 2, 604, 62], ⟨areaIndex (2,6,8), true, (59689/500000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (2,6,8), true, (59689/500000)⟩, ⟨areaIndex (2,4,6), true, (82451/500000)⟩, ⟨areaIndex (1,6,8), true, (26083/250000)⟩, ⟨areaIndex (2,5,8), true, (284323/1000000)⟩, ⟨areaIndex (0,8,9), true, (302367/1000000)⟩, ⟨areaIndex (0,6,9), true, (162861/1000000)⟩, ⟨areaIndex (0,5,6), true, (78507/500000)⟩, ⟨areaIndex (0,4,6), true, (13413/125000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 22, [599, 505, 72, 12, 622, 606, 579], ⟨areaIndex (3,7,9), true, (18113/100000)⟩⟩, ⟨.polynomial 61, [27, 594, 26, 600, 607, 22, 571], ⟨areaIndex (5,1,7), true, (130539/1000000)⟩⟩, ⟨.polynomial 62, [566, 11, 29, 623, 628, 24, 579], ⟨areaIndex (3,5,6), true, (157239/1000000)⟩⟩, ⟨.polynomial 63, [16, 0, 27, 25, 612, 64, 67], ⟨areaIndex (5,6,8), true, (103849/500000)⟩⟩, ⟨.polynomial 75, [17, 607, 28, 24, 613, 57, 68], ⟨areaIndex (6,8,9), true, (218747/1000000)⟩⟩, ⟨.polynomial 64, [49, 12, 6], ⟨areaIndex (0,2,4), true, (407971/1000000)⟩⟩, ⟨.polynomial 25, [649, 13, 66], ⟨areaIndex (0,3,4), true, (24107/62500)⟩⟩, ⟨.polynomial 79, [8, 626, 62], ⟨areaIndex (2,4,1), true, (88757/200000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (2,4,1), true, (88757/200000)⟩, ⟨areaIndex (0,3,4), true, (24107/62500)⟩, ⟨areaIndex (0,2,4), true, (407971/1000000)⟩, ⟨areaIndex (6,8,9), true, (218747/1000000)⟩, ⟨areaIndex (5,6,8), true, (103849/500000)⟩, ⟨areaIndex (3,5,6), true, (157239/1000000)⟩, ⟨areaIndex (5,1,7), true, (130539/1000000)⟩, ⟨areaIndex (3,7,9), true, (18113/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 28, [629, 621, 17], ⟨areaIndex (2,5,9), true, (42397/125000)⟩⟩, ⟨.polynomial 65, [628, 9, 11], ⟨areaIndex (2,1,8), true, (31671/100000)⟩⟩, ⟨.polynomial 29, [10, 623, 5], ⟨areaIndex (2,8,9), true, (3449/8000)⟩⟩, ⟨.polynomial 30, [23, 617, 612], ⟨areaIndex (3,4,5), true, (65643/200000)⟩⟩, ⟨.polynomial 31, [24, 11, 605], ⟨areaIndex (3,4,9), true, (83269/200000)⟩⟩, ⟨.polynomial 82, [10, 618, 74], ⟨areaIndex (3,5,1), true, (429371/1000000)⟩⟩, ⟨.polynomial 76, [619, 72, 16], ⟨areaIndex (3,1,8), true, (349163/1000000)⟩⟩, ⟨.polynomial 32, [616, 613, 13], ⟨areaIndex (4,5,1), true, (316539/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (4,5,1), true, (316539/1000000)⟩, ⟨areaIndex (3,1,8), true, (349163/1000000)⟩, ⟨areaIndex (3,5,1), true, (429371/1000000)⟩, ⟨areaIndex (3,4,9), true, (83269/200000)⟩, ⟨areaIndex (3,4,5), true, (65643/200000)⟩, ⟨areaIndex (2,8,9), true, (3449/8000)⟩, ⟨areaIndex (2,1,8), true, (31671/100000)⟩, ⟨areaIndex (2,5,9), true, (42397/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 35, [0], ⟨areaIndex (3,4,1), false, (683461/1000000)⟩⟩, ⟨.polynomial 36, [5], ⟨areaIndex (3,5,1), false, (134357/200000)⟩⟩, ⟨.polynomial 36, [4], ⟨areaIndex (3,4,5), false, (570629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [606, 20, 26, 63, 655, 50, 3], ⟨areaIndex (5,1,6), true, (179303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [606, 641, 26, 64, 13, 584, 8], ⟨areaIndex (3,4,6), true, (185577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [607, 642, 27, 65, 56, 526, 627], ⟨areaIndex (3,6,7), true, (134901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [608, 643, 28, 66, 56, 649, 39], ⟨areaIndex (3,6,8), true, (38029/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [608, 23, 654, 67, 610, 646], ⟨areaIndex (2,4,6), false, (12307/31250)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,4,6), false, (12307/31250)⟩, ⟨areaIndex (3,6,8), true, (38029/250000)⟩, ⟨areaIndex (3,6,7), true, (134901/1000000)⟩, ⟨areaIndex (3,4,6), true, (185577/1000000)⟩, ⟨areaIndex (5,1,6), true, (179303/1000000)⟩, ⟨areaIndex (3,4,5), false, (570629/1000000)⟩, ⟨areaIndex (3,5,1), false, (134357/200000)⟩, ⟨areaIndex (3,4,1), false, (683461/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [609, 24, 655, 68, 662, 38, 618], ⟨areaIndex (4,6,7), true, (26917/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [607, 2, 656, 668, 36, 53, 38], ⟨areaIndex (4,1,6), true, (93169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [608, 3, 657, 669, 76, 51, 34], ⟨areaIndex (1,6,7), true, (157303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [609, 4, 658, 670, 659, 50, 37], ⟨areaIndex (1,6,9), true, (159777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [605, 48, 641, 29, 675, 39, 660], ⟨areaIndex (0,1,6), true, (48587/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [606, 622, 77, 43, 616, 613], ⟨areaIndex (0,2,7), false, (118461/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [607, 623, 78, 44, 677, 41, 662], ⟨areaIndex (0,1,7), true, (109223/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [12, 632, 637, 43, 660, 32, 652], ⟨areaIndex (2,6,7), true, (52359/500000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (2,6,7), true, (52359/500000)⟩, ⟨areaIndex (0,1,7), true, (109223/1000000)⟩, ⟨areaIndex (0,2,7), false, (118461/200000)⟩, ⟨areaIndex (0,1,6), true, (48587/500000)⟩, ⟨areaIndex (1,6,9), true, (159777/1000000)⟩, ⟨areaIndex (1,6,7), true, (157303/1000000)⟩, ⟨areaIndex (4,1,6), true, (93169/500000)⟩, ⟨areaIndex (4,6,7), true, (26917/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [13, 633, 638, 44, 13], ⟨areaIndex (3,4,7), false, (384629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [14, 634, 639, 45, 56, 54, 624], ⟨areaIndex (1,7,9), true, (178341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [15, 635, 640, 46, 637, 54, 43], ⟨areaIndex (6,7,9), true, (149939/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 9, 640, 14, 684, 29, 682], ⟨areaIndex (0,2,6), true, (67929/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [605, 8, 639, 641, 642, 34, 626], ⟨areaIndex (5,6,7), true, (98059/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [605, 3, 630, 635, 44, 8, 42], ⟨areaIndex (0,6,7), true, (55463/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [606, 4, 631, 636, 30, 660], ⟨areaIndex (2,4,7), true, (91919/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [607, 5, 632, 637, 662, 29, 28], ⟨areaIndex (2,7,8), true, (91889/500000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (2,7,8), true, (91889/500000)⟩, ⟨areaIndex (2,4,7), true, (91919/500000)⟩, ⟨areaIndex (0,6,7), true, (55463/500000)⟩, ⟨areaIndex (5,6,7), true, (98059/1000000)⟩, ⟨areaIndex (0,2,6), true, (67929/500000)⟩, ⟨areaIndex (6,7,9), true, (149939/1000000)⟩, ⟨areaIndex (1,7,9), true, (178341/1000000)⟩, ⟨areaIndex (3,4,7), false, (384629/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [608, 6, 633, 638, 68, 27], ⟨areaIndex (3,4,7), true, (142289/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [609, 7, 634, 639, 650, 26, 57], ⟨areaIndex (3,7,8), true, (4031/25000)⟩⟩, ⟨.polynomial 67, [6, 673, 42], ⟨areaIndex (0,2,8), true, (87059/250000)⟩⟩, ⟨.polynomial 40, [686, 5, 21], ⟨areaIndex (0,3,7), true, (338827/1000000)⟩⟩, ⟨.polynomial 41, [687, 675, 21], ⟨areaIndex (0,3,8), true, (84529/250000)⟩⟩, ⟨.polynomial 80, [6, 589, 646], ⟨areaIndex (2,4,5), true, (49511/125000)⟩⟩, ⟨.polynomial 77, [47, 665, 20], ⟨areaIndex (2,4,1), true, (5553/12500)⟩⟩, ⟨.polynomial 42, [668, 666, 27], ⟨areaIndex (2,5,1), true, (365303/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (2,5,1), true, (365303/1000000)⟩, ⟨areaIndex (2,4,1), true, (5553/12500)⟩, ⟨areaIndex (2,4,5), true, (49511/125000)⟩, ⟨areaIndex (0,3,8), true, (84529/250000)⟩, ⟨areaIndex (0,3,7), true, (338827/1000000)⟩, ⟨areaIndex (0,2,8), true, (87059/250000)⟩, ⟨areaIndex (3,7,8), true, (4031/25000)⟩, ⟨areaIndex (3,4,7), true, (142289/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 68, [667, 16, 21], ⟨areaIndex (2,1,7), true, (355021/1000000)⟩⟩, ⟨.polynomial 0, [8, 655, 650], ⟨areaIndex (3,4,5), true, (328289/1000000)⟩⟩, ⟨.polynomial 69, [29, 655, 24], ⟨areaIndex (3,4,1), true, (92983/200000)⟩⟩, ⟨.polynomial 44, [10, 50, 644], ⟨areaIndex (3,4,9), true, (416419/1000000)⟩⟩, ⟨.polynomial 81, [49, 657, 32], ⟨areaIndex (3,5,1), true, (214771/500000)⟩⟩, ⟨.polynomial 45, [658, 31, 26], ⟨areaIndex (3,1,7), true, (96301/250000)⟩⟩, ⟨.polynomial 46, [659, 31, 56], ⟨areaIndex (3,1,8), true, (43681/125000)⟩⟩, ⟨.polynomial 47, [660, 658, 27], ⟨areaIndex (3,1,9), true, (345777/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (3,1,9), true, (345777/1000000)⟩, ⟨areaIndex (3,1,8), true, (43681/125000)⟩, ⟨areaIndex (3,1,7), true, (96301/250000)⟩, ⟨areaIndex (3,5,1), true, (214771/500000)⟩, ⟨areaIndex (3,4,9), true, (416419/1000000)⟩, ⟨areaIndex (3,4,1), true, (92983/200000)⟩, ⟨areaIndex (3,4,5), true, (328289/1000000)⟩, ⟨areaIndex (2,1,7), true, (355021/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 49, [657, 31, 19], ⟨areaIndex (4,5,6), true, (298727/1000000)⟩⟩, ⟨.polynomial 50, [655, 650, 23], ⟨areaIndex (4,1,9), true, (364341/1000000)⟩⟩, ⟨.polynomial 51, [33, 651, 23], ⟨areaIndex (4,6,9), true, (350607/1000000)⟩⟩, ⟨.polynomial 70, [706, 63, 16, 691, 643], ⟨areaIndex (0,1,8), true, (6597/62500)⟩⟩, ⟨.polynomial 2, [624, 51, 686, 14, 637], ⟨areaIndex (2,3,5), true, (16603/100000)⟩⟩, ⟨.polynomial 52, [11, 6, 670, 8, 44], ⟨areaIndex (3,5,8), true, (2263/10000)⟩⟩, ⟨.polynomial 9, [15, 655, 684, 660, 630], ⟨areaIndex (2,4,7), true, (183911/1000000)⟩⟩, ⟨.polynomial 10, [12, 657, 672, 661, 30], ⟨areaIndex (4,1,8), true, (134899/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (4,1,8), true, (134899/1000000)⟩, ⟨areaIndex (2,4,7), true, (183911/1000000)⟩, ⟨areaIndex (3,5,8), true, (2263/10000)⟩, ⟨areaIndex (2,3,5), true, (16603/100000)⟩, ⟨areaIndex (0,1,8), true, (6597/62500)⟩, ⟨areaIndex (4,6,9), true, (350607/1000000)⟩, ⟨areaIndex (4,1,9), true, (364341/1000000)⟩, ⟨areaIndex (4,5,6), true, (298727/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 11, [13, 657, 12, 662, 632], ⟨areaIndex (3,4,7), true, (71201/500000)⟩⟩, ⟨.polynomial 14, [712, 7, 697, 18, 639], ⟨areaIndex (0,4,1), true, (26501/200000)⟩⟩, ⟨.polynomial 54, [11, 8, 10, 2, 49], ⟨areaIndex (1,8,9), true, (63633/250000)⟩⟩, ⟨.polynomial 55, [688, 8, 680, 10, 43], ⟨areaIndex (5,6,9), true, (153337/1000000)⟩⟩, ⟨.polynomial 78, [14, 662, 26, 666, 35], ⟨areaIndex (1,7,8), true, (1057/8000)⟩⟩, ⟨.polynomial 18, [692, 74, 628, 33, 691, 700, 642], ⟨areaIndex (0,4,6), true, (53679/500000)⟩⟩, ⟨.polynomial 19, [20, 41, 54, 713, 17, 0, 53], ⟨areaIndex (0,5,6), true, (7861/50000)⟩⟩, ⟨.polynomial 56, [13, 714, 15, 1, 19, 42, 54], ⟨areaIndex (0,6,9), true, (163097/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,6,9), true, (163097/1000000)⟩, ⟨areaIndex (0,5,6), true, (7861/50000)⟩, ⟨areaIndex (0,4,6), true, (53679/500000)⟩, ⟨areaIndex (1,7,8), true, (1057/8000)⟩, ⟨areaIndex (5,6,9), true, (153337/1000000)⟩, ⟨areaIndex (1,8,9), true, (63633/250000)⟩, ⟨areaIndex (0,4,1), true, (26501/200000)⟩, ⟨areaIndex (3,4,7), true, (71201/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 72, [8, 11, 17, 26, 681, 24, 55], ⟨areaIndex (2,5,8), true, (142497/500000)⟩⟩, ⟨.polynomial 73, [44, 33, 704, 24, 13, 41, 43], ⟨areaIndex (1,6,8), true, (20911/200000)⟩⟩, ⟨.polynomial 59, [28, 679, 17, 607, 695, 23, 56], ⟨areaIndex (2,4,6), true, (82551/500000)⟩⟩, ⟨.polynomial 74, [696, 20, 71, 608, 2, 680, 57], ⟨areaIndex (2,6,8), true, (119749/1000000)⟩⟩, ⟨.polynomial 22, [675, 581, 67, 11, 698, 682, 655], ⟨areaIndex (3,7,9), true, (1133/6250)⟩⟩, ⟨.polynomial 61, [24, 670, 23, 676, 683, 19, 647], ⟨areaIndex (5,1,7), true, (65323/500000)⟩⟩, ⟨.polynomial 62, [642, 10, 26, 699, 704, 21, 655], ⟨areaIndex (3,5,6), true, (157333/1000000)⟩⟩, ⟨.polynomial 64, [43, 9, 4], ⟨areaIndex (0,2,4), true, (204159/500000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,2,4), true, (204159/500000)⟩, ⟨areaIndex (3,5,6), true, (157333/1000000)⟩, ⟨areaIndex (5,1,7), true, (65323/500000)⟩, ⟨areaIndex (3,7,9), true, (1133/6250)⟩, ⟨areaIndex (2,6,8), true, (119749/1000000)⟩, ⟨areaIndex (2,4,6), true, (82551/500000)⟩, ⟨areaIndex (1,6,8), true, (20911/200000)⟩, ⟨areaIndex (2,5,8), true, (142497/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 25, [723, 10, 59], ⟨areaIndex (0,3,4), true, (77187/200000)⟩⟩, ⟨.polynomial 30, [16, 687, 682], ⟨areaIndex (3,4,5), true, (164201/500000)⟩⟩, ⟨.polynomial 31, [17, 5, 675], ⟨areaIndex (3,4,9), true, (208341/500000)⟩⟩, ⟨.polynomial 82, [4, 688, 63], ⟨areaIndex (3,5,1), true, (107409/250000)⟩⟩, ⟨.polynomial 32, [685, 682, 6], ⟨areaIndex (4,5,1), true, (158323/500000)⟩⟩, ⟨.polynomial 35, [0], ⟨areaIndex (3,4,1), false, (341677/500000)⟩⟩, ⟨.polynomial 36, [2], ⟨areaIndex (3,4,5), false, (142591/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [674, 12, 17, 51, 723, 39, 2], ⟨areaIndex (5,1,6), true, (89701/500000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (5,1,6), true, (89701/500000)⟩, ⟨areaIndex (3,4,5), false, (142591/250000)⟩, ⟨areaIndex (3,4,1), false, (341677/500000)⟩, ⟨areaIndex (4,5,1), true, (158323/500000)⟩, ⟨areaIndex (3,5,1), true, (107409/250000)⟩, ⟨areaIndex (3,4,9), true, (208341/500000)⟩, ⟨areaIndex (3,4,5), true, (164201/500000)⟩, ⟨areaIndex (0,3,4), true, (77187/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [674, 709, 17, 52, 7, 652, 6], ⟨areaIndex (3,4,6), true, (7427/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [675, 710, 18, 53, 45, 594, 695], ⟨areaIndex (3,6,7), true, (16867/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [676, 711, 19, 54, 45, 717, 28], ⟨areaIndex (3,6,8), true, (152283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [676, 15, 722, 55, 678, 714], ⟨areaIndex (2,4,6), false, (393697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [677, 16, 723, 56, 730, 29, 686], ⟨areaIndex (4,6,7), true, (107689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [675, 2, 724, 736, 27, 42, 29], ⟨areaIndex (4,1,6), true, (186601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [676, 3, 725, 737, 63, 40, 25], ⟨areaIndex (1,6,7), true, (31503/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [677, 4, 726, 738, 727, 39, 28], ⟨areaIndex (1,6,9), true, (79971/500000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (1,6,9), true, (79971/500000)⟩, ⟨areaIndex (1,6,7), true, (31503/200000)⟩, ⟨areaIndex (4,1,6), true, (186601/1000000)⟩, ⟨areaIndex (4,6,7), true, (107689/1000000)⟩, ⟨areaIndex (2,4,6), false, (393697/1000000)⟩, ⟨areaIndex (3,6,8), true, (152283/1000000)⟩, ⟨areaIndex (3,6,7), true, (16867/125000)⟩, ⟨areaIndex (3,4,6), true, (7427/40000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [673, 37, 709, 21, 743, 30, 728], ⟨areaIndex (0,1,6), true, (97191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [10, 698, 703, 32, 10], ⟨areaIndex (3,4,7), false, (96091/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [11, 699, 704, 33, 42, 40, 689], ⟨areaIndex (1,7,9), true, (178459/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [12, 700, 705, 34, 702, 40, 31], ⟨areaIndex (6,7,9), true, (37517/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 6, 705, 11, 749, 20, 747], ⟨areaIndex (0,2,6), true, (16989/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [670, 5, 704, 706, 707, 23, 691], ⟨areaIndex (5,6,7), true, (49037/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [670, 3, 695, 700, 51, 19], ⟨areaIndex (3,4,7), true, (35611/250000)⟩⟩, ⟨.polynomial 41, [746, 734, 12], ⟨areaIndex (0,3,8), true, (338283/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (0,3,8), true, (338283/1000000)⟩, ⟨areaIndex (3,4,7), true, (35611/250000)⟩, ⟨areaIndex (5,6,7), true, (49037/500000)⟩, ⟨areaIndex (0,2,6), true, (16989/125000)⟩, ⟨areaIndex (6,7,9), true, (37517/250000)⟩, ⟨areaIndex (1,7,9), true, (178459/1000000)⟩, ⟨areaIndex (3,4,7), false, (96091/250000)⟩, ⟨areaIndex (0,1,6), true, (97191/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 0, [1, 710, 705], ⟨areaIndex (3,4,5), true, (82111/250000)⟩⟩, ⟨.polynomial 69, [16, 710, 11], ⟨areaIndex (3,4,1), true, (116319/250000)⟩⟩, ⟨.polynomial 81, [27, 711, 18], ⟨areaIndex (3,5,1), true, (85947/200000)⟩⟩, ⟨.polynomial 45, [712, 17, 12], ⟨areaIndex (3,1,7), true, (385451/1000000)⟩⟩, ⟨.polynomial 46, [713, 17, 34], ⟨areaIndex (3,1,8), true, (174919/500000)⟩⟩, ⟨.polynomial 47, [714, 712, 13], ⟨areaIndex (3,1,9), true, (172971/500000)⟩⟩, ⟨.polynomial 49, [711, 17, 8], ⟨areaIndex (4,5,6), true, (298763/1000000)⟩⟩, ⟨.polynomial 50, [709, 704, 12], ⟨areaIndex (4,1,9), true, (364459/1000000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (4,1,9), true, (364459/1000000)⟩, ⟨areaIndex (4,5,6), true, (298763/1000000)⟩, ⟨areaIndex (3,1,9), true, (172971/500000)⟩, ⟨areaIndex (3,1,8), true, (174919/500000)⟩, ⟨areaIndex (3,1,7), true, (385451/1000000)⟩, ⟨areaIndex (3,5,1), true, (85947/200000)⟩, ⟨areaIndex (3,4,1), true, (116319/250000)⟩, ⟨areaIndex (3,4,5), true, (82111/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 51, [19, 705, 12], ⟨areaIndex (4,6,9), true, (350757/1000000)⟩⟩, ⟨.polynomial 52, [8, 4, 722, 6, 27], ⟨areaIndex (3,5,8), true, (56657/250000)⟩⟩, ⟨.polynomial 10, [8, 708, 723, 712, 16], ⟨areaIndex (4,1,8), true, (135079/1000000)⟩⟩, ⟨.polynomial 54, [6, 3, 5, 0, 29], ⟨areaIndex (1,8,9), true, (63741/250000)⟩⟩, ⟨.polynomial 55, [737, 3, 729, 5, 24], ⟨areaIndex (5,6,9), true, (153431/1000000)⟩⟩, ⟨.polynomial 18, [740, 45, 676, 16, 739, 748, 690], ⟨areaIndex (0,4,6), true, (107389/1000000)⟩⟩, ⟨.polynomial 19, [13, 21, 33, 761, 11, 0, 32], ⟨areaIndex (0,5,6), true, (157339/1000000)⟩⟩, ⟨.polynomial 61, [12, 712, 11, 718, 725, 7, 689], ⟨areaIndex (5,1,7), true, (130707/1000000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (5,1,7), true, (130707/1000000)⟩, ⟨areaIndex (0,5,6), true, (157339/1000000)⟩, ⟨areaIndex (0,4,6), true, (107389/1000000)⟩, ⟨areaIndex (5,6,9), true, (153431/1000000)⟩, ⟨areaIndex (1,8,9), true, (63741/250000)⟩, ⟨areaIndex (4,1,8), true, (135079/1000000)⟩, ⟨areaIndex (3,5,8), true, (56657/250000)⟩, ⟨areaIndex (4,6,9), true, (350757/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 28, [741, 733, 3], ⟨areaIndex (2,5,9), true, (339431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [707, 742, 2, 20, 17, 748, 7], ⟨areaIndex (3,6,8), true, (152381/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [704, 0, 753, 765, 754, 12, 6], ⟨areaIndex (1,6,9), true, (80019/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [692, 0, 726, 728, 729, 3, 713], ⟨areaIndex (5,6,7), true, (49041/500000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (5,6,7), true, (49041/500000)⟩, ⟨areaIndex (1,6,9), true, (80019/500000)⟩, ⟨areaIndex (3,6,8), true, (152381/1000000)⟩, ⟨areaIndex (2,5,9), true, (339431/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def factor0 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-339431/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-56657/250000),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-364459/1000000),[])]
def factor4 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-49041/500000),[])]
def factor5 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (2,4,9), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (339431/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((339431/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,8), true, (56657/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((56657/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (364459/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((364459/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (49041/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((49041/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((43279/100000),(220/251)), ((23343/55000),(220/251)), ((43279/100000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(627797/1000000)), ((31/251),(241291/500000)), ((52579/100000),(220/251)), ((258709/500000),(83721/100000)), ((329709/500000),1), ((31/251),(31657/55000)), ((31/251),(67133/125000)), ((788877/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(627797/1000000)), ((31/251),(241291/500000)), ((258709/500000),(220/251)), ((258709/500000),(83839/100000)), ((325523/500000),1), ((31/251),(31657/55000)), ((31/251),(67133/125000)), ((788877/1000000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(553493/1000000)⟩, ⟨0,13,true,(10962/15625)⟩, ⟨1,12,false,(67133/125000)⟩, ⟨2,10,true,(325523/500000)⟩, ⟨3,13,true,(788877/1000000)⟩, ⟨4,8,true,(420063/1000000)⟩, ⟨5,8,true,(258709/500000)⟩, ⟨6,9,false,(83839/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨1,4,true,(43279/100000)⟩, ⟨2,10,true,(8151/12500)⟩, ⟨5,8,true,(521749/1000000)⟩, ⟨6,9,false,(41889/50000)⟩, ⟨7,2,true,(43279/100000)⟩, ⟨2,10,true,(329709/500000)⟩, ⟨5,8,true,(52579/100000)⟩, ⟨6,9,false,(83721/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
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
  exact coordinate_bounds p hbox hs hstate86


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,3) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2954513369561/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((12246453695113/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((839828611611/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-29447429077/125500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((10265064471/343750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-233780569455791/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((293539705238371/3465055000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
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
  have hf8 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (1,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,0,4) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb11 := (Bracket.fact (6,9,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb12 := (Bracket.fact (3,6,5) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb13 := (Bracket.fact (6,2,1) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb14 := (Bracket.fact (7,2,5) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb15 := (Bracket.fact (4,6,0) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb16 := (Bracket.fact (6,8,2) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb17 := (Bracket.fact (7,8,0) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb18 := (Bracket.fact (7,8,2) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb19 := (Bracket.fact (7,8,1) false) :: tb18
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
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,8), false, (29440183/62750000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,9), false, (5281346101/6300100000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (56721/100000)⟩, ⟨areaIndex (2,8,9), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (21146041517/37812500000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (17909623/31375000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (292215759947/1380500000000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (43279/100000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (43279/100000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (29440183/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((29440183/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,9) true (5281346101/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((5281346101/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (56721/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((56721/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (21146041517/37812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((21146041517/37812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (17909623/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((17909623/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (292215759947/1380500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-292215759947/1380500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (43279/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-43279/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (43279/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-43279/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (5,6,2,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 4 9 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 2 7 0 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.2
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 38, 32], ⟨areaIndex (3,4,7), false, (38121/100000)⟩⟩, ⟨.polynomial 1, [80, 49, 79, 54, 12], ⟨areaIndex (0,2,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [63, 53, 59, 58, 12], ⟨areaIndex (2,3,5), true, (29603/250000)⟩⟩, ⟨.polynomial 3, [61, 56, 60, 57, 9], ⟨areaIndex (2,3,4), true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [60, 49, 57, 56, 12], ⟨areaIndex (2,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [80, 46, 77, 48, 20], ⟨areaIndex (3,5,8), true, (17587/125000)⟩⟩, ⟨.polynomial 6, [48, 41, 46, 43, 8], ⟨areaIndex (3,4,6), true, (11851/125000)⟩⟩, ⟨.polynomial 7, [3, 37, 60, 50, 19], ⟨areaIndex (3,4,9), true, (73633/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,9), true, (73633/250000)⟩, ⟨areaIndex (3,4,6), true, (11851/125000)⟩, ⟨areaIndex (3,5,8), true, (17587/125000)⟩, ⟨areaIndex (2,4,6), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (103239/1000000)⟩, ⟨areaIndex (2,3,5), true, (29603/250000)⟩, ⟨areaIndex (0,2,9), true, (103239/1000000)⟩, ⟨areaIndex (3,4,7), false, (38121/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 38, 61, 39, 20], ⟨areaIndex (4,8,9), true, (106073/1000000)⟩⟩, ⟨.polynomial 9, [64, 34, 62, 38, 9], ⟨areaIndex (2,4,7), true, (180709/1000000)⟩⟩, ⟨.polynomial 10, [52, 36, 51, 39, 9], ⟨areaIndex (4,1,8), true, (126229/1000000)⟩⟩, ⟨.polynomial 11, [53, 36, 3, 40, 11], ⟨areaIndex (3,4,7), true, (29041/250000)⟩⟩, ⟨.polynomial 12, [9, 42, 63, 55, 24], ⟨areaIndex (3,5,9), true, (32193/250000)⟩⟩, ⟨.polynomial 13, [52, 45, 51, 47, 18], ⟨areaIndex (5,1,7), true, (23341/200000)⟩⟩, ⟨.polynomial 14, [92, 42, 77, 69, 21], ⟨areaIndex (0,4,1), true, (116977/1000000)⟩⟩, ⟨.polynomial 15, [13, 43, 78, 68, 28], ⟨areaIndex (2,1,9), true, (55607/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,1,9), true, (55607/500000)⟩, ⟨areaIndex (0,4,1), true, (116977/1000000)⟩, ⟨areaIndex (5,1,7), true, (23341/200000)⟩, ⟨areaIndex (3,5,9), true, (32193/250000)⟩, ⟨areaIndex (3,4,7), true, (29041/250000)⟩, ⟨areaIndex (4,1,8), true, (126229/1000000)⟩, ⟨areaIndex (2,4,7), true, (180709/1000000)⟩, ⟨areaIndex (4,8,9), true, (106073/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 84, 61, 87, 67, 86, 35], ⟨areaIndex (5,6,9), true, (112813/1000000)⟩⟩, ⟨.polynomial 17, [45, 94, 1, 87, 70, 83, 28], ⟨areaIndex (0,6,9), true, (719/6250)⟩⟩, ⟨.polynomial 18, [72, 0, 9, 95, 71, 80, 24], ⟨areaIndex (0,4,6), true, (97097/1000000)⟩⟩, ⟨.polynomial 19, [62, 85, 53, 93, 58, 0, 23], ⟨areaIndex (0,5,6), true, (2143/20000)⟩⟩, ⟨.polynomial 20, [49, 14, 46, 59, 9, 58, 25], ⟨areaIndex (1,7,8), true, (4589/40000)⟩⟩, ⟨.polynomial 21, [50, 8, 46, 60, 49, 59, 26], ⟨areaIndex (1,7,9), true, (68909/500000)⟩⟩, ⟨.polynomial 22, [52, 81, 73, 10, 75, 60, 34], ⟨areaIndex (3,7,9), true, (38261/250000)⟩⟩, ⟨.polynomial 23, [19, 45, 76, 61, 80, 55, 26], ⟨areaIndex (2,5,7), true, (119397/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,7), true, (119397/1000000)⟩, ⟨areaIndex (3,7,9), true, (38261/250000)⟩, ⟨areaIndex (1,7,9), true, (68909/500000)⟩, ⟨areaIndex (1,7,8), true, (4589/40000)⟩, ⟨areaIndex (0,5,6), true, (2143/20000)⟩, ⟨areaIndex (0,4,6), true, (97097/1000000)⟩, ⟨areaIndex (0,6,9), true, (719/6250)⟩, ⟨areaIndex (5,6,9), true, (112813/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [98, 5, 17], ⟨areaIndex (0,3,4), true, (56981/200000)⟩⟩, ⟨.polynomial 25, [15, 1, 57], ⟨areaIndex (2,4,5), true, (196553/500000)⟩⟩, ⟨.polynomial 26, [16, 36, 51], ⟨areaIndex (2,7,9), false, (301393/500000)⟩⟩, ⟨.polynomial 27, [79, 72, 10], ⟨areaIndex (2,5,9), true, (298813/1000000)⟩⟩, ⟨.polynomial 28, [16, 66, 60], ⟨areaIndex (3,4,5), true, (75541/250000)⟩⟩, ⟨.polynomial 29, [17, 6, 54], ⟨areaIndex (3,4,9), true, (11319/31250)⟩⟩, ⟨.polynomial 30, [62, 59, 16], ⟨areaIndex (4,5,1), true, (60541/200000)⟩⟩, ⟨.polynomial 31, [60, 56, 9], ⟨areaIndex (4,1,9), true, (161909/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,1,9), true, (161909/500000)⟩, ⟨areaIndex (4,5,1), true, (60541/200000)⟩, ⟨areaIndex (3,4,9), true, (11319/31250)⟩, ⟨areaIndex (3,4,5), true, (75541/250000)⟩, ⟨areaIndex (2,5,9), true, (298813/1000000)⟩, ⟨areaIndex (2,7,9), false, (301393/500000)⟩, ⟨areaIndex (2,4,5), true, (196553/500000)⟩, ⟨areaIndex (0,3,4), true, (56981/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [65, 33], ⟨areaIndex (5,6,8), true, (30209/200000)⟩⟩, ⟨.polynomial 33, [29], ⟨areaIndex (2,3,1), true, (103239/1000000)⟩⟩, ⟨.polynomial 34, [3], ⟨areaIndex (3,4,1), false, (139459/200000)⟩⟩, ⟨.polynomial 35, [6], ⟨areaIndex (3,5,1), false, (174459/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [55, 31, 17, 113, 108, 94, 77], ⟨areaIndex (3,6,8), true, (62697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [55, 89, 17, 114, 12, 33, 8], ⟨areaIndex (3,4,6), true, (19317/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [56, 90, 18, 115, 111, 97, 76], ⟨areaIndex (3,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [56, 85, 101, 116, 24, 94, 28], ⟨areaIndex (4,1,6), true, (84073/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,1,6), true, (84073/500000)⟩, ⟨areaIndex (3,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,4,6), true, (19317/125000)⟩, ⟨areaIndex (3,6,8), true, (62697/500000)⟩, ⟨areaIndex (3,5,1), false, (174459/250000)⟩, ⟨areaIndex (3,4,1), false, (139459/200000)⟩, ⟨areaIndex (2,3,1), true, (103239/1000000)⟩, ⟨areaIndex (5,6,8), true, (30209/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 86, 102, 117, 109, 30, 66], ⟨areaIndex (4,6,7), true, (107171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [58, 87, 103, 118, 106, 90, 20], ⟨areaIndex (1,6,7), true, (126563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [57, 4, 23, 116, 105, 78, 10], ⟨areaIndex (1,6,9), true, (35023/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,4, true⟩, [57, 6, 105, 117, 62, 39, 97], ⟨areaIndex (2,4,6), false, (435319/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [58, 7, 106, 118, 111, 83, 68], ⟨areaIndex (5,1,6), true, (41769/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [56, 5, 95, 40, 17, 75, 68], ⟨areaIndex (5,6,9), true, (132483/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [56, 73, 91, 41, 124, 31, 109], ⟨areaIndex (0,1,6), true, (11943/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [57, 72, 91, 37, 66, 63], ⟨areaIndex (0,2,7), false, (296109/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,7), false, (296109/500000)⟩, ⟨areaIndex (0,1,6), true, (11943/125000)⟩, ⟨areaIndex (5,6,9), true, (132483/1000000)⟩, ⟨areaIndex (5,1,6), true, (41769/250000)⟩, ⟨areaIndex (2,4,6), false, (435319/1000000)⟩, ⟨areaIndex (1,6,9), true, (35023/250000)⟩, ⟨areaIndex (1,6,7), true, (126563/1000000)⟩, ⟨areaIndex (4,6,7), true, (107171/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 73, 92, 38, 126, 33, 111], ⟨areaIndex (0,1,7), true, (12579/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [58, 4, 99, 101, 45, 20, 91], ⟨areaIndex (3,4,6), true, (160867/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [23, 70, 95, 97, 40, 103], ⟨areaIndex (2,4,6), true, (134953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [56, 83, 89, 39, 111, 0, 103], ⟨areaIndex (2,6,7), true, (49939/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [57, 84, 90, 40, 109, 105, 24], ⟨areaIndex (2,7,9), true, (351101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [58, 85, 91, 41, 18, 17], ⟨areaIndex (3,1,7), false, (58333/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [59, 86, 92, 42, 93, 23], ⟨areaIndex (5,1,7), true, (7537/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [60, 87, 93, 43, 91, 23, 78], ⟨areaIndex (1,7,9), true, (161341/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,7,9), true, (161341/1000000)⟩, ⟨areaIndex (5,1,7), true, (7537/62500)⟩, ⟨areaIndex (3,1,7), false, (58333/100000)⟩, ⟨areaIndex (2,7,9), true, (351101/1000000)⟩, ⟨areaIndex (2,6,7), true, (49939/500000)⟩, ⟨areaIndex (2,4,6), true, (134953/1000000)⟩, ⟨areaIndex (3,4,6), true, (160867/1000000)⟩, ⟨areaIndex (0,1,7), true, (12579/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [61, 88, 94, 44, 91, 83, 10], ⟨areaIndex (6,7,9), true, (65791/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 15, 18, 94, 137, 135, 133], ⟨areaIndex (0,2,6), true, (122653/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [60, 15, 93, 95, 96, 3, 80], ⟨areaIndex (5,6,7), true, (48359/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [59, 3, 84, 88, 40, 12, 41], ⟨areaIndex (0,6,7), true, (99129/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [60, 4, 85, 89, 56, 26, 117], ⟨areaIndex (2,3,7), true, (131637/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, false⟩, [61, 5, 86, 90, 72, 68], ⟨areaIndex (2,1,7), false, (683613/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [62, 6, 87, 91, 72, 46], ⟨areaIndex (2,7,9), false, (115057/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [63, 7, 88, 92, 105, 33], ⟨areaIndex (3,4,7), true, (127099/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,7), true, (127099/1000000)⟩, ⟨areaIndex (2,7,9), false, (115057/200000)⟩, ⟨areaIndex (2,1,7), false, (683613/1000000)⟩, ⟨areaIndex (2,3,7), true, (131637/1000000)⟩, ⟨areaIndex (0,6,7), true, (99129/1000000)⟩, ⟨areaIndex (5,6,7), true, (48359/500000)⟩, ⟨areaIndex (0,2,6), true, (122653/1000000)⟩, ⟨areaIndex (6,7,9), true, (65791/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [6, 45, 13], ⟨areaIndex (0,2,4), true, (354703/1000000)⟩⟩, ⟨.polynomial 37, [7, 5, 13], ⟨areaIndex (0,2,7), true, (16083/50000)⟩⟩, ⟨.polynomial 38, [140, 47, 16], ⟨areaIndex (0,3,4), true, (87741/250000)⟩⟩, ⟨.polynomial 39, [141, 7, 28], ⟨areaIndex (0,3,7), true, (155099/500000)⟩⟩, ⟨.polynomial 40, [142, 130, 31], ⟨areaIndex (0,3,8), true, (155697/500000)⟩⟩, ⟨.polynomial 41, [121, 119, 24], ⟨areaIndex (2,5,1), true, (88269/250000)⟩⟩, ⟨.polynomial 42, [122, 115, 24], ⟨areaIndex (2,5,9), true, (318483/1000000)⟩⟩, ⟨.polynomial 0, [7, 109, 103], ⟨areaIndex (3,4,5), true, (313099/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,5), true, (313099/1000000)⟩, ⟨areaIndex (2,5,9), true, (318483/1000000)⟩, ⟨areaIndex (2,5,1), true, (88269/250000)⟩, ⟨areaIndex (0,3,8), true, (155697/500000)⟩, ⟨areaIndex (0,3,7), true, (155099/500000)⟩, ⟨areaIndex (0,3,4), true, (87741/250000)⟩, ⟨areaIndex (0,2,7), true, (16083/50000)⟩, ⟨areaIndex (0,2,4), true, (354703/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [8, 49, 97], ⟨areaIndex (3,4,9), true, (373143/1000000)⟩⟩, ⟨.polynomial 44, [110, 34, 31], ⟨areaIndex (3,1,7), true, (10551/31250)⟩⟩, ⟨.polynomial 45, [111, 37, 95], ⟨areaIndex (3,1,8), true, (155697/500000)⟩⟩, ⟨.polynomial 46, [112, 110, 32], ⟨areaIndex (3,1,9), true, (81523/250000)⟩⟩, ⟨.polynomial 47, [108, 105, 21], ⟨areaIndex (4,5,1), true, (9581/31250)⟩⟩, ⟨.polynomial 48, [109, 36, 18], ⟨areaIndex (4,5,6), true, (296889/1000000)⟩⟩, ⟨.polynomial 49, [107, 103, 22], ⟨areaIndex (4,1,9), true, (347341/1000000)⟩⟩, ⟨.polynomial 50, [38, 104, 22], ⟨areaIndex (4,6,9), true, (331753/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,6,9), true, (331753/1000000)⟩, ⟨areaIndex (4,1,9), true, (347341/1000000)⟩, ⟨areaIndex (4,5,6), true, (296889/1000000)⟩, ⟨areaIndex (4,5,1), true, (9581/31250)⟩, ⟨areaIndex (3,1,9), true, (81523/250000)⟩, ⟨areaIndex (3,1,8), true, (155697/500000)⟩, ⟨areaIndex (3,1,7), true, (10551/31250)⟩, ⟨areaIndex (3,4,9), true, (373143/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 1, [15, 64, 158, 133, 91], ⟨areaIndex (0,2,9), true, (118643/1000000)⟩⟩, ⟨.polynomial 2, [77, 10, 138, 55, 91], ⟨areaIndex (2,3,5), true, (162643/1000000)⟩⟩, ⟨.polynomial 51, [10, 7, 123, 121, 47], ⟨areaIndex (3,5,8), true, (24693/125000)⟩⟩, ⟨.polynomial 52, [16, 109, 152, 124, 82], ⟨areaIndex (0,4,8), true, (108309/1000000)⟩⟩, ⟨.polynomial 11, [126, 109, 11, 113, 84], ⟨areaIndex (3,4,7), true, (64433/500000)⟩⟩, ⟨.polynomial 14, [163, 6, 148, 140, 92], ⟨areaIndex (0,4,1), true, (64171/500000)⟩⟩, ⟨.polynomial 53, [11, 7, 10, 75, 51], ⟨areaIndex (1,8,9), true, (3346/15625)⟩⟩, ⟨.polynomial 54, [139, 7, 132, 9, 43], ⟨areaIndex (5,6,9), true, (1343/10000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (5,6,9), true, (1343/10000)⟩, ⟨areaIndex (1,8,9), true, (3346/15625)⟩, ⟨areaIndex (0,4,1), true, (64171/500000)⟩, ⟨areaIndex (3,4,7), true, (64433/500000)⟩, ⟨areaIndex (0,4,8), true, (108309/1000000)⟩, ⟨areaIndex (3,5,8), true, (24693/125000)⟩, ⟨areaIndex (2,3,5), true, (162643/1000000)⟩, ⟨areaIndex (0,2,9), true, (118643/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [7, 9, 151, 141, 101], ⟨areaIndex (2,1,9), true, (25199/200000)⟩⟩, ⟨.polynomial 17, [10, 31, 0, 70, 142, 42, 100], ⟨areaIndex (0,6,9), true, (138213/1000000)⟩⟩, ⟨.polynomial 18, [144, 0, 81, 32, 143, 152, 96], ⟨areaIndex (0,4,6), true, (20629/200000)⟩⟩, ⟨.polynomial 19, [19, 44, 14, 165, 130, 0, 56], ⟨areaIndex (0,5,6), true, (147811/1000000)⟩⟩, ⟨.polynomial 55, [13, 166, 16, 1, 19, 45, 57], ⟨areaIndex (0,6,9), true, (14569/100000)⟩⟩, ⟨.polynomial 56, [14, 24, 17, 9, 20, 157, 58], ⟨areaIndex (0,8,9), true, (255531/1000000)⟩⟩, ⟨.polynomial 57, [83, 12, 19, 68, 135, 24, 59], ⟨areaIndex (2,5,8), true, (63021/250000)⟩⟩, ⟨.polynomial 58, [84, 152, 20, 148, 136, 6, 60], ⟨areaIndex (2,8,9), true, (377233/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,8,9), true, (377233/1000000)⟩, ⟨areaIndex (2,5,8), true, (63021/250000)⟩, ⟨areaIndex (0,8,9), true, (255531/1000000)⟩, ⟨areaIndex (0,6,9), true, (14569/100000)⟩, ⟨areaIndex (0,5,6), true, (147811/1000000)⟩, ⟨areaIndex (0,4,6), true, (20629/200000)⟩, ⟨areaIndex (0,6,9), true, (138213/1000000)⟩, ⟨areaIndex (2,1,9), true, (25199/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 20, [125, 13, 122, 135, 85, 134, 101], ⟨areaIndex (1,7,8), true, (62023/500000)⟩⟩, ⟨.polynomial 59, [71, 134, 19, 63, 149, 139, 61], ⟨areaIndex (2,4,6), true, (19109/125000)⟩⟩, ⟨.polynomial 60, [150, 23, 65, 64, 3, 135, 62], ⟨areaIndex (2,6,8), true, (609/6250)⟩⟩, ⟨.polynomial 22, [129, 38, 28, 14, 152, 137, 111], ⟨areaIndex (3,7,9), true, (85381/500000)⟩⟩, ⟨.polynomial 61, [139, 125, 26, 130, 138, 21, 103], ⟨areaIndex (5,1,7), true, (124003/1000000)⟩⟩, ⟨.polynomial 62, [97, 13, 28, 153, 158, 23, 111], ⟨areaIndex (3,5,6), true, (74957/500000)⟩⟩, ⟨.polynomial 63, [91, 0, 27, 24, 143, 57, 67], ⟨areaIndex (5,6,8), true, (45501/250000)⟩⟩, ⟨.polynomial 64, [45, 12, 5], ⟨areaIndex (0,2,4), true, (37867/100000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,2,4), true, (37867/100000)⟩, ⟨areaIndex (5,6,8), true, (45501/250000)⟩, ⟨areaIndex (3,5,6), true, (74957/500000)⟩, ⟨areaIndex (5,1,7), true, (124003/1000000)⟩, ⟨areaIndex (3,7,9), true, (85381/500000)⟩, ⟨areaIndex (2,6,8), true, (609/6250)⟩, ⟨areaIndex (2,4,6), true, (19109/125000)⟩, ⟨areaIndex (1,7,8), true, (62023/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [178, 13, 54], ⟨areaIndex (0,3,4), true, (89253/250000)⟩⟩, ⟨.polynomial 27, [157, 150, 17], ⟨areaIndex (2,5,9), true, (3203/10000)⟩⟩, ⟨.polynomial 65, [156, 7, 127], ⟨areaIndex (2,1,8), true, (3543/12500)⟩⟩, ⟨.polynomial 28, [22, 145, 139], ⟨areaIndex (3,4,5), true, (157433/500000)⟩⟩, ⟨.polynomial 29, [23, 8, 133], ⟨areaIndex (3,4,9), true, (98157/250000)⟩⟩, ⟨.polynomial 30, [141, 138, 8], ⟨areaIndex (4,5,1), true, (310003/1000000)⟩⟩, ⟨.polynomial 66, [44, 47], ⟨areaIndex (0,2,9), true, (70387/500000)⟩⟩, ⟨.polynomial 34, [1], ⟨areaIndex (3,4,1), false, (689997/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,4,1), false, (689997/1000000)⟩, ⟨areaIndex (0,2,9), true, (70387/500000)⟩, ⟨areaIndex (4,5,1), true, (310003/1000000)⟩, ⟨areaIndex (3,4,9), true, (98157/250000)⟩, ⟨areaIndex (3,4,5), true, (157433/500000)⟩, ⟨areaIndex (2,1,8), true, (3543/12500)⟩, ⟨areaIndex (2,5,9), true, (3203/10000)⟩, ⟨areaIndex (0,3,4), true, (89253/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [4], ⟨areaIndex (3,5,1), false, (342567/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [132, 15, 22, 55, 44, 171, 154], ⟨areaIndex (3,6,8), true, (28277/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [133, 16, 23, 56, 181, 44, 4], ⟨areaIndex (5,1,6), true, (170451/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [133, 167, 23, 57, 10, 111, 7], ⟨areaIndex (3,4,6), true, (175061/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [134, 168, 24, 58, 48, 55, 154], ⟨areaIndex (3,6,7), true, (130551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [134, 18, 179, 59, 136, 171], ⟨areaIndex (2,4,6), false, (411661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [132, 4, 180, 192, 32, 160, 107], ⟨areaIndex (4,1,6), true, (10933/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [133, 5, 181, 193, 70, 45, 22], ⟨areaIndex (1,6,7), true, (35677/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,6,7), true, (35677/250000)⟩, ⟨areaIndex (4,1,6), true, (10933/62500)⟩, ⟨areaIndex (2,4,6), false, (411661/1000000)⟩, ⟨areaIndex (3,6,7), true, (130551/1000000)⟩, ⟨areaIndex (3,4,6), true, (175061/1000000)⟩, ⟨areaIndex (5,1,6), true, (170451/1000000)⟩, ⟨areaIndex (3,6,8), true, (28277/200000)⟩, ⟨areaIndex (3,5,1), false, (342567/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [134, 6, 182, 194, 183, 44, 33], ⟨areaIndex (1,6,9), true, (30047/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [131, 41, 166, 23, 199, 35, 184], ⟨areaIndex (0,1,6), true, (96749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [132, 147, 69, 112, 200, 36, 185], ⟨areaIndex (0,1,7), true, (107157/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [61, 3, 71, 173, 17, 146, 145], ⟨areaIndex (5,6,9), true, (2809/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [129, 156, 162, 39, 184, 26, 176], ⟨areaIndex (2,6,7), true, (3213/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [130, 157, 163, 40, 182, 178, 19], ⟨areaIndex (2,7,9), true, (178213/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [131, 158, 164, 41, 50, 47, 149], ⟨areaIndex (1,7,9), true, (172919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [132, 159, 165, 42, 162, 47, 3], ⟨areaIndex (6,7,9), true, (71463/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (6,7,9), true, (71463/500000)⟩, ⟨areaIndex (1,7,9), true, (172919/1000000)⟩, ⟨areaIndex (2,7,9), true, (178213/500000)⟩, ⟨areaIndex (2,6,7), true, (3213/31250)⟩, ⟨areaIndex (5,6,9), true, (2809/20000)⟩, ⟨areaIndex (0,1,7), true, (107157/1000000)⟩, ⟨areaIndex (0,1,6), true, (96749/1000000)⟩, ⟨areaIndex (1,6,9), true, (30047/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 9, 165, 12, 208, 24, 206], ⟨areaIndex (0,2,6), true, (131503/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [131, 8, 164, 166, 167, 28, 151], ⟨areaIndex (5,6,7), true, (48589/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [130, 3, 155, 159, 39, 8, 37], ⟨areaIndex (0,6,7), true, (53289/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [131, 4, 156, 160, 185, 24, 35], ⟨areaIndex (2,7,8), true, (33939/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [132, 5, 157, 161, 174, 23], ⟨areaIndex (3,4,7), true, (66007/500000)⟩⟩, ⟨.polynomial 67, [4, 195, 34], ⟨areaIndex (0,2,8), true, (321943/1000000)⟩⟩, ⟨.polynomial 38, [208, 43, 18], ⟨areaIndex (0,3,4), true, (185603/500000)⟩⟩, ⟨.polynomial 39, [209, 4, 18], ⟨areaIndex (0,3,7), true, (330129/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,3,7), true, (330129/1000000)⟩, ⟨areaIndex (0,3,4), true, (185603/500000)⟩, ⟨areaIndex (0,2,8), true, (321943/1000000)⟩, ⟨areaIndex (3,4,7), true, (66007/500000)⟩, ⟨areaIndex (2,7,8), true, (33939/200000)⟩, ⟨areaIndex (0,6,7), true, (53289/500000)⟩, ⟨areaIndex (5,6,7), true, (48589/500000)⟩, ⟨areaIndex (0,2,6), true, (131503/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [210, 198, 22], ⟨areaIndex (0,3,8), true, (65477/200000)⟩⟩, ⟨.polynomial 41, [189, 187, 22], ⟨areaIndex (2,5,1), true, (356451/1000000)⟩⟩, ⟨.polynomial 42, [190, 183, 14], ⟨areaIndex (2,5,9), true, (6529/20000)⟩⟩, ⟨.polynomial 68, [189, 14, 19], ⟨areaIndex (2,1,7), true, (84631/250000)⟩⟩, ⟨.polynomial 0, [7, 178, 172], ⟨areaIndex (3,4,5), true, (159007/500000)⟩⟩, ⟨.polynomial 69, [25, 178, 22], ⟨areaIndex (3,4,1), true, (442989/1000000)⟩⟩, ⟨.polynomial 43, [9, 42, 167], ⟨areaIndex (3,4,9), true, (6184/15625)⟩⟩, ⟨.polynomial 44, [180, 26, 23], ⟨areaIndex (3,1,7), true, (366259/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,1,7), true, (366259/1000000)⟩, ⟨areaIndex (3,4,9), true, (6184/15625)⟩, ⟨areaIndex (3,4,1), true, (442989/1000000)⟩, ⟨areaIndex (3,4,5), true, (159007/500000)⟩, ⟨areaIndex (2,1,7), true, (84631/250000)⟩, ⟨areaIndex (2,5,9), true, (6529/20000)⟩, ⟨areaIndex (2,5,1), true, (356451/1000000)⟩, ⟨areaIndex (0,3,8), true, (65477/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [181, 30, 165], ⟨areaIndex (3,1,8), true, (65477/200000)⟩⟩, ⟨.polynomial 46, [182, 180, 24], ⟨areaIndex (3,1,9), true, (67247/200000)⟩⟩, ⟨.polynomial 48, [178, 105, 16], ⟨areaIndex (4,5,6), true, (297349/1000000)⟩⟩, ⟨.polynomial 49, [176, 172, 20], ⟨areaIndex (4,1,9), true, (358919/1000000)⟩⟩, ⟨.polynomial 50, [107, 173, 20], ⟨areaIndex (4,6,9), true, (343097/1000000)⟩⟩, ⟨.polynomial 70, [227, 55, 15, 212, 165], ⟨areaIndex (0,1,8), true, (94083/1000000)⟩⟩, ⟨.polynomial 2, [146, 11, 207, 124, 160], ⟨areaIndex (2,3,5), true, (81791/500000)⟩⟩, ⟨.polynomial 51, [10, 6, 192, 190, 39], ⟨areaIndex (3,5,8), true, (209221/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,5,8), true, (209221/1000000)⟩, ⟨areaIndex (2,3,5), true, (81791/500000)⟩, ⟨areaIndex (0,1,8), true, (94083/1000000)⟩, ⟨areaIndex (4,6,9), true, (343097/1000000)⟩, ⟨areaIndex (4,1,9), true, (358919/1000000)⟩, ⟨areaIndex (4,5,6), true, (297349/1000000)⟩, ⟨areaIndex (3,1,9), true, (67247/200000)⟩, ⟨areaIndex (3,1,8), true, (65477/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 71, [193, 6, 9, 7, 40], ⟨areaIndex (3,8,9), true, (233103/1000000)⟩⟩, ⟨.polynomial 52, [18, 179, 222, 194, 152], ⟨areaIndex (0,4,8), true, (113247/1000000)⟩⟩, ⟨.polynomial 10, [12, 180, 195, 183, 153], ⟨areaIndex (4,1,8), true, (130759/1000000)⟩⟩, ⟨.polynomial 11, [13, 180, 12, 184, 155], ⟨areaIndex (3,4,7), true, (135523/1000000)⟩⟩, ⟨.polynomial 14, [234, 8, 219, 211, 163], ⟨areaIndex (0,4,1), true, (32567/250000)⟩⟩, ⟨.polynomial 53, [12, 9, 11, 2, 45], ⟨areaIndex (1,8,9), true, (7313/31250)⟩⟩, ⟨.polynomial 54, [210, 9, 203, 11, 40], ⟨areaIndex (5,6,9), true, (28937/200000)⟩⟩, ⟨.polynomial 15, [48, 11, 222, 212, 172], ⟨areaIndex (2,1,9), true, (27419/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,1,9), true, (27419/200000)⟩, ⟨areaIndex (5,6,9), true, (28937/200000)⟩, ⟨areaIndex (1,8,9), true, (7313/31250)⟩, ⟨areaIndex (0,4,1), true, (32567/250000)⟩, ⟨areaIndex (3,4,7), true, (135523/1000000)⟩, ⟨areaIndex (4,1,8), true, (130759/1000000)⟩, ⟨areaIndex (0,4,8), true, (113247/1000000)⟩, ⟨areaIndex (3,8,9), true, (233103/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 17, [12, 31, 0, 69, 213, 38, 171], ⟨areaIndex (0,6,9), true, (146587/1000000)⟩⟩, ⟨.polynomial 18, [215, 0, 152, 32, 214, 223, 167], ⟨areaIndex (0,4,6), true, (6569/62500)⟩⟩, ⟨.polynomial 19, [21, 40, 52, 236, 201, 0, 50], ⟨areaIndex (0,5,6), true, (76149/500000)⟩⟩, ⟨.polynomial 55, [15, 237, 17, 1, 20, 41, 51], ⟨areaIndex (0,6,9), true, (155087/1000000)⟩⟩, ⟨.polynomial 56, [16, 27, 18, 10, 21, 14, 52], ⟨areaIndex (0,8,9), true, (279447/1000000)⟩⟩, ⟨.polynomial 57, [10, 14, 20, 139, 206, 27, 53], ⟨areaIndex (2,5,8), true, (265561/1000000)⟩⟩, ⟨.polynomial 72, [44, 34, 228, 26, 16, 41, 118], ⟨areaIndex (1,6,8), true, (97217/1000000)⟩⟩, ⟨.polynomial 20, [196, 15, 193, 206, 12, 205, 172], ⟨areaIndex (1,7,8), true, (126703/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (1,7,8), true, (126703/1000000)⟩, ⟨areaIndex (1,6,8), true, (97217/1000000)⟩, ⟨areaIndex (2,5,8), true, (265561/1000000)⟩, ⟨areaIndex (0,8,9), true, (279447/1000000)⟩, ⟨areaIndex (0,6,9), true, (155087/1000000)⟩, ⟨areaIndex (0,5,6), true, (76149/500000)⟩, ⟨areaIndex (0,4,6), true, (6569/62500)⟩, ⟨areaIndex (0,6,9), true, (146587/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [142, 205, 21, 134, 220, 26, 55], ⟨areaIndex (2,4,6), true, (158297/1000000)⟩⟩, ⟨.polynomial 60, [221, 24, 66, 135, 3, 206, 56], ⟨areaIndex (2,6,8), true, (107911/1000000)⟩⟩, ⟨.polynomial 22, [200, 109, 31, 14, 223, 208, 182], ⟨areaIndex (3,7,9), true, (175399/1000000)⟩⟩, ⟨.polynomial 61, [210, 196, 27, 201, 209, 23, 174], ⟨areaIndex (5,1,7), true, (8029/62500)⟩⟩, ⟨.polynomial 62, [168, 13, 29, 224, 229, 25, 182], ⟨areaIndex (3,5,6), true, (30737/200000)⟩⟩, ⟨.polynomial 63, [18, 0, 28, 26, 214, 58, 61], ⟨areaIndex (5,6,8), true, (96591/500000)⟩⟩, ⟨.polynomial 73, [19, 209, 29, 25, 215, 53, 62], ⟨areaIndex (6,8,9), true, (200663/1000000)⟩⟩, ⟨.polynomial 64, [46, 13, 6], ⟨areaIndex (0,2,4), true, (49363/125000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,2,4), true, (49363/125000)⟩, ⟨areaIndex (6,8,9), true, (200663/1000000)⟩, ⟨areaIndex (5,6,8), true, (96591/500000)⟩, ⟨areaIndex (3,5,6), true, (30737/200000)⟩, ⟨areaIndex (5,1,7), true, (8029/62500)⟩, ⟨areaIndex (3,7,9), true, (175399/1000000)⟩, ⟨areaIndex (2,6,8), true, (107911/1000000)⟩, ⟨areaIndex (2,4,6), true, (158297/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 24, [250, 14, 60], ⟨areaIndex (0,3,4), true, (74633/200000)⟩⟩, ⟨.polynomial 74, [8, 227, 58], ⟨areaIndex (2,4,1), true, (17049/40000)⟩⟩, ⟨.polynomial 27, [230, 223, 19], ⟨areaIndex (2,5,9), true, (66137/200000)⟩⟩, ⟨.polynomial 65, [229, 9, 12], ⟨areaIndex (2,1,8), true, (18633/62500)⟩⟩, ⟨.polynomial 75, [10, 225, 5], ⟨areaIndex (2,8,9), true, (200787/500000)⟩⟩, ⟨.polynomial 28, [25, 219, 213], ⟨areaIndex (3,4,5), true, (321523/1000000)⟩⟩, ⟨.polynomial 29, [26, 11, 207], ⟨areaIndex (3,4,9), true, (201961/500000)⟩⟩, ⟨.polynomial 76, [220, 69, 16], ⟨areaIndex (3,1,8), true, (165801/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,1,8), true, (165801/500000)⟩, ⟨areaIndex (3,4,9), true, (201961/500000)⟩, ⟨areaIndex (3,4,5), true, (321523/1000000)⟩, ⟨areaIndex (2,8,9), true, (200787/500000)⟩, ⟨areaIndex (2,1,8), true, (18633/62500)⟩, ⟨areaIndex (2,5,9), true, (66137/200000)⟩, ⟨areaIndex (2,4,1), true, (17049/40000)⟩, ⟨areaIndex (0,3,4), true, (74633/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 30, [216, 213, 12], ⟨areaIndex (4,5,1), true, (9827/31250)⟩⟩, ⟨.polynomial 34, [0], ⟨areaIndex (3,4,1), false, (21423/31250)⟩⟩, ⟨.polynomial 35, [4], ⟨areaIndex (3,5,1), false, (678477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [206, 18, 25, 58, 50, 245, 228], ⟨areaIndex (3,6,8), true, (146771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [207, 19, 26, 59, 255, 50, 3], ⟨areaIndex (5,1,6), true, (175337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [207, 241, 26, 60, 12, 185, 7], ⟨areaIndex (3,4,6), true, (181221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [208, 242, 27, 61, 54, 129, 228], ⟨areaIndex (3,6,7), true, (8343/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [208, 21, 253, 62, 210, 245], ⟨areaIndex (2,4,6), false, (199811/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,6), false, (199811/500000)⟩, ⟨areaIndex (3,6,7), true, (8343/62500)⟩, ⟨areaIndex (3,4,6), true, (181221/1000000)⟩, ⟨areaIndex (5,1,6), true, (175337/1000000)⟩, ⟨areaIndex (3,6,8), true, (146771/1000000)⟩, ⟨areaIndex (3,5,1), false, (678477/1000000)⟩, ⟨areaIndex (3,4,1), false, (21423/31250)⟩, ⟨areaIndex (4,5,1), true, (9827/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [206, 4, 254, 266, 35, 50, 37], ⟨areaIndex (4,1,6), true, (1447/8000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [207, 5, 255, 267, 70, 49, 25], ⟨areaIndex (1,6,7), true, (152179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [208, 6, 256, 268, 257, 48, 36], ⟨areaIndex (1,6,9), true, (31017/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [205, 46, 240, 26, 273, 38, 258], ⟨areaIndex (0,1,6), true, (48477/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [206, 221, 70, 186, 274, 39, 259], ⟨areaIndex (0,1,7), true, (21631/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [135, 3, 72, 247, 18, 220, 219], ⟨areaIndex (5,6,9), true, (145911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [203, 230, 236, 42, 258, 29, 250], ⟨areaIndex (2,6,7), true, (51853/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [204, 231, 237, 43, 256, 252, 20], ⟨areaIndex (2,7,9), true, (11231/31250)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,7,9), true, (11231/31250)⟩, ⟨areaIndex (2,6,7), true, (51853/500000)⟩, ⟨areaIndex (5,6,9), true, (145911/1000000)⟩, ⟨areaIndex (0,1,7), true, (21631/200000)⟩, ⟨areaIndex (0,1,6), true, (48477/500000)⟩, ⟨areaIndex (1,6,9), true, (31017/200000)⟩, ⟨areaIndex (1,6,7), true, (152179/1000000)⟩, ⟨areaIndex (4,1,6), true, (1447/8000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [205, 232, 238, 44, 54, 52, 223], ⟨areaIndex (1,7,9), true, (176481/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [206, 233, 239, 45, 236, 52, 3], ⟨areaIndex (6,7,9), true, (146647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 9, 239, 12, 282, 26, 280], ⟨areaIndex (0,2,6), true, (33489/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [205, 8, 238, 240, 241, 31, 225], ⟨areaIndex (5,6,7), true, (97779/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [204, 3, 229, 233, 42, 8, 40], ⟨areaIndex (0,6,7), true, (21769/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [205, 4, 230, 234, 27, 258], ⟨areaIndex (2,4,7), true, (181001/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [206, 5, 231, 235, 260, 26, 25], ⟨areaIndex (2,7,8), true, (176001/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [207, 6, 232, 236, 65, 24], ⟨areaIndex (3,4,7), true, (3421/25000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,4,7), true, (3421/25000)⟩, ⟨areaIndex (2,7,8), true, (176001/1000000)⟩, ⟨areaIndex (2,4,7), true, (181001/1000000)⟩, ⟨areaIndex (0,6,7), true, (21769/200000)⟩, ⟨areaIndex (5,6,7), true, (97779/1000000)⟩, ⟨areaIndex (0,2,6), true, (33489/250000)⟩, ⟨areaIndex (6,7,9), true, (146647/1000000)⟩, ⟨areaIndex (1,7,9), true, (176481/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [208, 7, 233, 237, 249, 24, 55], ⟨areaIndex (3,7,8), true, (154189/1000000)⟩⟩, ⟨.polynomial 67, [6, 271, 39], ⟨areaIndex (0,2,8), true, (334867/1000000)⟩⟩, ⟨.polynomial 38, [284, 48, 20], ⟨areaIndex (0,3,4), true, (15173/40000)⟩⟩, ⟨.polynomial 39, [285, 6, 20], ⟨areaIndex (0,3,7), true, (335333/1000000)⟩⟩, ⟨.polynomial 40, [286, 274, 24], ⟨areaIndex (0,3,8), true, (332771/1000000)⟩⟩, ⟨.polynomial 77, [7, 189, 245], ⟨areaIndex (2,4,5), true, (196699/500000)⟩⟩, ⟨.polynomial 78, [45, 264, 21], ⟨areaIndex (2,4,1), true, (108043/250000)⟩⟩, ⟨.polynomial 41, [267, 265, 26], ⟨areaIndex (2,5,1), true, (361337/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,5,1), true, (361337/1000000)⟩, ⟨areaIndex (2,4,1), true, (108043/250000)⟩, ⟨areaIndex (2,4,5), true, (196699/500000)⟩, ⟨areaIndex (0,3,8), true, (332771/1000000)⟩, ⟨areaIndex (0,3,7), true, (335333/1000000)⟩, ⟨areaIndex (0,3,4), true, (15173/40000)⟩, ⟨areaIndex (0,2,8), true, (334867/1000000)⟩, ⟨areaIndex (3,7,8), true, (154189/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 42, [268, 261, 18], ⟨areaIndex (2,5,9), true, (331911/1000000)⟩⟩, ⟨.polynomial 68, [267, 18, 23], ⟨areaIndex (2,1,7), true, (69777/200000)⟩⟩, ⟨.polynomial 0, [10, 256, 250], ⟨areaIndex (3,4,5), true, (8071/25000)⟩⟩, ⟨.polynomial 69, [29, 256, 26], ⟨areaIndex (3,4,1), true, (56887/125000)⟩⟩, ⟨.polynomial 43, [12, 49, 245], ⟨areaIndex (3,4,9), true, (405239/1000000)⟩⟩, ⟨.polynomial 44, [258, 30, 27], ⟨areaIndex (3,1,7), true, (378667/1000000)⟩⟩, ⟨.polynomial 45, [259, 34, 55], ⟨areaIndex (3,1,8), true, (84247/250000)⟩⟩, ⟨.polynomial 46, [260, 258, 28], ⟨areaIndex (3,1,9), true, (68217/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,1,9), true, (68217/200000)⟩, ⟨areaIndex (3,1,8), true, (84247/250000)⟩, ⟨areaIndex (3,1,7), true, (378667/1000000)⟩, ⟨areaIndex (3,4,9), true, (405239/1000000)⟩, ⟨areaIndex (3,4,1), true, (56887/125000)⟩, ⟨areaIndex (3,4,5), true, (8071/25000)⟩, ⟨areaIndex (2,1,7), true, (69777/200000)⟩, ⟨areaIndex (2,5,9), true, (331911/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 48, [256, 183, 20], ⟨areaIndex (4,5,6), true, (5959/20000)⟩⟩, ⟨.polynomial 49, [254, 250, 24], ⟨areaIndex (4,1,9), true, (362481/1000000)⟩⟩, ⟨.polynomial 50, [185, 251, 24], ⟨areaIndex (4,6,9), true, (173409/500000)⟩⟩, ⟨.polynomial 70, [305, 62, 17, 290, 243], ⟨areaIndex (0,1,8), true, (20017/200000)⟩⟩, ⟨.polynomial 2, [224, 11, 285, 14, 238], ⟨areaIndex (2,3,5), true, (82159/500000)⟩⟩, ⟨.polynomial 51, [10, 6, 270, 268, 43], ⟨areaIndex (3,5,8), true, (21741/100000)⟩⟩, ⟨.polynomial 71, [271, 6, 9, 7, 44], ⟨areaIndex (3,8,9), true, (122737/500000)⟩⟩, ⟨.polynomial 52, [20, 257, 300, 272, 230], ⟨areaIndex (0,4,8), true, (28807/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,4,8), true, (28807/250000)⟩, ⟨areaIndex (3,8,9), true, (122737/500000)⟩, ⟨areaIndex (3,5,8), true, (21741/100000)⟩, ⟨areaIndex (2,3,5), true, (82159/500000)⟩, ⟨areaIndex (0,1,8), true, (20017/200000)⟩, ⟨areaIndex (4,6,9), true, (173409/500000)⟩, ⟨areaIndex (4,1,9), true, (362481/1000000)⟩, ⟨areaIndex (4,5,6), true, (5959/20000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 9, [17, 257, 285, 261, 232], ⟨areaIndex (2,4,7), true, (181961/1000000)⟩⟩, ⟨.polynomial 10, [13, 259, 274, 262, 232], ⟨areaIndex (4,1,8), true, (133713/1000000)⟩⟩, ⟨.polynomial 11, [14, 259, 13, 263, 234], ⟨areaIndex (3,4,7), true, (139009/1000000)⟩⟩, ⟨.polynomial 14, [313, 9, 298, 20, 242], ⟨areaIndex (0,4,1), true, (132149/1000000)⟩⟩, ⟨.polynomial 53, [13, 10, 12, 2, 50], ⟨areaIndex (1,8,9), true, (30589/125000)⟩⟩, ⟨.polynomial 54, [289, 10, 282, 12, 45], ⟨areaIndex (5,6,9), true, (3001/20000)⟩⟩, ⟨.polynomial 79, [16, 264, 29, 267, 237], ⟨areaIndex (1,7,8), true, (25999/200000)⟩⟩, ⟨.polynomial 18, [293, 75, 230, 36, 292, 301, 245], ⟨areaIndex (0,4,6), true, (106303/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,4,6), true, (106303/1000000)⟩, ⟨areaIndex (1,7,8), true, (25999/200000)⟩, ⟨areaIndex (5,6,9), true, (3001/20000)⟩, ⟨areaIndex (1,8,9), true, (30589/125000)⟩, ⟨areaIndex (0,4,1), true, (132149/1000000)⟩, ⟨areaIndex (3,4,7), true, (139009/1000000)⟩, ⟨areaIndex (4,1,8), true, (133713/1000000)⟩, ⟨areaIndex (2,4,7), true, (181961/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 19, [21, 44, 55, 314, 279, 0, 54], ⟨areaIndex (0,5,6), true, (155429/1000000)⟩⟩, ⟨.polynomial 55, [15, 315, 17, 1, 20, 45, 55], ⟨areaIndex (0,6,9), true, (9961/62500)⟩⟩, ⟨.polynomial 56, [16, 29, 18, 10, 21, 14, 56], ⟨areaIndex (0,8,9), true, (9139/31250)⟩⟩, ⟨.polynomial 57, [9, 14, 20, 29, 284, 27, 57], ⟨areaIndex (2,5,8), true, (274451/1000000)⟩⟩, ⟨.polynomial 72, [48, 37, 306, 26, 16, 45, 196], ⟨areaIndex (1,6,8), true, (101127/1000000)⟩⟩, ⟨.polynomial 59, [31, 282, 20, 211, 297, 25, 58], ⟨areaIndex (2,4,6), true, (161641/1000000)⟩⟩, ⟨.polynomial 60, [298, 23, 72, 212, 2, 283, 59], ⟨areaIndex (2,6,8), true, (56603/500000)⟩⟩, ⟨.polynomial 22, [277, 186, 30, 12, 300, 285, 259], ⟨areaIndex (3,7,9), true, (178149/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,7,9), true, (178149/1000000)⟩, ⟨areaIndex (2,6,8), true, (56603/500000)⟩, ⟨areaIndex (2,4,6), true, (161641/1000000)⟩, ⟨areaIndex (1,6,8), true, (101127/1000000)⟩, ⟨areaIndex (2,5,8), true, (274451/1000000)⟩, ⟨areaIndex (0,8,9), true, (9139/31250)⟩, ⟨areaIndex (0,6,9), true, (9961/62500)⟩, ⟨areaIndex (0,5,6), true, (155429/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 61, [287, 273, 26, 278, 286, 22, 251], ⟨areaIndex (5,1,7), true, (26047/200000)⟩⟩, ⟨.polynomial 62, [245, 11, 28, 301, 306, 24, 259], ⟨areaIndex (3,5,6), true, (155513/1000000)⟩⟩, ⟨.polynomial 63, [16, 0, 27, 25, 291, 61, 64], ⟨areaIndex (5,6,8), true, (200581/1000000)⟩⟩, ⟨.polynomial 73, [17, 286, 28, 24, 292, 56, 65], ⟨areaIndex (6,8,9), true, (209663/1000000)⟩⟩, ⟨.polynomial 64, [49, 12, 6], ⟨areaIndex (0,2,4), true, (4019/10000)⟩⟩, ⟨.polynomial 24, [327, 13, 63], ⟨areaIndex (0,3,4), true, (95131/250000)⟩⟩, ⟨.polynomial 74, [8, 304, 61], ⟨areaIndex (2,4,1), true, (108879/250000)⟩⟩, ⟨.polynomial 27, [307, 300, 17], ⟨areaIndex (2,5,9), true, (6721/20000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,5,9), true, (6721/20000)⟩, ⟨areaIndex (2,4,1), true, (108879/250000)⟩, ⟨areaIndex (0,3,4), true, (95131/250000)⟩, ⟨areaIndex (0,2,4), true, (4019/10000)⟩, ⟨areaIndex (6,8,9), true, (209663/1000000)⟩, ⟨areaIndex (5,6,8), true, (200581/1000000)⟩, ⟨areaIndex (3,5,6), true, (155513/1000000)⟩, ⟨areaIndex (5,1,7), true, (26047/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 65, [306, 9, 11], ⟨areaIndex (2,1,8), true, (307333/1000000)⟩⟩, ⟨.polynomial 75, [10, 302, 5], ⟨areaIndex (2,8,9), true, (415869/1000000)⟩⟩, ⟨.polynomial 28, [23, 296, 290], ⟨areaIndex (3,4,5), true, (325009/1000000)⟩⟩, ⟨.polynomial 29, [24, 11, 284], ⟨areaIndex (3,4,9), true, (205079/500000)⟩⟩, ⟨.polynomial 76, [297, 72, 15], ⟨areaIndex (3,1,8), true, (170449/500000)⟩⟩, ⟨.polynomial 30, [293, 290, 12], ⟨areaIndex (4,5,1), true, (63247/200000)⟩⟩, ⟨.polynomial 34, [0], ⟨areaIndex (3,4,1), false, (136753/200000)⟩⟩, ⟨.polynomial 35, [4], ⟨areaIndex (3,5,1), false, (674991/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,5,1), false, (674991/1000000)⟩, ⟨areaIndex (3,4,1), false, (136753/200000)⟩, ⟨areaIndex (4,5,1), true, (63247/200000)⟩, ⟨areaIndex (3,1,8), true, (170449/500000)⟩, ⟨areaIndex (3,4,9), true, (205079/500000)⟩, ⟨areaIndex (3,4,5), true, (325009/1000000)⟩, ⟨areaIndex (2,8,9), true, (415869/1000000)⟩, ⟨areaIndex (2,1,8), true, (307333/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [283, 18, 24, 61, 331, 48, 2], ⟨areaIndex (5,1,6), true, (177679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [283, 317, 24, 62, 11, 261, 6], ⟨areaIndex (3,4,6), true, (91833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [284, 318, 25, 63, 54, 205, 304], ⟨areaIndex (3,6,7), true, (26873/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [285, 319, 26, 64, 54, 325, 37], ⟨areaIndex (3,6,8), true, (149469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [285, 21, 330, 65, 287, 322], ⟨areaIndex (2,4,6), false, (79257/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [286, 22, 331, 66, 338, 36, 295], ⟨areaIndex (4,6,7), true, (107373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [284, 2, 332, 344, 34, 50, 36], ⟨areaIndex (4,1,6), true, (92291/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [285, 3, 333, 345, 74, 49, 32], ⟨areaIndex (1,6,7), true, (155391/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,6,7), true, (155391/1000000)⟩, ⟨areaIndex (4,1,6), true, (92291/500000)⟩, ⟨areaIndex (4,6,7), true, (107373/1000000)⟩, ⟨areaIndex (2,4,6), false, (79257/200000)⟩, ⟨areaIndex (3,6,8), true, (149469/1000000)⟩, ⟨areaIndex (3,6,7), true, (26873/200000)⟩, ⟨areaIndex (3,4,6), true, (91833/500000)⟩, ⟨areaIndex (5,1,6), true, (177679/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [286, 4, 334, 346, 335, 48, 35], ⟨areaIndex (1,6,9), true, (157597/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [283, 46, 318, 27, 351, 37, 336], ⟨areaIndex (0,1,6), true, (97153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [284, 299, 74, 41, 293, 290], ⟨areaIndex (0,2,7), false, (592047/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [285, 300, 75, 42, 353, 39, 338], ⟨areaIndex (0,1,7), true, (27263/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [281, 308, 314, 41, 336, 30, 328], ⟨areaIndex (2,6,7), true, (52127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [282, 309, 315, 42, 334, 330, 21], ⟨areaIndex (2,7,9), true, (14441/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [283, 310, 316, 43, 54, 52, 301], ⟨areaIndex (1,7,9), true, (8893/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [284, 311, 317, 44, 314, 52, 41], ⟨areaIndex (6,7,9), true, (148597/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (6,7,9), true, (148597/1000000)⟩, ⟨areaIndex (1,7,9), true, (8893/50000)⟩, ⟨areaIndex (2,7,9), true, (14441/40000)⟩, ⟨areaIndex (2,6,7), true, (52127/500000)⟩, ⟨areaIndex (0,1,7), true, (27263/250000)⟩, ⟨areaIndex (0,2,7), false, (592047/1000000)⟩, ⟨areaIndex (0,1,6), true, (97153/1000000)⟩, ⟨areaIndex (1,6,9), true, (157597/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 9, 317, 14, 360, 27, 358], ⟨areaIndex (0,2,6), true, (135013/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [283, 8, 316, 318, 319, 32, 303], ⟨areaIndex (5,6,7), true, (49009/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [282, 3, 307, 311, 42, 8, 40], ⟨areaIndex (0,6,7), true, (55017/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [283, 4, 308, 312, 28, 336], ⟨areaIndex (2,4,7), true, (91251/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [284, 5, 309, 313, 338, 27, 26], ⟨areaIndex (2,7,8), true, (89899/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [285, 6, 310, 314, 65, 25], ⟨areaIndex (3,4,7), true, (139803/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [286, 7, 311, 315, 327, 25, 55], ⟨areaIndex (3,7,8), true, (15769/100000)⟩⟩, ⟨.polynomial 67, [6, 349, 40], ⟨areaIndex (0,2,8), true, (341219/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,2,8), true, (341219/1000000)⟩, ⟨areaIndex (3,7,8), true, (15769/100000)⟩, ⟨areaIndex (3,4,7), true, (139803/1000000)⟩, ⟨areaIndex (2,7,8), true, (89899/500000)⟩, ⟨areaIndex (2,4,7), true, (91251/500000)⟩, ⟨areaIndex (0,6,7), true, (55017/500000)⟩, ⟨areaIndex (5,6,7), true, (49009/500000)⟩, ⟨areaIndex (0,2,6), true, (135013/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [362, 48, 22], ⟨areaIndex (0,3,4), true, (382969/1000000)⟩⟩, ⟨.polynomial 39, [363, 6, 22], ⟨areaIndex (0,3,7), true, (337399/1000000)⟩⟩, ⟨.polynomial 40, [364, 352, 22], ⟨areaIndex (0,3,8), true, (335469/1000000)⟩⟩, ⟨.polynomial 77, [7, 267, 323], ⟨areaIndex (2,4,5), true, (394899/1000000)⟩⟩, ⟨.polynomial 78, [46, 342, 21], ⟨areaIndex (2,4,1), true, (439223/1000000)⟩⟩, ⟨.polynomial 41, [345, 343, 28], ⟨areaIndex (2,5,1), true, (363679/1000000)⟩⟩, ⟨.polynomial 68, [344, 17, 22], ⟨areaIndex (2,1,7), true, (70529/200000)⟩⟩, ⟨.polynomial 0, [9, 333, 327], ⟨areaIndex (3,4,5), true, (325803/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,4,5), true, (325803/1000000)⟩, ⟨areaIndex (2,1,7), true, (70529/200000)⟩, ⟨areaIndex (2,5,1), true, (363679/1000000)⟩, ⟨areaIndex (2,4,1), true, (439223/1000000)⟩, ⟨areaIndex (2,4,5), true, (394899/1000000)⟩, ⟨areaIndex (0,3,8), true, (335469/1000000)⟩, ⟨areaIndex (0,3,7), true, (337399/1000000)⟩, ⟨areaIndex (0,3,4), true, (382969/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 69, [30, 333, 25], ⟨areaIndex (3,4,1), true, (7207/15625)⟩⟩, ⟨.polynomial 43, [11, 49, 322], ⟨areaIndex (3,4,9), true, (51369/125000)⟩⟩, ⟨.polynomial 44, [335, 31, 26], ⟨areaIndex (3,1,7), true, (95689/250000)⟩⟩, ⟨.polynomial 45, [336, 31, 54], ⟨areaIndex (3,1,8), true, (85899/250000)⟩⟩, ⟨.polynomial 46, [337, 335, 27], ⟨areaIndex (3,1,9), true, (343597/1000000)⟩⟩, ⟨.polynomial 48, [333, 31, 19], ⟨areaIndex (4,5,6), true, (298391/1000000)⟩⟩, ⟨.polynomial 49, [331, 327, 23], ⟨areaIndex (4,1,9), true, (18193/50000)⟩⟩, ⟨.polynomial 50, [33, 328, 23], ⟨areaIndex (4,6,9), true, (34897/100000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (4,6,9), true, (34897/100000)⟩, ⟨areaIndex (4,1,9), true, (18193/50000)⟩, ⟨areaIndex (4,5,6), true, (298391/1000000)⟩, ⟨areaIndex (3,1,9), true, (343597/1000000)⟩, ⟨areaIndex (3,1,8), true, (85899/250000)⟩, ⟨areaIndex (3,1,7), true, (95689/250000)⟩, ⟨areaIndex (3,4,9), true, (51369/125000)⟩, ⟨areaIndex (3,4,1), true, (7207/15625)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 70, [382, 61, 16, 367, 320], ⟨areaIndex (0,1,8), true, (51619/500000)⟩⟩, ⟨.polynomial 2, [301, 49, 362, 13, 315], ⟨areaIndex (2,3,5), true, (165283/1000000)⟩⟩, ⟨.polynomial 51, [10, 6, 347, 345, 43], ⟨areaIndex (3,5,8), true, (111291/500000)⟩⟩, ⟨.polynomial 71, [348, 6, 9, 7, 44], ⟨areaIndex (3,8,9), true, (253239/1000000)⟩⟩, ⟨.polynomial 52, [19, 334, 377, 349, 307], ⟨areaIndex (0,4,8), true, (116117/1000000)⟩⟩, ⟨.polynomial 9, [16, 334, 362, 338, 309], ⟨areaIndex (2,4,7), true, (183101/1000000)⟩⟩, ⟨.polynomial 10, [13, 336, 351, 339, 309], ⟨areaIndex (4,1,8), true, (67607/500000)⟩⟩, ⟨.polynomial 11, [14, 336, 13, 340, 311], ⟨areaIndex (3,4,7), true, (70463/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,4,7), true, (70463/500000)⟩, ⟨areaIndex (4,1,8), true, (67607/500000)⟩, ⟨areaIndex (2,4,7), true, (183101/1000000)⟩, ⟨areaIndex (0,4,8), true, (116117/1000000)⟩, ⟨areaIndex (3,8,9), true, (253239/1000000)⟩, ⟨areaIndex (3,5,8), true, (111291/500000)⟩, ⟨areaIndex (2,3,5), true, (165283/1000000)⟩, ⟨areaIndex (0,1,8), true, (51619/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 14, [390, 9, 375, 19, 319], ⟨areaIndex (0,4,1), true, (133551/1000000)⟩⟩, ⟨.polynomial 53, [13, 10, 12, 2, 50], ⟨areaIndex (1,8,9), true, (250787/1000000)⟩⟩, ⟨.polynomial 54, [366, 10, 359, 12, 45], ⟨areaIndex (5,6,9), true, (75961/500000)⟩⟩, ⟨.polynomial 79, [16, 341, 28, 344, 314], ⟨areaIndex (1,7,8), true, (131847/1000000)⟩⟩, ⟨.polynomial 18, [370, 74, 307, 35, 369, 378, 322], ⟨areaIndex (0,4,6), true, (53443/500000)⟩⟩, ⟨.polynomial 19, [21, 43, 55, 391, 356, 0, 54], ⟨areaIndex (0,5,6), true, (156957/1000000)⟩⟩, ⟨.polynomial 55, [15, 392, 17, 1, 20, 44, 55], ⟨areaIndex (0,6,9), true, (16159/100000)⟩⟩, ⟨.polynomial 56, [16, 28, 18, 10, 21, 14, 56], ⟨areaIndex (0,8,9), true, (149457/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,8,9), true, (149457/500000)⟩, ⟨areaIndex (0,6,9), true, (16159/100000)⟩, ⟨areaIndex (0,5,6), true, (156957/1000000)⟩, ⟨areaIndex (0,4,6), true, (53443/500000)⟩, ⟨areaIndex (1,7,8), true, (131847/1000000)⟩, ⟨areaIndex (5,6,9), true, (75961/500000)⟩, ⟨areaIndex (1,8,9), true, (250787/1000000)⟩, ⟨areaIndex (0,4,1), true, (133551/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 57, [9, 14, 20, 28, 361, 26, 57], ⟨areaIndex (2,5,8), true, (70147/250000)⟩⟩, ⟨.polynomial 72, [47, 36, 383, 26, 16, 44, 46], ⟨areaIndex (1,6,8), true, (103077/1000000)⟩⟩, ⟨.polynomial 59, [30, 359, 20, 288, 374, 25, 58], ⟨areaIndex (2,4,6), true, (81799/500000)⟩⟩, ⟨.polynomial 60, [375, 23, 72, 289, 2, 360, 59], ⟨areaIndex (2,6,8), true, (58339/500000)⟩⟩, ⟨.polynomial 22, [354, 263, 68, 12, 377, 362, 336], ⟨areaIndex (3,7,9), true, (44979/250000)⟩⟩, ⟨.polynomial 61, [364, 350, 26, 355, 363, 22, 328], ⟨areaIndex (5,1,7), true, (65421/500000)⟩⟩, ⟨.polynomial 62, [322, 11, 28, 378, 383, 24, 336], ⟨areaIndex (3,5,6), true, (489/3125)⟩⟩, ⟨.polynomial 63, [16, 0, 27, 25, 368, 62, 64], ⟨areaIndex (5,6,8), true, (205053/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (5,6,8), true, (205053/1000000)⟩, ⟨areaIndex (3,5,6), true, (489/3125)⟩, ⟨areaIndex (5,1,7), true, (65421/500000)⟩, ⟨areaIndex (3,7,9), true, (44979/250000)⟩, ⟨areaIndex (2,6,8), true, (58339/500000)⟩, ⟨areaIndex (2,4,6), true, (81799/500000)⟩, ⟨areaIndex (1,6,8), true, (103077/1000000)⟩, ⟨areaIndex (2,5,8), true, (70147/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 73, [17, 363, 28, 24, 369, 55, 65], ⟨areaIndex (6,8,9), true, (43037/200000)⟩⟩, ⟨.polynomial 64, [48, 12, 6], ⟨areaIndex (0,2,4), true, (405497/1000000)⟩⟩, ⟨.polynomial 24, [404, 13, 64], ⟨areaIndex (0,3,4), true, (5993/15625)⟩⟩, ⟨.polynomial 74, [8, 381, 60], ⟨areaIndex (2,4,1), true, (22059/50000)⟩⟩, ⟨.polynomial 27, [384, 377, 17], ⟨areaIndex (2,5,9), true, (168961/500000)⟩⟩, ⟨.polynomial 65, [383, 9, 11], ⟨areaIndex (2,1,8), true, (62551/200000)⟩⟩, ⟨.polynomial 75, [10, 379, 5], ⟨areaIndex (2,8,9), true, (424863/1000000)⟩⟩, ⟨.polynomial 28, [23, 373, 367], ⟨areaIndex (3,4,5), true, (163463/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,4,5), true, (163463/500000)⟩, ⟨areaIndex (2,8,9), true, (424863/1000000)⟩, ⟨areaIndex (2,1,8), true, (62551/200000)⟩, ⟨areaIndex (2,5,9), true, (168961/500000)⟩, ⟨areaIndex (2,4,1), true, (22059/50000)⟩, ⟨areaIndex (0,3,4), true, (5993/15625)⟩, ⟨areaIndex (0,2,4), true, (405497/1000000)⟩, ⟨areaIndex (6,8,9), true, (43037/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 29, [24, 11, 361], ⟨areaIndex (3,4,9), true, (206921/500000)⟩⟩, ⟨.polynomial 76, [374, 69, 15], ⟨areaIndex (3,1,8), true, (172773/500000)⟩⟩, ⟨.polynomial 30, [370, 367, 12], ⟨areaIndex (4,5,1), true, (158421/500000)⟩⟩, ⟨.polynomial 34, [0], ⟨areaIndex (3,4,1), false, (341579/500000)⟩⟩, ⟨.polynomial 35, [4], ⟨areaIndex (3,5,1), false, (336537/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [360, 18, 24, 60, 408, 47, 2], ⟨areaIndex (5,1,6), true, (178729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [360, 394, 24, 61, 11, 338, 6], ⟨areaIndex (3,4,6), true, (184789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [361, 395, 25, 62, 53, 282, 381], ⟨areaIndex (3,6,7), true, (134729/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,6,7), true, (134729/1000000)⟩, ⟨areaIndex (3,4,6), true, (184789/1000000)⟩, ⟨areaIndex (5,1,6), true, (178729/1000000)⟩, ⟨areaIndex (3,5,1), false, (336537/500000)⟩, ⟨areaIndex (3,4,1), false, (341579/500000)⟩, ⟨areaIndex (4,5,1), true, (158421/500000)⟩, ⟨areaIndex (3,1,8), true, (172773/500000)⟩, ⟨areaIndex (3,4,9), true, (206921/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [362, 396, 26, 63, 53, 402, 37], ⟨areaIndex (3,6,8), true, (37759/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [362, 21, 407, 64, 364, 399], ⟨areaIndex (2,4,6), false, (394847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [363, 22, 408, 65, 415, 36, 372], ⟨areaIndex (4,6,7), true, (53779/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [361, 2, 409, 421, 34, 50, 36], ⟨areaIndex (4,1,6), true, (186767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [362, 3, 410, 422, 72, 49, 32], ⟨areaIndex (1,6,7), true, (156959/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [363, 4, 411, 423, 412, 48, 35], ⟨areaIndex (1,6,9), true, (19873/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [360, 46, 395, 27, 428, 37, 413], ⟨areaIndex (0,1,6), true, (48651/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [361, 376, 73, 41, 370, 367], ⟨areaIndex (0,2,7), false, (147973/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,2,7), false, (147973/250000)⟩, ⟨areaIndex (0,1,6), true, (48651/500000)⟩, ⟨areaIndex (1,6,9), true, (19873/125000)⟩, ⟨areaIndex (1,6,7), true, (156959/1000000)⟩, ⟨areaIndex (4,1,6), true, (186767/1000000)⟩, ⟨areaIndex (4,6,7), true, (53779/500000)⟩, ⟨areaIndex (2,4,6), false, (394847/1000000)⟩, ⟨areaIndex (3,6,8), true, (37759/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [362, 377, 74, 42, 430, 39, 415], ⟨areaIndex (0,1,7), true, (54851/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [358, 385, 391, 41, 413, 30, 405], ⟨areaIndex (2,6,7), true, (4183/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [359, 386, 392, 42, 411, 407, 21], ⟨areaIndex (2,7,9), true, (361683/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [360, 387, 393, 43, 54, 52, 378], ⟨areaIndex (1,7,9), true, (89249/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [361, 388, 394, 44, 391, 52, 41], ⟨areaIndex (6,7,9), true, (18701/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 9, 394, 14, 437, 27, 435], ⟨areaIndex (0,2,6), true, (6777/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [360, 8, 393, 395, 396, 32, 380], ⟨areaIndex (5,6,7), true, (981/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [359, 3, 384, 388, 42, 8, 40], ⟨areaIndex (0,6,7), true, (110661/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,6,7), true, (110661/1000000)⟩, ⟨areaIndex (5,6,7), true, (981/10000)⟩, ⟨areaIndex (0,2,6), true, (6777/50000)⟩, ⟨areaIndex (6,7,9), true, (18701/125000)⟩, ⟨areaIndex (1,7,9), true, (89249/500000)⟩, ⟨areaIndex (2,7,9), true, (361683/1000000)⟩, ⟨areaIndex (2,6,7), true, (4183/40000)⟩, ⟨areaIndex (0,1,7), true, (54851/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [360, 4, 385, 389, 28, 413], ⟨areaIndex (2,4,7), true, (183417/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [361, 5, 386, 390, 415, 27, 26], ⟨areaIndex (2,7,8), true, (11383/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [362, 6, 387, 391, 65, 25], ⟨areaIndex (3,4,7), true, (141393/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [363, 7, 388, 392, 404, 25, 55], ⟨areaIndex (3,7,8), true, (9981/62500)⟩⟩, ⟨.polynomial 67, [6, 426, 40], ⟨areaIndex (0,2,8), true, (172609/500000)⟩⟩, ⟨.polynomial 38, [439, 48, 22], ⟨areaIndex (0,3,4), true, (15387/40000)⟩⟩, ⟨.polynomial 39, [440, 6, 22], ⟨areaIndex (0,3,7), true, (33839/100000)⟩⟩, ⟨.polynomial 40, [441, 429, 22], ⟨areaIndex (0,3,8), true, (84259/250000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,3,8), true, (84259/250000)⟩, ⟨areaIndex (0,3,7), true, (33839/100000)⟩, ⟨areaIndex (0,3,4), true, (15387/40000)⟩, ⟨areaIndex (0,2,8), true, (172609/500000)⟩, ⟨areaIndex (3,7,8), true, (9981/62500)⟩, ⟨areaIndex (3,4,7), true, (141393/1000000)⟩, ⟨areaIndex (2,7,8), true, (11383/62500)⟩, ⟨areaIndex (2,4,7), true, (183417/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 77, [7, 344, 400], ⟨areaIndex (2,4,5), true, (197907/500000)⟩⟩, ⟨.polynomial 78, [46, 419, 21], ⟨areaIndex (2,4,1), true, (88673/200000)⟩⟩, ⟨.polynomial 41, [422, 420, 28], ⟨areaIndex (2,5,1), true, (364729/1000000)⟩⟩, ⟨.polynomial 68, [421, 17, 22], ⟨areaIndex (2,1,7), true, (177267/500000)⟩⟩, ⟨.polynomial 0, [9, 410, 404], ⟨areaIndex (3,4,5), true, (327393/1000000)⟩⟩, ⟨.polynomial 69, [30, 410, 25], ⟨areaIndex (3,4,1), true, (116139/250000)⟩⟩, ⟨.polynomial 43, [11, 49, 399], ⟨areaIndex (3,4,9), true, (414309/1000000)⟩⟩, ⟨.polynomial 44, [412, 31, 26], ⟨areaIndex (3,1,7), true, (24043/62500)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,1,7), true, (24043/62500)⟩, ⟨areaIndex (3,4,9), true, (414309/1000000)⟩, ⟨areaIndex (3,4,1), true, (116139/250000)⟩, ⟨areaIndex (3,4,5), true, (327393/1000000)⟩, ⟨areaIndex (2,1,7), true, (177267/500000)⟩, ⟨areaIndex (2,5,1), true, (364729/1000000)⟩, ⟨areaIndex (2,4,1), true, (88673/200000)⟩, ⟨areaIndex (2,4,5), true, (197907/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [413, 31, 54], ⟨areaIndex (3,1,8), true, (347113/1000000)⟩⟩, ⟨.polynomial 46, [414, 412, 27], ⟨areaIndex (3,1,9), true, (43123/125000)⟩⟩, ⟨.polynomial 48, [410, 31, 19], ⟨areaIndex (4,5,6), true, (149329/500000)⟩⟩, ⟨.polynomial 49, [408, 404, 23], ⟨areaIndex (4,1,9), true, (182249/500000)⟩⟩, ⟨.polynomial 50, [33, 405, 23], ⟨areaIndex (4,6,9), true, (175083/500000)⟩⟩, ⟨.polynomial 70, [459, 61, 16, 444, 397], ⟨areaIndex (0,1,8), true, (104943/1000000)⟩⟩, ⟨.polynomial 2, [378, 49, 439, 13, 392], ⟨areaIndex (2,3,5), true, (33159/200000)⟩⟩, ⟨.polynomial 51, [10, 6, 424, 422, 43], ⟨areaIndex (3,5,8), true, (45053/200000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (3,5,8), true, (45053/200000)⟩, ⟨areaIndex (2,3,5), true, (33159/200000)⟩, ⟨areaIndex (0,1,8), true, (104943/1000000)⟩, ⟨areaIndex (4,6,9), true, (175083/500000)⟩, ⟨areaIndex (4,1,9), true, (182249/500000)⟩, ⟨areaIndex (4,5,6), true, (149329/500000)⟩, ⟨areaIndex (3,1,9), true, (43123/125000)⟩, ⟨areaIndex (3,1,8), true, (347113/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 71, [425, 6, 9, 7, 44], ⟨areaIndex (3,8,9), true, (128737/500000)⟩⟩, ⟨.polynomial 52, [19, 411, 454, 426, 384], ⟨areaIndex (0,4,8), true, (116533/1000000)⟩⟩, ⟨.polynomial 9, [16, 411, 439, 415, 386], ⟨areaIndex (2,4,7), true, (18377/100000)⟩⟩, ⟨.polynomial 10, [13, 413, 428, 416, 386], ⟨areaIndex (4,1,8), true, (136021/1000000)⟩⟩, ⟨.polynomial 11, [14, 413, 13, 417, 388], ⟨areaIndex (3,4,7), true, (142003/1000000)⟩⟩, ⟨.polynomial 14, [467, 9, 452, 19, 396], ⟨areaIndex (0,4,1), true, (67173/500000)⟩⟩, ⟨.polynomial 53, [13, 10, 12, 2, 50], ⟨areaIndex (1,8,9), true, (25389/100000)⟩⟩, ⟨.polynomial 54, [443, 10, 436, 12, 45], ⟨areaIndex (5,6,9), true, (7641/50000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (5,6,9), true, (7641/50000)⟩, ⟨areaIndex (1,8,9), true, (25389/100000)⟩, ⟨areaIndex (0,4,1), true, (67173/500000)⟩, ⟨areaIndex (3,4,7), true, (142003/1000000)⟩, ⟨areaIndex (4,1,8), true, (136021/1000000)⟩, ⟨areaIndex (2,4,7), true, (18377/100000)⟩, ⟨areaIndex (0,4,8), true, (116533/1000000)⟩, ⟨areaIndex (3,8,9), true, (128737/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 79, [16, 418, 28, 421, 391], ⟨areaIndex (1,7,8), true, (132807/1000000)⟩⟩, ⟨.polynomial 18, [447, 74, 384, 35, 446, 455, 399], ⟨areaIndex (0,4,6), true, (6699/62500)⟩⟩, ⟨.polynomial 19, [21, 43, 55, 468, 433, 0, 54], ⟨areaIndex (0,5,6), true, (31533/200000)⟩⟩, ⟨.polynomial 55, [15, 469, 17, 1, 20, 44, 55], ⟨areaIndex (0,6,9), true, (40689/250000)⟩⟩, ⟨.polynomial 56, [16, 28, 18, 10, 21, 14, 56], ⟨areaIndex (0,8,9), true, (75579/250000)⟩⟩, ⟨.polynomial 57, [9, 14, 20, 28, 438, 26, 57], ⟨areaIndex (2,5,8), true, (11351/40000)⟩⟩, ⟨.polynomial 72, [47, 36, 460, 26, 16, 44, 46], ⟨areaIndex (1,6,8), true, (104187/1000000)⟩⟩, ⟨.polynomial 59, [30, 436, 20, 365, 451, 25, 58], ⟨areaIndex (2,4,6), true, (10293/62500)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,4,6), true, (10293/62500)⟩, ⟨areaIndex (1,6,8), true, (104187/1000000)⟩, ⟨areaIndex (2,5,8), true, (11351/40000)⟩, ⟨areaIndex (0,8,9), true, (75579/250000)⟩, ⟨areaIndex (0,6,9), true, (40689/250000)⟩, ⟨areaIndex (0,5,6), true, (31533/200000)⟩, ⟨areaIndex (0,4,6), true, (6699/62500)⟩, ⟨areaIndex (1,7,8), true, (132807/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 60, [452, 23, 72, 366, 2, 437, 59], ⟨areaIndex (2,6,8), true, (59311/500000)⟩⟩, ⟨.polynomial 22, [431, 340, 68, 12, 454, 439, 413], ⟨areaIndex (3,7,9), true, (90413/500000)⟩⟩, ⟨.polynomial 61, [441, 427, 26, 432, 440, 22, 405], ⟨areaIndex (5,1,7), true, (131127/1000000)⟩⟩, ⟨.polynomial 62, [399, 11, 28, 455, 460, 24, 413], ⟨areaIndex (3,5,6), true, (157027/1000000)⟩⟩, ⟨.polynomial 63, [16, 0, 27, 25, 445, 62, 64], ⟨areaIndex (5,6,8), true, (12959/62500)⟩⟩, ⟨.polynomial 73, [17, 440, 28, 24, 446, 55, 65], ⟨areaIndex (6,8,9), true, (218079/1000000)⟩⟩, ⟨.polynomial 64, [48, 12, 6], ⟨areaIndex (0,2,4), true, (101853/250000)⟩⟩, ⟨.polynomial 24, [481, 13, 64], ⟨areaIndex (0,3,4), true, (384973/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,3,4), true, (384973/1000000)⟩, ⟨areaIndex (0,2,4), true, (101853/250000)⟩, ⟨areaIndex (6,8,9), true, (218079/1000000)⟩, ⟨areaIndex (5,6,8), true, (12959/62500)⟩, ⟨areaIndex (3,5,6), true, (157027/1000000)⟩, ⟨areaIndex (5,1,7), true, (131127/1000000)⟩, ⟨areaIndex (3,7,9), true, (90413/500000)⟩, ⟨areaIndex (2,6,8), true, (59311/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 74, [8, 458, 60], ⟨areaIndex (2,4,1), true, (88891/200000)⟩⟩, ⟨.polynomial 27, [461, 454, 17], ⟨areaIndex (2,5,9), true, (16941/50000)⟩⟩, ⟨.polynomial 65, [460, 9, 11], ⟨areaIndex (2,1,8), true, (315809/1000000)⟩⟩, ⟨.polynomial 75, [10, 456, 5], ⟨areaIndex (2,8,9), true, (429701/1000000)⟩⟩, ⟨.polynomial 28, [23, 450, 444], ⟨areaIndex (3,4,5), true, (328003/1000000)⟩⟩, ⟨.polynomial 29, [24, 11, 438], ⟨areaIndex (3,4,9), true, (415829/1000000)⟩⟩, ⟨.polynomial 76, [451, 69, 15], ⟨areaIndex (3,1,8), true, (348223/1000000)⟩⟩, ⟨.polynomial 30, [447, 444, 12], ⟨areaIndex (4,5,1), true, (317127/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (4,5,1), true, (317127/1000000)⟩, ⟨areaIndex (3,1,8), true, (348223/1000000)⟩, ⟨areaIndex (3,4,9), true, (415829/1000000)⟩, ⟨areaIndex (3,4,5), true, (328003/1000000)⟩, ⟨areaIndex (2,8,9), true, (429701/1000000)⟩, ⟨areaIndex (2,1,8), true, (315809/1000000)⟩, ⟨areaIndex (2,5,9), true, (16941/50000)⟩, ⟨areaIndex (2,4,1), true, (88891/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 34, [0], ⟨areaIndex (3,4,1), false, (682873/1000000)⟩⟩, ⟨.polynomial 35, [4], ⟨areaIndex (3,5,1), false, (671997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [437, 18, 24, 60, 485, 47, 2], ⟨areaIndex (5,1,6), true, (44809/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [437, 471, 24, 61, 11, 415, 6], ⟨areaIndex (3,4,6), true, (185363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [438, 472, 25, 62, 53, 359, 458], ⟨areaIndex (3,6,7), true, (67451/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [439, 473, 26, 63, 53, 479, 37], ⟨areaIndex (3,6,8), true, (151873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [439, 21, 484, 64, 441, 476], ⟨areaIndex (2,4,6), false, (39413/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [440, 22, 485, 65, 492, 36, 449], ⟨areaIndex (4,6,7), true, (53833/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (4,6,7), true, (53833/500000)⟩, ⟨areaIndex (2,4,6), false, (39413/100000)⟩, ⟨areaIndex (3,6,8), true, (151873/1000000)⟩, ⟨areaIndex (3,6,7), true, (67451/500000)⟩, ⟨areaIndex (3,4,6), true, (185363/1000000)⟩, ⟨areaIndex (5,1,6), true, (44809/250000)⟩, ⟨areaIndex (3,5,1), false, (671997/1000000)⟩, ⟨areaIndex (3,4,1), false, (682873/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [438, 2, 486, 498, 34, 50, 36], ⟨areaIndex (4,1,6), true, (18797/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [439, 3, 487, 499, 72, 49, 32], ⟨areaIndex (1,6,7), true, (78933/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [440, 4, 488, 500, 489, 48, 35], ⟨areaIndex (1,6,9), true, (15971/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [437, 46, 472, 27, 505, 37, 490], ⟨areaIndex (0,1,6), true, (48693/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [438, 453, 73, 41, 447, 444], ⟨areaIndex (0,2,7), false, (591801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [439, 454, 74, 42, 507, 39, 492], ⟨areaIndex (0,1,7), true, (110061/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [435, 462, 468, 41, 490, 30, 482], ⟨areaIndex (2,6,7), true, (104753/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [436, 463, 469, 42, 488, 484, 21], ⟨areaIndex (2,7,9), true, (362019/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,7,9), true, (362019/1000000)⟩, ⟨areaIndex (2,6,7), true, (104753/1000000)⟩, ⟨areaIndex (0,1,7), true, (110061/1000000)⟩, ⟨areaIndex (0,2,7), false, (591801/1000000)⟩, ⟨areaIndex (0,1,6), true, (48693/500000)⟩, ⟨areaIndex (1,6,9), true, (15971/100000)⟩, ⟨areaIndex (1,6,7), true, (78933/500000)⟩, ⟨areaIndex (4,1,6), true, (18797/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [437, 464, 470, 43, 54, 52, 455], ⟨areaIndex (1,7,9), true, (17883/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [438, 465, 471, 44, 468, 52, 41], ⟨areaIndex (6,7,9), true, (150141/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 9, 471, 14, 514, 27, 512], ⟨areaIndex (0,2,6), true, (135819/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [437, 8, 470, 472, 473, 32, 457], ⟨areaIndex (5,6,7), true, (49069/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [436, 3, 461, 465, 42, 8, 40], ⟨areaIndex (0,6,7), true, (6937/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [437, 4, 462, 466, 28, 490], ⟨areaIndex (2,4,7), true, (91973/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [438, 5, 463, 467, 492, 27, 26], ⟨areaIndex (2,7,8), true, (183403/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [439, 6, 464, 468, 65, 25], ⟨areaIndex (3,4,7), true, (17781/125000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (3,4,7), true, (17781/125000)⟩, ⟨areaIndex (2,7,8), true, (183403/1000000)⟩, ⟨areaIndex (2,4,7), true, (91973/500000)⟩, ⟨areaIndex (0,6,7), true, (6937/62500)⟩, ⟨areaIndex (5,6,7), true, (49069/500000)⟩, ⟨areaIndex (0,2,6), true, (135819/1000000)⟩, ⟨areaIndex (6,7,9), true, (150141/1000000)⟩, ⟨areaIndex (1,7,9), true, (17883/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [440, 7, 465, 469, 481, 25, 55], ⟨areaIndex (3,7,8), true, (40203/250000)⟩⟩, ⟨.polynomial 67, [6, 503, 40], ⟨areaIndex (0,2,8), true, (347441/1000000)⟩⟩, ⟨.polynomial 38, [516, 48, 22], ⟨areaIndex (0,3,4), true, (385547/1000000)⟩⟩, ⟨.polynomial 39, [517, 6, 22], ⟨areaIndex (0,3,7), true, (169447/500000)⟩⟩, ⟨.polynomial 40, [518, 506, 22], ⟨areaIndex (0,3,8), true, (337873/1000000)⟩⟩, ⟨.polynomial 77, [7, 421, 477], ⟨areaIndex (2,4,5), true, (396343/1000000)⟩⟩, ⟨.polynomial 78, [46, 496, 21], ⟨areaIndex (2,4,1), true, (222829/500000)⟩⟩, ⟨.polynomial 41, [499, 497, 28], ⟨areaIndex (2,5,1), true, (91309/250000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,5,1), true, (91309/250000)⟩, ⟨areaIndex (2,4,1), true, (222829/500000)⟩, ⟨areaIndex (2,4,5), true, (396343/1000000)⟩, ⟨areaIndex (0,3,8), true, (337873/1000000)⟩, ⟨areaIndex (0,3,7), true, (169447/500000)⟩, ⟨areaIndex (0,3,4), true, (385547/1000000)⟩, ⟨areaIndex (0,2,8), true, (347441/1000000)⟩, ⟨areaIndex (3,7,8), true, (40203/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 68, [498, 17, 22], ⟨areaIndex (2,1,7), true, (355619/1000000)⟩⟩, ⟨.polynomial 0, [9, 487, 481], ⟨areaIndex (3,4,5), true, (41031/125000)⟩⟩, ⟨.polynomial 69, [30, 487, 25], ⟨areaIndex (3,4,1), true, (466333/1000000)⟩⟩, ⟨.polynomial 43, [11, 49, 476], ⟨areaIndex (3,4,9), true, (208037/500000)⟩⟩, ⟨.polynomial 44, [489, 31, 26], ⟨areaIndex (3,1,7), true, (48221/125000)⟩⟩, ⟨.polynomial 45, [490, 31, 54], ⟨areaIndex (3,1,8), true, (17453/50000)⟩⟩, ⟨.polynomial 46, [491, 489, 27], ⟨areaIndex (3,1,9), true, (34571/100000)⟩⟩, ⟨.polynomial 48, [487, 31, 19], ⟨areaIndex (4,5,6), true, (74701/250000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (4,5,6), true, (74701/250000)⟩, ⟨areaIndex (3,1,9), true, (34571/100000)⟩, ⟨areaIndex (3,1,8), true, (17453/50000)⟩, ⟨areaIndex (3,1,7), true, (48221/125000)⟩, ⟨areaIndex (3,4,9), true, (208037/500000)⟩, ⟨areaIndex (3,4,1), true, (466333/1000000)⟩, ⟨areaIndex (3,4,5), true, (41031/125000)⟩, ⟨areaIndex (2,1,7), true, (355619/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 49, [485, 481, 23], ⟨areaIndex (4,1,9), true, (36483/100000)⟩⟩, ⟨.polynomial 50, [33, 482, 23], ⟨areaIndex (4,6,9), true, (350807/1000000)⟩⟩, ⟨.polynomial 70, [536, 61, 16, 521, 474], ⟨areaIndex (0,1,8), true, (105859/1000000)⟩⟩, ⟨.polynomial 2, [455, 49, 516, 13, 469], ⟨areaIndex (2,3,5), true, (166069/1000000)⟩⟩, ⟨.polynomial 51, [10, 6, 501, 499, 43], ⟨areaIndex (3,5,8), true, (226729/1000000)⟩⟩, ⟨.polynomial 71, [502, 6, 9, 7, 44], ⟨areaIndex (3,8,9), true, (259763/1000000)⟩⟩, ⟨.polynomial 52, [19, 488, 531, 503, 461], ⟨areaIndex (0,4,8), true, (58373/500000)⟩⟩, ⟨.polynomial 9, [16, 488, 516, 492, 463], ⟨areaIndex (2,4,7), true, (9207/50000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,4,7), true, (9207/50000)⟩, ⟨areaIndex (0,4,8), true, (58373/500000)⟩, ⟨areaIndex (3,8,9), true, (259763/1000000)⟩, ⟨areaIndex (3,5,8), true, (226729/1000000)⟩, ⟨areaIndex (2,3,5), true, (166069/1000000)⟩, ⟨areaIndex (0,1,8), true, (105859/1000000)⟩, ⟨areaIndex (4,6,9), true, (350807/1000000)⟩, ⟨areaIndex (4,1,9), true, (36483/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 10, [13, 490, 505, 493, 463], ⟨areaIndex (4,1,8), true, (68227/500000)⟩⟩, ⟨.polynomial 11, [14, 490, 13, 494, 465], ⟨areaIndex (3,4,7), true, (5703/40000)⟩⟩, ⟨.polynomial 14, [544, 9, 529, 19, 473], ⟨areaIndex (0,4,1), true, (134783/1000000)⟩⟩, ⟨.polynomial 53, [13, 10, 12, 2, 50], ⟨areaIndex (1,8,9), true, (15973/62500)⟩⟩, ⟨.polynomial 54, [520, 10, 513, 12, 45], ⟨areaIndex (5,6,9), true, (38321/250000)⟩⟩, ⟨.polynomial 79, [16, 495, 28, 498, 468], ⟨areaIndex (1,7,8), true, (133343/1000000)⟩⟩, ⟨.polynomial 18, [524, 74, 461, 35, 523, 532, 476], ⟨areaIndex (0,4,6), true, (53671/500000)⟩⟩, ⟨.polynomial 19, [21, 43, 55, 545, 510, 0, 54], ⟨areaIndex (0,5,6), true, (9877/62500)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,5,6), true, (9877/62500)⟩, ⟨areaIndex (0,4,6), true, (53671/500000)⟩, ⟨areaIndex (1,7,8), true, (133343/1000000)⟩, ⟨areaIndex (5,6,9), true, (38321/250000)⟩, ⟨areaIndex (1,8,9), true, (15973/62500)⟩, ⟨areaIndex (0,4,1), true, (134783/1000000)⟩, ⟨areaIndex (3,4,7), true, (5703/40000)⟩, ⟨areaIndex (4,1,8), true, (68227/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 55, [15, 546, 17, 1, 20, 44, 55], ⟨areaIndex (0,6,9), true, (32673/200000)⟩⟩, ⟨.polynomial 56, [16, 28, 18, 10, 21, 14, 56], ⟨areaIndex (0,8,9), true, (152057/500000)⟩⟩, ⟨.polynomial 57, [9, 14, 20, 28, 515, 26, 57], ⟨areaIndex (2,5,8), true, (285521/1000000)⟩⟩, ⟨.polynomial 72, [47, 36, 537, 26, 16, 44, 46], ⟨areaIndex (1,6,8), true, (52401/500000)⟩⟩, ⟨.polynomial 59, [30, 513, 20, 442, 528, 25, 58], ⟨areaIndex (2,4,6), true, (82647/500000)⟩⟩, ⟨.polynomial 60, [529, 23, 72, 443, 2, 514, 59], ⟨areaIndex (2,6,8), true, (29919/250000)⟩⟩, ⟨.polynomial 22, [508, 417, 68, 12, 531, 516, 490], ⟨areaIndex (3,7,9), true, (45323/250000)⟩⟩, ⟨.polynomial 61, [518, 504, 26, 509, 517, 22, 482], ⟨areaIndex (5,1,7), true, (32821/250000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (5,1,7), true, (32821/250000)⟩, ⟨areaIndex (3,7,9), true, (45323/250000)⟩, ⟨areaIndex (2,6,8), true, (29919/250000)⟩, ⟨areaIndex (2,4,6), true, (82647/500000)⟩, ⟨areaIndex (1,6,8), true, (52401/500000)⟩, ⟨areaIndex (2,5,8), true, (285521/1000000)⟩, ⟨areaIndex (0,8,9), true, (152057/500000)⟩, ⟨areaIndex (0,6,9), true, (32673/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 62, [476, 11, 28, 532, 537, 24, 490], ⟨areaIndex (3,5,6), true, (31463/200000)⟩⟩, ⟨.polynomial 63, [16, 0, 27, 25, 522, 62, 64], ⟨areaIndex (5,6,8), true, (208583/1000000)⟩⟩, ⟨.polynomial 73, [17, 517, 28, 24, 523, 55, 65], ⟨areaIndex (6,8,9), true, (109827/500000)⟩⟩, ⟨.polynomial 64, [48, 12, 6], ⟨areaIndex (0,2,4), true, (81691/200000)⟩⟩, ⟨.polynomial 24, [558, 13, 64], ⟨areaIndex (0,3,4), true, (77141/200000)⟩⟩, ⟨.polynomial 74, [8, 535, 60], ⟨areaIndex (2,4,1), true, (55783/125000)⟩⟩, ⟨.polynomial 27, [538, 531, 17], ⟨areaIndex (2,5,9), true, (84821/250000)⟩⟩, ⟨.polynomial 65, [537, 9, 11], ⟨areaIndex (2,1,8), true, (158739/500000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,1,8), true, (158739/500000)⟩, ⟨areaIndex (2,5,9), true, (84821/250000)⟩, ⟨areaIndex (2,4,1), true, (55783/125000)⟩, ⟨areaIndex (0,3,4), true, (77141/200000)⟩, ⟨areaIndex (0,2,4), true, (81691/200000)⟩, ⟨areaIndex (6,8,9), true, (109827/500000)⟩, ⟨areaIndex (5,6,8), true, (208583/1000000)⟩, ⟨areaIndex (3,5,6), true, (31463/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 75, [10, 533, 5], ⟨areaIndex (2,8,9), true, (43233/100000)⟩⟩, ⟨.polynomial 28, [23, 527, 521], ⟨areaIndex (3,4,5), true, (13143/40000)⟩⟩, ⟨.polynomial 29, [24, 11, 515], ⟨areaIndex (3,4,9), true, (416867/1000000)⟩⟩, ⟨.polynomial 76, [528, 69, 15], ⟨areaIndex (3,1,8), true, (13987/40000)⟩⟩, ⟨.polynomial 30, [524, 521, 12], ⟨areaIndex (4,5,1), true, (79321/250000)⟩⟩, ⟨.polynomial 34, [0], ⟨areaIndex (3,4,1), false, (170679/250000)⟩⟩, ⟨.polynomial 35, [4], ⟨areaIndex (3,5,1), false, (26857/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [514, 18, 24, 60, 562, 47, 2], ⟨areaIndex (5,1,6), true, (179499/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (5,1,6), true, (179499/1000000)⟩, ⟨areaIndex (3,5,1), false, (26857/40000)⟩, ⟨areaIndex (3,4,1), false, (170679/250000)⟩, ⟨areaIndex (4,5,1), true, (79321/250000)⟩, ⟨areaIndex (3,1,8), true, (13987/40000)⟩, ⟨areaIndex (3,4,9), true, (416867/1000000)⟩, ⟨areaIndex (3,4,5), true, (13143/40000)⟩, ⟨areaIndex (2,8,9), true, (43233/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [514, 548, 24, 61, 11, 492, 6], ⟨areaIndex (3,4,6), true, (37133/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [515, 549, 25, 62, 53, 436, 535], ⟨areaIndex (3,6,7), true, (134991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [516, 550, 26, 63, 53, 556, 37], ⟨areaIndex (3,6,8), true, (152327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [516, 21, 561, 64, 518, 553], ⟨areaIndex (2,4,6), false, (63/160)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [517, 22, 562, 65, 569, 36, 526], ⟨areaIndex (4,6,7), true, (53863/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [515, 2, 563, 575, 34, 50, 36], ⟨areaIndex (4,1,6), true, (188623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [516, 3, 564, 576, 72, 49, 32], ⟨areaIndex (1,6,7), true, (15837/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [517, 4, 565, 577, 566, 48, 35], ⟨areaIndex (1,6,9), true, (80049/500000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (1,6,9), true, (80049/500000)⟩, ⟨areaIndex (1,6,7), true, (15837/100000)⟩, ⟨areaIndex (4,1,6), true, (188623/1000000)⟩, ⟨areaIndex (4,6,7), true, (53863/500000)⟩, ⟨areaIndex (2,4,6), false, (63/160)⟩, ⟨areaIndex (3,6,8), true, (152327/1000000)⟩, ⟨areaIndex (3,6,7), true, (134991/1000000)⟩, ⟨areaIndex (3,4,6), true, (37133/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [514, 46, 549, 27, 582, 37, 567], ⟨areaIndex (0,1,6), true, (97433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [515, 530, 73, 41, 524, 521], ⟨areaIndex (0,2,7), false, (591751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [516, 531, 74, 42, 584, 39, 569], ⟨areaIndex (0,1,7), true, (110257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [512, 539, 545, 41, 567, 30, 559], ⟨areaIndex (2,6,7), true, (104853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [513, 540, 546, 42, 565, 561, 21], ⟨areaIndex (2,7,9), true, (90549/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [514, 541, 547, 43, 54, 52, 532], ⟨areaIndex (1,7,9), true, (179003/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [515, 542, 548, 44, 545, 52, 41], ⟨areaIndex (6,7,9), true, (150423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 9, 548, 14, 591, 27, 589], ⟨areaIndex (0,2,6), true, (135971/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,2,6), true, (135971/1000000)⟩, ⟨areaIndex (6,7,9), true, (150423/1000000)⟩, ⟨areaIndex (1,7,9), true, (179003/1000000)⟩, ⟨areaIndex (2,7,9), true, (90549/250000)⟩, ⟨areaIndex (2,6,7), true, (104853/1000000)⟩, ⟨areaIndex (0,1,7), true, (110257/1000000)⟩, ⟨areaIndex (0,2,7), false, (591751/1000000)⟩, ⟨areaIndex (0,1,6), true, (97433/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [514, 8, 547, 549, 550, 32, 534], ⟨areaIndex (5,6,7), true, (1227/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [513, 3, 538, 542, 42, 8, 40], ⟨areaIndex (0,6,7), true, (111167/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [514, 4, 539, 543, 28, 567], ⟨areaIndex (2,4,7), true, (92119/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [515, 5, 540, 544, 569, 27, 26], ⟨areaIndex (2,7,8), true, (184097/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [516, 6, 541, 545, 65, 25], ⟨areaIndex (3,4,7), true, (142703/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [517, 7, 542, 546, 558, 25, 55], ⟨areaIndex (3,7,8), true, (161417/1000000)⟩⟩, ⟨.polynomial 67, [6, 580, 40], ⟨areaIndex (0,2,8), true, (348647/1000000)⟩⟩, ⟨.polynomial 38, [593, 48, 22], ⟨areaIndex (0,3,4), true, (386007/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (0,3,4), true, (386007/1000000)⟩, ⟨areaIndex (0,2,8), true, (348647/1000000)⟩, ⟨areaIndex (3,7,8), true, (161417/1000000)⟩, ⟨areaIndex (3,4,7), true, (142703/1000000)⟩, ⟨areaIndex (2,7,8), true, (184097/1000000)⟩, ⟨areaIndex (2,4,7), true, (92119/500000)⟩, ⟨areaIndex (0,6,7), true, (111167/1000000)⟩, ⟨areaIndex (5,6,7), true, (1227/12500)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 39, [594, 6, 22], ⟨areaIndex (0,3,7), true, (169579/500000)⟩⟩, ⟨.polynomial 40, [595, 583, 22], ⟨areaIndex (0,3,8), true, (338327/1000000)⟩⟩, ⟨.polynomial 77, [7, 498, 554], ⟨areaIndex (2,4,5), true, (79327/200000)⟩⟩, ⟨.polynomial 78, [46, 573, 21], ⟨areaIndex (2,4,1), true, (446917/1000000)⟩⟩, ⟨.polynomial 41, [576, 574, 28], ⟨areaIndex (2,5,1), true, (365499/1000000)⟩⟩, ⟨.polynomial 68, [575, 17, 22], ⟨areaIndex (2,1,7), true, (356223/1000000)⟩⟩, ⟨.polynomial 0, [9, 564, 558], ⟨areaIndex (3,4,5), true, (328703/1000000)⟩⟩, ⟨.polynomial 69, [30, 564, 25], ⟨areaIndex (3,4,1), true, (58411/125000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,4,1), true, (58411/125000)⟩, ⟨areaIndex (3,4,5), true, (328703/1000000)⟩, ⟨areaIndex (2,1,7), true, (356223/1000000)⟩, ⟨areaIndex (2,5,1), true, (365499/1000000)⟩, ⟨areaIndex (2,4,1), true, (446917/1000000)⟩, ⟨areaIndex (2,4,5), true, (79327/200000)⟩, ⟨areaIndex (0,3,8), true, (338327/1000000)⟩, ⟨areaIndex (0,3,7), true, (169579/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 43, [11, 49, 553], ⟨areaIndex (3,4,9), true, (83399/200000)⟩⟩, ⟨.polynomial 44, [566, 31, 26], ⟨areaIndex (3,1,7), true, (386361/1000000)⟩⟩, ⟨.polynomial 45, [567, 31, 54], ⟨areaIndex (3,1,8), true, (350129/1000000)⟩⟩, ⟨.polynomial 46, [568, 566, 27], ⟨areaIndex (3,1,9), true, (173049/500000)⟩⟩, ⟨.polynomial 48, [564, 31, 19], ⟨areaIndex (4,5,6), true, (149443/500000)⟩⟩, ⟨.polynomial 49, [562, 558, 23], ⟨areaIndex (4,1,9), true, (365003/1000000)⟩⟩, ⟨.polynomial 50, [33, 559, 23], ⟨areaIndex (4,6,9), true, (351149/1000000)⟩⟩, ⟨.polynomial 70, [613, 61, 16, 598, 551], ⟨areaIndex (0,1,8), true, (106349/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,1,8), true, (106349/1000000)⟩, ⟨areaIndex (4,6,9), true, (351149/1000000)⟩, ⟨areaIndex (4,1,9), true, (365003/1000000)⟩, ⟨areaIndex (4,5,6), true, (149443/500000)⟩, ⟨areaIndex (3,1,9), true, (173049/500000)⟩, ⟨areaIndex (3,1,8), true, (350129/1000000)⟩, ⟨areaIndex (3,1,7), true, (386361/1000000)⟩, ⟨areaIndex (3,4,9), true, (83399/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 2, [532, 49, 593, 13, 546], ⟨areaIndex (2,3,5), true, (166217/1000000)⟩⟩, ⟨.polynomial 51, [10, 6, 578, 576, 43], ⟨areaIndex (3,5,8), true, (227529/1000000)⟩⟩, ⟨.polynomial 52, [18, 564, 607, 579, 537], ⟨areaIndex (0,4,8), true, (58429/500000)⟩⟩, ⟨.polynomial 9, [15, 564, 592, 568, 539], ⟨areaIndex (2,4,7), true, (23043/125000)⟩⟩, ⟨.polynomial 10, [12, 566, 581, 569, 539], ⟨areaIndex (4,1,8), true, (136687/1000000)⟩⟩, ⟨.polynomial 11, [13, 566, 12, 570, 541], ⟨areaIndex (3,4,7), true, (71439/500000)⟩⟩, ⟨.polynomial 14, [620, 8, 605, 18, 549], ⟨areaIndex (0,4,1), true, (135021/1000000)⟩⟩, ⟨.polynomial 53, [12, 9, 11, 2, 49], ⟨areaIndex (1,8,9), true, (256483/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (1,8,9), true, (256483/1000000)⟩, ⟨areaIndex (0,4,1), true, (135021/1000000)⟩, ⟨areaIndex (3,4,7), true, (71439/500000)⟩, ⟨areaIndex (4,1,8), true, (136687/1000000)⟩, ⟨areaIndex (2,4,7), true, (23043/125000)⟩, ⟨areaIndex (0,4,8), true, (58429/500000)⟩, ⟨areaIndex (3,5,8), true, (227529/1000000)⟩, ⟨areaIndex (2,3,5), true, (166217/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 54, [596, 9, 589, 11, 44], ⟨areaIndex (5,6,9), true, (38383/250000)⟩⟩, ⟨.polynomial 79, [15, 571, 27, 574, 544], ⟨areaIndex (1,7,8), true, (26727/200000)⟩⟩, ⟨.polynomial 18, [600, 73, 537, 34, 599, 608, 552], ⟨areaIndex (0,4,6), true, (4297/40000)⟩⟩, ⟨.polynomial 19, [20, 42, 54, 621, 586, 0, 53], ⟨areaIndex (0,5,6), true, (15823/100000)⟩⟩, ⟨.polynomial 55, [14, 622, 16, 1, 19, 43, 54], ⟨areaIndex (0,6,9), true, (16369/100000)⟩⟩, ⟨.polynomial 56, [15, 27, 17, 10, 20, 13, 55], ⟨areaIndex (0,8,9), true, (152539/500000)⟩⟩, ⟨.polynomial 57, [9, 13, 19, 27, 591, 25, 56], ⟨areaIndex (2,5,8), true, (3581/12500)⟩⟩, ⟨.polynomial 72, [46, 35, 613, 25, 15, 43, 45], ⟨areaIndex (1,6,8), true, (5257/50000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (1,6,8), true, (5257/50000)⟩, ⟨areaIndex (2,5,8), true, (3581/12500)⟩, ⟨areaIndex (0,8,9), true, (152539/500000)⟩, ⟨areaIndex (0,6,9), true, (16369/100000)⟩, ⟨areaIndex (0,5,6), true, (15823/100000)⟩, ⟨areaIndex (0,4,6), true, (4297/40000)⟩, ⟨areaIndex (1,7,8), true, (26727/200000)⟩, ⟨areaIndex (5,6,9), true, (38383/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 59, [29, 589, 19, 518, 604, 24, 57], ⟨areaIndex (2,4,6), true, (8281/50000)⟩⟩, ⟨.polynomial 60, [605, 22, 71, 519, 2, 590, 58], ⟨areaIndex (2,6,8), true, (120249/1000000)⟩⟩, ⟨.polynomial 22, [584, 493, 67, 12, 607, 592, 566], ⟨areaIndex (3,7,9), true, (5673/31250)⟩⟩, ⟨.polynomial 61, [594, 580, 25, 585, 593, 21, 558], ⟨areaIndex (5,1,7), true, (131369/1000000)⟩⟩, ⟨.polynomial 62, [552, 11, 27, 608, 613, 23, 566], ⟨areaIndex (3,5,6), true, (39367/250000)⟩⟩, ⟨.polynomial 63, [16, 0, 26, 24, 598, 61, 63], ⟨areaIndex (5,6,8), true, (209261/1000000)⟩⟩, ⟨.polynomial 73, [17, 593, 27, 23, 599, 54, 64], ⟨areaIndex (6,8,9), true, (110257/500000)⟩⟩, ⟨.polynomial 64, [47, 12, 6], ⟨areaIndex (0,2,4), true, (51127/125000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,2,4), true, (51127/125000)⟩, ⟨areaIndex (6,8,9), true, (110257/500000)⟩, ⟨areaIndex (5,6,8), true, (209261/1000000)⟩, ⟨areaIndex (3,5,6), true, (39367/250000)⟩, ⟨areaIndex (5,1,7), true, (131369/1000000)⟩, ⟨areaIndex (3,7,9), true, (5673/31250)⟩, ⟨areaIndex (2,6,8), true, (120249/1000000)⟩, ⟨areaIndex (2,4,6), true, (8281/50000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 24, [634, 13, 63], ⟨areaIndex (0,3,4), true, (38609/100000)⟩⟩, ⟨.polynomial 74, [8, 611, 59], ⟨areaIndex (2,4,1), true, (447243/1000000)⟩⟩, ⟨.polynomial 27, [614, 607, 17], ⟨areaIndex (2,5,9), true, (84883/250000)⟩⟩, ⟨.polynomial 65, [613, 9, 11], ⟨areaIndex (2,1,8), true, (318389/1000000)⟩⟩, ⟨.polynomial 75, [10, 609, 5], ⟨areaIndex (2,8,9), true, (433763/1000000)⟩⟩, ⟨.polynomial 28, [23, 603, 597], ⟨areaIndex (3,4,5), true, (164439/500000)⟩⟩, ⟨.polynomial 29, [24, 11, 591], ⟨areaIndex (3,4,9), true, (208707/500000)⟩⟩, ⟨.polynomial 30, [599, 596, 11], ⟨areaIndex (4,5,1), true, (317369/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (4,5,1), true, (317369/1000000)⟩, ⟨areaIndex (3,4,9), true, (208707/500000)⟩, ⟨areaIndex (3,4,5), true, (164439/500000)⟩, ⟨areaIndex (2,8,9), true, (433763/1000000)⟩, ⟨areaIndex (2,1,8), true, (318389/1000000)⟩, ⟨areaIndex (2,5,9), true, (84883/250000)⟩, ⟨areaIndex (2,4,1), true, (447243/1000000)⟩, ⟨areaIndex (0,3,4), true, (38609/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 34, [0], ⟨areaIndex (3,4,1), false, (682631/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨areaIndex (3,5,1), false, (335561/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [589, 17, 23, 58, 637, 45, 2], ⟨areaIndex (5,1,6), true, (89819/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [589, 623, 23, 59, 10, 567, 5], ⟨areaIndex (3,4,6), true, (92913/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [590, 624, 24, 60, 51, 511, 610], ⟨areaIndex (3,6,7), true, (67519/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [591, 625, 25, 61, 51, 631, 35], ⟨areaIndex (3,6,8), true, (2384/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [591, 20, 636, 62, 593, 628], ⟨areaIndex (2,4,6), false, (393543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [592, 21, 637, 63, 644, 35, 601], ⟨areaIndex (4,6,7), true, (53879/500000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (4,6,7), true, (53879/500000)⟩, ⟨areaIndex (2,4,6), false, (393543/1000000)⟩, ⟨areaIndex (3,6,8), true, (2384/15625)⟩, ⟨areaIndex (3,6,7), true, (67519/500000)⟩, ⟨areaIndex (3,4,6), true, (92913/500000)⟩, ⟨areaIndex (5,1,6), true, (89819/500000)⟩, ⟨areaIndex (3,5,1), false, (335561/500000)⟩, ⟨areaIndex (3,4,1), false, (682631/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [590, 2, 638, 650, 33, 48, 35], ⟨areaIndex (4,1,6), true, (11811/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [591, 3, 639, 651, 70, 47, 31], ⟨areaIndex (1,6,7), true, (31729/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [592, 4, 640, 652, 641, 46, 34], ⟨areaIndex (1,6,9), true, (160309/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [589, 44, 624, 26, 657, 36, 642], ⟨areaIndex (0,1,6), true, (48729/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [590, 605, 71, 40, 599, 596], ⟨areaIndex (0,2,7), false, (591723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [586, 613, 619, 39, 641, 28, 633], ⟨areaIndex (2,6,7), true, (52453/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [587, 614, 620, 40, 50, 48, 605], ⟨areaIndex (1,7,9), true, (35819/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [588, 615, 621, 41, 618, 48, 38], ⟨areaIndex (6,7,9), true, (150573/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (6,7,9), true, (150573/1000000)⟩, ⟨areaIndex (1,7,9), true, (35819/200000)⟩, ⟨areaIndex (2,6,7), true, (52453/500000)⟩, ⟨areaIndex (0,2,7), false, (591723/1000000)⟩, ⟨areaIndex (0,1,6), true, (48729/500000)⟩, ⟨areaIndex (1,6,9), true, (160309/1000000)⟩, ⟨areaIndex (1,6,7), true, (31729/200000)⟩, ⟨areaIndex (4,1,6), true, (11811/62500)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 7, 621, 12, 664, 24, 662], ⟨areaIndex (0,2,6), true, (136053/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [587, 6, 620, 622, 623, 29, 607], ⟨areaIndex (5,6,7), true, (98171/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [586, 3, 611, 615, 24, 639], ⟨areaIndex (2,4,7), true, (184397/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [587, 4, 612, 616, 641, 23, 22], ⟨areaIndex (2,7,8), true, (46119/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [588, 5, 613, 617, 60, 21], ⟨areaIndex (3,4,7), true, (71473/500000)⟩⟩, ⟨.polynomial 67, [4, 651, 35], ⟨areaIndex (0,2,8), true, (174651/500000)⟩⟩, ⟨.polynomial 40, [664, 652, 16], ⟨areaIndex (0,3,8), true, (21161/62500)⟩⟩, ⟨.polynomial 77, [4, 567, 623], ⟨areaIndex (2,4,5), true, (198397/500000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,4,5), true, (198397/500000)⟩, ⟨areaIndex (0,3,8), true, (21161/62500)⟩, ⟨areaIndex (0,2,8), true, (174651/500000)⟩, ⟨areaIndex (3,4,7), true, (71473/500000)⟩, ⟨areaIndex (2,7,8), true, (46119/250000)⟩, ⟨areaIndex (2,4,7), true, (184397/1000000)⟩, ⟨areaIndex (5,6,7), true, (98171/1000000)⟩, ⟨areaIndex (0,2,6), true, (136053/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 78, [39, 642, 15], ⟨areaIndex (2,4,1), true, (111899/250000)⟩⟩, ⟨.polynomial 41, [645, 643, 22], ⟨areaIndex (2,5,1), true, (182819/500000)⟩⟩, ⟨.polynomial 68, [644, 12, 16], ⟨areaIndex (2,1,7), true, (356551/1000000)⟩⟩, ⟨.polynomial 0, [6, 633, 627], ⟨areaIndex (3,4,5), true, (164473/500000)⟩⟩, ⟨.polynomial 69, [24, 633, 19], ⟨areaIndex (3,4,1), true, (233901/500000)⟩⟩, ⟨.polynomial 43, [8, 42, 622], ⟨areaIndex (3,4,9), true, (208741/500000)⟩⟩, ⟨.polynomial 44, [635, 25, 20], ⟨areaIndex (3,1,7), true, (386683/1000000)⟩⟩, ⟨.polynomial 45, [636, 25, 47], ⟨areaIndex (3,1,8), true, (87679/250000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (3,1,8), true, (87679/250000)⟩, ⟨areaIndex (3,1,7), true, (386683/1000000)⟩, ⟨areaIndex (3,4,9), true, (208741/500000)⟩, ⟨areaIndex (3,4,1), true, (233901/500000)⟩, ⟨areaIndex (3,4,5), true, (164473/500000)⟩, ⟨areaIndex (2,1,7), true, (356551/1000000)⟩, ⟨areaIndex (2,5,1), true, (182819/500000)⟩, ⟨areaIndex (2,4,1), true, (111899/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 46, [637, 635, 21], ⟨areaIndex (3,1,9), true, (346309/1000000)⟩⟩, ⟨.polynomial 48, [633, 25, 15], ⟨areaIndex (4,5,6), true, (298929/1000000)⟩⟩, ⟨.polynomial 49, [631, 627, 19], ⟨areaIndex (4,1,9), true, (73019/200000)⟩⟩, ⟨.polynomial 50, [27, 628, 19], ⟨areaIndex (4,6,9), true, (351331/1000000)⟩⟩, ⟨.polynomial 70, [682, 54, 14, 667, 620], ⟨areaIndex (0,1,8), true, (106613/1000000)⟩⟩, ⟨.polynomial 2, [601, 42, 662, 13, 615], ⟨areaIndex (2,3,5), true, (166297/1000000)⟩⟩, ⟨.polynomial 51, [10, 6, 647, 645, 37], ⟨areaIndex (3,5,8), true, (45593/200000)⟩⟩, ⟨.polynomial 9, [14, 632, 660, 636, 607], ⟨areaIndex (2,4,7), true, (92227/500000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (2,4,7), true, (92227/500000)⟩, ⟨areaIndex (3,5,8), true, (45593/200000)⟩, ⟨areaIndex (2,3,5), true, (166297/1000000)⟩, ⟨areaIndex (0,1,8), true, (106613/1000000)⟩, ⟨areaIndex (4,6,9), true, (351331/1000000)⟩, ⟨areaIndex (4,1,9), true, (73019/200000)⟩, ⟨areaIndex (4,5,6), true, (298929/1000000)⟩, ⟨areaIndex (3,1,9), true, (346309/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 10, [11, 634, 649, 637, 607], ⟨areaIndex (4,1,8), true, (136813/1000000)⟩⟩, ⟨.polynomial 11, [12, 634, 11, 638, 609], ⟨areaIndex (3,4,7), true, (447/3125)⟩⟩, ⟨.polynomial 53, [10, 7, 9, 1, 41], ⟨areaIndex (1,8,9), true, (128491/500000)⟩⟩, ⟨.polynomial 54, [663, 7, 656, 9, 36], ⟨areaIndex (5,6,9), true, (76833/500000)⟩⟩, ⟨.polynomial 18, [666, 63, 603, 27, 665, 674, 618], ⟨areaIndex (0,4,6), true, (107469/1000000)⟩⟩, ⟨.polynomial 19, [17, 33, 45, 687, 652, 0, 44], ⟨areaIndex (0,5,6), true, (2474/15625)⟩⟩, ⟨.polynomial 57, [5, 8, 14, 22, 655, 20, 45], ⟨areaIndex (2,5,8), true, (71751/250000)⟩⟩, ⟨.polynomial 72, [35, 27, 677, 20, 10, 33, 34], ⟨areaIndex (1,6,8), true, (105323/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (1,6,8), true, (105323/1000000)⟩, ⟨areaIndex (2,5,8), true, (71751/250000)⟩, ⟨areaIndex (0,5,6), true, (2474/15625)⟩, ⟨areaIndex (0,4,6), true, (107469/1000000)⟩, ⟨areaIndex (5,6,9), true, (76833/500000)⟩, ⟨areaIndex (1,8,9), true, (128491/500000)⟩, ⟨areaIndex (3,4,7), true, (447/3125)⟩, ⟨areaIndex (4,1,8), true, (136813/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 60, [668, 16, 58, 582, 1, 653, 46], ⟨areaIndex (2,6,8), true, (60281/500000)⟩⟩, ⟨.polynomial 22, [647, 556, 54, 7, 670, 655, 629], ⟨areaIndex (3,7,9), true, (181667/1000000)⟩⟩, ⟨.polynomial 61, [657, 643, 19, 648, 656, 15, 621], ⟨areaIndex (5,1,7), true, (26283/200000)⟩⟩, ⟨.polynomial 29, [9, 1, 644], ⟨areaIndex (3,4,9), true, (417707/1000000)⟩⟩, ⟨.polynomial 30, [652, 649, 1], ⟨areaIndex (4,5,1), true, (63483/200000)⟩⟩, ⟨.polynomial 34, [0], ⟨areaIndex (3,4,1), false, (136517/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [640, 674, 8, 37, 31, 680, 15], ⟨areaIndex (3,6,8), true, (152711/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [640, 6, 685, 38, 642, 677], ⟨areaIndex (2,4,6), false, (49179/125000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (2,4,6), false, (49179/125000)⟩, ⟨areaIndex (3,6,8), true, (152711/1000000)⟩, ⟨areaIndex (3,4,1), false, (136517/200000)⟩, ⟨areaIndex (4,5,1), true, (63483/200000)⟩, ⟨areaIndex (3,4,9), true, (417707/1000000)⟩, ⟨areaIndex (5,1,7), true, (26283/200000)⟩, ⟨areaIndex (3,7,9), true, (181667/1000000)⟩, ⟨areaIndex (2,6,8), true, (60281/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [641, 7, 686, 39, 693, 16, 650], ⟨areaIndex (4,6,7), true, (1684/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [639, 2, 687, 699, 688, 24, 14], ⟨areaIndex (1,6,9), true, (20053/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [631, 658, 664, 16, 25, 23, 649], ⟨areaIndex (1,7,9), true, (35829/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [632, 659, 665, 17, 662, 23, 15], ⟨areaIndex (6,7,9), true, (75327/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,7, true⟩, [630, 2, 663, 665, 666, 9, 650], ⟨areaIndex (5,6,7), true, (98177/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [629, 2, 654, 658, 32, 9], ⟨areaIndex (3,4,7), true, (35769/250000)⟩⟩, ⟨.polynomial 0, [0, 668, 662], ⟨areaIndex (3,4,5), true, (82269/250000)⟩⟩, ⟨.polynomial 45, [668, 8, 15], ⟨areaIndex (3,1,8), true, (175517/500000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (3,1,8), true, (175517/500000)⟩, ⟨areaIndex (3,4,5), true, (82269/250000)⟩, ⟨areaIndex (3,4,7), true, (35769/250000)⟩, ⟨areaIndex (5,6,7), true, (98177/1000000)⟩, ⟨areaIndex (6,7,9), true, (75327/500000)⟩, ⟨areaIndex (1,7,9), true, (35829/200000)⟩, ⟨areaIndex (1,6,9), true, (20053/125000)⟩, ⟨areaIndex (4,6,7), true, (1684/15625)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 48, [664, 7, 3], ⟨areaIndex (4,5,6), true, (298953/1000000)⟩⟩, ⟨.polynomial 49, [662, 658, 6], ⟨areaIndex (4,1,9), true, (73029/200000)⟩⟩, ⟨.polynomial 50, [9, 659, 6], ⟨areaIndex (4,6,9), true, (35143/100000)⟩⟩, ⟨.polynomial 51, [4, 3, 676, 674, 13], ⟨areaIndex (3,5,8), true, (1141/5000)⟩⟩, ⟨.polynomial 54, [688, 1, 681, 3, 12], ⟨areaIndex (5,6,9), true, (76869/500000)⟩⟩, ⟨.polynomial 27, [689, 682, 0], ⟨areaIndex (2,5,9), true, (169869/500000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (2,5,9), true, (169869/500000)⟩, ⟨areaIndex (5,6,9), true, (76869/500000)⟩, ⟨areaIndex (3,5,8), true, (1141/5000)⟩, ⟨areaIndex (4,6,9), true, (35143/100000)⟩, ⟨areaIndex (4,1,9), true, (73029/200000)⟩, ⟨areaIndex (4,5,6), true, (298953/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-169869/500000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-1141/5000),[])]
def factor2 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-73029/200000),[])]
def factor3 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (2,5,9), true, (169869/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((169869/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,8), true, (1141/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((1141/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (73029/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((73029/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((433303/1000000),(220/251)), ((23343/55000),(220/251)), ((433303/1000000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(627797/1000000)), ((31/251),(241291/500000)), ((526303/1000000),(220/251)), ((258709/500000),(837147/1000000)), ((661503/1000000),1), ((31/251),(31657/55000)), ((31/251),(536757/1000000)), ((789563/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((433179/1000000),(220/251)), ((23343/55000),(220/251)), ((433303/1000000),(220/251)), ((23343/55000),(220/251)), ((43301/200000),(627797/1000000)), ((31/251),(241291/500000)), ((525991/1000000),(220/251)), ((258709/500000),(418591/500000)), ((330519/500000),1), ((31/251),(31657/55000)), ((31/251),(536757/1000000)), ((789563/1000000),1)]
def cutGroup0 : List Cut := [⟨0,4,true,(433179/1000000)⟩, ⟨0,12,false,(536757/1000000)⟩, ⟨1,10,true,(330519/500000)⟩, ⟨2,13,true,(789563/1000000)⟩, ⟨3,8,true,(525991/1000000)⟩, ⟨4,9,false,(418591/500000)⟩, ⟨5,2,true,(433179/1000000)⟩, ⟨0,4,true,(433303/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨1,10,true,(330697/500000)⟩, ⟨3,8,true,(526243/1000000)⟩, ⟨4,9,false,(837147/1000000)⟩, ⟨5,2,true,(433303/1000000)⟩, ⟨1,10,true,(661503/1000000)⟩, ⟨3,8,true,(526303/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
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
  exact coordinate_bounds p hbox hs hstate79


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppp.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRpmpppmmm
