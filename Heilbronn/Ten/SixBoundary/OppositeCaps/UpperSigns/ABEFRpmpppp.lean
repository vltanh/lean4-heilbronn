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

/-! The scalar contradiction of the AB/EF route Rpmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmpppp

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

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (2,5,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩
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
  have hf12 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,8,5) true) :: tb12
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
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht19
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb19 = some (Bracket.fact (2,7,9) true))
  let tb20 := (Bracket.fact (2,7,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (1,[156, 38]), (-1,[136, 58]), (-1,[356, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (-1,[147, 235]), (-1,[127, 345]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(1,[56, 138]), (-1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (-1,[256, 134]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (-1,[578, 124]), (1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (8,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (1,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (1,5,4,6,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [[(-1,[15, 68]), (1,[56, 18]), (-1,[58, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,0,4,5,6⟩
def clause : Clause := [[(1,[14, 156]), (-1,[15, 146]), (-1,[16, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (-1,[568, 123]), (1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (1,[356, 157]), (-1,[357, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,0,5,6,8⟩
def clause : Clause := [[(-1,[15, 168]), (-1,[16, 158]), (1,[18, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(1,[56, 168]), (-1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(-1,[356, 168]), (-1,[136, 568]), (1,[368, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(1,[156, 689]), (-1,[568, 169]), (-1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (-1,[36, 48]), (1,[38, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(1,[134, 167]), (-1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (-1,[136, 157]), (1,[137, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨1,4,5,6,7⟩
def clause : Clause := [[(1,[145, 167]), (-1,[146, 157]), (-1,[147, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨1,4,5,6,8⟩
def clause : Clause := [[(-1,[145, 168]), (1,[146, 158]), (-1,[148, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(-1,[36, 456]), (-1,[46, 356]), (1,[56, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(1,[36, 146]), (-1,[46, 136]), (-1,[16, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [[(-1,[36, 468]), (1,[46, 368]), (-1,[68, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(1,[36, 156]), (-1,[56, 136]), (-1,[16, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(1,[46, 568]), (-1,[56, 468]), (-1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(-1,[46, 167]), (-1,[16, 467]), (1,[67, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(1,[46, 168]), (-1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.1
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.2
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 6 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [70, 63, 69, 67, 19], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 1, [71, 39, 0, 55, 17], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 2, [69, 41, 68, 43, 19], ⟨358, true, (117951/1000000)⟩⟩, ⟨.polynomial 3, [70, 38, 2, 40, 7], ⟨36, true, (107401/1000000)⟩⟩, ⟨.polynomial 4, [44, 34, 43, 37, 9], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 5, [55, 41, 53, 43, 17], ⟨157, true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [5, 32, 64, 44, 8], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 6, [6, 33, 65, 45, 20], ⟨139, true, (112739/1000000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (112739/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨157, true, (120173/1000000)⟩, ⟨148, true, (22731/200000)⟩, ⟨36, true, (107401/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨123, true, (107401/1000000)⟩, ⟨13, true, (106073/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [57, 74, 32, 78, 55, 4, 24], ⟨268, true, (93393/1000000)⟩⟩, ⟨.polynomial 8, [58, 64, 51, 71, 55, 65, 27], ⟨569, true, (21037/200000)⟩⟩, ⟨.polynomial 9, [48, 66, 45, 72, 47, 69, 24], ⟨156, true, (50573/250000)⟩⟩, ⟨.polynomial 10, [7, 58, 67, 65, 77, 60, 30], ⟨368, true, (29659/250000)⟩⟩, ⟨.polynomial 11, [77, 49, 73, 53, 76, 50, 28], ⟨146, true, (14543/125000)⟩⟩, ⟨.polynomial 12, [78, 49, 41, 80, 73, 54, 17], ⟨47, true, (3019/31250)⟩⟩, ⟨.polynomial 13, [66, 50, 42, 68, 58, 55, 18], ⟨247, true, (113949/1000000)⟩⟩, ⟨.polynomial 14, [39, 14, 71, 53, 77, 50, 18], ⟨56, true, (174033/1000000)⟩⟩]
def state1 : List Endpoint := [⟨56, true, (174033/1000000)⟩, ⟨247, true, (113949/1000000)⟩, ⟨47, true, (3019/31250)⟩, ⟨146, true, (14543/125000)⟩, ⟨368, true, (29659/250000)⟩, ⟨156, true, (50573/250000)⟩, ⟨569, true, (21037/200000)⟩, ⟨268, true, (93393/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [69, 51, 48, 14, 65, 56, 20], ⟨246, true, (108823/1000000)⟩⟩, ⟨.polynomial 16, [71, 45, 53, 69, 65, 57, 18], ⟨237, true, (18223/100000)⟩⟩, ⟨.polynomial 17, [66, 13, 41, 70, 65, 46, 19], ⟨278, true, (132019/1000000)⟩⟩, ⟨.polynomial 18, [56, 47, 44, 59, 55, 6, 20], ⟨367, true, (132453/1000000)⟩⟩, ⟨.polynomial 19, [58, 47, 54, 51, 17, 48, 20], ⟨347, true, (1511/12500)⟩⟩, ⟨.polynomial 20, [59, 78, 14, 1, 20, 46, 37], ⟨167, true, (101187/1000000)⟩⟩, ⟨.polynomial 21, [60, 78, 15, 10, 21, 46, 38], ⟨168, true, (30499/250000)⟩⟩, ⟨.polynomial 22, [91, 7, 72], ⟨25, true, (360033/1000000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (360033/1000000)⟩, ⟨168, true, (30499/250000)⟩, ⟨167, true, (101187/1000000)⟩, ⟨347, true, (1511/12500)⟩, ⟨367, true, (132453/1000000)⟩, ⟨278, true, (132019/1000000)⟩, ⟨237, true, (18223/100000)⟩, ⟨246, true, (108823/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [20, 81, 4], ⟨37, true, (166427/500000)⟩⟩, ⟨.polynomial 24, [21, 81, 13], ⟨38, true, (319037/1000000)⟩⟩, ⟨.polynomial 25, [8, 74, 62], ⟨235, true, (36823/100000)⟩⟩, ⟨.polynomial 26, [12, 75, 58], ⟨245, true, (299949/1000000)⟩⟩, ⟨.polynomial 27, [77, 73, 17], ⟨125, true, (97073/250000)⟩⟩, ⟨.polynomial 28, [78, 71, 19], ⟨259, true, (58237/200000)⟩⟩, ⟨.polynomial 29, [78, 11, 53], ⟨258, true, (318019/1000000)⟩⟩, ⟨.polynomial 30, [76, 22, 8], ⟨128, true, (308389/1000000)⟩⟩]
def state3 : List Endpoint := [⟨128, true, (308389/1000000)⟩, ⟨258, true, (318019/1000000)⟩, ⟨259, true, (58237/200000)⟩, ⟨125, true, (97073/250000)⟩, ⟨245, true, (299949/1000000)⟩, ⟨235, true, (36823/100000)⟩, ⟨38, true, (319037/1000000)⟩, ⟨37, true, (166427/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [23, 74, 52], ⟨289, true, (279393/1000000)⟩⟩, ⟨.polynomial 32, [69, 13, 58], ⟨356, true, (318453/1000000)⟩⟩, ⟨.polynomial 33, [69, 14, 12], ⟨137, true, (4083/12500)⟩⟩, ⟨.polynomial 34, [70, 23, 12], ⟨138, true, (5213/15625)⟩⟩, ⟨.polynomial 35, [67, 64, 30], ⟨145, true, (306173/1000000)⟩⟩, ⟨.polynomial 36, [31, 60, 58], ⟨158, true, (306173/1000000)⟩⟩, ⟨.polynomial 37, [5, 56], ⟨89, true, (24439/200000)⟩⟩, ⟨.polynomial 38, [14, 53], ⟨78, true, (18197/125000)⟩⟩]
def state4 : List Endpoint := [⟨78, true, (18197/125000)⟩, ⟨89, true, (24439/200000)⟩, ⟨158, true, (306173/1000000)⟩, ⟨145, true, (306173/1000000)⟩, ⟨138, true, (5213/15625)⟩, ⟨137, true, (4083/12500)⟩, ⟨356, true, (318453/1000000)⟩, ⟨289, true, (279393/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨78, true, (18197/125000)⟩, ⟨89, true, (24439/200000)⟩, ⟨158, true, (306173/1000000)⟩, ⟨145, true, (306173/1000000)⟩, ⟨138, true, (5213/15625)⟩, ⟨137, true, (4083/12500)⟩, ⟨356, true, (318453/1000000)⟩, ⟨128, true, (308389/1000000)⟩, ⟨258, true, (318019/1000000)⟩, ⟨259, true, (58237/200000)⟩, ⟨125, true, (97073/250000)⟩, ⟨245, true, (299949/1000000)⟩, ⟨235, true, (36823/100000)⟩, ⟨38, true, (319037/1000000)⟩, ⟨25, true, (360033/1000000)⟩, ⟨168, true, (30499/250000)⟩, ⟨347, true, (1511/12500)⟩, ⟨367, true, (132453/1000000)⟩, ⟨237, true, (18223/100000)⟩, ⟨246, true, (108823/1000000)⟩, ⟨56, true, (174033/1000000)⟩, ⟨47, true, (3019/31250)⟩, ⟨139, true, (112739/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨148, true, (22731/200000)⟩, ⟨36, true, (107401/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 24, 26, 32, 33, 35, 36, 37, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 75, 76, 78, 79, 80, 81, 82, 83, 85, 88, 89, 91, 92, 96, 98, 100, 104, 105, 107, 109, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [12, 36], ⟨234, true, (119863/1000000)⟩⟩, ⟨.polynomial 40, [6, 31], ⟨178, true, (4253/40000)⟩⟩, ⟨.polynomial 41, [1], ⟨123, true, (119863/1000000)⟩⟩, ⟨.polynomial 42, [26], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 43, [7], ⟨134, false, (693827/1000000)⟩⟩, ⟨.polynomial 44, [62], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, false⟩, [48, 12, 26, 31, 47, 45], ⟨16, false, (420199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [49, 13, 27, 32, 20, 33], ⟨368, true, (130367/1000000)⟩⟩]
def state5 : List Endpoint := [⟨368, true, (130367/1000000)⟩, ⟨16, false, (420199/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (693827/1000000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (119863/1000000)⟩, ⟨178, true, (4253/40000)⟩, ⟨234, true, (119863/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 14, 28, 33, 77, 30, 57], ⟨169, true, (96919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 1, 77, 34, 81, 68, 33], ⟨146, true, (150403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [50, 2, 78, 35, 31, 26, 60], ⟨467, true, (98321/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [51, 3, 79, 36, 34, 68, 13], ⟨156, true, (239553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [52, 4, 80, 37, 82, 17, 10], ⟨167, true, (33309/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [51, 69, 77, 31, 50, 47], ⟨127, false, (178379/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [52, 70, 78, 32, 24, 71], ⟨157, true, (133671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 5, 78, 34, 24, 67, 64], ⟨569, true, (127007/1000000)⟩⟩]
def state6 : List Endpoint := [⟨569, true, (127007/1000000)⟩, ⟨157, true, (133671/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨167, true, (33309/250000)⟩, ⟨156, true, (239553/1000000)⟩, ⟨467, true, (98321/1000000)⟩, ⟨146, true, (150403/1000000)⟩, ⟨169, true, (96919/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 0,1, true⟩, [49, 0, 77, 81, 90, 39, 85], ⟨16, true, (5927/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [3, 4, 79, 80, 16, 76, 33], ⟨346, true, (159691/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [4, 5, 80, 81, 27, 67, 63], ⟨569, true, (130007/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 9, 74, 1, 13, 47], ⟨456, false, (219997/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [51, 8, 75, 26, 95, 34, 94], ⟨26, true, (121333/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [52, 9, 76, 27, 94, 17], ⟨36, true, (22563/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [53, 10, 77, 28, 64, 45], ⟨56, false, (212931/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [54, 11, 78, 29, 83, 82], ⟨346, true, (83653/500000)⟩⟩]
def state7 : List Endpoint := [⟨346, true, (83653/500000)⟩, ⟨56, false, (212931/500000)⟩, ⟨36, true, (22563/200000)⟩, ⟨26, true, (121333/1000000)⟩, ⟨456, false, (219997/500000)⟩, ⟨569, true, (130007/1000000)⟩, ⟨346, true, (159691/1000000)⟩, ⟨16, true, (5927/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [55, 12, 79, 30, 55], ⟨356, false, (271971/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,8, false⟩, [56, 13, 80, 31, 51, 29], ⟨368, true, (33433/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [57, 14, 81, 32, 84, 79, 50], ⟨468, true, (12563/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [58, 15, 82, 33, 58], ⟨156, false, (232521/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [59, 13, 33, 84, 86, 81, 52], ⟨478, true, (95191/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [4, 77, 46, 85, 102, 49], ⟨57, true, (148411/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [5, 78, 47, 86, 26, 53, 13], ⟨17, true, (100221/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 79, 48, 87, 88, 19], ⟨157, true, (159613/1000000)⟩⟩]
def state8 : List Endpoint := [⟨157, true, (159613/1000000)⟩, ⟨17, true, (100221/1000000)⟩, ⟨57, true, (148411/1000000)⟩, ⟨478, true, (95191/1000000)⟩, ⟨156, false, (232521/500000)⟩, ⟨468, true, (12563/125000)⟩, ⟨368, true, (33433/250000)⟩, ⟨356, false, (271971/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 0, 83, 86, 103, 52, 15], ⟨67, true, (26597/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [61, 1, 84, 87, 44, 100], ⟨247, true, (1463/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [62, 2, 85, 88, 100, 42, 41], ⟨278, true, (164159/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [63, 3, 86, 89, 8, 82, 50], ⟨678, true, (132817/1000000)⟩⟩, ⟨.polynomial 45, [8, 29], ⟨15, false, (2407/4000)⟩⟩, ⟨.polynomial 46, [16, 57, 102], ⟨25, true, (194183/500000)⟩⟩, ⟨.polynomial 47, [17, 5, 100], ⟨27, true, (320721/1000000)⟩⟩, ⟨.polynomial 48, [17, 110, 15], ⟨34, true, (373121/1000000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (373121/1000000)⟩, ⟨27, true, (320721/1000000)⟩, ⟨25, true, (194183/500000)⟩, ⟨15, false, (2407/4000)⟩, ⟨678, true, (132817/1000000)⟩, ⟨278, true, (164159/1000000)⟩, ⟨247, true, (1463/12500)⟩, ⟨67, true, (26597/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨34, true, (373121/1000000)⟩, ⟨27, true, (320721/1000000)⟩, ⟨25, true, (194183/500000)⟩, ⟨15, false, (2407/4000)⟩, ⟨678, true, (132817/1000000)⟩, ⟨278, true, (164159/1000000)⟩, ⟨247, true, (1463/12500)⟩, ⟨67, true, (26597/250000)⟩, ⟨157, true, (159613/1000000)⟩, ⟨17, true, (100221/1000000)⟩, ⟨57, true, (148411/1000000)⟩, ⟨478, true, (95191/1000000)⟩, ⟨156, false, (232521/500000)⟩, ⟨368, true, (33433/250000)⟩, ⟨356, false, (271971/500000)⟩, ⟨56, false, (212931/500000)⟩, ⟨36, true, (22563/200000)⟩, ⟨26, true, (121333/1000000)⟩, ⟨456, false, (219997/500000)⟩, ⟨569, true, (130007/1000000)⟩, ⟨16, true, (5927/62500)⟩, ⟨167, true, (33309/250000)⟩, ⟨467, true, (98321/1000000)⟩, ⟨146, true, (150403/1000000)⟩, ⟨169, true, (96919/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (693827/1000000)⟩, ⟨123, true, (119863/1000000)⟩, ⟨78, true, (18197/125000)⟩, ⟨89, true, (24439/200000)⟩, ⟨356, true, (318453/1000000)⟩, ⟨235, true, (36823/100000)⟩, ⟨168, true, (30499/250000)⟩, ⟨367, true, (132453/1000000)⟩, ⟨47, true, (3019/31250)⟩, ⟨15, true, (21567/200000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 23, 27, 29, 30, 31, 34, 35, 37, 40, 41, 46, 52, 55, 57, 61, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 113, 114, 115] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [16, 7, 33], ⟨37, true, (43957/125000)⟩⟩, ⟨.polynomial 50, [35, 11, 59], ⟨45, true, (338019/1000000)⟩⟩, ⟨.polynomial 51, [12, 30, 54], ⟨58, true, (386987/1000000)⟩⟩, ⟨.polynomial 52, [9, 71, 61], ⟨245, true, (947/3125)⟩⟩, ⟨.polynomial 53, [72, 9, 56], ⟨258, true, (350159/1000000)⟩⟩, ⟨.polynomial 54, [74, 70, 24], ⟨259, true, (316007/1000000)⟩⟩, ⟨.polynomial 55, [73, 72, 27], ⟨127, true, (79809/250000)⟩⟩, ⟨.polynomial 56, [66, 40, 28], ⟨137, true, (358689/1000000)⟩⟩]
def state10 : List Endpoint := [⟨137, true, (358689/1000000)⟩, ⟨127, true, (79809/250000)⟩, ⟨259, true, (316007/1000000)⟩, ⟨258, true, (350159/1000000)⟩, ⟨245, true, (947/3125)⟩, ⟨58, true, (386987/1000000)⟩, ⟨45, true, (338019/1000000)⟩, ⟨37, true, (43957/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [67, 21, 40], ⟨138, true, (43591/125000)⟩⟩, ⟨.polynomial 58, [67, 64, 17], ⟨145, true, (345613/1000000)⟩⟩, ⟨.polynomial 59, [68, 32, 63], ⟨456, true, (284321/1000000)⟩⟩, ⟨.polynomial 60, [64, 63, 15], ⟨568, true, (318817/1000000)⟩⟩, ⟨.polynomial 0, [87, 47, 86, 85, 62], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 61, [86, 84, 29, 10, 60], ⟨56, true, (187983/1000000)⟩⟩, ⟨.polynomial 62, [49, 85, 11, 34, 29], ⟨18, true, (27431/250000)⟩⟩, ⟨.polynomial 3, [88, 74, 2, 45, 55], ⟨36, true, (56451/500000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (56451/500000)⟩, ⟨18, true, (27431/250000)⟩, ⟨56, true, (187983/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨568, true, (318817/1000000)⟩, ⟨456, true, (284321/1000000)⟩, ⟨145, true, (345613/1000000)⟩, ⟨138, true, (43591/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [80, 7, 78, 77, 42], ⟨358, true, (155099/1000000)⟩⟩, ⟨.polynomial 64, [17, 74, 15, 79, 42], ⟨48, true, (21613/100000)⟩⟩, ⟨.polynomial 4, [81, 75, 80, 8, 43], ⟨148, true, (234029/1000000)⟩⟩, ⟨.polynomial 65, [92, 72, 5, 79, 33], ⟨57, true, (37699/250000)⟩⟩, ⟨.polynomial 66, [81, 77, 3, 10, 56], ⟨345, true, (70381/500000)⟩⟩, ⟨.polynomial 6, [8, 75, 93, 82, 59], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 6, [9, 76, 94, 83, 25], ⟨139, true, (123959/1000000)⟩⟩, ⟨.polynomial 67, [1, 46, 43, 13, 35], ⟨14, true, (659/6250)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (659/6250)⟩, ⟨139, true, (123959/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨345, true, (70381/500000)⟩, ⟨57, true, (37699/250000)⟩, ⟨148, true, (234029/1000000)⟩, ⟨48, true, (21613/100000)⟩, ⟨358, true, (155099/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [85, 5, 15, 14, 50], ⟨158, true, (407797/1000000)⟩⟩, ⟨.polynomial 69, [0, 49, 79, 57, 37], ⟨189, true, (21877/200000)⟩⟩, ⟨.polynomial 70, [10, 14, 97, 56, 41], ⟨368, true, (77033/500000)⟩⟩, ⟨.polynomial 71, [8, 100, 18, 25, 89, 5, 53], ⟨58, true, (418471/1000000)⟩⟩, ⟨.polynomial 72, [91, 99, 9, 12, 90, 48, 67], ⟨46, true, (108279/1000000)⟩⟩, ⟨.polynomial 73, [86, 28, 12, 63, 91, 9, 54], ⟨78, true, (25209/125000)⟩⟩, ⟨.polynomial 8, [99, 59, 95, 2, 24, 101, 79], ⟨569, true, (138417/1000000)⟩⟩, ⟨.polynomial 9, [92, 102, 90, 3, 61, 16, 78], ⟨156, true, (48091/200000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (48091/200000)⟩, ⟨569, true, (138417/1000000)⟩, ⟨78, true, (25209/125000)⟩, ⟨46, true, (108279/1000000)⟩, ⟨58, true, (418471/1000000)⟩, ⟨368, true, (77033/500000)⟩, ⟨189, true, (21877/200000)⟩, ⟨158, true, (407797/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 12, [8, 92, 87, 105, 41, 11, 72], ⟨47, true, (100919/1000000)⟩⟩, ⟨.polynomial 13, [103, 93, 88, 64, 26, 12, 73], ⟨247, true, (135371/1000000)⟩⟩, ⟨.polynomial 14, [22, 21, 105, 95, 6, 93, 73], ⟨56, true, (199877/1000000)⟩⟩, ⟨.polynomial 15, [31, 94, 24, 62, 104, 98, 75], ⟨246, true, (29017/250000)⟩⟩, ⟨.polynomial 74, [105, 27, 24, 63, 31, 95, 76], ⟨268, true, (58877/500000)⟩⟩, ⟨.polynomial 16, [68, 92, 97, 107, 105, 100, 74], ⟨237, true, (24581/125000)⟩⟩, ⟨.polynomial 18, [68, 93, 91, 101, 98, 61, 75], ⟨367, true, (144331/1000000)⟩⟩, ⟨.polynomial 19, [100, 50, 30, 97, 22, 94, 75], ⟨347, true, (67267/500000)⟩⟩]
def state14 : List Endpoint := [⟨347, true, (67267/500000)⟩, ⟨367, true, (144331/1000000)⟩, ⟨237, true, (24581/125000)⟩, ⟨268, true, (58877/500000)⟩, ⟨246, true, (29017/250000)⟩, ⟨56, true, (199877/1000000)⟩, ⟨247, true, (135371/1000000)⟩, ⟨47, true, (100919/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨347, true, (67267/500000)⟩, ⟨367, true, (144331/1000000)⟩, ⟨237, true, (24581/125000)⟩, ⟨268, true, (58877/500000)⟩, ⟨246, true, (29017/250000)⟩, ⟨56, true, (199877/1000000)⟩, ⟨247, true, (135371/1000000)⟩, ⟨47, true, (100919/1000000)⟩, ⟨156, true, (48091/200000)⟩, ⟨569, true, (138417/1000000)⟩, ⟨78, true, (25209/125000)⟩, ⟨46, true, (108279/1000000)⟩, ⟨368, true, (77033/500000)⟩, ⟨189, true, (21877/200000)⟩, ⟨14, true, (659/6250)⟩, ⟨139, true, (123959/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨345, true, (70381/500000)⟩, ⟨57, true, (37699/250000)⟩, ⟨148, true, (234029/1000000)⟩, ⟨48, true, (21613/100000)⟩, ⟨358, true, (155099/1000000)⟩, ⟨36, true, (56451/500000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨568, true, (318817/1000000)⟩, ⟨145, true, (345613/1000000)⟩, ⟨138, true, (43591/125000)⟩, ⟨137, true, (358689/1000000)⟩, ⟨27, true, (320721/1000000)⟩, ⟨25, true, (194183/500000)⟩, ⟨678, true, (132817/1000000)⟩, ⟨67, true, (26597/250000)⟩, ⟨157, true, (159613/1000000)⟩, ⟨17, true, (100221/1000000)⟩, ⟨26, true, (121333/1000000)⟩, ⟨456, false, (219997/500000)⟩, ⟨16, true, (5927/62500)⟩, ⟨167, true, (33309/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (693827/1000000)⟩, ⟨235, true, (36823/100000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 30, 31, 32, 41, 42, 44, 47, 48, 49, 57, 58, 60, 61, 65, 66, 71, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [19, 63, 26, 61, 65, 32, 39], ⟨578, true, (49753/500000)⟩⟩, ⟨.polynomial 76, [76, 9, 41, 37, 30, 63, 53], ⟨126, true, (106561/1000000)⟩⟩, ⟨.polynomial 77, [62, 29, 23, 60, 67, 34, 40], ⟨178, true, (204661/1000000)⟩⟩, ⟨.polynomial 21, [67, 74, 19, 15, 26, 27, 55], ⟨168, true, (131949/1000000)⟩⟩, ⟨.polynomial 23, [26, 35, 5], ⟨37, true, (363621/1000000)⟩⟩, ⟨.polynomial 24, [27, 76, 17], ⟨38, true, (11249/31250)⟩⟩, ⟨.polynomial 78, [24, 16, 5], ⟨58, true, (225987/500000)⟩⟩, ⟨.polynomial 25, [9, 75, 70], ⟨235, true, (47831/125000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (47831/125000)⟩, ⟨58, true, (225987/500000)⟩, ⟨38, true, (11249/31250)⟩, ⟨37, true, (363621/1000000)⟩, ⟨168, true, (131949/1000000)⟩, ⟨178, true, (204661/1000000)⟩, ⟨126, true, (106561/1000000)⟩, ⟨578, true, (49753/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [14, 76, 69], ⟨245, true, (321371/1000000)⟩⟩, ⟨.polynomial 28, [78, 75, 18], ⟨259, true, (324417/1000000)⟩⟩, ⟨.polynomial 32, [73, 11, 66], ⟨356, true, (330331/1000000)⟩⟩, ⟨.polynomial 33, [73, 12, 48], ⟨137, true, (370567/1000000)⟩⟩, ⟨.polynomial 34, [74, 24, 8], ⟨138, true, (75803/200000)⟩⟩, ⟨.polynomial 36, [45, 12, 10], ⟨158, true, (23189/50000)⟩⟩, ⟨.polynomial 79, [70, 13, 44], ⟨568, true, (325323/1000000)⟩⟩, ⟨.polynomial 39, [7, 64], ⟨234, true, (31139/250000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (31139/250000)⟩, ⟨568, true, (325323/1000000)⟩, ⟨158, true, (23189/50000)⟩, ⟨138, true, (75803/200000)⟩, ⟨137, true, (370567/1000000)⟩, ⟨356, true, (330331/1000000)⟩, ⟨259, true, (324417/1000000)⟩, ⟨245, true, (321371/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 80, [5, 51], ⟨346, true, (37651/200000)⟩⟩, ⟨.polynomial 41, [1], ⟨123, true, (31139/250000)⟩⟩, ⟨.polynomial 42, [34], ⟨13, true, (21621/200000)⟩⟩, ⟨.polynomial 43, [44], ⟨134, false, (654387/1000000)⟩⟩, ⟨.polynomial 44, [37], ⟨135, false, (429619/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 24, 92, 55, 35, 91, 40], ⟨146, true, (36817/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [74, 11, 27, 44, 16, 43], ⟨368, true, (77821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,1, false⟩, [75, 86, 41, 18, 97, 73, 70], ⟨127, false, (709551/1000000)⟩⟩]
def state17 : List Endpoint := [⟨127, false, (709551/1000000)⟩, ⟨368, true, (77821/500000)⟩, ⟨146, true, (36817/200000)⟩, ⟨135, false, (429619/500000)⟩, ⟨134, false, (654387/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨123, true, (31139/250000)⟩, ⟨346, true, (37651/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [76, 87, 42, 19, 44, 89, 84], ⟨478, true, (6629/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [76, 2, 96, 47, 98, 18], ⟨56, true, (200789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [77, 3, 97, 48, 33, 26, 1], ⟨467, true, (107359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [78, 4, 98, 49, 43, 91, 13], ⟨156, true, (136269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [79, 5, 99, 50, 61, 16, 25], ⟨167, true, (41097/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [80, 6, 100, 51, 101, 44, 42], ⟨169, true, (3163/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [78, 8, 28, 34, 20, 89, 87], ⟨569, true, (141603/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,1, true⟩, [77, 0, 97, 100, 105, 47, 103], ⟨16, true, (18973/200000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (18973/200000)⟩, ⟨569, true, (141603/1000000)⟩, ⟨169, true, (3163/31250)⟩, ⟨167, true, (41097/250000)⟩, ⟨156, true, (136269/500000)⟩, ⟨467, true, (107359/1000000)⟩, ⟨56, true, (200789/1000000)⟩, ⟨478, true, (6629/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨16, true, (18973/200000)⟩, ⟨169, true, (3163/31250)⟩, ⟨167, true, (41097/250000)⟩, ⟨156, true, (136269/500000)⟩, ⟨467, true, (107359/1000000)⟩, ⟨56, true, (200789/1000000)⟩, ⟨127, false, (709551/1000000)⟩, ⟨146, true, (36817/200000)⟩, ⟨135, false, (429619/500000)⟩, ⟨134, false, (654387/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨123, true, (31139/250000)⟩, ⟨346, true, (37651/200000)⟩, ⟨568, true, (325323/1000000)⟩, ⟨138, true, (75803/200000)⟩, ⟨137, true, (370567/1000000)⟩, ⟨356, true, (330331/1000000)⟩, ⟨259, true, (324417/1000000)⟩, ⟨245, true, (321371/1000000)⟩, ⟨235, true, (47831/125000)⟩, ⟨168, true, (131949/1000000)⟩, ⟨178, true, (204661/1000000)⟩, ⟨126, true, (106561/1000000)⟩, ⟨578, true, (49753/500000)⟩, ⟨367, true, (144331/1000000)⟩, ⟨47, true, (100919/1000000)⟩, ⟨46, true, (108279/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨345, true, (70381/500000)⟩, ⟨148, true, (234029/1000000)⟩, ⟨358, true, (155099/1000000)⟩, ⟨145, true, (345613/1000000)⟩, ⟨27, true, (320721/1000000)⟩, ⟨157, true, (159613/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 33, 39, 43, 48, 49, 51, 53, 57, 60, 64, 70, 73, 74, 75, 76, 77, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [6, 2, 55, 22, 17, 46, 44], ⟨569, true, (73307/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 8, 51, 13, 29, 9], ⟨356, false, (475409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 9, 52, 14, 36, 38], ⟨456, false, (208973/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 6, 53, 19, 63, 13], ⟨36, true, (4667/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [12, 7, 54, 20, 45, 31], ⟨56, false, (403101/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [13, 8, 55, 21, 13], ⟨136, false, (256369/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,8, false⟩, [14, 9, 56, 22, 36, 20], ⟨368, true, (81249/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [15, 10, 57, 23, 16, 38], ⟨146, false, (11783/40000)⟩⟩]
def state19 : List Endpoint := [⟨146, false, (11783/40000)⟩, ⟨368, true, (81249/500000)⟩, ⟨136, false, (256369/1000000)⟩, ⟨56, false, (403101/1000000)⟩, ⟨36, true, (4667/40000)⟩, ⟨456, false, (208973/500000)⟩, ⟨356, false, (475409/1000000)⟩, ⟨569, true, (73307/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [16, 11, 58, 24, 61, 56, 37], ⟨468, true, (73609/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 12, 59, 25, 17], ⟨156, false, (435907/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 43, 25, 61, 63, 58, 39], ⟨478, true, (13533/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 56, 35, 62, 71, 16], ⟨57, true, (175039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [10, 57, 36, 63, 22, 39, 12], ⟨17, true, (50737/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [11, 58, 37, 64, 21, 7], ⟨137, false, (28661/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [12, 59, 38, 65, 66, 17], ⟨157, true, (7563/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,8, true⟩, [13, 60, 39, 66, 29, 50, 35], ⟨178, false, (205497/500000)⟩⟩]
def state20 : List Endpoint := [⟨178, false, (205497/500000)⟩, ⟨157, true, (7563/40000)⟩, ⟨137, false, (28661/50000)⟩, ⟨17, true, (50737/500000)⟩, ⟨57, true, (175039/1000000)⟩, ⟨478, true, (13533/125000)⟩, ⟨156, false, (435907/1000000)⟩, ⟨468, true, (73609/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 18, 40, 66, 78, 77, 48], ⟨26, true, (25989/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [53, 2, 64, 66, 8, 30, 37], ⟨678, true, (168209/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [53, 39, 41, 3, 23, 18, 76], ⟨67, true, (7469/62500)⟩⟩, ⟨.polynomial 48, [15, 45, 31], ⟨34, true, (413209/1000000)⟩⟩, ⟨.polynomial 50, [45, 8, 69], ⟨45, true, (184479/500000)⟩⟩, ⟨.polynomial 81, [77, 43, 24], ⟨125, true, (472099/1000000)⟩⟩, ⟨.polynomial 55, [44, 77, 24], ⟨127, true, (363949/1000000)⟩⟩, ⟨.polynomial 82, [35, 73, 30], ⟨134, true, (23267/50000)⟩⟩]
def state21 : List Endpoint := [⟨134, true, (23267/50000)⟩, ⟨127, true, (363949/1000000)⟩, ⟨125, true, (472099/1000000)⟩, ⟨45, true, (184479/500000)⟩, ⟨34, true, (413209/1000000)⟩, ⟨67, true, (7469/62500)⟩, ⟨678, true, (168209/1000000)⟩, ⟨26, true, (25989/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 83, [40, 74, 27], ⟨135, true, (695869/1000000)⟩⟩, ⟨.polynomial 56, [75, 49, 27], ⟨137, true, (401719/1000000)⟩⟩, ⟨.polynomial 57, [76, 19, 46], ⟨138, true, (387447/1000000)⟩⟩, ⟨.polynomial 58, [76, 74, 12], ⟨145, true, (15003/40000)⟩⟩, ⟨.polynomial 59, [77, 32, 73], ⟨456, true, (293359/1000000)⟩⟩, ⟨.polynomial 84, [14, 52, 50], ⟨158, true, (246621/500000)⟩⟩, ⟨.polynomial 60, [75, 53, 12], ⟨568, true, (72143/200000)⟩⟩, ⟨.polynomial 0, [93, 58, 92, 91, 74], ⟨13, true, (108109/1000000)⟩⟩]
def state22 : List Endpoint := [⟨13, true, (108109/1000000)⟩, ⟨568, true, (72143/200000)⟩, ⟨158, true, (246621/500000)⟩, ⟨456, true, (293359/1000000)⟩, ⟨145, true, (15003/40000)⟩, ⟨138, true, (387447/1000000)⟩, ⟨137, true, (401719/1000000)⟩, ⟨135, true, (695869/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨13, true, (108109/1000000)⟩, ⟨568, true, (72143/200000)⟩, ⟨158, true, (246621/500000)⟩, ⟨456, true, (293359/1000000)⟩, ⟨145, true, (15003/40000)⟩, ⟨138, true, (387447/1000000)⟩, ⟨137, true, (401719/1000000)⟩, ⟨135, true, (695869/1000000)⟩, ⟨134, true, (23267/50000)⟩, ⟨127, true, (363949/1000000)⟩, ⟨125, true, (472099/1000000)⟩, ⟨45, true, (184479/500000)⟩, ⟨34, true, (413209/1000000)⟩, ⟨67, true, (7469/62500)⟩, ⟨26, true, (25989/200000)⟩, ⟨178, false, (205497/500000)⟩, ⟨17, true, (50737/500000)⟩, ⟨478, true, (13533/125000)⟩, ⟨156, false, (435907/1000000)⟩, ⟨146, false, (11783/40000)⟩, ⟨56, false, (403101/1000000)⟩, ⟨456, false, (208973/500000)⟩, ⟨356, false, (475409/1000000)⟩, ⟨569, true, (73307/500000)⟩, ⟨16, true, (18973/200000)⟩, ⟨169, true, (3163/31250)⟩, ⟨167, true, (41097/250000)⟩, ⟨156, true, (136269/500000)⟩, ⟨146, true, (36817/200000)⟩, ⟨135, false, (429619/500000)⟩, ⟨134, false, (654387/1000000)⟩, ⟨123, true, (31139/250000)⟩, ⟨356, true, (330331/1000000)⟩, ⟨245, true, (321371/1000000)⟩, ⟨235, true, (47831/125000)⟩, ⟨168, true, (131949/1000000)⟩, ⟨345, true, (70381/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 22, 24, 27, 29, 30, 31, 32, 33, 34, 35, 39, 40, 41, 43, 48, 50, 51, 52, 60, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 3, [60, 52, 0, 32, 29], ⟨36, true, (116677/1000000)⟩⟩, ⟨.polynomial 63, [37, 6, 55, 8, 31], ⟨358, true, (182237/1000000)⟩⟩, ⟨.polynomial 64, [14, 52, 13, 56, 39], ⟨48, true, (237717/1000000)⟩⟩, ⟨.polynomial 4, [11, 53, 57, 7, 40], ⟨148, true, (12771/50000)⟩⟩, ⟨.polynomial 66, [11, 54, 2, 8, 42], ⟨345, true, (158541/1000000)⟩⟩, ⟨.polynomial 66, [42, 43, 12, 55, 9], ⟨358, false, (102443/200000)⟩⟩, ⟨.polynomial 85, [13, 53, 59, 33, 28], ⟨157, true, (592/3125)⟩⟩, ⟨.polynomial 6, [7, 55, 66, 14, 47], ⟨15, true, (54181/500000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (54181/500000)⟩, ⟨157, true, (592/3125)⟩, ⟨358, false, (102443/200000)⟩, ⟨345, true, (158541/1000000)⟩, ⟨148, true, (12771/50000)⟩, ⟨48, true, (237717/1000000)⟩, ⟨358, true, (182237/1000000)⟩, ⟨36, true, (116677/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 67, [0, 36, 32, 12, 26], ⟨14, true, (127387/1000000)⟩⟩, ⟨.polynomial 86, [1, 44, 33, 11, 27], ⟨18, true, (140143/1000000)⟩⟩, ⟨.polynomial 87, [34, 11, 68, 37, 30], ⟨168, true, (147767/1000000)⟩⟩, ⟨.polynomial 88, [43, 39, 63, 14, 29], ⟨346, true, (202087/1000000)⟩⟩, ⟨.polynomial 89, [44, 1, 64, 13, 30], ⟨368, true, (37787/200000)⟩⟩, ⟨.polynomial 90, [14, 38, 36, 2, 31], ⟨689, true, (8341/62500)⟩⟩, ⟨.polynomial 71, [10, 74, 19, 25, 68, 6, 44], ⟨58, true, (504733/1000000)⟩⟩, ⟨.polynomial 72, [23, 73, 11, 14, 69, 39, 56], ⟨46, true, (14837/125000)⟩⟩]
def state24 : List Endpoint := [⟨46, true, (14837/125000)⟩, ⟨58, true, (504733/1000000)⟩, ⟨689, true, (8341/62500)⟩, ⟨368, true, (37787/200000)⟩, ⟨346, true, (202087/1000000)⟩, ⟨168, true, (147767/1000000)⟩, ⟨18, true, (140143/1000000)⟩, ⟨14, true, (127387/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 9, [23, 74, 68, 1, 48, 6, 59], ⟨156, true, (274417/1000000)⟩⟩, ⟨.polynomial 91, [13, 51, 22, 50, 71, 27, 47], ⟨258, true, (101681/250000)⟩⟩, ⟨.polynomial 12, [9, 71, 67, 78, 34, 13, 47], ⟨47, true, (53813/500000)⟩⟩, ⟨.polynomial 13, [76, 72, 68, 53, 28, 14, 48], ⟨247, true, (77253/500000)⟩⟩, ⟨.polynomial 92, [31, 72, 23, 20, 4, 27, 50], ⟨56, true, (2839/12500)⟩⟩, ⟨.polynomial 74, [77, 26, 22, 52, 3, 73, 50], ⟨268, true, (138247/1000000)⟩⟩, ⟨.polynomial 18, [54, 71, 69, 30, 75, 50, 61], ⟨367, true, (4947/31250)⟩⟩, ⟨.polynomial 75, [19, 76, 28, 74, 77, 16, 53], ⟨578, true, (23657/200000)⟩⟩]
def state25 : List Endpoint := [⟨578, true, (23657/200000)⟩, ⟨367, true, (4947/31250)⟩, ⟨268, true, (138247/1000000)⟩, ⟨56, true, (2839/12500)⟩, ⟨247, true, (77253/500000)⟩, ⟨47, true, (53813/500000)⟩, ⟨258, true, (101681/250000)⟩, ⟨156, true, (274417/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨578, true, (23657/200000)⟩, ⟨367, true, (4947/31250)⟩, ⟨268, true, (138247/1000000)⟩, ⟨56, true, (2839/12500)⟩, ⟨247, true, (77253/500000)⟩, ⟨47, true, (53813/500000)⟩, ⟨156, true, (274417/1000000)⟩, ⟨46, true, (14837/125000)⟩, ⟨689, true, (8341/62500)⟩, ⟨368, true, (37787/200000)⟩, ⟨346, true, (202087/1000000)⟩, ⟨168, true, (147767/1000000)⟩, ⟨18, true, (140143/1000000)⟩, ⟨14, true, (127387/1000000)⟩, ⟨15, true, (54181/500000)⟩, ⟨157, true, (592/3125)⟩, ⟨358, false, (102443/200000)⟩, ⟨345, true, (158541/1000000)⟩, ⟨148, true, (12771/50000)⟩, ⟨48, true, (237717/1000000)⟩, ⟨36, true, (116677/1000000)⟩, ⟨456, true, (293359/1000000)⟩, ⟨137, true, (401719/1000000)⟩, ⟨67, true, (7469/62500)⟩, ⟨26, true, (25989/200000)⟩, ⟨178, false, (205497/500000)⟩, ⟨17, true, (50737/500000)⟩, ⟨478, true, (13533/125000)⟩, ⟨146, false, (11783/40000)⟩, ⟨456, false, (208973/500000)⟩, ⟨167, true, (41097/250000)⟩, ⟨146, true, (36817/200000)⟩, ⟨356, true, (330331/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨289, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 27, 30, 37, 38, 39, 40, 41, 43, 45, 50, 52, 56, 61, 62, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 93, [17, 11, 42, 44, 46, 6, 28], ⟨358, true, (7821/40000)⟩⟩, ⟨.polynomial 77, [43, 23, 0, 42, 47, 16, 26], ⟨345, true, (178011/1000000)⟩⟩, ⟨.polynomial 77, [44, 24, 1, 43, 48, 17, 35], ⟨178, true, (23909/100000)⟩⟩, ⟨.polynomial 94, [23, 10, 13], ⟨34, true, (21873/50000)⟩⟩, ⟨.polynomial 23, [24, 27, 5], ⟨37, true, (78897/200000)⟩⟩, ⟨.polynomial 95, [15, 49, 36], ⟨134, true, (119793/250000)⟩⟩, ⟨.polynomial 96, [38, 50, 12], ⟨135, true, (174437/250000)⟩⟩, ⟨.polynomial 32, [52, 8, 47], ⟨356, true, (21519/62500)⟩⟩]
def state26 : List Endpoint := [⟨356, true, (21519/62500)⟩, ⟨135, true, (174437/250000)⟩, ⟨134, true, (119793/250000)⟩, ⟨37, true, (78897/200000)⟩, ⟨34, true, (21873/50000)⟩, ⟨178, true, (23909/100000)⟩, ⟨345, true, (178011/1000000)⟩, ⟨358, true, (7821/40000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 33, [52, 9, 38], ⟨137, true, (103923/250000)⟩⟩, ⟨.polynomial 35, [52, 50, 24], ⟨145, true, (4693/12500)⟩⟩, ⟨.polynomial 36, [25, 10, 7], ⟨158, true, (109363/200000)⟩⟩, ⟨.polynomial 80, [3, 40], ⟨346, true, (101819/500000)⟩⟩, ⟨.polynomial 42, [26], ⟨13, true, (54181/500000)⟩⟩, ⟨.polynomial 43, [3], ⟨134, false, (7807/12500)⟩⟩, ⟨.polynomial 43, [8], ⟨145, false, (130207/250000)⟩⟩, ⟨.polynomial 44, [13], ⟨135, false, (821989/1000000)⟩⟩]
def state27 : List Endpoint := [⟨135, false, (821989/1000000)⟩, ⟨145, false, (130207/250000)⟩, ⟨134, false, (7807/12500)⟩, ⟨13, true, (54181/500000)⟩, ⟨346, true, (101819/500000)⟩, ⟨158, true, (109363/200000)⟩, ⟨145, true, (4693/12500)⟩, ⟨137, true, (103923/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [9], ⟨345, false, (75563/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [55, 19, 65, 41, 22, 21, 44], ⟨467, true, (7209/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [54, 27, 66, 38, 14, 37], ⟨46, true, (11887/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [55, 28, 67, 39, 32, 13, 37], ⟨146, true, (10509/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [56, 29, 68, 40, 34, 13, 9], ⟨156, true, (292471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [57, 30, 69, 41, 47, 12, 18], ⟨167, true, (9007/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [57, 30, 69, 24, 73, 34, 71], ⟨16, true, (49001/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [9, 3, 67, 11, 9], ⟨346, false, (16069/50000)⟩⟩]
def state28 : List Endpoint := [⟨346, false, (16069/50000)⟩, ⟨16, true, (49001/500000)⟩, ⟨167, true, (9007/50000)⟩, ⟨156, true, (292471/1000000)⟩, ⟨146, true, (10509/50000)⟩, ⟨46, true, (11887/100000)⟩, ⟨467, true, (7209/62500)⟩, ⟨345, false, (75563/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨346, false, (16069/50000)⟩, ⟨16, true, (49001/500000)⟩, ⟨167, true, (9007/50000)⟩, ⟨156, true, (292471/1000000)⟩, ⟨146, true, (10509/50000)⟩, ⟨46, true, (11887/100000)⟩, ⟨467, true, (7209/62500)⟩, ⟨345, false, (75563/250000)⟩, ⟨135, false, (821989/1000000)⟩, ⟨145, false, (130207/250000)⟩, ⟨134, false, (7807/12500)⟩, ⟨13, true, (54181/500000)⟩, ⟨346, true, (101819/500000)⟩, ⟨356, true, (21519/62500)⟩, ⟨135, true, (174437/250000)⟩, ⟨134, true, (119793/250000)⟩, ⟨37, true, (78897/200000)⟩, ⟨345, true, (178011/1000000)⟩, ⟨367, true, (4947/31250)⟩, ⟨56, true, (2839/12500)⟩, ⟨15, true, (54181/500000)⟩, ⟨358, false, (102443/200000)⟩, ⟨48, true, (237717/1000000)⟩, ⟨456, true, (293359/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 22, 25, 27, 38, 40, 43, 45, 58, 60, 61, 63, 64, 65, 66, 68, 69, 70, 72, 74, 75, 76] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 4, 31, 12, 17, 8], ⟨356, false, (79293/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 5, 32, 13, 8, 10], ⟨456, false, (184859/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,8, false⟩, [12, 6, 33, 14, 23, 32, 26], ⟨568, false, (590419/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 6, 34, 16, 38, 14], ⟨36, true, (30977/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,5, false⟩, [12, 7, 35, 17, 30, 24], ⟨56, false, (91201/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [13, 8, 36, 18, 22, 20], ⟨346, true, (220849/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [14, 9, 37, 19, 14], ⟨136, false, (92607/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [15, 10, 38, 20, 15], ⟨156, false, (76937/200000)⟩⟩]
def state29 : List Endpoint := [⟨156, false, (76937/200000)⟩, ⟨136, false, (92607/500000)⟩, ⟨346, true, (220849/1000000)⟩, ⟨56, false, (91201/250000)⟩, ⟨36, true, (30977/250000)⟩, ⟨568, false, (590419/1000000)⟩, ⟨456, false, (184859/500000)⟩, ⟨356, false, (79293/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 36, 26, 40, 43, 27], ⟨57, true, (216069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,4, true⟩, [8, 37, 27, 41, 16, 9], ⟨347, false, (59589/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,5, true⟩, [9, 38, 28, 42, 9], ⟨357, false, (145161/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [10, 39, 29, 43, 19, 4], ⟨137, false, (479803/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [11, 40, 30, 44, 29, 35], ⟨457, true, (11057/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [12, 41, 31, 45, 27, 16], ⟨157, true, (116139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,6, true⟩, [13, 42, 32, 46, 45, 6], ⟨167, false, (182397/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, true⟩, [3, 17, 33, 46, 25, 5], ⟨346, false, (157607/500000)⟩⟩]
def state30 : List Endpoint := [⟨346, false, (157607/500000)⟩, ⟨167, false, (182397/1000000)⟩, ⟨157, true, (116139/500000)⟩, ⟨457, true, (11057/100000)⟩, ⟨137, false, (479803/1000000)⟩, ⟨357, false, (145161/1000000)⟩, ⟨347, false, (59589/250000)⟩, ⟨57, true, (216069/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, true⟩, [4, 18, 34, 47, 24, 5], ⟨356, false, (95547/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, false⟩, [5, 19, 35, 48, 31, 3], ⟨156, true, (76747/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,6, true⟩, [16, 46, 24, 5, 12, 31], ⟨367, true, (20371/125000)⟩⟩, ⟨.polynomial 48, [15, 24, 13], ⟨34, true, (463627/1000000)⟩⟩, ⟨.polynomial 97, [36, 11, 52], ⟨35, true, (351777/500000)⟩⟩, ⟨.polynomial 98, [46, 17, 55], ⟨368, false, (179337/500000)⟩⟩, ⟨.polynomial 82, [16, 53, 26], ⟨134, true, (524029/1000000)⟩⟩, ⟨.polynomial 83, [36, 54, 5], ⟨135, true, (186073/250000)⟩⟩]
def state31 : List Endpoint := [⟨135, true, (186073/250000)⟩, ⟨134, true, (524029/1000000)⟩, ⟨368, false, (179337/500000)⟩, ⟨35, true, (351777/500000)⟩, ⟨34, true, (463627/1000000)⟩, ⟨367, true, (20371/125000)⟩, ⟨156, true, (76747/250000)⟩, ⟨356, false, (95547/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 99, [56, 5, 52], ⟨356, true, (43621/125000)⟩⟩, ⟨.polynomial 99, [8, 57, 53], ⟨367, false, (49047/250000)⟩⟩, ⟨.polynomial 56, [57, 7, 28], ⟨137, true, (109027/250000)⟩⟩, ⟨.polynomial 58, [14, 56, 13], ⟨145, true, (54481/125000)⟩⟩, ⟨.polynomial 59, [15, 34, 56], ⟨456, true, (159457/500000)⟩⟩, ⟨.polynomial 0, [66, 49, 65, 8, 56], ⟨13, true, (13679/125000)⟩⟩, ⟨.polynomial 100, [10, 64, 26, 52, 55], ⟨46, true, (25217/200000)⟩⟩, ⟨.polynomial 3, [10, 62, 1, 6, 39], ⟨36, true, (63029/500000)⟩⟩]
def state32 : List Endpoint := [⟨36, true, (63029/500000)⟩, ⟨46, true, (25217/200000)⟩, ⟨13, true, (13679/125000)⟩, ⟨456, true, (159457/500000)⟩, ⟨145, true, (54481/125000)⟩, ⟨137, true, (109027/250000)⟩, ⟨367, false, (49047/250000)⟩, ⟨356, true, (43621/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨36, true, (63029/500000)⟩, ⟨46, true, (25217/200000)⟩, ⟨456, true, (159457/500000)⟩, ⟨145, true, (54481/125000)⟩, ⟨137, true, (109027/250000)⟩, ⟨367, false, (49047/250000)⟩, ⟨356, true, (43621/125000)⟩, ⟨135, true, (186073/250000)⟩, ⟨134, true, (524029/1000000)⟩, ⟨368, false, (179337/500000)⟩, ⟨156, true, (76747/250000)⟩, ⟨356, false, (95547/250000)⟩, ⟨346, false, (157607/500000)⟩, ⟨167, false, (182397/1000000)⟩, ⟨137, false, (479803/1000000)⟩, ⟨156, false, (76937/200000)⟩, ⟨56, false, (91201/250000)⟩, ⟨568, false, (590419/1000000)⟩, ⟨16, true, (49001/500000)⟩, ⟨167, true, (9007/50000)⟩, ⟨146, true, (10509/50000)⟩, ⟨467, true, (7209/62500)⟩, ⟨345, false, (75563/250000)⟩, ⟨135, false, (821989/1000000)⟩, ⟨134, false, (7807/12500)⟩, ⟨345, true, (178011/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 20, 24, 27, 29, 33, 34, 36, 38, 39, 40, 42, 49, 56, 60, 61, 62, 63, 64, 65, 66] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 101, [25, 30, 8, 6, 23], ⟨346, true, (242611/1000000)⟩⟩, ⟨.polynomial 4, [9, 30, 33, 4, 23], ⟨148, true, (18459/62500)⟩⟩, ⟨.polynomial 102, [1, 31, 34, 4, 24], ⟨468, true, (6911/40000)⟩⟩, ⟨.polynomial 85, [10, 30, 34, 13, 14], ⟨157, true, (255813/1000000)⟩⟩, ⟨.polynomial 103, [28, 17, 34, 32, 8], ⟨146, false, (241383/1000000)⟩⟩, ⟨.polynomial 104, [12, 24, 35, 1, 19], ⟨156, true, (13161/40000)⟩⟩, ⟨.polynomial 105, [26, 2, 34, 0, 19], ⟨145, true, (462541/1000000)⟩⟩, ⟨.polynomial 106, [2, 33, 5, 1, 0], ⟨168, false, (9117/40000)⟩⟩]
def state33 : List Endpoint := [⟨168, false, (9117/40000)⟩, ⟨145, true, (462541/1000000)⟩, ⟨156, true, (13161/40000)⟩, ⟨146, false, (241383/1000000)⟩, ⟨157, true, (255813/1000000)⟩, ⟨468, true, (6911/40000)⟩, ⟨148, true, (18459/62500)⟩, ⟨346, true, (242611/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 107, [8, 10, 9, 14, 20], ⟨56, true, (66781/250000)⟩⟩, ⟨.polynomial 108, [10, 39, 27, 8, 4], ⟨36, true, (73539/500000)⟩⟩, ⟨.polynomial 109, [0, 7, 43, 9, 19], ⟨46, true, (66877/500000)⟩⟩, ⟨.polynomial 110, [2, 41, 29, 17, 26], ⟨36, true, (153481/1000000)⟩⟩, ⟨.polynomial 111, [28, 17, 0, 39, 18], ⟨67, false, (164189/1000000)⟩⟩, ⟨.polynomial 112, [2, 7, 31, 15, 8], ⟨56, true, (311797/1000000)⟩⟩, ⟨.polynomial 113, [0, 11, 47, 16, 31], ⟨46, true, (5659/40000)⟩⟩, ⟨.polynomial 114, [0, 34, 33, 36, 2], ⟨146, true, (112033/500000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (112033/500000)⟩, ⟨46, true, (5659/40000)⟩, ⟨56, true, (311797/1000000)⟩, ⟨67, false, (164189/1000000)⟩, ⟨36, true, (153481/1000000)⟩, ⟨46, true, (66877/500000)⟩, ⟨36, true, (73539/500000)⟩, ⟨56, true, (66781/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨146, true, (112033/500000)⟩, ⟨67, false, (164189/1000000)⟩, ⟨168, false, (9117/40000)⟩, ⟨146, false, (241383/1000000)⟩, ⟨468, true, (6911/40000)⟩, ⟨16, true, (49001/500000)⟩, ⟨167, true, (9007/50000)⟩, ⟨467, true, (7209/62500)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 3, 8, 11, 13, 34, 35, 37, 49] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 114, [1, 3, 5, 7, 6], ⟨46, false, (157259/1000000)⟩⟩, ⟨.polynomial 115, [6, 5, 9, 1, 3], ⟨46, true, (82857/500000)⟩⟩]
def state35 : List Endpoint := [⟨46, true, (82857/500000)⟩, ⟨46, false, (157259/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmppp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  exact false_of_endpoints (index := areaIndex (0,4,6))
    (l := 0) (u := 1) (low := (82857/500000)) (high := (157259/1000000))
    hstate35 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmpppp
