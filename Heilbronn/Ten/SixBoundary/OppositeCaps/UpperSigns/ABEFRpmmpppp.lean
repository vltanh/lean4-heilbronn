module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmmpp

/-! The scalar contradiction of the AB/EF route Rpmmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpppp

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

def facts : List SFact := [Bracket.fact (3,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (0,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2346595875951/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-81450936733/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb3 := (Bracket.fact (2,6,8) false) :: tb2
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
  have hf4 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (6,0,3) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (7,0,4) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) ((hP 6).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,9)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (6,7,9)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb7 := (Bracket.fact (7,0,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb8 := (Bracket.fact (3,6,5) false) :: tb7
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
  have hf10 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,5) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,8,5) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb13 := (Bracket.fact (7,8,0) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb14 := (Bracket.fact (7,8,1) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb15 := (Bracket.fact (6,9,4) false) :: tb14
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
  have hf16 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb17 := (Bracket.fact (0,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht17
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb17 = some (Bracket.fact (2,7,9) true))
  let tb18 := (Bracket.fact (2,7,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (3,7,9) true) :=
    Plucker.infer_sound (p := ⟨3,0,6,7,9⟩) ht18
      (by decide : Plucker.infer ⟨3,0,6,7,9⟩ tb18 = some (Bracket.fact (3,7,9) true))
  let tb19 := (Bracket.fact (3,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,5,9), false, (1329069793/2761000000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,5,9), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (5,6,9), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (347/500)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (347/500)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 0 7 3 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 5 7 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (3,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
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
def terms : SignedPoly := earSupportTerms (1,5,4,6,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,0,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 0 9 4 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 3 5 0 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 4 1 3 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 4 7 0 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 5 6 0 3 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 5 7 0 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (0,1,9,6,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,0,4,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨4,0,3,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C95

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.1
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.2
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 6 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,6,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 50, 30], ⟨areaIndex (0,3,7), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [5, 28, 18], ⟨areaIndex (3,5,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [6, 33, 29], ⟨areaIndex (5,6,9), false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [5, 28, 27], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 3, [65, 55, 63, 61, 20], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [66, 54, 65, 60, 19], ⟨areaIndex (0,2,8), true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [65, 55, 0, 57, 22], ⟨areaIndex (0,1,8), true, (107453/1000000)⟩⟩, ⟨.polynomial 6, [61, 51, 59, 56, 19], ⟨areaIndex (0,5,6), true, (120173/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,5,6), true, (120173/1000000)⟩, ⟨areaIndex (0,1,8), true, (107453/1000000)⟩, ⟨areaIndex (0,2,8), true, (103239/1000000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩, ⟨areaIndex (5,6,9), false, (380989/1000000)⟩, ⟨areaIndex (3,5,6), false, (566989/1000000)⟩, ⟨areaIndex (0,3,7), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [69, 40, 3, 51, 22], ⟨areaIndex (2,3,1), true, (107401/1000000)⟩⟩, ⟨.polynomial 8, [66, 37, 4, 38, 14], ⟨areaIndex (0,3,9), true, (19703/125000)⟩⟩, ⟨.polynomial 9, [67, 37, 0, 41, 14], ⟨areaIndex (0,3,6), true, (144117/1000000)⟩⟩, ⟨.polynomial 10, [43, 38, 42, 39, 15], ⟨areaIndex (3,1,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 11, [63, 43, 4, 44, 26], ⟨areaIndex (5,1,6), true, (24951/200000)⟩⟩, ⟨.polynomial 12, [70, 33, 64, 42, 18], ⟨areaIndex (0,5,9), true, (147273/1000000)⟩⟩, ⟨.polynomial 13, [71, 33, 6, 44, 12], ⟨areaIndex (0,5,7), true, (16693/125000)⟩⟩, ⟨.polynomial 14, [7, 44, 1, 46, 29], ⟨areaIndex (5,6,9), true, (14203/100000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (5,6,9), true, (14203/100000)⟩, ⟨areaIndex (0,5,7), true, (16693/125000)⟩, ⟨areaIndex (0,5,9), true, (147273/1000000)⟩, ⟨areaIndex (5,1,6), true, (24951/200000)⟩, ⟨areaIndex (3,1,6), true, (120173/1000000)⟩, ⟨areaIndex (0,3,6), true, (144117/1000000)⟩, ⟨areaIndex (0,3,9), true, (19703/125000)⟩, ⟨areaIndex (2,3,1), true, (107401/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [30, 13, 2, 47, 45], ⟨areaIndex (0,5,6), false, (26373/62500)⟩⟩, ⟨.polynomial 15, [49, 36, 47, 4, 15], ⟨areaIndex (5,1,7), true, (26859/200000)⟩⟩, ⟨.polynomial 16, [48, 2, 47, 37, 16], ⟨areaIndex (5,7,9), true, (137129/1000000)⟩⟩, ⟨.polynomial 17, [14, 39, 65, 51, 22], ⟨areaIndex (0,5,1), true, (21567/200000)⟩⟩, ⟨.polynomial 18, [9, 46, 72, 51, 3], ⟨areaIndex (3,4,6), true, (78389/500000)⟩⟩, ⟨.polynomial 19, [11, 41, 67, 50, 30], ⟨areaIndex (3,1,9), true, (120003/1000000)⟩⟩, ⟨.polynomial 20, [42, 78, 0, 7, 51, 69, 27], ⟨areaIndex (0,7,9), true, (121523/1000000)⟩⟩, ⟨.polynomial 21, [54, 0, 50, 8, 52, 68, 22], ⟨areaIndex (5,6,9), true, (2007/12500)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (5,6,9), true, (2007/12500)⟩, ⟨areaIndex (0,7,9), true, (121523/1000000)⟩, ⟨areaIndex (3,1,9), true, (120003/1000000)⟩, ⟨areaIndex (3,4,6), true, (78389/500000)⟩, ⟨areaIndex (0,5,1), true, (21567/200000)⟩, ⟨areaIndex (5,7,9), true, (137129/1000000)⟩, ⟨areaIndex (5,1,7), true, (26859/200000)⟩, ⟨areaIndex (0,5,6), false, (26373/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [81, 60, 53, 83, 10, 15, 31], ⟨areaIndex (0,3,9), true, (172639/1000000)⟩⟩, ⟨.polynomial 23, [78, 56, 73, 59, 77, 57, 39], ⟨areaIndex (4,1,6), true, (14543/125000)⟩⟩, ⟨.polynomial 24, [67, 56, 50, 69, 63, 60, 31], ⟨areaIndex (2,4,7), true, (113949/1000000)⟩⟩, ⟨.polynomial 25, [81, 54, 53, 2, 79, 56, 33], ⟨areaIndex (0,5,6), true, (165197/1000000)⟩⟩, ⟨.polynomial 26, [71, 52, 58, 69, 67, 61, 30], ⟨areaIndex (2,3,7), true, (18223/100000)⟩⟩, ⟨.polynomial 27, [60, 53, 48, 62, 59, 3, 31], ⟨areaIndex (3,6,7), true, (132453/1000000)⟩⟩, ⟨.polynomial 28, [62, 82, 10, 9, 25, 56, 44], ⟨areaIndex (4,1,6), true, (126689/1000000)⟩⟩, ⟨.polynomial 29, [51, 10, 9, 57, 60, 0, 36], ⟨areaIndex (4,6,9), true, (19393/125000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,6,9), true, (19393/125000)⟩, ⟨areaIndex (4,1,6), true, (126689/1000000)⟩, ⟨areaIndex (3,6,7), true, (132453/1000000)⟩, ⟨areaIndex (2,3,7), true, (18223/100000)⟩, ⟨areaIndex (0,5,6), true, (165197/1000000)⟩, ⟨areaIndex (2,4,7), true, (113949/1000000)⟩, ⟨areaIndex (4,1,6), true, (14543/125000)⟩, ⟨areaIndex (0,3,9), true, (172639/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [12, 53, 25, 57, 81, 56, 32], ⟨areaIndex (0,4,7), true, (100751/1000000)⟩⟩, ⟨.polynomial 31, [66, 52, 2, 63, 21, 58, 29], ⟨areaIndex (3,4,6), true, (80123/500000)⟩⟩, ⟨.polynomial 32, [66, 79, 14, 4, 29, 53, 48], ⟨areaIndex (1,6,7), true, (101187/1000000)⟩⟩, ⟨.polynomial 33, [64, 80, 21, 5, 10, 54, 49], ⟨areaIndex (6,7,9), true, (114209/1000000)⟩⟩, ⟨.polynomial 34, [25, 88, 2], ⟨areaIndex (0,3,4), true, (397363/1000000)⟩⟩, ⟨.polynomial 35, [51, 22, 67], ⟨areaIndex (0,3,7), false, (649951/1000000)⟩⟩, ⟨.polynomial 36, [9, 77, 68], ⟨areaIndex (2,3,5), true, (36823/100000)⟩⟩, ⟨.polynomial 37, [12, 78, 64], ⟨areaIndex (2,4,5), true, (299949/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,4,5), true, (299949/1000000)⟩, ⟨areaIndex (2,3,5), true, (36823/100000)⟩, ⟨areaIndex (0,3,7), false, (649951/1000000)⟩, ⟨areaIndex (0,3,4), true, (397363/1000000)⟩, ⟨areaIndex (6,7,9), true, (114209/1000000)⟩, ⟨areaIndex (1,6,7), true, (101187/1000000)⟩, ⟨areaIndex (3,4,6), true, (80123/500000)⟩, ⟨areaIndex (0,4,7), true, (100751/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [78, 75, 5], ⟨areaIndex (2,1,7), true, (287187/1000000)⟩⟩, ⟨.polynomial 39, [7, 68, 9], ⟨areaIndex (3,4,9), true, (40839/100000)⟩⟩, ⟨.polynomial 40, [72, 12, 61], ⟨areaIndex (3,5,6), true, (318453/1000000)⟩⟩, ⟨.polynomial 41, [47, 70, 19], ⟨areaIndex (3,5,6), false, (499429/1000000)⟩⟩, ⟨.polynomial 41, [1, 48, 71], ⟨areaIndex (5,6,9), false, (10673/31250)⟩⟩, ⟨.polynomial 42, [33, 15, 10], ⟨areaIndex (3,1,7), true, (353813/1000000)⟩⟩, ⟨.polynomial 43, [16, 73, 10], ⟨areaIndex (3,7,9), true, (169831/500000)⟩⟩, ⟨.polynomial 44, [72, 71, 29], ⟨areaIndex (4,5,1), true, (64059/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,5,1), true, (64059/200000)⟩, ⟨areaIndex (3,7,9), true, (169831/500000)⟩, ⟨areaIndex (3,1,7), true, (353813/1000000)⟩, ⟨areaIndex (5,6,9), false, (10673/31250)⟩, ⟨areaIndex (3,5,6), false, (499429/1000000)⟩, ⟨areaIndex (3,5,6), true, (318453/1000000)⟩, ⟨areaIndex (3,4,9), true, (40839/100000)⟩, ⟨areaIndex (2,1,7), true, (287187/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [105, 52], ⟨areaIndex (0,3,9), true, (7327/40000)⟩⟩, ⟨.polynomial 46, [10, 57], ⟨areaIndex (2,3,4), true, (119863/1000000)⟩⟩, ⟨.polynomial 47, [76, 6], ⟨areaIndex (3,4,5), true, (17849/125000)⟩⟩, ⟨.polynomial 48, [1], ⟨areaIndex (2,3,1), true, (119863/1000000)⟩⟩, ⟨.polynomial 49, [32], ⟨areaIndex (0,3,1), true, (21567/200000)⟩⟩, ⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (135941/200000)⟩⟩, ⟨.polynomial 51, [3], ⟨areaIndex (3,5,1), false, (107151/125000)⟩⟩, ⟨.polynomial 51, [87], ⟨areaIndex (3,4,5), false, (153/500)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,4,5), false, (153/500)⟩, ⟨areaIndex (3,5,1), false, (107151/125000)⟩, ⟨areaIndex (3,4,1), false, (135941/200000)⟩, ⟨areaIndex (0,3,1), true, (21567/200000)⟩, ⟨areaIndex (2,3,1), true, (119863/1000000)⟩, ⟨areaIndex (3,4,5), true, (17849/125000)⟩, ⟨areaIndex (2,3,4), true, (119863/1000000)⟩, ⟨areaIndex (0,3,9), true, (7327/40000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [72, 96, 28, 114, 19, 6, 5], ⟨areaIndex (3,4,6), true, (32071/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [72, 0, 109, 46, 37, 89, 9], ⟨areaIndex (5,1,6), true, (13079/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [73, 1, 110, 47, 105, 12, 82], ⟨areaIndex (1,6,7), true, (60949/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [73, 16, 31, 48, 73], ⟨areaIndex (0,3,6), false, (78569/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 17, 32, 49, 106, 38, 80], ⟨areaIndex (1,6,9), true, (98089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [23, 31, 106, 50, 47, 90, 42], ⟨areaIndex (5,6,9), true, (218877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [72, 80, 106, 34, 123, 23, 104], ⟨areaIndex (2,3,6), true, (122203/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, false⟩, [8, 5, 51, 20, 76, 74], ⟨areaIndex (0,1,6), false, (103701/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,1,6), false, (103701/250000)⟩, ⟨areaIndex (2,3,6), true, (122203/1000000)⟩, ⟨areaIndex (5,6,9), true, (218877/1000000)⟩, ⟨areaIndex (1,6,9), true, (98089/1000000)⟩, ⟨areaIndex (0,3,6), false, (78569/200000)⟩, ⟨areaIndex (1,6,7), true, (60949/500000)⟩, ⟨areaIndex (5,1,6), true, (13079/62500)⟩, ⟨areaIndex (3,4,6), true, (32071/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,1, false⟩, [9, 6, 52, 21, 9], ⟨areaIndex (3,1,6), false, (329491/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [21, 84, 35, 95, 79, 5], ⟨areaIndex (0,3,7), false, (623219/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [22, 85, 36, 96, 123, 38], ⟨areaIndex (0,5,7), true, (159993/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [23, 86, 37, 97, 12, 2], ⟨areaIndex (3,1,7), false, (299659/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [24, 87, 38, 98, 100, 10], ⟨areaIndex (5,1,7), true, (168199/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [25, 88, 39, 99, 98, 7], ⟨areaIndex (5,7,9), true, (169989/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [74, 8, 97, 27, 84, 56], ⟨areaIndex (0,5,6), false, (33527/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [75, 9, 98, 28, 18, 51, 117], ⟨areaIndex (0,1,6), true, (12393/125000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,1,6), true, (12393/125000)⟩, ⟨areaIndex (0,5,6), false, (33527/100000)⟩, ⟨areaIndex (5,7,9), true, (169989/1000000)⟩, ⟨areaIndex (5,1,7), true, (168199/1000000)⟩, ⟨areaIndex (3,1,7), false, (299659/500000)⟩, ⟨areaIndex (0,5,7), true, (159993/1000000)⟩, ⟨areaIndex (0,3,7), false, (623219/1000000)⟩, ⟨areaIndex (3,1,6), false, (329491/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,4, false⟩, [76, 10, 99, 29, 21, 30], ⟨areaIndex (3,4,6), true, (190351/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,5, true⟩, [77, 11, 100, 30, 77], ⟨areaIndex (3,5,6), false, (55139/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [78, 12, 101, 31, 106, 52], ⟨areaIndex (3,1,6), true, (68233/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [79, 13, 102, 32, 19, 76], ⟨areaIndex (4,5,6), false, (370943/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [80, 14, 103, 33, 22, 28, 99], ⟨areaIndex (4,1,6), false, (114703/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [81, 15, 104, 34, 22, 97], ⟨areaIndex (5,1,6), false, (13979/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [82, 8, 31, 108, 82], ⟨areaIndex (3,7,9), false, (49/100)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 5,9, true⟩, [83, 9, 32, 109, 83], ⟨areaIndex (5,7,9), false, (320327/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (5,7,9), false, (320327/1000000)⟩, ⟨areaIndex (3,7,9), false, (49/100)⟩, ⟨areaIndex (5,1,6), false, (13979/40000)⟩, ⟨areaIndex (4,1,6), false, (114703/500000)⟩, ⟨areaIndex (4,5,6), false, (370943/1000000)⟩, ⟨areaIndex (3,1,6), true, (68233/500000)⟩, ⟨areaIndex (3,5,6), false, (55139/125000)⟩, ⟨areaIndex (3,4,6), true, (190351/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [12, 21, 50, 5, 109, 100, 10], ⟨areaIndex (5,6,9), true, (23277/100000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,1, true⟩, [2, 45, 108, 51, 29, 40, 117], ⟨areaIndex (2,1,6), true, (136117/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [84, 13, 106, 107, 134, 54, 10], ⟨areaIndex (0,6,7), true, (105657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [85, 14, 107, 108, 43, 124], ⟨areaIndex (2,4,7), true, (1463/12500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [8, 103, 106, 109, 34, 45, 21], ⟨areaIndex (2,3,7), true, (91359/500000)⟩⟩, ⟨.polynomial 52, [7, 21], ⟨areaIndex (0,5,1), false, (45051/100000)⟩⟩, ⟨.polynomial 53, [20, 3, 56], ⟨areaIndex (0,3,6), false, (385109/1000000)⟩⟩, ⟨.polynomial 54, [54, 20, 112], ⟨areaIndex (0,4,5), true, (22109/62500)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,4,5), true, (22109/62500)⟩, ⟨areaIndex (0,3,6), false, (385109/1000000)⟩, ⟨areaIndex (0,5,1), false, (45051/100000)⟩, ⟨areaIndex (2,3,7), true, (91359/500000)⟩, ⟨areaIndex (2,4,7), true, (1463/12500)⟩, ⟨areaIndex (0,6,7), true, (105657/1000000)⟩, ⟨areaIndex (2,1,6), true, (136117/1000000)⟩, ⟨areaIndex (5,6,9), true, (23277/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [3, 127, 118], ⟨areaIndex (2,3,5), true, (184359/500000)⟩⟩, ⟨.polynomial 56, [5, 128, 114], ⟨areaIndex (2,4,5), true, (947/3125)⟩⟩, ⟨.polynomial 57, [130, 8, 32], ⟨areaIndex (2,5,1), true, (438381/1000000)⟩⟩, ⟨.polynomial 58, [9, 126, 32], ⟨areaIndex (2,1,7), true, (70203/200000)⟩⟩, ⟨.polynomial 59, [19, 17, 61], ⟨areaIndex (3,4,1), true, (226753/500000)⟩⟩, ⟨.polynomial 60, [19, 123, 112], ⟨areaIndex (3,6,7), false, (31889/125000)⟩⟩, ⟨.polynomial 1, [98, 121, 13], ⟨areaIndex (3,5,6), false, (427219/1000000)⟩⟩, ⟨.polynomial 2, [120, 119, 26], ⟨areaIndex (4,5,1), true, (354199/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,5,1), true, (354199/1000000)⟩, ⟨areaIndex (3,5,6), false, (427219/1000000)⟩, ⟨areaIndex (3,6,7), false, (31889/125000)⟩, ⟨areaIndex (3,4,1), true, (226753/500000)⟩, ⟨areaIndex (2,1,7), true, (70203/200000)⟩, ⟨areaIndex (2,5,1), true, (438381/1000000)⟩, ⟨areaIndex (2,4,5), true, (947/3125)⟩, ⟨areaIndex (2,3,5), true, (184359/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 3, [157, 76, 155, 153, 112], ⟨areaIndex (0,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 61, [158, 126, 48, 8, 111], ⟨areaIndex (2,3,9), true, (150693/1000000)⟩⟩, ⟨.polynomial 8, [155, 76, 1, 127, 43], ⟨areaIndex (0,3,9), true, (184651/1000000)⟩⟩, ⟨.polynomial 9, [156, 126, 0, 56, 103], ⟨areaIndex (0,3,6), true, (81903/500000)⟩⟩, ⟨.polynomial 10, [104, 35, 132, 127, 57], ⟨areaIndex (3,1,9), false, (115283/200000)⟩⟩, ⟨.polynomial 12, [158, 121, 81, 130, 46], ⟨areaIndex (0,5,9), true, (162597/1000000)⟩⟩, ⟨.polynomial 13, [159, 121, 74, 132, 7], ⟨areaIndex (0,5,7), true, (37407/200000)⟩⟩, ⟨.polynomial 15, [135, 122, 133, 45, 8], ⟨areaIndex (5,1,7), true, (49157/250000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,1,7), true, (49157/250000)⟩, ⟨areaIndex (0,5,7), true, (37407/200000)⟩, ⟨areaIndex (0,5,9), true, (162597/1000000)⟩, ⟨areaIndex (3,1,9), false, (115283/200000)⟩, ⟨areaIndex (0,3,6), true, (81903/500000)⟩, ⟨areaIndex (0,3,9), true, (184651/1000000)⟩, ⟨areaIndex (2,3,9), true, (150693/1000000)⟩, ⟨areaIndex (0,3,1), true, (108073/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 16, [134, 23, 133, 123, 9], ⟨areaIndex (5,7,9), true, (40349/200000)⟩⟩, ⟨.polynomial 62, [164, 125, 151, 14, 19], ⟨areaIndex (2,1,9), true, (54847/500000)⟩⟩, ⟨.polynomial 17, [9, 126, 152, 138, 5], ⟨areaIndex (0,5,1), true, (2022/15625)⟩⟩, ⟨.polynomial 17, [10, 127, 153, 139, 21], ⟨areaIndex (3,1,9), true, (82787/500000)⟩⟩, ⟨.polynomial 63, [1, 77, 36, 12, 30], ⟨areaIndex (0,4,1), true, (36849/250000)⟩⟩, ⟨.polynomial 64, [13, 48, 78, 129, 31], ⟨areaIndex (4,1,9), true, (16641/125000)⟩⟩, ⟨.polynomial 65, [10, 129, 27, 67, 16], ⟨areaIndex (0,5,6), true, (38321/200000)⟩⟩, ⟨.polynomial 66, [24, 66, 0, 138, 68], ⟨areaIndex (0,6,9), false, (89267/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,6,9), false, (89267/250000)⟩, ⟨areaIndex (0,5,6), true, (38321/200000)⟩, ⟨areaIndex (4,1,9), true, (16641/125000)⟩, ⟨areaIndex (0,4,1), true, (36849/250000)⟩, ⟨areaIndex (3,1,9), true, (82787/500000)⟩, ⟨areaIndex (0,5,1), true, (2022/15625)⟩, ⟨areaIndex (2,1,9), true, (54847/500000)⟩, ⟨areaIndex (5,7,9), true, (40349/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [164, 54, 40, 138, 35], ⟨areaIndex (0,5,6), true, (205411/1000000)⟩⟩, ⟨.polynomial 67, [165, 55, 41, 139, 42], ⟨areaIndex (4,1,6), true, (140551/1000000)⟩⟩, ⟨.polynomial 67, [43, 37, 166, 56, 140], ⟨areaIndex (0,1,6), false, (205919/1000000)⟩⟩, ⟨.polynomial 68, [72, 1, 40, 141, 37], ⟨areaIndex (3,4,6), true, (11851/50000)⟩⟩, ⟨.polynomial 69, [73, 55, 143, 58, 71], ⟨areaIndex (3,1,6), true, (74221/500000)⟩⟩, ⟨.polynomial 70, [137, 17, 9, 4, 146, 45, 62], ⟨areaIndex (0,6,9), true, (27543/200000)⟩⟩, ⟨.polynomial 71, [22, 0, 4, 16, 144, 164, 40], ⟨areaIndex (0,4,9), true, (55843/200000)⟩⟩, ⟨.polynomial 22, [176, 13, 148, 178, 17, 67, 126], ⟨areaIndex (0,3,9), true, (190817/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,9), true, (190817/1000000)⟩, ⟨areaIndex (0,4,9), true, (55843/200000)⟩, ⟨areaIndex (0,6,9), true, (27543/200000)⟩, ⟨areaIndex (3,1,6), true, (74221/500000)⟩, ⟨areaIndex (3,4,6), true, (11851/50000)⟩, ⟨areaIndex (0,1,6), false, (205919/1000000)⟩, ⟨areaIndex (4,1,6), true, (140551/1000000)⟩, ⟨areaIndex (0,5,6), true, (205411/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 23, [11, 77, 48, 69, 172, 152, 134], ⟨areaIndex (4,1,6), true, (143341/1000000)⟩⟩, ⟨.polynomial 72, [173, 150, 3, 70, 2, 78, 135], ⟨areaIndex (4,6,9), true, (98759/500000)⟩⟩, ⟨.polynomial 24, [163, 152, 146, 33, 30, 71, 67], ⟨areaIndex (2,4,7), true, (3613/25000)⟩⟩, ⟨.polynomial 73, [16, 150, 143, 23, 169, 80, 58], ⟨areaIndex (0,5,9), true, (34529/200000)⟩⟩, ⟨.polynomial 25, [36, 151, 150, 4, 176, 153, 53], ⟨areaIndex (3,4,9), true, (449423/1000000)⟩⟩, ⟨.polynomial 74, [144, 5, 42, 154, 22, 152, 46], ⟨areaIndex (0,5,6), true, (221359/1000000)⟩⟩, ⟨.polynomial 75, [36, 153, 152, 28, 166, 1, 130], ⟨areaIndex (2,4,6), true, (14877/100000)⟩⟩, ⟨.polynomial 76, [68, 156, 146, 19, 23, 154, 48], ⟨areaIndex (5,1,6), true, (241391/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,1,6), true, (241391/1000000)⟩, ⟨areaIndex (2,4,6), true, (14877/100000)⟩, ⟨areaIndex (0,5,6), true, (221359/1000000)⟩, ⟨areaIndex (3,4,9), true, (449423/1000000)⟩, ⟨areaIndex (0,5,9), true, (34529/200000)⟩, ⟨areaIndex (2,4,7), true, (3613/25000)⟩, ⟨areaIndex (4,6,9), true, (98759/500000)⟩, ⟨areaIndex (4,1,6), true, (143341/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [85, 152, 147, 35, 158, 7, 130], ⟨areaIndex (3,6,7), true, (14789/100000)⟩⟩, ⟨.polynomial 77, [86, 19, 156, 33, 158, 8, 75], ⟨areaIndex (5,6,9), true, (257191/1000000)⟩⟩, ⟨.polynomial 77, [85, 76, 87, 20, 157, 34, 159], ⟨areaIndex (4,1,6), false, (225949/1000000)⟩⟩, ⟨.polynomial 78, [190, 9, 25, 183, 177, 4, 0], ⟨areaIndex (0,2,9), true, (1173/6250)⟩⟩, ⟨.polynomial 79, [25, 154, 60, 157, 6, 156, 54], ⟨areaIndex (0,4,7), true, (119727/1000000)⟩⟩, ⟨.polynomial 80, [36, 3, 25, 7, 179, 90, 55], ⟨areaIndex (0,3,9), true, (134577/500000)⟩⟩, ⟨.polynomial 81, [161, 31, 16, 164, 0, 153, 54], ⟨areaIndex (0,3,6), true, (172427/1000000)⟩⟩, ⟨.polynomial 33, [164, 52, 11, 6, 1, 154, 149], ⟨areaIndex (6,7,9), true, (70673/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (6,7,9), true, (70673/500000)⟩, ⟨areaIndex (0,3,6), true, (172427/1000000)⟩, ⟨areaIndex (0,3,9), true, (134577/500000)⟩, ⟨areaIndex (0,4,7), true, (119727/1000000)⟩, ⟨areaIndex (0,2,9), true, (1173/6250)⟩, ⟨areaIndex (4,1,6), false, (225949/1000000)⟩, ⟨areaIndex (5,6,9), true, (257191/1000000)⟩, ⟨areaIndex (3,6,7), true, (14789/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 82, [1, 10, 93], ⟨areaIndex (0,3,5), true, (712239/1000000)⟩⟩, ⟨.polynomial 82, [151, 11, 94], ⟨areaIndex (0,3,6), false, (336683/1000000)⟩⟩, ⟨.polynomial 35, [152, 35, 168], ⟨areaIndex (0,3,7), false, (29823/50000)⟩⟩, ⟨.polynomial 83, [1, 27, 166], ⟨areaIndex (0,3,9), false, (600751/1000000)⟩⟩, ⟨.polynomial 84, [24, 23, 19], ⟨areaIndex (3,4,1), true, (528803/1000000)⟩⟩, ⟨.polynomial 39, [25, 168, 19], ⟨areaIndex (3,4,9), true, (263769/500000)⟩⟩, ⟨.polynomial 85, [99, 25, 14], ⟨areaIndex (3,5,1), true, (354143/500000)⟩⟩, ⟨.polynomial 40, [173, 14, 162], ⟨areaIndex (3,5,6), true, (33389/100000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,5,6), true, (33389/100000)⟩, ⟨areaIndex (3,5,1), true, (354143/500000)⟩, ⟨areaIndex (3,4,9), true, (263769/500000)⟩, ⟨areaIndex (3,4,1), true, (528803/1000000)⟩, ⟨areaIndex (0,3,9), false, (600751/1000000)⟩, ⟨areaIndex (0,3,7), false, (29823/50000)⟩, ⟨areaIndex (0,3,6), false, (336683/1000000)⟩, ⟨areaIndex (0,3,5), true, (712239/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [148, 171, 14], ⟨areaIndex (3,5,6), false, (201399/500000)⟩⟩, ⟨.polynomial 43, [16, 172, 9], ⟨areaIndex (3,7,9), true, (95559/250000)⟩⟩, ⟨.polynomial 44, [171, 170, 42], ⟨areaIndex (4,5,1), true, (95657/250000)⟩⟩, ⟨.polynomial 86, [32, 9], ⟨areaIndex (0,3,1), false, (38367/125000)⟩⟩, ⟨.polynomial 87, [18, 77], ⟨areaIndex (0,5,9), true, (172901/1000000)⟩⟩, ⟨.polynomial 47, [175, 4], ⟨areaIndex (3,4,5), true, (84573/500000)⟩⟩, ⟨.polynomial 49, [43], ⟨areaIndex (0,3,1), true, (2022/15625)⟩⟩, ⟨.polynomial 49, [3], ⟨areaIndex (0,5,1), false, (38367/125000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,5,1), false, (38367/125000)⟩, ⟨areaIndex (0,3,1), true, (2022/15625)⟩, ⟨areaIndex (3,4,5), true, (84573/500000)⟩, ⟨areaIndex (0,5,9), true, (172901/1000000)⟩, ⟨areaIndex (0,3,1), false, (38367/125000)⟩, ⟨areaIndex (4,5,1), true, (95657/250000)⟩, ⟨areaIndex (3,7,9), true, (95559/250000)⟩, ⟨areaIndex (3,5,6), false, (201399/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 50, [5], ⟨areaIndex (3,4,1), false, (154343/250000)⟩⟩, ⟨.polynomial 50, [12], ⟨areaIndex (4,5,1), false, (471197/1000000)⟩⟩, ⟨.polynomial 51, [4], ⟨areaIndex (3,5,1), false, (415427/500000)⟩⟩, ⟨.polynomial 51, [12], ⟨areaIndex (3,4,5), false, (145857/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [170, 12, 30, 21, 170], ⟨areaIndex (0,3,6), false, (160623/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [18, 28, 74, 22, 8, 186, 52], ⟨areaIndex (5,6,9), true, (136773/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [166, 183, 197, 35, 26, 39, 9], ⟨areaIndex (0,7,9), true, (94611/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [6, 38, 42, 43, 9, 4], ⟨areaIndex (3,5,6), false, (198753/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,5,6), false, (198753/500000)⟩, ⟨areaIndex (0,7,9), true, (94611/500000)⟩, ⟨areaIndex (5,6,9), true, (136773/500000)⟩, ⟨areaIndex (0,3,6), false, (160623/500000)⟩, ⟨areaIndex (3,4,5), false, (145857/500000)⟩, ⟨areaIndex (3,5,1), false, (415427/500000)⟩, ⟨areaIndex (4,5,1), false, (471197/1000000)⟩, ⟨areaIndex (3,4,1), false, (154343/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [7, 39, 43, 44, 4, 6], ⟨areaIndex (4,5,6), false, (31623/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [8, 40, 44, 45, 18, 14], ⟨areaIndex (5,1,6), true, (256449/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [2, 181, 33, 192, 176, 5], ⟨areaIndex (0,3,7), false, (270763/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [3, 182, 34, 193, 26, 37], ⟨areaIndex (0,5,7), true, (218423/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [4, 183, 35, 194, 14, 190], ⟨areaIndex (4,5,7), true, (104847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [5, 184, 36, 195, 22, 3], ⟨areaIndex (5,1,7), true, (56427/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [6, 185, 37, 196, 195, 8], ⟨areaIndex (5,7,9), true, (45273/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [171, 9, 194, 23, 30, 33], ⟨areaIndex (0,3,6), true, (41463/200000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,6), true, (41463/200000)⟩, ⟨areaIndex (5,7,9), true, (45273/200000)⟩, ⟨areaIndex (5,1,7), true, (56427/250000)⟩, ⟨areaIndex (4,5,7), true, (104847/1000000)⟩, ⟨areaIndex (0,5,7), true, (218423/1000000)⟩, ⟨areaIndex (0,3,7), false, (270763/500000)⟩, ⟨areaIndex (5,1,6), true, (256449/1000000)⟩, ⟨areaIndex (4,5,6), false, (31623/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [172, 10, 195, 24, 182, 19], ⟨areaIndex (0,5,6), false, (151459/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,7, false⟩, [173, 11, 196, 25, 6, 5, 10], ⟨areaIndex (0,6,7), false, (61819/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,4, false⟩, [174, 12, 197, 26, 20, 28], ⟨areaIndex (3,4,6), true, (254811/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [175, 13, 198, 27, 28, 63], ⟨areaIndex (3,1,6), true, (160897/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [176, 14, 199, 28, 19, 25, 62], ⟨areaIndex (4,1,6), false, (80539/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [177, 6, 27, 203, 22, 66, 219], ⟨areaIndex (0,1,7), true, (61213/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [178, 7, 28, 204, 178], ⟨areaIndex (3,7,9), false, (54203/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,1, true⟩, [0, 39, 202, 46, 24, 1, 221], ⟨areaIndex (0,1,6), true, (55589/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,1,6), true, (55589/500000)⟩, ⟨areaIndex (3,7,9), false, (54203/125000)⟩, ⟨areaIndex (0,1,7), true, (61213/500000)⟩, ⟨areaIndex (4,1,6), false, (80539/500000)⟩, ⟨areaIndex (3,1,6), true, (160897/1000000)⟩, ⟨areaIndex (3,4,6), true, (254811/1000000)⟩, ⟨areaIndex (0,6,7), false, (61819/500000)⟩, ⟨areaIndex (0,5,6), false, (151459/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 10, 200, 11, 228, 50, 0], ⟨areaIndex (0,6,7), true, (61189/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,6, true⟩, [16, 196, 199, 12, 6, 33], ⟨areaIndex (3,6,7), true, (17313/100000)⟩⟩, ⟨.polynomial 88, [10, 52, 34], ⟨areaIndex (0,3,5), true, (190641/250000)⟩⟩, ⟨.polynomial 53, [11, 2, 1], ⟨areaIndex (0,3,7), true, (502823/1000000)⟩⟩, ⟨.polynomial 53, [17, 3, 2], ⟨areaIndex (0,3,6), false, (123009/500000)⟩⟩, ⟨.polynomial 54, [48, 17, 16], ⟨areaIndex (0,4,5), true, (442997/1000000)⟩⟩, ⟨.polynomial 59, [11, 10, 61], ⟨areaIndex (3,4,1), true, (559049/1000000)⟩⟩, ⟨.polynomial 59, [30, 11, 62], ⟨areaIndex (3,4,6), false, (156567/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,6), false, (156567/500000)⟩, ⟨areaIndex (3,4,1), true, (559049/1000000)⟩, ⟨areaIndex (0,4,5), true, (442997/1000000)⟩, ⟨areaIndex (0,3,6), false, (123009/500000)⟩, ⟨areaIndex (0,3,7), true, (502823/1000000)⟩, ⟨areaIndex (0,3,5), true, (190641/250000)⟩, ⟨areaIndex (3,6,7), true, (17313/100000)⟩, ⟨areaIndex (0,6,7), true, (61189/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [214, 6, 203], ⟨areaIndex (3,5,6), true, (35913/100000)⟩⟩, ⟨.polynomial 89, [17, 52, 5, 237, 15], ⟨areaIndex (0,3,4), true, (289489/500000)⟩⟩, ⟨.polynomial 90, [7, 232, 35, 37, 34], ⟨areaIndex (0,3,9), true, (6079/20000)⟩⟩, ⟨.polynomial 90, [8, 233, 36, 38, 47], ⟨areaIndex (0,5,1), true, (77647/500000)⟩⟩, ⟨.polynomial 91, [6, 12, 240, 0, 19], ⟨areaIndex (0,4,1), true, (210267/1000000)⟩⟩, ⟨.polynomial 92, [3, 4, 21, 39, 203], ⟨areaIndex (3,4,6), true, (55447/200000)⟩⟩, ⟨.polynomial 92, [204, 6, 22, 40, 5], ⟨areaIndex (0,3,4), false, (333297/500000)⟩⟩, ⟨.polynomial 93, [5, 218, 4, 1, 10], ⟨areaIndex (3,4,9), true, (561383/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,4,9), true, (561383/1000000)⟩, ⟨areaIndex (0,3,4), false, (333297/500000)⟩, ⟨areaIndex (3,4,6), true, (55447/200000)⟩, ⟨areaIndex (0,4,1), true, (210267/1000000)⟩, ⟨areaIndex (0,5,1), true, (77647/500000)⟩, ⟨areaIndex (0,3,9), true, (6079/20000)⟩, ⟨areaIndex (0,3,4), true, (289489/500000)⟩, ⟨areaIndex (3,5,6), true, (35913/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 94, [42, 219, 0, 7, 196], ⟨areaIndex (3,4,6), true, (72159/250000)⟩⟩, ⟨.polynomial 95, [4, 0, 245, 10, 20], ⟨areaIndex (0,3,4), true, (13991/20000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,3,4), true, (13991/20000)⟩, ⟨areaIndex (3,4,6), true, (72159/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS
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
  exact false_of_endpoints (index := areaIndex (0,3,4))
    (l := 0) (u := 3) (low := (13991/20000)) (high := (333297/500000))
    hstate24 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmmpppp
