module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEFBoundsRpmpppmmm

/-! The scalar contradiction of the AB/EF route Rpmpppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmpppmmmm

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

def facts : List SFact := [Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmpppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-29578445842577/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((12181505244009/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((815850530919/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3242222913179/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((160545871243/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-234485539059129/2761000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((287207351738371/3465055000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (7,0,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 0) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (5,0,8)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,0,8) true
    change 0 < sarea (W 7) (W 0) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (7,0,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,0,3) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (1,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,0,4) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb12 := (Bracket.fact (6,9,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb13 := (Bracket.fact (3,6,5) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb14 := (Bracket.fact (6,2,1) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb15 := (Bracket.fact (7,2,5) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,2,8)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (7,2,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb17 := (Bracket.fact (4,6,0) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb18 := (Bracket.fact (6,8,2) false) :: tb17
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
  have hf20 : SFact.Holds W (Bracket.fact (7,9,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 3) (by decide) (by decide)) ((hQ 3).le) (p.vertex_edge_nonneg 3 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,8)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,9,8)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (7,9,8) true
    change 0 < sarea (W 7) (W 9) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (7,9,8) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,8,9), false, (44213845157/63001000000)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (4,5,8), false, (5879957/12550000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,5,8), false, (566697/1000000)⟩, ⟨areaIndex (3,4,9), false, (52809469357/63001000000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (566697/1000000)⟩, ⟨areaIndex (2,8,9), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (338257834961/605000000000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,8,9), true, (279/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,1,8), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (433303/1000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (433303/1000000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmpppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (44213845157/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((44213845157/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (5879957/12550000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((5879957/12550000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (566697/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((566697/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52809469357/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52809469357/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (566697/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((566697/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (338257834961/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((338257834961/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 2 8 true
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
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (433303/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-433303/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 2 4 1 false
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
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (433303/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-433303/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,3,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 5 6 0 2 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.six 5 8 4 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (2,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,1,7,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,3,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C101

namespace C102
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C102

namespace C103
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C104

namespace C105
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C106

namespace C107
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C108

namespace C109
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C110

namespace C111
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C112

namespace C113
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C116

namespace C117
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C118

namespace C119
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C119

namespace C120
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨9,2,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C126

namespace C127
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C127

namespace C128
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C128

namespace C129
def rel : Relation := Relation.six 5 7 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C129

namespace C130
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C130

namespace C131
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C131

namespace C132
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C133

namespace C134
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨4,1,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨1,0,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨7,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C144

namespace C145
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C145

namespace C146
def rel : Relation := Relation.six 4 7 0 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C146

namespace C147
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C147

namespace C148
def rel : Relation := Relation.six 7 9 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C148

namespace C149
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C149

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C62.terms (by simpa [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C63.terms (by
      have h := p.upper_area.1
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have h := p.upper_area.2
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C67.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel false (by decide) (by decide +kernel),
    equation_clause hs C102.rel false (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel false (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel false (by decide) (by decide +kernel),
    equation_clause hs C109.rel true (by decide) (by decide +kernel),
    equation_clause hs C110.rel false (by decide) (by decide +kernel),
    equation_clause hs C111.rel true (by decide) (by decide +kernel),
    equation_clause hs C112.rel false (by decide) (by decide +kernel),
    equation_clause hs C113.rel true (by decide) (by decide +kernel),
    equation_clause hs C114.rel true (by decide) (by decide +kernel),
    equation_clause hs C115.rel true (by decide) (by decide +kernel),
    equation_clause hs C116.rel false (by decide) (by decide +kernel),
    equation_clause hs C117.rel true (by decide) (by decide +kernel),
    equation_clause hs C118.rel true (by decide) (by decide +kernel),
    equation_clause hs C119.rel true (by decide) (by decide +kernel),
    equation_clause hs C120.rel true (by decide) (by decide +kernel),
    equation_clause hs C121.rel true (by decide) (by decide +kernel),
    equation_clause hs C122.rel true (by decide) (by decide +kernel),
    equation_clause hs C123.rel false (by decide) (by decide +kernel),
    equation_clause hs C124.rel false (by decide) (by decide +kernel),
    equation_clause hs C125.rel false (by decide) (by decide +kernel),
    equation_clause hs C126.rel false (by decide) (by decide +kernel),
    equation_clause hs C127.rel true (by decide) (by decide +kernel),
    equation_clause hs C128.rel false (by decide) (by decide +kernel),
    equation_clause hs C129.rel true (by decide) (by decide +kernel),
    equation_clause hs C130.rel false (by decide) (by decide +kernel),
    equation_clause hs C131.rel false (by decide) (by decide +kernel),
    equation_clause hs C132.rel true (by decide) (by decide +kernel),
    equation_clause hs C133.rel true (by decide) (by decide +kernel),
    equation_clause hs C134.rel true (by decide) (by decide +kernel),
    equation_clause hs C135.rel true (by decide) (by decide +kernel),
    equation_clause hs C136.rel true (by decide) (by decide +kernel),
    equation_clause hs C137.rel false (by decide) (by decide +kernel),
    equation_clause hs C138.rel true (by decide) (by decide +kernel),
    equation_clause hs C139.rel true (by decide) (by decide +kernel),
    equation_clause hs C140.rel true (by decide) (by decide +kernel),
    equation_clause hs C141.rel false (by decide) (by decide +kernel),
    equation_clause hs C142.rel false (by decide) (by decide +kernel),
    equation_clause hs C143.rel false (by decide) (by decide +kernel),
    equation_clause hs C144.rel false (by decide) (by decide +kernel),
    equation_clause hs C145.rel false (by decide) (by decide +kernel),
    equation_clause hs C146.rel false (by decide) (by decide +kernel),
    equation_clause hs C147.rel false (by decide) (by decide +kernel),
    equation_clause hs C148.rel false (by decide) (by decide +kernel),
    equation_clause hs C149.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 32, 27], ⟨areaIndex (1,7,9), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [85, 59, 82, 61, 22], ⟨areaIndex (2,5,8), true, (150417/1000000)⟩⟩, ⟨.polynomial 2, [87, 54, 85, 59, 16], ⟨areaIndex (0,2,9), true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [68, 58, 64, 63, 16], ⟨areaIndex (2,3,5), true, (29603/250000)⟩⟩, ⟨.polynomial 4, [66, 61, 65, 62, 13], ⟨areaIndex (2,3,4), true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [65, 54, 62, 61, 16], ⟨areaIndex (2,4,6), true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [86, 52, 82, 54, 24], ⟨areaIndex (3,5,8), true, (140753/1000000)⟩⟩, ⟨.polynomial 7, [2, 40, 64, 55, 22], ⟨areaIndex (3,4,9), true, (73633/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,9), true, (73633/250000)⟩, ⟨areaIndex (3,5,8), true, (140753/1000000)⟩, ⟨areaIndex (2,4,6), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (103239/1000000)⟩, ⟨areaIndex (2,3,5), true, (29603/250000)⟩, ⟨areaIndex (0,2,9), true, (103239/1000000)⟩, ⟨areaIndex (2,5,8), true, (150417/1000000)⟩, ⟨areaIndex (1,7,9), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 34, 65, 54, 14], ⟨areaIndex (2,4,8), true, (348/3125)⟩⟩, ⟨.polynomial 9, [3, 43, 0, 45, 24], ⟨areaIndex (4,6,8), true, (93619/1000000)⟩⟩, ⟨.polynomial 10, [1, 43, 67, 44, 25], ⟨areaIndex (4,8,9), true, (147813/500000)⟩⟩, ⟨.polynomial 11, [70, 38, 68, 43, 12], ⟨areaIndex (2,4,7), true, (180709/1000000)⟩⟩, ⟨.polynomial 12, [59, 46, 58, 49, 20], ⟨areaIndex (4,1,8), true, (127369/500000)⟩⟩, ⟨.polynomial 13, [60, 40, 5, 45, 14], ⟨areaIndex (3,4,7), true, (29041/250000)⟩⟩, ⟨.polynomial 14, [94, 49, 89, 58, 22], ⟨areaIndex (0,5,7), true, (23379/200000)⟩⟩, ⟨.polynomial 15, [95, 49, 90, 8, 23], ⟨areaIndex (0,5,8), true, (282623/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,8), true, (282623/1000000)⟩, ⟨areaIndex (0,5,7), true, (23379/200000)⟩, ⟨areaIndex (3,4,7), true, (29041/250000)⟩, ⟨areaIndex (4,1,8), true, (127369/500000)⟩, ⟨areaIndex (2,4,7), true, (180709/1000000)⟩, ⟨areaIndex (4,8,9), true, (147813/500000)⟩, ⟨areaIndex (4,6,8), true, (93619/1000000)⟩, ⟨areaIndex (2,4,8), true, (348/3125)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 49, 71, 64, 31], ⟨areaIndex (3,5,9), true, (32193/250000)⟩⟩, ⟨.polynomial 17, [15, 50, 72, 51, 32], ⟨areaIndex (5,8,9), true, (66543/500000)⟩⟩, ⟨.polynomial 18, [63, 53, 62, 55, 26], ⟨areaIndex (5,1,7), true, (23379/200000)⟩⟩, ⟨.polynomial 19, [64, 53, 12, 56, 27], ⟨areaIndex (5,1,8), true, (282623/1000000)⟩⟩, ⟨.polynomial 20, [103, 51, 87, 79, 30], ⟨areaIndex (0,4,1), true, (29251/250000)⟩⟩, ⟨.polynomial 21, [63, 52, 62, 8, 28], ⟨areaIndex (1,8,9), true, (21237/125000)⟩⟩, ⟨.polynomial 22, [98, 56, 6, 68, 27], ⟨areaIndex (0,4,8), true, (9187/50000)⟩⟩, ⟨.polynomial 23, [69, 1, 65, 12, 25], ⟨areaIndex (3,8,9), true, (130519/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,8,9), true, (130519/1000000)⟩, ⟨areaIndex (0,4,8), true, (9187/50000)⟩, ⟨areaIndex (1,8,9), true, (21237/125000)⟩, ⟨areaIndex (0,4,1), true, (29251/250000)⟩, ⟨areaIndex (5,1,8), true, (282623/1000000)⟩, ⟨areaIndex (5,1,7), true, (23379/200000)⟩, ⟨areaIndex (5,8,9), true, (66543/500000)⟩, ⟨areaIndex (3,5,9), true, (32193/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [21, 55, 91, 81, 40], ⟨areaIndex (2,1,9), true, (55607/500000)⟩⟩, ⟨.polynomial 25, [56, 107, 0, 99, 82, 95, 39], ⟨areaIndex (0,6,9), true, (719/6250)⟩⟩, ⟨.polynomial 26, [17, 0, 15, 108, 83, 92, 35], ⟨areaIndex (0,4,6), true, (119619/1000000)⟩⟩, ⟨.polynomial 27, [75, 97, 64, 105, 72, 0, 34], ⟨areaIndex (0,5,6), true, (118341/1000000)⟩⟩, ⟨.polynomial 28, [59, 109, 3, 5, 85, 96, 42], ⟨areaIndex (0,8,9), true, (185759/1000000)⟩⟩, ⟨.polynomial 29, [85, 0, 78, 13, 84, 95, 48], ⟨areaIndex (5,6,9), true, (60379/500000)⟩⟩, ⟨.polynomial 30, [54, 87, 12, 18, 53, 21, 45], ⟨areaIndex (7,8,9), true, (143403/1000000)⟩⟩, ⟨.polynomial 31, [18, 92, 73, 88, 77, 6, 38], ⟨areaIndex (2,8,9), true, (78449/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,8,9), true, (78449/250000)⟩, ⟨areaIndex (7,8,9), true, (143403/1000000)⟩, ⟨areaIndex (5,6,9), true, (60379/500000)⟩, ⟨areaIndex (0,8,9), true, (185759/1000000)⟩, ⟨areaIndex (0,5,6), true, (118341/1000000)⟩, ⟨areaIndex (0,4,6), true, (119619/1000000)⟩, ⟨areaIndex (0,6,9), true, (719/6250)⟩, ⟨areaIndex (2,1,9), true, (55607/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [105, 15, 59, 112, 104, 76, 40], ⟨areaIndex (0,7,9), true, (138027/1000000)⟩⟩, ⟨.polynomial 33, [65, 16, 60, 78, 64, 77, 41], ⟨areaIndex (1,7,9), true, (138027/1000000)⟩⟩, ⟨.polynomial 34, [25, 73, 23, 98, 91, 74, 43], ⟨areaIndex (3,4,6), true, (116819/1000000)⟩⟩, ⟨.polynomial 35, [68, 98, 90, 21, 92, 79, 50], ⟨areaIndex (3,7,9), true, (38261/250000)⟩⟩, ⟨.polynomial 36, [27, 8, 13, 92, 117, 72, 57], ⟨areaIndex (5,6,8), true, (156677/1000000)⟩⟩, ⟨.polynomial 37, [32, 7, 29, 93, 98, 73, 50], ⟨areaIndex (3,5,6), true, (33571/250000)⟩⟩, ⟨.polynomial 38, [29, 61, 6, 73, 95, 62, 38], ⟨areaIndex (2,5,7), true, (148307/1000000)⟩⟩, ⟨.polynomial 39, [86, 63, 81, 74, 85, 20, 41], ⟨areaIndex (3,5,7), true, (20263/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,5,7), true, (20263/200000)⟩, ⟨areaIndex (2,5,7), true, (148307/1000000)⟩, ⟨areaIndex (3,5,6), true, (33571/250000)⟩, ⟨areaIndex (5,6,8), true, (156677/1000000)⟩, ⟨areaIndex (3,7,9), true, (38261/250000)⟩, ⟨areaIndex (3,4,6), true, (116819/1000000)⟩, ⟨areaIndex (1,7,9), true, (138027/1000000)⟩, ⟨areaIndex (0,7,9), true, (138027/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [70, 22, 67, 3, 69, 64, 43], ⟨areaIndex (6,7,9), true, (112897/1000000)⟩⟩, ⟨.polynomial 41, [98, 107, 113, 91, 38, 31, 62], ⟨areaIndex (6,8,9), true, (2903/20000)⟩⟩, ⟨.polynomial 42, [37, 11, 99, 80, 103, 70, 48], ⟨areaIndex (2,7,8), true, (62807/500000)⟩⟩, ⟨.polynomial 43, [76, 0, 98, 71, 100, 67, 58], ⟨areaIndex (7,8,9), true, (74037/500000)⟩⟩, ⟨.polynomial 44, [81, 82, 89, 72, 91, 68, 52], ⟨areaIndex (1,7,8), true, (93273/500000)⟩⟩, ⟨.polynomial 45, [127, 18, 39], ⟨areaIndex (0,2,4), true, (41599/125000)⟩⟩, ⟨.polynomial 46, [124, 19, 11], ⟨areaIndex (0,3,4), true, (164719/500000)⟩⟩, ⟨.polynomial 47, [125, 21, 86], ⟨areaIndex (0,3,9), true, (3763/12500)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,9), true, (3763/12500)⟩, ⟨areaIndex (0,3,4), true, (164719/500000)⟩, ⟨areaIndex (0,2,4), true, (41599/125000)⟩, ⟨areaIndex (1,7,8), true, (93273/500000)⟩, ⟨areaIndex (7,8,9), true, (74037/500000)⟩, ⟨areaIndex (2,7,8), true, (62807/500000)⟩, ⟨areaIndex (6,8,9), true, (2903/20000)⟩, ⟨areaIndex (6,7,9), true, (112897/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [121, 33, 83], ⟨areaIndex (0,4,5), true, (60579/200000)⟩⟩, ⟨.polynomial 49, [122, 16, 76], ⟨areaIndex (0,4,9), true, (324027/1000000)⟩⟩, ⟨.polynomial 50, [38, 11, 85], ⟨areaIndex (2,4,5), true, (6594/15625)⟩⟩, ⟨.polynomial 51, [39, 64, 78], ⟨areaIndex (2,7,9), false, (301393/500000)⟩⟩, ⟨.polynomial 52, [108, 101, 22], ⟨areaIndex (2,5,9), true, (153379/500000)⟩⟩, ⟨.polynomial 53, [104, 102, 12], ⟨areaIndex (2,7,9), true, (298897/1000000)⟩⟩, ⟨.polynomial 54, [104, 103, 12], ⟨areaIndex (2,8,9), true, (6623/20000)⟩⟩, ⟨.polynomial 55, [41, 15, 90], ⟨areaIndex (3,4,5), true, (310479/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,4,5), true, (310479/1000000)⟩, ⟨areaIndex (2,8,9), true, (6623/20000)⟩, ⟨areaIndex (2,7,9), true, (298897/1000000)⟩, ⟨areaIndex (2,5,9), true, (153379/500000)⟩, ⟨areaIndex (2,7,9), false, (301393/500000)⟩, ⟨areaIndex (2,4,5), true, (6594/15625)⟩, ⟨areaIndex (0,4,9), true, (324027/1000000)⟩, ⟨areaIndex (0,4,5), true, (60579/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [42, 20, 83], ⟨areaIndex (3,4,9), true, (11319/31250)⟩⟩, ⟨.polynomial 57, [92, 89, 38], ⟨areaIndex (4,5,1), true, (60579/200000)⟩⟩, ⟨.polynomial 58, [90, 85, 24], ⟨areaIndex (4,1,9), true, (324027/1000000)⟩⟩, ⟨.polynomial 59, [87, 86, 15], ⟨areaIndex (4,8,9), true, (167037/500000)⟩⟩, ⟨.polynomial 60, [7, 80], ⟨areaIndex (0,5,9), true, (99853/1000000)⟩⟩, ⟨.polynomial 61, [122, 9], ⟨areaIndex (2,3,7), true, (114603/1000000)⟩⟩, ⟨.polynomial 62, [57], ⟨areaIndex (2,3,1), true, (103239/1000000)⟩⟩, ⟨.polynomial 63, [5], ⟨areaIndex (3,4,1), false, (139421/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,1), false, (139421/200000)⟩, ⟨areaIndex (2,3,1), true, (103239/1000000)⟩, ⟨areaIndex (2,3,7), true, (114603/1000000)⟩, ⟨areaIndex (0,5,9), true, (99853/1000000)⟩, ⟨areaIndex (4,8,9), true, (167037/500000)⟩, ⟨areaIndex (4,1,9), true, (324027/1000000)⟩, ⟨areaIndex (4,5,1), true, (60579/200000)⟩, ⟨areaIndex (3,4,9), true, (11319/31250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [8], ⟨areaIndex (3,5,1), false, (689521/1000000)⟩⟩, ⟨.polynomial 65, [], ⟨areaIndex (3,4,8), false, (249/1000)⟩⟩, ⟨.polynomial 66, [], ⟨areaIndex (4,5,9), false, (249/1000)⟩⟩, ⟨.polynomial 67, [], ⟨areaIndex (5,1,9), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [89, 62, 41, 150, 144, 130, 114], ⟨areaIndex (3,6,8), true, (62697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [89, 125, 41, 151, 22, 64, 13], ⟨areaIndex (3,4,6), true, (161659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [90, 126, 42, 152, 147, 8, 30], ⟨areaIndex (3,6,7), true, (63771/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [90, 121, 137, 153, 22, 20, 105], ⟨areaIndex (4,5,6), true, (19123/62500)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,5,6), true, (19123/62500)⟩, ⟨areaIndex (3,6,7), true, (63771/500000)⟩, ⟨areaIndex (3,4,6), true, (161659/1000000)⟩, ⟨areaIndex (3,6,8), true, (62697/500000)⟩, ⟨areaIndex (5,1,9), false, (249/1000)⟩, ⟨areaIndex (4,5,9), false, (249/1000)⟩, ⟨areaIndex (3,4,8), false, (249/1000)⟩, ⟨areaIndex (3,5,1), false, (689521/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 122, 138, 154, 51, 131, 59], ⟨areaIndex (4,1,6), true, (188929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [92, 123, 139, 155, 146, 61, 101], ⟨areaIndex (4,6,7), true, (107171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [93, 124, 140, 156, 24, 131, 14], ⟨areaIndex (4,6,9), true, (96357/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [94, 125, 141, 157, 144, 128, 30], ⟨areaIndex (1,6,7), true, (138167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [94, 6, 49, 154, 143, 117, 17], ⟨areaIndex (1,6,9), true, (72553/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [94, 8, 143, 155, 148, 122, 57], ⟨areaIndex (5,1,6), true, (178623/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [91, 3, 127, 72, 161, 57, 145], ⟨areaIndex (0,1,6), true, (47773/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [92, 4, 128, 73, 92], ⟨areaIndex (2,4,6), false, (398067/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,4,6), false, (398067/1000000)⟩, ⟨areaIndex (0,1,6), true, (47773/500000)⟩, ⟨areaIndex (5,1,6), true, (178623/1000000)⟩, ⟨areaIndex (1,6,9), true, (72553/500000)⟩, ⟨areaIndex (1,6,7), true, (138167/1000000)⟩, ⟨areaIndex (4,6,9), true, (96357/250000)⟩, ⟨areaIndex (4,6,7), true, (107171/1000000)⟩, ⟨areaIndex (4,1,6), true, (188929/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [93, 5, 129, 74, 27, 113], ⟨areaIndex (5,6,9), true, (3619/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [94, 108, 27, 69, 164, 60, 148], ⟨areaIndex (0,1,7), true, (20237/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [94, 4, 136, 138, 77, 26, 129], ⟨areaIndex (3,4,6), true, (161789/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [94, 2, 132, 139, 32, 140], ⟨areaIndex (2,4,6), true, (34459/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,8, true⟩, [95, 3, 133, 140, 75, 118, 24], ⟨areaIndex (4,6,8), true, (159571/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [93, 120, 45, 71, 165, 36], ⟨areaIndex (0,5,7), true, (6263/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [94, 121, 46, 72, 38, 36, 25], ⟨areaIndex (0,7,9), true, (172947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [95, 122, 47, 73, 23, 22], ⟨areaIndex (3,1,7), false, (11623/20000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,1,7), false, (11623/20000)⟩, ⟨areaIndex (0,7,9), true, (172947/1000000)⟩, ⟨areaIndex (0,5,7), true, (6263/50000)⟩, ⟨areaIndex (4,6,8), true, (159571/1000000)⟩, ⟨areaIndex (2,4,6), true, (34459/250000)⟩, ⟨areaIndex (3,4,6), true, (161789/1000000)⟩, ⟨areaIndex (0,1,7), true, (20237/200000)⟩, ⟨areaIndex (5,6,9), true, (3619/25000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [96, 123, 48, 74, 133, 30], ⟨areaIndex (5,1,7), true, (6263/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [97, 124, 49, 75, 130, 30, 114], ⟨areaIndex (1,7,9), true, (164827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [26, 17, 133, 7, 176, 44, 173], ⟨areaIndex (0,2,6), true, (12499/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [3, 15, 20, 134, 27, 123], ⟨areaIndex (4,1,6), false, (417677/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [96, 3, 124, 127, 25, 24], ⟨areaIndex (5,7,9), false, (3262/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,4, true⟩, [96, 117, 121, 128, 108, 84], ⟨areaIndex (2,4,7), false, (393971/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [97, 118, 122, 129, 10, 150, 144], ⟨areaIndex (2,6,7), true, (101899/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [98, 119, 123, 130, 152, 42, 40], ⟨areaIndex (2,7,9), true, (77693/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,7,9), true, (77693/200000)⟩, ⟨areaIndex (2,6,7), true, (101899/1000000)⟩, ⟨areaIndex (2,4,7), false, (393971/1000000)⟩, ⟨areaIndex (5,7,9), false, (3262/15625)⟩, ⟨areaIndex (4,1,6), false, (417677/1000000)⟩, ⟨areaIndex (0,2,6), true, (12499/100000)⟩, ⟨areaIndex (1,7,9), true, (164827/1000000)⟩, ⟨areaIndex (5,1,7), true, (6263/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,4, true⟩, [99, 120, 124, 131, 104, 142], ⟨areaIndex (3,4,7), false, (323263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [100, 121, 125, 132, 14, 59, 28], ⟨areaIndex (3,6,7), true, (67191/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [101, 122, 126, 133, 41, 81, 74], ⟨areaIndex (3,7,9), true, (87727/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [102, 123, 127, 134, 24, 18, 57], ⟨areaIndex (6,7,9), true, (192609/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [101, 10, 127, 132, 73, 21, 74], ⟨areaIndex (0,6,7), true, (105589/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [102, 11, 128, 133, 96, 38, 162], ⟨areaIndex (2,3,7), true, (131637/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [103, 12, 129, 134, 115, 77], ⟨areaIndex (2,7,9), false, (115057/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [104, 13, 130, 135, 150, 46], ⟨areaIndex (3,4,7), true, (127099/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,4,7), true, (127099/1000000)⟩, ⟨areaIndex (2,7,9), false, (115057/200000)⟩, ⟨areaIndex (2,3,7), true, (131637/1000000)⟩, ⟨areaIndex (0,6,7), true, (105589/1000000)⟩, ⟨areaIndex (6,7,9), true, (192609/1000000)⟩, ⟨areaIndex (3,7,9), true, (87727/500000)⟩, ⟨areaIndex (3,6,7), true, (67191/500000)⟩, ⟨areaIndex (3,4,7), false, (323263/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,5, false⟩, [105, 14, 131, 136, 112, 149, 87], ⟨areaIndex (3,5,7), false, (292751/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [106, 15, 132, 137, 92, 45], ⟨areaIndex (4,7,8), true, (95137/1000000)⟩⟩, ⟨.polynomial 68, [15, 79, 22], ⟨areaIndex (0,2,4), true, (76489/200000)⟩⟩, ⟨.polynomial 69, [16, 79, 163], ⟨areaIndex (0,2,5), true, (336331/1000000)⟩⟩, ⟨.polynomial 70, [17, 7, 13], ⟨areaIndex (0,2,7), true, (166239/500000)⟩⟩, ⟨.polynomial 71, [187, 82, 26], ⟨areaIndex (0,3,4), true, (46801/125000)⟩⟩, ⟨.polynomial 72, [188, 176, 41], ⟨areaIndex (0,3,8), true, (155697/500000)⟩⟩, ⟨.polynomial 73, [184, 25, 146], ⟨areaIndex (0,4,5), true, (15563/50000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,5), true, (15563/50000)⟩, ⟨areaIndex (0,3,8), true, (155697/500000)⟩, ⟨areaIndex (0,3,4), true, (46801/125000)⟩, ⟨areaIndex (0,2,7), true, (166239/500000)⟩, ⟨areaIndex (0,2,5), true, (336331/1000000)⟩, ⟨areaIndex (0,2,4), true, (76489/200000)⟩, ⟨areaIndex (4,7,8), true, (95137/1000000)⟩, ⟨areaIndex (3,5,7), false, (292751/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [185, 25, 139], ⟨areaIndex (0,4,9), true, (358947/1000000)⟩⟩, ⟨.polynomial 75, [169, 167, 35], ⟨areaIndex (2,5,1), true, (364623/1000000)⟩⟩, ⟨.polynomial 76, [170, 163, 33], ⟨areaIndex (2,5,9), true, (8269/25000)⟩⟩, ⟨.polynomial 77, [169, 20, 39], ⟨areaIndex (2,1,7), true, (166533/500000)⟩⟩, ⟨.polynomial 78, [12, 76, 151], ⟨areaIndex (3,4,5), true, (160707/500000)⟩⟩, ⟨.polynomial 79, [34, 160, 44], ⟨areaIndex (3,4,1), true, (221859/500000)⟩⟩, ⟨.polynomial 80, [14, 19, 145], ⟨areaIndex (3,4,9), true, (395553/1000000)⟩⟩, ⟨.polynomial 81, [162, 21, 43], ⟨areaIndex (3,1,7), true, (365549/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,1,7), true, (365549/1000000)⟩, ⟨areaIndex (3,4,9), true, (395553/1000000)⟩, ⟨areaIndex (3,4,1), true, (221859/500000)⟩, ⟨areaIndex (3,4,5), true, (160707/500000)⟩, ⟨areaIndex (2,1,7), true, (166533/500000)⟩, ⟨areaIndex (2,5,9), true, (8269/25000)⟩, ⟨areaIndex (2,5,1), true, (364623/1000000)⟩, ⟨areaIndex (0,4,9), true, (358947/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [163, 51, 142], ⟨areaIndex (3,1,8), true, (155697/500000)⟩⟩, ⟨.polynomial 83, [164, 160, 44], ⟨areaIndex (3,1,9), true, (165553/500000)⟩⟩, ⟨.polynomial 84, [157, 154, 33], ⟨areaIndex (4,5,1), true, (15563/50000)⟩⟩, ⟨.polynomial 85, [158, 17, 147], ⟨areaIndex (4,5,8), true, (281137/1000000)⟩⟩, ⟨.polynomial 0, [156, 151, 34], ⟨areaIndex (4,1,9), true, (350827/1000000)⟩⟩, ⟨.polynomial 86, [51, 152, 25], ⟨areaIndex (4,6,9), true, (19639/50000)⟩⟩, ⟨.polynomial 87, [20, 153, 82], ⟨areaIndex (4,8,9), true, (336211/1000000)⟩⟩, ⟨.polynomial 2, [20, 102, 210, 184, 141], ⟨areaIndex (0,2,9), true, (122163/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,2,9), true, (122163/1000000)⟩, ⟨areaIndex (4,8,9), true, (336211/1000000)⟩, ⟨areaIndex (4,6,9), true, (19639/50000)⟩, ⟨areaIndex (4,1,9), true, (350827/1000000)⟩, ⟨areaIndex (4,5,8), true, (281137/1000000)⟩, ⟨areaIndex (4,5,1), true, (15563/50000)⟩, ⟨areaIndex (3,1,9), true, (165553/500000)⟩, ⟨areaIndex (3,1,8), true, (155697/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 4, [190, 185, 189, 119, 137], ⟨areaIndex (2,3,4), true, (109083/1000000)⟩⟩, ⟨.polynomial 88, [117, 178, 186, 34, 26], ⟨areaIndex (2,4,6), true, (152139/1000000)⟩⟩, ⟨.polynomial 89, [13, 9, 176, 175, 66], ⟨areaIndex (3,5,8), true, (10069/50000)⟩⟩, ⟨.polynomial 90, [177, 9, 12, 10, 67], ⟨areaIndex (3,8,9), true, (3451/15625)⟩⟩, ⟨.polynomial 91, [22, 8, 20, 178, 140], ⟨areaIndex (0,4,8), true, (236823/1000000)⟩⟩, ⟨.polynomial 92, [4, 9, 82, 179, 141], ⟨areaIndex (2,4,8), true, (30843/250000)⟩⟩, ⟨.polynomial 12, [16, 10, 180, 11, 142], ⟨areaIndex (4,1,8), true, (271207/1000000)⟩⟩, ⟨.polynomial 13, [17, 162, 16, 167, 136], ⟨areaIndex (3,4,7), true, (27121/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,4,7), true, (27121/200000)⟩, ⟨areaIndex (4,1,8), true, (271207/1000000)⟩, ⟨areaIndex (2,4,8), true, (30843/250000)⟩, ⟨areaIndex (0,4,8), true, (236823/1000000)⟩, ⟨areaIndex (3,8,9), true, (3451/15625)⟩, ⟨areaIndex (3,5,8), true, (10069/50000)⟩, ⟨areaIndex (2,4,6), true, (152139/1000000)⟩, ⟨areaIndex (2,3,4), true, (109083/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 93, [168, 9, 1, 163, 137], ⟨areaIndex (4,7,8), true, (98143/1000000)⟩⟩, ⟨.polynomial 94, [20, 161, 6, 172, 140], ⟨areaIndex (3,5,7), true, (25943/250000)⟩⟩, ⟨.polynomial 20, [221, 13, 205, 197, 148], ⟨areaIndex (0,4,1), true, (16119/125000)⟩⟩, ⟨.polynomial 95, [218, 4, 0, 18, 75], ⟨areaIndex (0,1,8), true, (93783/1000000)⟩⟩, ⟨.polynomial 21, [19, 15, 18, 5, 76], ⟨areaIndex (1,8,9), true, (35691/125000)⟩⟩, ⟨.polynomial 96, [197, 15, 190, 69, 61], ⟨areaIndex (5,6,9), true, (163247/1000000)⟩⟩, ⟨.polynomial 97, [26, 169, 46, 174, 48], ⟨areaIndex (1,7,9), true, (170323/1000000)⟩⟩, ⟨.polynomial 98, [5, 175, 23, 178, 46], ⟨areaIndex (5,1,7), true, (135019/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,1,7), true, (135019/1000000)⟩, ⟨areaIndex (1,7,9), true, (170323/1000000)⟩, ⟨areaIndex (5,6,9), true, (163247/1000000)⟩, ⟨areaIndex (1,8,9), true, (35691/125000)⟩, ⟨areaIndex (0,1,8), true, (93783/1000000)⟩, ⟨areaIndex (0,4,1), true, (16119/125000)⟩, ⟨areaIndex (3,5,7), true, (25943/250000)⟩, ⟨areaIndex (4,7,8), true, (98143/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [16, 19, 211, 201, 160], ⟨areaIndex (2,1,9), true, (127959/1000000)⟩⟩, ⟨.polynomial 25, [20, 54, 0, 118, 202, 66, 159], ⟨areaIndex (0,6,9), true, (17893/125000)⟩⟩, ⟨.polynomial 26, [12, 0, 19, 55, 203, 212, 155], ⟨areaIndex (0,4,6), true, (141729/1000000)⟩⟩, ⟨.polynomial 27, [30, 68, 24, 225, 192, 0, 83], ⟨areaIndex (0,5,6), true, (173673/1000000)⟩⟩, ⟨.polynomial 99, [23, 226, 26, 1, 29, 69, 84], ⟨areaIndex (0,6,9), true, (33667/200000)⟩⟩, ⟨.polynomial 100, [24, 38, 27, 16, 30, 9, 85], ⟨areaIndex (0,8,9), true, (80603/250000)⟩⟩, ⟨.polynomial 101, [33, 199, 183, 214, 31, 206, 70], ⟨areaIndex (3,5,9), true, (189231/1000000)⟩⟩, ⟨.polynomial 102, [16, 215, 30, 21, 197, 205, 87], ⟨areaIndex (2,6,8), true, (29137/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,6,8), true, (29137/250000)⟩, ⟨areaIndex (3,5,9), true, (189231/1000000)⟩, ⟨areaIndex (0,8,9), true, (80603/250000)⟩, ⟨areaIndex (0,6,9), true, (33667/200000)⟩, ⟨areaIndex (0,5,6), true, (173673/1000000)⟩, ⟨areaIndex (0,4,6), true, (141729/1000000)⟩, ⟨areaIndex (0,6,9), true, (17893/125000)⟩, ⟨areaIndex (2,1,9), true, (127959/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 103, [28, 201, 25, 208, 185, 0, 72], ⟨areaIndex (5,8,9), true, (171459/1000000)⟩⟩, ⟨.polynomial 104, [18, 51, 32, 141, 199, 37, 89], ⟨areaIndex (2,7,8), true, (176369/1000000)⟩⟩, ⟨.polynomial 31, [19, 215, 33, 211, 200, 9, 90], ⟨areaIndex (2,8,9), true, (217811/500000)⟩⟩, ⟨.polynomial 105, [104, 198, 83, 92, 211, 37, 90], ⟨areaIndex (2,4,6), true, (81289/500000)⟩⟩, ⟨.polynomial 35, [189, 54, 41, 20, 213, 18, 171], ⟨areaIndex (3,7,9), true, (187119/1000000)⟩⟩, ⟨.polynomial 106, [237, 22, 26, 18, 46, 34, 93], ⟨areaIndex (0,5,8), true, (68973/200000)⟩⟩, ⟨.polynomial 107, [241, 32, 13, 11, 225, 2, 66], ⟨areaIndex (0,2,9), true, (6683/40000)⟩⟩, ⟨.polynomial 108, [51, 186, 120, 46, 50, 192, 172], ⟨areaIndex (0,5,7), true, (131699/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,5,7), true, (131699/1000000)⟩, ⟨areaIndex (0,2,9), true, (6683/40000)⟩, ⟨areaIndex (0,5,8), true, (68973/200000)⟩, ⟨areaIndex (3,7,9), true, (187119/1000000)⟩, ⟨areaIndex (2,4,6), true, (81289/500000)⟩, ⟨areaIndex (2,8,9), true, (217811/500000)⟩, ⟨areaIndex (2,7,8), true, (176369/1000000)⟩, ⟨areaIndex (5,8,9), true, (171459/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 37, [31, 18, 41, 216, 221, 88, 173], ⟨areaIndex (3,5,6), true, (499/3125)⟩⟩, ⟨.polynomial 38, [27, 184, 6, 196, 218, 185, 161], ⟨areaIndex (2,5,7), true, (166043/1000000)⟩⟩, ⟨.polynomial 39, [44, 186, 41, 197, 208, 18, 57], ⟨areaIndex (4,1,8), true, (282773/1000000)⟩⟩, ⟨.polynomial 39, [45, 187, 42, 198, 209, 19, 165], ⟨areaIndex (3,5,7), true, (54969/500000)⟩⟩, ⟨.polynomial 109, [237, 11, 191, 6, 51, 188, 167], ⟨areaIndex (0,7,9), true, (86869/500000)⟩⟩, ⟨.polynomial 110, [41, 45, 34, 197, 211, 21, 173], ⟨areaIndex (1,7,8), true, (118277/500000)⟩⟩, ⟨.polynomial 111, [225, 232, 27, 14, 249, 81, 187], ⟨areaIndex (1,6,8), true, (25123/250000)⟩⟩, ⟨.polynomial 112, [4, 206, 46, 41, 213, 90, 103], ⟨areaIndex (6,8,9), true, (29067/125000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (6,8,9), true, (29067/125000)⟩, ⟨areaIndex (1,6,8), true, (25123/250000)⟩, ⟨areaIndex (1,7,8), true, (118277/500000)⟩, ⟨areaIndex (0,7,9), true, (86869/500000)⟩, ⟨areaIndex (3,5,7), true, (54969/500000)⟩, ⟨areaIndex (4,1,8), true, (282773/1000000)⟩, ⟨areaIndex (2,5,7), true, (166043/1000000)⟩, ⟨areaIndex (3,5,6), true, (499/3125)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 43, [201, 14, 53, 31, 225, 192, 183], ⟨areaIndex (7,8,9), true, (41089/250000)⟩⟩, ⟨.polynomial 45, [78, 22, 13], ⟨areaIndex (0,2,4), true, (429297/1000000)⟩⟩, ⟨.polynomial 48, [243, 10, 205], ⟨areaIndex (0,4,5), true, (317699/1000000)⟩⟩, ⟨.polynomial 49, [244, 6, 198], ⟨areaIndex (0,4,9), true, (179869/500000)⟩⟩, ⟨.polynomial 50, [160, 10, 207], ⟨areaIndex (2,4,5), true, (54969/125000)⟩⟩, ⟨.polynomial 113, [17, 227, 100], ⟨areaIndex (2,4,1), true, (444507/1000000)⟩⟩, ⟨.polynomial 52, [230, 223, 32], ⟨areaIndex (2,5,9), true, (349247/1000000)⟩⟩, ⟨.polynomial 114, [13, 72, 82], ⟨areaIndex (2,5,9), false, (61801/100000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,5,9), false, (61801/100000)⟩, ⟨areaIndex (2,5,9), true, (349247/1000000)⟩, ⟨areaIndex (2,4,1), true, (444507/1000000)⟩, ⟨areaIndex (2,4,5), true, (54969/125000)⟩, ⟨areaIndex (0,4,9), true, (179869/500000)⟩, ⟨areaIndex (0,4,5), true, (317699/1000000)⟩, ⟨areaIndex (0,2,4), true, (429297/1000000)⟩, ⟨areaIndex (7,8,9), true, (41089/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 54, [24, 225, 8], ⟨areaIndex (2,8,9), true, (110521/250000)⟩⟩, ⟨.polynomial 55, [41, 13, 212], ⟨areaIndex (3,4,5), true, (338543/1000000)⟩⟩, ⟨.polynomial 115, [114, 112, 57], ⟨areaIndex (4,1,8), false, (634711/1000000)⟩⟩, ⟨.polynomial 56, [43, 22, 206], ⟨areaIndex (3,4,9), true, (103931/250000)⟩⟩, ⟨.polynomial 57, [215, 212, 36], ⟨areaIndex (4,5,1), true, (321019/1000000)⟩⟩, ⟨.polynomial 116, [216, 44, 205], ⟨areaIndex (4,5,8), true, (284143/1000000)⟩⟩, ⟨.polynomial 58, [214, 209, 39], ⟨areaIndex (4,1,9), true, (356323/1000000)⟩⟩, ⟨.polynomial 59, [46, 210, 14], ⟨areaIndex (4,8,9), true, (355499/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,8,9), true, (355499/1000000)⟩, ⟨areaIndex (4,1,9), true, (356323/1000000)⟩, ⟨areaIndex (4,5,8), true, (284143/1000000)⟩, ⟨areaIndex (4,5,1), true, (321019/1000000)⟩, ⟨areaIndex (3,4,9), true, (103931/250000)⟩, ⟨areaIndex (4,1,8), false, (634711/1000000)⟩, ⟨areaIndex (3,4,5), true, (338543/1000000)⟩, ⟨areaIndex (2,8,9), true, (110521/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [9, 204], ⟨areaIndex (0,5,9), true, (28421/250000)⟩⟩, ⟨.polynomial 62, [56], ⟨areaIndex (2,3,1), true, (109083/1000000)⟩⟩, ⟨.polynomial 63, [5], ⟨areaIndex (3,4,1), false, (678981/1000000)⟩⟩, ⟨.polynomial 63, [69], ⟨areaIndex (4,5,1), false, (278141/500000)⟩⟩, ⟨.polynomial 64, [10], ⟨areaIndex (3,5,1), false, (661457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [210, 33, 42, 98, 78, 251, 235], ⟨areaIndex (3,6,8), true, (72229/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [211, 34, 43, 99, 261, 76, 9], ⟨areaIndex (5,1,6), true, (190097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [210, 39, 257, 100, 20, 18, 9], ⟨areaIndex (4,5,6), true, (3951/12500)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,5,6), true, (3951/12500)⟩, ⟨areaIndex (5,1,6), true, (190097/1000000)⟩, ⟨areaIndex (3,6,8), true, (72229/500000)⟩, ⟨areaIndex (3,5,1), false, (661457/1000000)⟩, ⟨areaIndex (4,5,1), false, (278141/500000)⟩, ⟨areaIndex (3,4,1), false, (678981/1000000)⟩, ⟨areaIndex (2,3,1), true, (109083/1000000)⟩, ⟨areaIndex (0,5,9), true, (28421/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [211, 40, 258, 101, 53, 18, 29], ⟨areaIndex (4,1,6), true, (10667/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [212, 41, 259, 102, 266, 181, 56], ⟨areaIndex (4,6,7), true, (1692/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [213, 42, 260, 103, 22, 251, 10], ⟨areaIndex (4,6,9), true, (8221/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,7, true⟩, [214, 43, 261, 104, 35, 33, 219], ⟨areaIndex (5,6,7), true, (56319/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [215, 44, 262, 105, 114, 80, 30], ⟨areaIndex (1,6,7), true, (168047/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [214, 7, 263, 275, 264, 75, 56], ⟨areaIndex (1,6,9), true, (162579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [211, 3, 247, 42, 281, 59, 265], ⟨areaIndex (0,1,6), true, (48407/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [212, 4, 248, 43, 212], ⟨areaIndex (2,4,6), false, (74489/200000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,4,6), false, (74489/200000)⟩, ⟨areaIndex (0,1,6), true, (48407/500000)⟩, ⟨areaIndex (1,6,9), true, (162579/1000000)⟩, ⟨areaIndex (1,6,7), true, (168047/1000000)⟩, ⟨areaIndex (5,6,7), true, (56319/500000)⟩, ⟨areaIndex (4,6,9), true, (8221/20000)⟩, ⟨areaIndex (4,6,7), true, (1692/15625)⟩, ⟨areaIndex (4,1,6), true, (10667/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [213, 5, 249, 44, 25, 233], ⟨areaIndex (5,6,9), true, (86827/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [214, 228, 105, 189, 284, 62, 268], ⟨areaIndex (0,1,7), true, (54467/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [26, 1, 251, 258, 29, 259], ⟨areaIndex (2,4,6), true, (17061/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [27, 2, 252, 259, 74, 25, 23], ⟨areaIndex (3,4,6), true, (189757/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,8, true⟩, [28, 3, 253, 260, 70, 22, 20], ⟨areaIndex (4,6,8), true, (5703/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 12, 248, 1, 291, 35, 288], ⟨areaIndex (0,2,6), true, (69531/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [19, 13, 249, 2, 20, 32], ⟨areaIndex (2,1,6), true, (47579/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 16, 250, 46, 215, 19], ⟨areaIndex (4,5,6), false, (242253/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,5,6), false, (242253/500000)⟩, ⟨areaIndex (2,1,6), true, (47579/500000)⟩, ⟨areaIndex (0,2,6), true, (69531/500000)⟩, ⟨areaIndex (4,6,8), true, (5703/31250)⟩, ⟨areaIndex (3,4,6), true, (189757/1000000)⟩, ⟨areaIndex (2,4,6), true, (17061/100000)⟩, ⟨areaIndex (0,1,7), true, (54467/500000)⟩, ⟨areaIndex (5,6,9), true, (86827/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [19, 17, 251, 47, 21, 27], ⟨areaIndex (4,1,6), false, (46809/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [21, 65, 241, 244, 142, 141], ⟨areaIndex (5,7,9), false, (51843/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,8, true⟩, [2, 14, 16, 245, 28, 5], ⟨areaIndex (4,7,8), true, (12317/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [214, 235, 0, 246, 39, 26, 61], ⟨areaIndex (0,7,9), true, (50989/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [215, 236, 1, 247, 9, 268, 60], ⟨areaIndex (2,6,7), true, (113079/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [216, 237, 2, 248, 270, 38, 36], ⟨areaIndex (2,7,9), true, (436107/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [217, 238, 3, 249, 10, 53, 24], ⟨areaIndex (3,6,7), true, (156651/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [218, 239, 4, 250, 35, 64, 83], ⟨areaIndex (3,7,9), true, (60117/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,7,9), true, (60117/250000)⟩, ⟨areaIndex (3,6,7), true, (156651/1000000)⟩, ⟨areaIndex (2,7,9), true, (436107/1000000)⟩, ⟨areaIndex (2,6,7), true, (113079/1000000)⟩, ⟨areaIndex (0,7,9), true, (50989/250000)⟩, ⟨areaIndex (4,7,8), true, (12317/125000)⟩, ⟨areaIndex (5,7,9), false, (51843/250000)⟩, ⟨areaIndex (4,1,6), false, (46809/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 1,9, true⟩, [219, 240, 5, 251, 33, 241, 75], ⟨areaIndex (1,7,9), true, (45871/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [220, 241, 6, 252, 22, 16, 49], ⟨areaIndex (6,7,9), true, (14529/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [219, 1, 245, 250, 71, 19, 69], ⟨areaIndex (0,6,7), true, (1917/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [220, 2, 246, 251, 90, 33, 280], ⟨areaIndex (2,3,7), true, (136537/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [221, 3, 247, 252, 46, 277], ⟨areaIndex (2,4,7), true, (91977/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [222, 4, 248, 253, 234, 76], ⟨areaIndex (2,7,9), false, (572579/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [223, 5, 249, 254, 104, 42], ⟨areaIndex (3,4,7), true, (8679/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,5, false⟩, [224, 6, 250, 255, 231, 268, 72], ⟨areaIndex (3,5,7), false, (141491/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,5,7), false, (141491/500000)⟩, ⟨areaIndex (3,4,7), true, (8679/62500)⟩, ⟨areaIndex (2,7,9), false, (572579/1000000)⟩, ⟨areaIndex (2,4,7), true, (91977/500000)⟩, ⟨areaIndex (2,3,7), true, (136537/1000000)⟩, ⟨areaIndex (0,6,7), true, (1917/15625)⟩, ⟨areaIndex (6,7,9), true, (14529/62500)⟩, ⟨areaIndex (1,7,9), true, (45871/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,9, false⟩, [225, 7, 251, 256, 230, 102], ⟨areaIndex (3,7,9), false, (256929/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, true⟩, [226, 8, 252, 257, 62, 41], ⟨areaIndex (4,7,8), true, (103129/1000000)⟩⟩, ⟨.polynomial 69, [20, 78, 282], ⟨areaIndex (0,2,5), true, (81147/200000)⟩⟩, ⟨.polynomial 70, [21, 8, 14], ⟨areaIndex (0,2,7), true, (374829/1000000)⟩⟩, ⟨.polynomial 72, [306, 294, 38], ⟨areaIndex (0,3,8), true, (165229/500000)⟩⟩, ⟨.polynomial 74, [302, 17, 256], ⟨areaIndex (0,4,9), true, (97489/250000)⟩⟩, ⟨.polynomial 117, [9, 68, 265], ⟨areaIndex (2,4,5), true, (442997/1000000)⟩⟩, ⟨.polynomial 118, [28, 24, 38], ⟨areaIndex (2,4,1), true, (119777/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,4,1), true, (119777/250000)⟩, ⟨areaIndex (2,4,5), true, (442997/1000000)⟩, ⟨areaIndex (0,4,9), true, (97489/250000)⟩, ⟨areaIndex (0,3,8), true, (165229/500000)⟩, ⟨areaIndex (0,2,7), true, (374829/1000000)⟩, ⟨areaIndex (0,2,5), true, (81147/200000)⟩, ⟨areaIndex (4,7,8), true, (103129/1000000)⟩, ⟨areaIndex (3,7,9), false, (256929/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 119, [11, 18, 259], ⟨areaIndex (2,4,9), true, (713061/1000000)⟩⟩, ⟨.polynomial 119, [246, 19, 260], ⟨areaIndex (2,4,7), false, (86847/250000)⟩⟩, ⟨.polynomial 76, [290, 283, 33], ⟨areaIndex (2,5,9), true, (179827/500000)⟩⟩, ⟨.polynomial 77, [28, 22, 38], ⟨areaIndex (2,1,7), true, (94071/250000)⟩⟩, ⟨.polynomial 120, [23, 285, 18], ⟨areaIndex (2,7,9), true, (438543/1000000)⟩⟩, ⟨.polynomial 78, [14, 73, 272], ⟨areaIndex (3,4,5), true, (170901/500000)⟩⟩, ⟨.polynomial 79, [34, 281, 45], ⟨areaIndex (3,4,1), true, (496097/1000000)⟩⟩, ⟨.polynomial 80, [16, 23, 266], ⟨areaIndex (3,4,9), true, (118083/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,4,9), true, (118083/250000)⟩, ⟨areaIndex (3,4,1), true, (496097/1000000)⟩, ⟨areaIndex (3,4,5), true, (170901/500000)⟩, ⟨areaIndex (2,7,9), true, (438543/1000000)⟩, ⟨areaIndex (2,1,7), true, (94071/250000)⟩, ⟨areaIndex (2,5,9), true, (179827/500000)⟩, ⟨areaIndex (2,4,7), false, (86847/250000)⟩, ⟨areaIndex (2,4,9), true, (713061/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 121, [79, 283, 49], ⟨areaIndex (3,5,1), true, (442777/1000000)⟩⟩, ⟨.polynomial 81, [284, 26, 44], ⟨areaIndex (3,1,7), true, (208849/500000)⟩⟩, ⟨.polynomial 82, [285, 52, 75], ⟨areaIndex (3,1,8), true, (6759/20000)⟩⟩, ⟨.polynomial 83, [286, 282, 45], ⟨areaIndex (3,1,9), true, (348579/1000000)⟩⟩, ⟨.polynomial 85, [279, 18, 268], ⟨areaIndex (4,5,8), true, (289129/1000000)⟩⟩, ⟨.polynomial 0, [277, 272, 28], ⟨areaIndex (4,1,9), true, (92371/250000)⟩⟩, ⟨.polynomial 86, [52, 273, 28], ⟨areaIndex (4,6,9), true, (54219/125000)⟩⟩, ⟨.polynomial 87, [21, 274, 78], ⟨areaIndex (4,8,9), true, (72097/200000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,8,9), true, (72097/200000)⟩, ⟨areaIndex (4,6,9), true, (54219/125000)⟩, ⟨areaIndex (4,1,9), true, (92371/250000)⟩, ⟨areaIndex (4,5,8), true, (289129/1000000)⟩, ⟨areaIndex (3,1,9), true, (348579/1000000)⟩, ⟨areaIndex (3,1,8), true, (6759/20000)⟩, ⟨areaIndex (3,1,7), true, (208849/500000)⟩, ⟨areaIndex (3,5,1), true, (442777/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 4, [310, 15, 309, 114, 257], ⟨areaIndex (2,3,4), true, (11493/100000)⟩⟩, ⟨.polynomial 5, [18, 298, 16, 305, 73], ⟨areaIndex (2,4,6), true, (173967/1000000)⟩⟩, ⟨.polynomial 89, [12, 7, 296, 9, 63], ⟨areaIndex (3,5,8), true, (57693/250000)⟩⟩, ⟨.polynomial 90, [297, 7, 11, 8, 64], ⟨areaIndex (3,8,9), true, (282839/1000000)⟩⟩, ⟨.polynomial 92, [3, 7, 21, 298, 260], ⟨areaIndex (2,4,8), true, (131337/1000000)⟩⟩, ⟨.polynomial 12, [14, 8, 299, 72, 261], ⟨areaIndex (4,1,8), true, (30579/100000)⟩⟩, ⟨.polynomial 93, [286, 6, 0, 281, 255], ⟨areaIndex (4,7,8), true, (107653/1000000)⟩⟩, ⟨.polynomial 94, [17, 279, 4, 290, 258], ⟨areaIndex (3,5,7), true, (113653/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,5,7), true, (113653/1000000)⟩, ⟨areaIndex (4,7,8), true, (107653/1000000)⟩, ⟨areaIndex (4,1,8), true, (30579/100000)⟩, ⟨areaIndex (2,4,8), true, (131337/1000000)⟩, ⟨areaIndex (3,8,9), true, (282839/1000000)⟩, ⟨areaIndex (3,5,8), true, (57693/250000)⟩, ⟨areaIndex (2,4,6), true, (173967/1000000)⟩, ⟨areaIndex (2,3,4), true, (11493/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 20, [339, 10, 323, 24, 266], ⟨areaIndex (0,4,1), true, (4411/31250)⟩⟩, ⟨.polynomial 122, [71, 64, 25, 300, 70], ⟨areaIndex (2,1,6), true, (99897/1000000)⟩⟩, ⟨.polynomial 123, [111, 60, 59, 11, 49], ⟨areaIndex (0,6,9), true, (21709/125000)⟩⟩, ⟨.polynomial 124, [31, 286, 332, 22, 25], ⟨areaIndex (0,7,9), true, (217749/1000000)⟩⟩, ⟨.polynomial 97, [24, 287, 23, 292, 259], ⟨areaIndex (2,4,7), true, (194513/1000000)⟩⟩, ⟨.polynomial 97, [25, 288, 24, 293, 27], ⟨areaIndex (1,7,9), true, (218139/1000000)⟩⟩, ⟨.polynomial 98, [6, 294, 20, 297, 165], ⟨areaIndex (5,1,7), true, (30573/200000)⟩⟩, ⟨.polynomial 125, [21, 290, 47, 295, 262], ⟨areaIndex (3,4,7), true, (31423/200000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,4,7), true, (31423/200000)⟩, ⟨areaIndex (5,1,7), true, (30573/200000)⟩, ⟨areaIndex (1,7,9), true, (218139/1000000)⟩, ⟨areaIndex (2,4,7), true, (194513/1000000)⟩, ⟨areaIndex (0,7,9), true, (217749/1000000)⟩, ⟨areaIndex (0,6,9), true, (21709/125000)⟩, ⟨areaIndex (2,1,6), true, (99897/1000000)⟩, ⟨areaIndex (0,4,1), true, (4411/31250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 24, [105, 18, 331, 31, 280], ⟨areaIndex (2,1,9), true, (152557/1000000)⟩⟩, ⟨.polynomial 126, [30, 18, 314, 298, 278], ⟨areaIndex (5,6,9), true, (3757/20000)⟩⟩, ⟨.polynomial 26, [13, 7, 18, 60, 33, 332, 275], ⟨areaIndex (0,4,6), true, (39719/250000)⟩⟩, ⟨.polynomial 27, [29, 68, 86, 345, 26, 0, 80], ⟨areaIndex (0,5,6), true, (24539/125000)⟩⟩, ⟨.polynomial 127, [300, 346, 26, 1, 4, 69, 81], ⟨areaIndex (0,6,7), true, (66439/500000)⟩⟩, ⟨.polynomial 101, [31, 318, 302, 333, 29, 325, 69], ⟨areaIndex (3,5,9), true, (14157/62500)⟩⟩, ⟨.polynomial 102, [16, 334, 27, 20, 316, 12, 83], ⟨areaIndex (2,6,8), true, (28431/200000)⟩⟩, ⟨.polynomial 104, [17, 51, 28, 10, 317, 35, 84], ⟨areaIndex (2,7,8), true, (104923/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,7,8), true, (104923/500000)⟩, ⟨areaIndex (2,6,8), true, (28431/200000)⟩, ⟨areaIndex (3,5,9), true, (14157/62500)⟩, ⟨areaIndex (0,6,7), true, (66439/500000)⟩, ⟨areaIndex (0,5,6), true, (24539/125000)⟩, ⟨areaIndex (0,4,6), true, (39719/250000)⟩, ⟨areaIndex (5,6,9), true, (3757/20000)⟩, ⟨areaIndex (2,1,9), true, (152557/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 31, [18, 333, 29, 39, 318, 7, 85], ⟨areaIndex (2,8,9), true, (25073/50000)⟩⟩, ⟨.polynomial 105, [42, 316, 81, 87, 329, 34, 84], ⟨areaIndex (2,4,6), true, (184161/1000000)⟩⟩, ⟨.polynomial 128, [354, 306, 345, 10, 353, 309, 85], ⟨areaIndex (0,4,7), true, (96087/1000000)⟩⟩, ⟨.polynomial 108, [48, 302, 113, 45, 47, 308, 288], ⟨areaIndex (0,5,7), true, (78347/500000)⟩⟩, ⟨.polynomial 37, [27, 10, 36, 332, 337, 84, 289], ⟨areaIndex (3,5,6), true, (548/3125)⟩⟩, ⟨.polynomial 38, [24, 300, 4, 312, 44, 301, 277], ⟨areaIndex (2,5,7), true, (178349/1000000)⟩⟩, ⟨.polynomial 39, [39, 302, 35, 313, 324, 15, 54], ⟨areaIndex (4,1,8), true, (324341/1000000)⟩⟩, ⟨.polynomial 39, [40, 303, 36, 314, 325, 16, 100], ⟨areaIndex (3,5,7), true, (28921/200000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,5,7), true, (28921/200000)⟩, ⟨areaIndex (4,1,8), true, (324341/1000000)⟩, ⟨areaIndex (2,5,7), true, (178349/1000000)⟩, ⟨areaIndex (3,5,6), true, (548/3125)⟩, ⟨areaIndex (0,5,7), true, (78347/500000)⟩, ⟨areaIndex (0,4,7), true, (96087/1000000)⟩, ⟨areaIndex (2,4,6), true, (184161/1000000)⟩, ⟨areaIndex (2,8,9), true, (25073/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 129, [41, 303, 34, 0, 36, 315, 286], ⟨areaIndex (5,1,7), true, (31491/200000)⟩⟩, ⟨.polynomial 110, [36, 39, 30, 313, 327, 0, 289], ⟨areaIndex (1,7,8), true, (276821/1000000)⟩⟩, ⟨.polynomial 111, [50, 348, 25, 11, 365, 77, 303], ⟨areaIndex (1,6,8), true, (118253/1000000)⟩⟩, ⟨.polynomial 112, [4, 322, 40, 36, 329, 85, 96], ⟨areaIndex (6,8,9), true, (56517/200000)⟩⟩, ⟨.polynomial 43, [317, 12, 49, 29, 51, 308, 299], ⟨areaIndex (7,8,9), true, (22563/125000)⟩⟩, ⟨.polynomial 130, [36, 0, 331, 48, 347, 312, 60], ⟨areaIndex (2,4,8), true, (34143/250000)⟩⟩, ⟨.polynomial 45, [80, 19, 12], ⟨areaIndex (0,2,4), true, (482099/1000000)⟩⟩, ⟨.polynomial 131, [365, 18, 72], ⟨areaIndex (0,3,7), true, (382529/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,3,7), true, (382529/1000000)⟩, ⟨areaIndex (0,2,4), true, (482099/1000000)⟩, ⟨areaIndex (2,4,8), true, (34143/250000)⟩, ⟨areaIndex (7,8,9), true, (22563/125000)⟩, ⟨areaIndex (6,8,9), true, (56517/200000)⟩, ⟨areaIndex (1,6,8), true, (118253/1000000)⟩, ⟨areaIndex (1,7,8), true, (276821/1000000)⟩, ⟨areaIndex (5,1,7), true, (31491/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 48, [13, 12, 323], ⟨areaIndex (0,4,5), true, (345781/1000000)⟩⟩, ⟨.polynomial 49, [14, 29, 316], ⟨areaIndex (0,4,9), true, (101709/250000)⟩⟩, ⟨.polynomial 50, [29, 12, 325], ⟨areaIndex (2,4,5), true, (232931/500000)⟩⟩, ⟨.polynomial 113, [17, 33, 98], ⟨areaIndex (2,4,1), true, (248699/500000)⟩⟩, ⟨.polynomial 51, [31, 55, 319], ⟨areaIndex (2,4,9), true, (90757/125000)⟩⟩, ⟨.polynomial 52, [349, 342, 27], ⟨areaIndex (2,5,9), true, (7477/20000)⟩⟩, ⟨.polynomial 114, [16, 72, 84], ⟨areaIndex (2,5,9), false, (300801/500000)⟩⟩, ⟨.polynomial 132, [37, 82, 98], ⟨areaIndex (2,1,7), true, (381023/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,1,7), true, (381023/1000000)⟩, ⟨areaIndex (2,5,9), false, (300801/500000)⟩, ⟨areaIndex (2,5,9), true, (7477/20000)⟩, ⟨areaIndex (2,4,9), true, (90757/125000)⟩, ⟨areaIndex (2,4,1), true, (248699/500000)⟩, ⟨areaIndex (2,4,5), true, (232931/500000)⟩, ⟨areaIndex (0,4,9), true, (101709/250000)⟩, ⟨areaIndex (0,4,5), true, (345781/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 54, [25, 345, 12], ⟨areaIndex (2,8,9), true, (25887/50000)⟩⟩, ⟨.polynomial 55, [33, 17, 332], ⟨areaIndex (3,4,5), true, (2467/6250)⟩⟩, ⟨.polynomial 115, [111, 232, 19], ⟨areaIndex (3,1,8), false, (15091/25000)⟩⟩, ⟨.polynomial 115, [112, 233, 56], ⟨areaIndex (4,1,8), false, (590031/1000000)⟩⟩, ⟨.polynomial 56, [36, 84, 327], ⟨areaIndex (3,4,9), true, (490583/1000000)⟩⟩, ⟨.polynomial 133, [24, 344, 110], ⟨areaIndex (3,5,1), true, (458457/1000000)⟩⟩, ⟨.polynomial 134, [345, 112, 19], ⟨areaIndex (3,1,8), true, (355711/1000000)⟩⟩, ⟨.polynomial 57, [338, 335, 22], ⟨areaIndex (4,5,1), true, (68691/200000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (4,5,1), true, (68691/200000)⟩, ⟨areaIndex (3,1,8), true, (355711/1000000)⟩, ⟨areaIndex (3,5,1), true, (458457/1000000)⟩, ⟨areaIndex (3,4,9), true, (490583/1000000)⟩, ⟨areaIndex (4,1,8), false, (590031/1000000)⟩, ⟨areaIndex (3,1,8), false, (15091/25000)⟩, ⟨areaIndex (3,4,5), true, (2467/6250)⟩, ⟨areaIndex (2,8,9), true, (25887/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 116, [339, 49, 328], ⟨areaIndex (4,5,8), true, (293653/1000000)⟩⟩, ⟨.polynomial 58, [337, 332, 43], ⟨areaIndex (4,1,9), true, (404139/1000000)⟩⟩, ⟨.polynomial 59, [51, 333, 21], ⟨areaIndex (4,8,9), true, (381157/1000000)⟩⟩, ⟨.polynomial 62, [58], ⟨areaIndex (2,3,1), true, (11493/100000)⟩⟩, ⟨.polynomial 63, [4], ⟨areaIndex (3,4,1), false, (131309/200000)⟩⟩, ⟨.polynomial 63, [70], ⟨areaIndex (4,5,1), false, (503903/1000000)⟩⟩, ⟨.polynomial 64, [12], ⟨areaIndex (3,5,1), false, (3783/6250)⟩⟩, ⟨.polynomial 64, [9], ⟨areaIndex (3,4,5), false, (541543/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,4,5), false, (541543/1000000)⟩, ⟨areaIndex (3,5,1), false, (3783/6250)⟩, ⟨areaIndex (4,5,1), false, (503903/1000000)⟩, ⟨areaIndex (3,4,1), false, (131309/200000)⟩, ⟨areaIndex (2,3,1), true, (11493/100000)⟩, ⟨areaIndex (4,8,9), true, (381157/1000000)⟩, ⟨areaIndex (4,1,9), true, (404139/1000000)⟩, ⟨areaIndex (4,5,8), true, (293653/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [333, 38, 45, 106, 83, 374, 358], ⟨areaIndex (3,6,8), true, (156377/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [333, 369, 45, 107, 25, 93, 33], ⟨areaIndex (3,6,7), true, (85659/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [333, 43, 380, 108, 25, 23, 9], ⟨areaIndex (4,5,6), true, (20897/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [334, 44, 381, 109, 58, 23, 36], ⟨areaIndex (4,1,6), true, (242971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [335, 45, 382, 110, 41, 55, 61], ⟨areaIndex (4,6,7), true, (3587/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [336, 46, 383, 111, 27, 24, 10], ⟨areaIndex (4,6,9), true, (221613/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [337, 47, 384, 112, 116, 22, 36], ⟨areaIndex (1,6,7), true, (96729/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [332, 1, 368, 45, 402, 62, 386], ⟨areaIndex (0,1,6), true, (98109/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,1,6), true, (98109/1000000)⟩, ⟨areaIndex (1,6,7), true, (96729/500000)⟩, ⟨areaIndex (4,6,9), true, (221613/500000)⟩, ⟨areaIndex (4,6,7), true, (3587/31250)⟩, ⟨areaIndex (4,1,6), true, (242971/1000000)⟩, ⟨areaIndex (4,5,6), true, (20897/62500)⟩, ⟨areaIndex (3,6,7), true, (85659/500000)⟩, ⟨areaIndex (3,6,8), true, (156377/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [333, 2, 369, 46, 333], ⟨areaIndex (2,4,6), false, (340269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [334, 3, 370, 47, 27, 354], ⟨areaIndex (5,6,9), true, (49729/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [27, 0, 371, 378, 31, 29], ⟨areaIndex (2,4,6), true, (36851/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [28, 1, 372, 379, 74, 25, 22], ⟨areaIndex (3,4,6), true, (216253/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,8, true⟩, [29, 2, 373, 380, 38, 19, 17], ⟨areaIndex (4,6,8), true, (24833/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [13, 360, 45, 61, 13], ⟨areaIndex (3,4,7), false, (151969/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [14, 361, 46, 62, 17, 15], ⟨areaIndex (3,1,7), false, (528923/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [15, 362, 47, 63, 25, 23], ⟨areaIndex (5,1,7), true, (85221/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (5,1,7), true, (85221/500000)⟩, ⟨areaIndex (3,1,7), false, (528923/1000000)⟩, ⟨areaIndex (3,4,7), false, (151969/500000)⟩, ⟨areaIndex (4,6,8), true, (24833/125000)⟩, ⟨areaIndex (3,4,6), true, (216253/1000000)⟩, ⟨areaIndex (2,4,6), true, (36851/200000)⟩, ⟨areaIndex (5,6,9), true, (49729/250000)⟩, ⟨areaIndex (2,4,6), false, (340269/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [16, 363, 48, 64, 84, 22, 353], ⟨areaIndex (1,7,9), true, (54993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [20, 13, 372, 5, 415, 42, 412], ⟨areaIndex (0,2,6), true, (37029/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [21, 14, 373, 6, 22, 38], ⟨areaIndex (2,1,6), true, (112989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [22, 15, 374, 7, 22], ⟨areaIndex (3,4,6), false, (160287/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [23, 16, 375, 8, 34, 21], ⟨areaIndex (3,5,6), false, (239631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [24, 17, 376, 9, 31, 29], ⟨areaIndex (5,1,6), true, (109157/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [25, 18, 377, 10, 90, 28], ⟨areaIndex (1,6,9), true, (93123/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [24, 1, 378, 58, 23, 25], ⟨areaIndex (4,5,6), false, (55929/125000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (4,5,6), false, (55929/125000)⟩, ⟨areaIndex (1,6,9), true, (93123/500000)⟩, ⟨areaIndex (5,1,6), true, (109157/500000)⟩, ⟨areaIndex (3,5,6), false, (239631/1000000)⟩, ⟨areaIndex (3,4,6), false, (160287/500000)⟩, ⟨areaIndex (2,1,6), true, (112989/1000000)⟩, ⟨areaIndex (0,2,6), true, (37029/250000)⟩, ⟨areaIndex (1,7,9), true, (54993/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [25, 2, 379, 59, 25], ⟨areaIndex (5,1,6), false, (8423/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [10, 18, 23, 380, 28, 369], ⟨areaIndex (4,1,6), false, (312099/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,8, false⟩, [11, 19, 24, 381, 39, 56], ⟨areaIndex (1,6,8), false, (253311/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 5,7, true⟩, [40, 56, 26, 382, 59, 11, 363], ⟨areaIndex (5,6,7), true, (123171/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [30, 12, 372, 375, 42, 101], ⟨areaIndex (3,4,7), true, (20551/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [31, 13, 373, 376, 387, 90, 38], ⟨areaIndex (3,7,8), true, (2608/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,5, false⟩, [6, 2, 25, 377, 30, 65], ⟨areaIndex (3,5,7), false, (126803/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,8, true⟩, [7, 3, 26, 378, 38, 18], ⟨areaIndex (4,7,8), true, (58313/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (4,7,8), true, (58313/500000)⟩, ⟨areaIndex (3,5,7), false, (126803/500000)⟩, ⟨areaIndex (3,7,8), true, (2608/15625)⟩, ⟨areaIndex (3,4,7), true, (20551/125000)⟩, ⟨areaIndex (5,6,7), true, (123171/1000000)⟩, ⟨areaIndex (1,6,8), false, (253311/1000000)⟩, ⟨areaIndex (4,1,6), false, (312099/1000000)⟩, ⟨areaIndex (5,1,6), false, (8423/25000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [347, 368, 0, 379, 21, 400, 73], ⟨areaIndex (2,6,7), true, (12087/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [348, 369, 1, 380, 52, 51, 48], ⟨areaIndex (2,7,9), true, (472323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [349, 370, 2, 381, 22, 69, 33], ⟨areaIndex (3,6,7), true, (172987/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [350, 371, 3, 382, 46, 77, 95], ⟨areaIndex (3,7,9), true, (290109/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [351, 372, 4, 383, 30, 26, 64], ⟨areaIndex (6,7,9), true, (132009/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [350, 20, 376, 381, 100, 41, 410], ⟨areaIndex (2,3,7), true, (141439/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [351, 21, 377, 382, 58, 57], ⟨areaIndex (2,4,7), true, (2471/12500)⟩⟩, ⟨.polynomial 117, [0, 73, 386], ⟨areaIndex (2,4,5), true, (469029/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,4,5), true, (469029/1000000)⟩, ⟨areaIndex (2,4,7), true, (2471/12500)⟩, ⟨areaIndex (2,3,7), true, (141439/1000000)⟩, ⟨areaIndex (6,7,9), true, (132009/500000)⟩, ⟨areaIndex (3,7,9), true, (290109/1000000)⟩, ⟨areaIndex (3,6,7), true, (172987/1000000)⟩, ⟨areaIndex (2,7,9), true, (472323/1000000)⟩, ⟨areaIndex (2,6,7), true, (12087/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 119, [1, 6, 379], ⟨areaIndex (2,4,9), true, (763003/1000000)⟩⟩, ⟨.polynomial 119, [366, 7, 380], ⟨areaIndex (2,4,7), false, (77793/250000)⟩⟩, ⟨.polynomial 76, [410, 403, 32], ⟨areaIndex (2,5,9), true, (96229/250000)⟩⟩, ⟨.polynomial 77, [24, 10, 36], ⟨areaIndex (2,1,7), true, (427317/1000000)⟩⟩, ⟨.polynomial 120, [11, 405, 7], ⟨areaIndex (2,7,9), true, (7467/15625)⟩⟩, ⟨.polynomial 78, [16, 77, 392], ⟨areaIndex (3,4,5), true, (402013/1000000)⟩⟩, ⟨.polynomial 79, [34, 401, 42], ⟨areaIndex (3,4,1), true, (17257/31250)⟩⟩, ⟨.polynomial 80, [18, 11, 386], ⟨areaIndex (3,4,9), true, (547517/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,4,9), true, (547517/1000000)⟩, ⟨areaIndex (3,4,1), true, (17257/31250)⟩, ⟨areaIndex (3,4,5), true, (402013/1000000)⟩, ⟨areaIndex (2,7,9), true, (7467/15625)⟩, ⟨areaIndex (2,1,7), true, (427317/1000000)⟩, ⟨areaIndex (2,5,9), true, (96229/250000)⟩, ⟨areaIndex (2,4,7), false, (77793/250000)⟩, ⟨areaIndex (2,4,9), true, (763003/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 121, [83, 403, 26], ⟨areaIndex (3,5,1), true, (243337/500000)⟩⟩, ⟨.polynomial 81, [404, 14, 42], ⟨areaIndex (3,1,7), true, (91889/200000)⟩⟩, ⟨.polynomial 82, [405, 49, 79], ⟨areaIndex (3,1,8), true, (36763/100000)⟩⟩, ⟨.polynomial 83, [406, 402, 28], ⟨areaIndex (3,1,9), true, (186123/500000)⟩⟩, ⟨.polynomial 84, [399, 396, 36], ⟨areaIndex (4,5,1), true, (178221/500000)⟩⟩, ⟨.polynomial 85, [400, 21, 389], ⟨areaIndex (4,5,8), true, (151313/500000)⟩⟩, ⟨.polynomial 0, [398, 393, 37], ⟨areaIndex (4,1,9), true, (101493/250000)⟩⟩, ⟨.polynomial 86, [50, 394, 18], ⟨areaIndex (4,6,9), true, (235901/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (4,6,9), true, (235901/500000)⟩, ⟨areaIndex (4,1,9), true, (101493/250000)⟩, ⟨areaIndex (4,5,8), true, (151313/500000)⟩, ⟨areaIndex (4,5,1), true, (178221/500000)⟩, ⟨areaIndex (3,1,9), true, (186123/500000)⟩, ⟨areaIndex (3,1,8), true, (36763/100000)⟩, ⟨areaIndex (3,1,7), true, (91889/200000)⟩, ⟨areaIndex (3,5,1), true, (243337/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 87, [24, 395, 83], ⟨areaIndex (4,8,9), true, (39013/100000)⟩⟩, ⟨.polynomial 4, [431, 16, 430, 83, 378], ⟨areaIndex (2,3,4), true, (12443/100000)⟩⟩, ⟨.polynomial 135, [12, 413, 11, 93, 59], ⟨areaIndex (3,4,6), true, (221757/1000000)⟩⟩, ⟨.polynomial 92, [1, 5, 19, 417, 59], ⟨areaIndex (2,4,8), true, (150081/1000000)⟩⟩, ⟨.polynomial 12, [13, 6, 418, 7, 60], ⟨areaIndex (4,1,8), true, (369807/1000000)⟩⟩, ⟨.polynomial 13, [14, 400, 13, 405, 374], ⟨areaIndex (3,4,7), true, (177691/1000000)⟩⟩, ⟨.polynomial 136, [58, 401, 406, 6, 375], ⟨areaIndex (4,6,7), true, (115489/1000000)⟩⟩, ⟨.polynomial 137, [446, 59, 55, 10, 38], ⟨areaIndex (0,4,1), true, (8543/50000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,4,1), true, (8543/50000)⟩, ⟨areaIndex (4,6,7), true, (115489/1000000)⟩, ⟨areaIndex (3,4,7), true, (177691/1000000)⟩, ⟨areaIndex (4,1,8), true, (369807/1000000)⟩, ⟨areaIndex (2,4,8), true, (150081/1000000)⟩, ⟨areaIndex (3,4,6), true, (221757/1000000)⟩, ⟨areaIndex (2,3,4), true, (12443/100000)⟩, ⟨areaIndex (4,8,9), true, (39013/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 138, [419, 9, 12, 60, 67], ⟨areaIndex (1,6,9), true, (39053/200000)⟩⟩, ⟨.polynomial 139, [110, 420, 57, 6, 39], ⟨areaIndex (0,3,6), true, (29263/250000)⟩⟩, ⟨.polynomial 140, [58, 53, 444, 62, 39], ⟨areaIndex (0,4,6), true, (166147/1000000)⟩⟩, ⟨.polynomial 123, [0, 2, 59, 11, 41], ⟨areaIndex (0,6,9), true, (252261/1000000)⟩⟩, ⟨.polynomial 141, [444, 65, 436, 9, 47], ⟨areaIndex (2,4,6), true, (13489/62500)⟩⟩, ⟨.polynomial 142, [445, 65, 0, 424, 49], ⟨areaIndex (2,1,6), true, (66549/500000)⟩⟩, ⟨.polynomial 96, [438, 14, 431, 67, 61], ⟨areaIndex (5,6,9), true, (55083/250000)⟩⟩, ⟨.polynomial 143, [426, 15, 422, 67, 51], ⟨areaIndex (1,6,9), true, (103679/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (1,6,9), true, (103679/500000)⟩, ⟨areaIndex (5,6,9), true, (55083/250000)⟩, ⟨areaIndex (2,1,6), true, (66549/500000)⟩, ⟨areaIndex (2,4,6), true, (13489/62500)⟩, ⟨areaIndex (0,6,9), true, (252261/1000000)⟩, ⟨areaIndex (0,4,6), true, (166147/1000000)⟩, ⟨areaIndex (0,3,6), true, (29263/250000)⟩, ⟨areaIndex (1,6,9), true, (39053/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 97, [28, 411, 27, 416, 383], ⟨areaIndex (2,4,7), true, (27011/125000)⟩⟩, ⟨.polynomial 97, [29, 412, 28, 417, 31], ⟨areaIndex (1,7,9), true, (135269/500000)⟩⟩, ⟨.polynomial 98, [106, 418, 24, 421, 60], ⟨areaIndex (5,1,7), true, (184829/1000000)⟩⟩, ⟨.polynomial 144, [13, 411, 45, 422, 44], ⟨areaIndex (4,7,8), true, (126369/1000000)⟩⟩, ⟨.polynomial 125, [26, 415, 40, 420, 387], ⟨areaIndex (3,4,7), true, (178931/1000000)⟩⟩, ⟨.polynomial 26, [17, 9, 20, 59, 36, 455, 398], ⟨areaIndex (0,4,6), true, (190079/1000000)⟩⟩, ⟨.polynomial 27, [32, 70, 25, 12, 29, 0, 81], ⟨areaIndex (0,5,6), true, (6613/25000)⟩⟩, ⟨.polynomial 145, [33, 9, 26, 455, 32, 447, 80], ⟨areaIndex (2,4,6), true, (45603/200000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,4,6), true, (45603/200000)⟩, ⟨areaIndex (0,5,6), true, (6613/25000)⟩, ⟨areaIndex (0,4,6), true, (190079/1000000)⟩, ⟨areaIndex (3,4,7), true, (178931/1000000)⟩, ⟨areaIndex (4,7,8), true, (126369/1000000)⟩, ⟨areaIndex (5,1,7), true, (184829/1000000)⟩, ⟨areaIndex (1,7,9), true, (135269/500000)⟩, ⟨areaIndex (2,4,7), true, (27011/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 102, [19, 456, 29, 0, 438, 10, 83], ⟨areaIndex (2,6,8), true, (3108/15625)⟩⟩, ⟨.polynomial 104, [20, 43, 30, 8, 439, 37, 84], ⟨areaIndex (2,7,8), true, (130597/500000)⟩⟩, ⟨.polynomial 146, [465, 19, 74, 429, 3, 426, 57], ⟨areaIndex (0,4,7), true, (65987/500000)⟩⟩, ⟨.polynomial 37, [25, 12, 35, 451, 456, 80, 408], ⟨areaIndex (3,5,6), true, (195801/1000000)⟩⟩, ⟨.polynomial 39, [37, 420, 33, 431, 442, 9, 96], ⟨areaIndex (3,5,7), true, (87059/500000)⟩⟩, ⟨.polynomial 147, [45, 13, 430, 15, 42, 81, 410], ⟨areaIndex (5,1,6), true, (46357/200000)⟩⟩, ⟨.polynomial 43, [431, 4, 43, 10, 45, 422, 413], ⟨areaIndex (7,8,9), true, (104269/500000)⟩⟩, ⟨.polynomial 148, [23, 50, 79, 426, 9, 13, 61], ⟨areaIndex (0,7,9), true, (338539/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,7,9), true, (338539/1000000)⟩, ⟨areaIndex (7,8,9), true, (104269/500000)⟩, ⟨areaIndex (5,1,6), true, (46357/200000)⟩, ⟨areaIndex (3,5,7), true, (87059/500000)⟩, ⟨areaIndex (3,5,6), true, (195801/1000000)⟩, ⟨areaIndex (0,4,7), true, (65987/500000)⟩, ⟨areaIndex (2,7,8), true, (130597/500000)⟩, ⟨areaIndex (2,6,8), true, (3108/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 49, [5, 0, 427], ⟨areaIndex (0,4,9), true, (563513/1000000)⟩⟩, ⟨.polynomial 149, [9, 450, 33], ⟨areaIndex (2,4,9), true, (792817/1000000)⟩⟩, ⟨.polynomial 51, [17, 415, 429], ⟨areaIndex (2,7,9), false, (567407/1000000)⟩⟩, ⟨.polynomial 133, [7, 446, 5], ⟨areaIndex (3,5,1), true, (260293/500000)⟩⟩, ⟨.polynomial 59, [16, 431, 5], ⟨areaIndex (4,8,9), true, (427907/1000000)⟩⟩, ⟨.polynomial 64, [1], ⟨areaIndex (3,4,5), false, (239707/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [425, 13, 472, 76, 5, 4, 1], ⟨areaIndex (4,6,9), true, (53373/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,7, true⟩, [420, 0, 456, 15, 22, 4], ⟨areaIndex (2,6,7), false, (3469/25000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,6,7), false, (3469/25000)⟩, ⟨areaIndex (4,6,9), true, (53373/100000)⟩, ⟨areaIndex (3,4,5), false, (239707/500000)⟩, ⟨areaIndex (4,8,9), true, (427907/1000000)⟩, ⟨areaIndex (3,5,1), true, (260293/500000)⟩, ⟨areaIndex (2,7,9), false, (567407/1000000)⟩, ⟨areaIndex (2,4,9), true, (792817/1000000)⟩, ⟨areaIndex (0,4,9), true, (563513/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [2, 443, 11, 19, 472, 16, 464], ⟨areaIndex (2,6,7), true, (28407/200000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,6,7), true, (28407/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpmpppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR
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
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 0) (u := 1) (low := (28407/200000)) (high := (3469/25000))
    hstate51 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpmpppmmm.bounds_hold p hc hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAPR hBFP hBPS hCFQ hCPS hEQS hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.Rpmpppmmmm
