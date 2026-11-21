module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSBoundsRppmmm

/-! The scalar contradiction of the AB/FS route Rppmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rppmmmmp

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

open MixedSigns.AB_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (4,0,7) false, Bracket.fact (0,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-257571438957/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-4954494431/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((240016557/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-232255287/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-39684179521951/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2554197996739/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-93941318429/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-290409/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((2380226399/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-6697454561167/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-215267795577/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-57129636731/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((1357068640188647/31500500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb14 := (Bracket.fact (3,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,2,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 1) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,9)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,7,9)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,2,9) false
    exact h
  let tb15 := (Bracket.fact (7,2,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,8,1) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb17 := (Bracket.fact (5,6,0) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb18 := (Bracket.fact (7,9,4) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,5,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 4) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 0 2 true
            [(-1,[0, 1]), (1,[0]), (1,[1, 3])] ((171290018310129/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 4) (W 0) (W 2) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb20 := (Bracket.fact (4,0,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (3,1,8), false, (151184556589603/251000000000000)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,9), false, (50599291869/63001000000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (24394781887/50000000000)⟩, ⟨areaIndex (2,1,8), false, (52246171643/63001000000)⟩, ⟨areaIndex (2,1,7), false, (5972380859/12600200000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,7), false, (22752684653729/50200000000000)⟩, ⟨areaIndex (2,5,1), false, (52510538899/63001000000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,9), false, (41580/63001)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,7), false, (8150874617/12600200000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (52018935319/63001000000)⟩, ⟨areaIndex (0,2,9), false, (130252073/251000000)⟩, ⟨areaIndex (0,2,7), false, (425813280099/1000000000000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (171290018310129/251000000000000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (717351/1000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (11901187061181/50200000000000)⟩, ⟨areaIndex (3,4,1), true, (5111841/10040000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,8,9), true, (1563851436103/6275000000000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,9), true, (1068321947/3150050000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (10490461101/63001000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (11817/62500)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (10982064681/63001000000)⟩, ⟨areaIndex (0,3,8), true, (6432894513131017/63001000000000000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (717351/1000000)⟩, ⟨areaIndex (0,3,4), true, (99815443410397/251000000000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (151184556589603/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((151184556589603/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (50599291869/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((50599291869/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (24394781887/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((24394781887/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52246171643/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52246171643/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,7) true (22752684653729/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 7 true
              [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((22752684653729/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52018935319/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52018935319/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (130252073/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((130252073/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (425813280099/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((425813280099/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (171290018310129/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((171290018310129/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (717351/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-717351/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (11901187061181/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-11901187061181/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (5111841/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-5111841/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (1563851436103/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-1563851436103/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (1068321947/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1068321947/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (10490461101/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10490461101/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (11817/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-11817/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10982064681/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10982064681/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (6432894513131017/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-6432894513131017/63001000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (717351/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-717351/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (99815443410397/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-99815443410397/251000000000000))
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
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 2 6 5 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 5 7 2 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 53, 37], ⟨areaIndex (2,4,7), false, (100899/200000)⟩⟩, ⟨.polynomial 1, [47, 43, 36], ⟨areaIndex (3,4,9), true, (16923/40000)⟩⟩, ⟨.polynomial 2, [81, 69, 78, 76, 20], ⟨areaIndex (0,2,5), true, (161381/500000)⟩⟩, ⟨.polynomial 3, [77, 72, 75, 73, 24], ⟨areaIndex (0,5,6), true, (100431/1000000)⟩⟩, ⟨.polynomial 4, [61, 54, 60, 58, 9], ⟨areaIndex (2,4,6), true, (49233/250000)⟩⟩, ⟨.polynomial 5, [79, 50, 76, 53, 26], ⟨areaIndex (3,5,8), true, (96071/1000000)⟩⟩, ⟨.polynomial 6, [66, 51, 65, 53, 6], ⟨areaIndex (2,3,4), true, (12169/100000)⟩⟩, ⟨.polynomial 7, [67, 1, 66, 51, 19], ⟨areaIndex (3,1,8), true, (24839/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,1,8), true, (24839/200000)⟩, ⟨areaIndex (2,3,4), true, (12169/100000)⟩, ⟨areaIndex (3,5,8), true, (96071/1000000)⟩, ⟨areaIndex (2,4,6), true, (49233/250000)⟩, ⟨areaIndex (0,5,6), true, (100431/1000000)⟩, ⟨areaIndex (0,2,5), true, (161381/500000)⟩, ⟨areaIndex (3,4,9), true, (16923/40000)⟩, ⟨areaIndex (2,4,7), false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 44, 65, 6, 12], ⟨areaIndex (2,4,9), true, (173949/500000)⟩⟩, ⟨.polynomial 9, [83, 43, 76, 53, 24], ⟨areaIndex (3,5,7), true, (40433/200000)⟩⟩, ⟨.polynomial 10, [70, 43, 62, 54, 20], ⟨areaIndex (3,1,9), true, (54251/200000)⟩⟩, ⟨.polynomial 11, [66, 48, 64, 52, 22], ⟨areaIndex (5,1,7), true, (2259/20000)⟩⟩, ⟨.polynomial 12, [69, 45, 64, 53, 22], ⟨areaIndex (4,1,9), true, (59389/500000)⟩⟩, ⟨.polynomial 13, [89, 1, 80, 66, 22], ⟨areaIndex (0,1,7), true, (15847/125000)⟩⟩, ⟨.polynomial 14, [71, 81, 51, 11, 67, 84, 29], ⟨areaIndex (2,4,7), true, (108481/500000)⟩⟩, ⟨.polynomial 14, [72, 82, 52, 12, 68, 85, 14], ⟨areaIndex (0,5,1), true, (141917/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,1), true, (141917/500000)⟩, ⟨areaIndex (2,4,7), true, (108481/500000)⟩, ⟨areaIndex (0,1,7), true, (15847/125000)⟩, ⟨areaIndex (4,1,9), true, (59389/500000)⟩, ⟨areaIndex (5,1,7), true, (2259/20000)⟩, ⟨areaIndex (3,1,9), true, (54251/200000)⟩, ⟨areaIndex (3,5,7), true, (40433/200000)⟩, ⟨areaIndex (2,4,9), true, (173949/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [70, 82, 66, 0, 68, 12, 40], ⟨areaIndex (1,6,9), true, (116469/1000000)⟩⟩, ⟨.polynomial 16, [44, 91, 59, 1, 6, 84, 31], ⟨areaIndex (3,1,7), true, (179301/1000000)⟩⟩, ⟨.polynomial 17, [76, 83, 59, 95, 73, 87, 29], ⟨areaIndex (0,5,6), true, (13051/125000)⟩⟩, ⟨.polynomial 18, [89, 72, 59, 97, 86, 76, 29], ⟨areaIndex (0,4,7), true, (146163/1000000)⟩⟩, ⟨.polynomial 19, [1, 72, 51, 98, 86, 74, 30], ⟨areaIndex (0,6,9), true, (9721/100000)⟩⟩, ⟨.polynomial 20, [90, 70, 83, 12, 89, 71, 43], ⟨areaIndex (4,6,8), true, (39253/250000)⟩⟩, ⟨.polynomial 21, [19, 59, 89, 79, 98, 63, 39], ⟨areaIndex (2,5,7), true, (8567/50000)⟩⟩, ⟨.polynomial 22, [81, 52, 64, 74, 80, 55, 33], ⟨areaIndex (4,6,7), true, (27449/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,6,7), true, (27449/250000)⟩, ⟨areaIndex (2,5,7), true, (8567/50000)⟩, ⟨areaIndex (4,6,8), true, (39253/250000)⟩, ⟨areaIndex (0,6,9), true, (9721/100000)⟩, ⟨areaIndex (0,4,7), true, (146163/1000000)⟩, ⟨areaIndex (0,5,6), true, (13051/125000)⟩, ⟨areaIndex (3,1,7), true, (179301/1000000)⟩, ⟨areaIndex (1,6,9), true, (116469/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [98, 51, 8, 66, 97, 54, 26], ⟨areaIndex (0,7,9), true, (135833/1000000)⟩⟩, ⟨.polynomial 24, [86, 52, 80, 67, 85, 55, 27], ⟨areaIndex (2,7,9), true, (123301/1000000)⟩⟩, ⟨.polynomial 25, [103, 95, 21], ⟨areaIndex (0,2,4), true, (95733/250000)⟩⟩, ⟨.polynomial 26, [96, 89, 5], ⟨areaIndex (0,4,8), true, (85753/250000)⟩⟩, ⟨.polynomial 27, [8, 3, 63], ⟨areaIndex (0,4,9), true, (93749/250000)⟩⟩, ⟨.polynomial 28, [96, 15, 17], ⟨areaIndex (0,5,1), true, (166363/500000)⟩⟩, ⟨.polynomial 29, [97, 5, 60], ⟨areaIndex (0,5,9), true, (321833/1000000)⟩⟩, ⟨.polynomial 30, [16, 5, 66], ⟨areaIndex (2,4,9), true, (433263/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,4,9), true, (433263/1000000)⟩, ⟨areaIndex (0,5,9), true, (321833/1000000)⟩, ⟨areaIndex (0,5,1), true, (166363/500000)⟩, ⟨areaIndex (0,4,9), true, (93749/250000)⟩, ⟨areaIndex (0,4,8), true, (85753/250000)⟩, ⟨areaIndex (0,2,4), true, (95733/250000)⟩, ⟨areaIndex (2,7,9), true, (123301/1000000)⟩, ⟨areaIndex (0,7,9), true, (135833/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [9, 6, 62], ⟨areaIndex (2,5,9), true, (387641/1000000)⟩⟩, ⟨.polynomial 32, [87, 83, 16], ⟨areaIndex (2,1,9), true, (302469/1000000)⟩⟩, ⟨.polynomial 33, [80, 16, 71], ⟨areaIndex (3,4,1), true, (7959/15625)⟩⟩, ⟨.polynomial 34, [25, 77, 65], ⟨areaIndex (3,5,9), true, (77633/200000)⟩⟩, ⟨.polynomial 35, [12, 71, 62], ⟨areaIndex (4,6,9), true, (73949/250000)⟩⟩, ⟨.polynomial 36, [25, 69, 66], ⟨areaIndex (5,1,6), true, (5979/20000)⟩⟩, ⟨.polynomial 37, [8], ⟨areaIndex (0,3,1), true, (166363/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [62, 90, 102, 116, 103, 5, 66], ⟨areaIndex (1,6,9), true, (138749/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,6,9), true, (138749/1000000)⟩, ⟨areaIndex (0,3,1), true, (166363/500000)⟩, ⟨areaIndex (5,1,6), true, (5979/20000)⟩, ⟨areaIndex (4,6,9), true, (73949/250000)⟩, ⟨areaIndex (3,5,9), true, (77633/200000)⟩, ⟨areaIndex (3,4,1), true, (7959/15625)⟩, ⟨areaIndex (2,1,9), true, (302469/1000000)⟩, ⟨areaIndex (2,5,9), true, (387641/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [62, 90, 19, 117, 115, 33, 38], ⟨areaIndex (3,4,6), true, (112581/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 91, 20, 118, 115, 102, 5], ⟨areaIndex (3,5,6), true, (319427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 1, 111, 114, 109, 32, 82], ⟨areaIndex (5,6,7), true, (21059/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 1, 24, 115, 15, 88, 82], ⟨areaIndex (4,6,8), true, (184113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [63, 87, 109, 116, 114, 92, 85], ⟨areaIndex (4,5,6), true, (26133/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 88, 110, 117, 20, 87, 72], ⟨areaIndex (6,7,9), true, (19807/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [63, 83, 32, 26, 15, 84, 79], ⟨areaIndex (5,7,9), true, (60631/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [63, 3, 109, 116, 67, 95, 41], ⟨areaIndex (3,5,6), false, (632867/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,6), false, (632867/1000000)⟩, ⟨areaIndex (5,7,9), true, (60631/500000)⟩, ⟨areaIndex (6,7,9), true, (19807/200000)⟩, ⟨areaIndex (4,5,6), true, (26133/200000)⟩, ⟨areaIndex (4,6,8), true, (184113/1000000)⟩, ⟨areaIndex (5,6,7), true, (21059/200000)⟩, ⟨areaIndex (3,5,6), true, (319427/1000000)⟩, ⟨areaIndex (3,4,6), true, (112581/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 36, 34, 115, 21, 106, 105], ⟨areaIndex (2,4,7), true, (277879/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [64, 37, 35, 116, 123, 93], ⟨areaIndex (3,5,7), true, (223849/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [64, 3, 25, 117, 119, 5, 13], ⟨areaIndex (4,6,7), true, (8083/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [64, 79, 113, 116, 130, 111, 110], ⟨areaIndex (2,3,6), true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 89, 105, 3, 111, 97, 44], ⟨areaIndex (3,7,8), true, (102889/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [60, 82, 104, 107, 112, 45, 0], ⟨areaIndex (3,6,8), true, (5053/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [59, 14, 104, 108, 111, 22], ⟨areaIndex (2,4,6), true, (26859/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [60, 15, 105, 109, 110, 22], ⟨areaIndex (2,5,6), true, (6443/31250)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,5,6), true, (6443/31250)⟩, ⟨areaIndex (2,4,6), true, (26859/125000)⟩, ⟨areaIndex (3,6,8), true, (5053/50000)⟩, ⟨areaIndex (3,7,8), true, (102889/1000000)⟩, ⟨areaIndex (2,3,6), true, (28993/250000)⟩, ⟨areaIndex (4,6,7), true, (8083/62500)⟩, ⟨areaIndex (3,5,7), true, (223849/1000000)⟩, ⟨areaIndex (2,4,7), true, (277879/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [61, 16, 106, 110, 49, 21, 54], ⟨areaIndex (3,4,6), true, (63259/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [62, 17, 107, 111, 118, 101, 21], ⟨areaIndex (3,5,6), true, (327719/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [63, 18, 108, 112, 69, 45], ⟨areaIndex (4,1,6), false, (519709/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [64, 19, 109, 113, 69, 92], ⟨areaIndex (5,1,6), false, (498011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 97, 42, 106, 24, 98, 93], ⟨areaIndex (5,7,9), true, (62159/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [62, 0, 103, 11, 22, 31, 125], ⟨areaIndex (0,1,7), true, (81093/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [63, 1, 104, 12, 122, 117, 28], ⟨areaIndex (2,1,7), true, (21077/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [64, 2, 105, 13, 11, 7, 113], ⟨areaIndex (2,6,7), true, (11077/100000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,6,7), true, (11077/100000)⟩, ⟨areaIndex (2,1,7), true, (21077/62500)⟩, ⟨areaIndex (0,1,7), true, (81093/500000)⟩, ⟨areaIndex (5,7,9), true, (62159/500000)⟩, ⟨areaIndex (5,1,6), false, (498011/1000000)⟩, ⟨areaIndex (4,1,6), false, (519709/1000000)⟩, ⟨areaIndex (3,5,6), true, (327719/1000000)⟩, ⟨areaIndex (3,4,6), true, (63259/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [65, 3, 106, 14, 107, 26, 24], ⟨areaIndex (1,6,7), true, (33009/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 0, 14, 102, 103, 98, 96], ⟨areaIndex (5,7,9), true, (31571/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [6, 1, 23, 54, 127, 126, 14], ⟨areaIndex (2,3,7), true, (169821/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [7, 2, 24, 55, 125, 124, 12], ⟨areaIndex (2,4,7), true, (289007/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [8, 3, 25, 56, 123, 12], ⟨areaIndex (2,5,7), true, (96747/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [9, 4, 26, 57, 113, 11], ⟨areaIndex (3,5,7), true, (225997/1000000)⟩⟩, ⟨.polynomial 38, [147, 133, 6], ⟨areaIndex (0,2,7), true, (29677/100000)⟩⟩, ⟨.polynomial 39, [143, 140, 14], ⟨areaIndex (0,3,4), true, (109759/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,4), true, (109759/250000)⟩, ⟨areaIndex (0,2,7), true, (29677/100000)⟩, ⟨areaIndex (3,5,7), true, (225997/1000000)⟩, ⟨areaIndex (2,5,7), true, (96747/500000)⟩, ⟨areaIndex (2,4,7), true, (289007/1000000)⟩, ⟨areaIndex (2,3,7), true, (169821/1000000)⟩, ⟨areaIndex (5,7,9), true, (31571/250000)⟩, ⟨areaIndex (1,6,7), true, (33009/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 40, [52, 10, 109], ⟨areaIndex (0,4,1), true, (401349/1000000)⟩⟩, ⟨.polynomial 41, [142, 135, 29], ⟨areaIndex (0,4,8), true, (370113/1000000)⟩⟩, ⟨.polynomial 42, [141, 12, 62], ⟨areaIndex (0,5,1), true, (46017/125000)⟩⟩, ⟨.polynomial 43, [23, 129, 118], ⟨areaIndex (2,3,1), true, (75493/250000)⟩⟩, ⟨.polynomial 0, [8, 13, 113], ⟨areaIndex (2,4,1), true, (719239/1000000)⟩⟩, ⟨.polynomial 44, [9, 51, 112], ⟨areaIndex (2,4,9), true, (126327/250000)⟩⟩, ⟨.polynomial 45, [88, 15, 66], ⟨areaIndex (2,5,7), false, (191653/500000)⟩⟩, ⟨.polynomial 46, [10, 53, 13], ⟨areaIndex (2,5,9), true, (443079/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,5,9), true, (443079/1000000)⟩, ⟨areaIndex (2,5,7), false, (191653/500000)⟩, ⟨areaIndex (2,4,9), true, (126327/250000)⟩, ⟨areaIndex (2,4,1), true, (719239/1000000)⟩, ⟨areaIndex (2,3,1), true, (75493/250000)⟩, ⟨areaIndex (0,5,1), true, (46017/125000)⟩, ⟨areaIndex (0,4,8), true, (370113/1000000)⟩, ⟨areaIndex (0,4,1), true, (401349/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [134, 130, 40], ⟨areaIndex (2,1,9), true, (324749/1000000)⟩⟩, ⟨.polynomial 48, [11, 123, 15], ⟨areaIndex (3,5,9), true, (445281/1000000)⟩⟩, ⟨.polynomial 49, [39, 16, 36], ⟨areaIndex (5,6,9), true, (165307/500000)⟩⟩, ⟨.polynomial 4, [6, 133, 5, 137, 88], ⟨areaIndex (2,4,6), true, (29177/125000)⟩⟩, ⟨.polynomial 50, [139, 134, 4, 138, 89], ⟨areaIndex (2,5,6), true, (216743/1000000)⟩⟩, ⟨.polynomial 6, [9, 130, 144, 50, 85], ⟨areaIndex (2,3,4), true, (15659/125000)⟩⟩, ⟨.polynomial 51, [130, 32, 80, 129, 38], ⟨areaIndex (3,1,8), true, (32167/250000)⟩⟩, ⟨.polynomial 11, [142, 124, 24, 128, 98], ⟨areaIndex (5,1,7), true, (24231/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (5,1,7), true, (24231/200000)⟩, ⟨areaIndex (3,1,8), true, (32167/250000)⟩, ⟨areaIndex (2,3,4), true, (15659/125000)⟩, ⟨areaIndex (2,5,6), true, (216743/1000000)⟩, ⟨areaIndex (2,4,6), true, (29177/125000)⟩, ⟨areaIndex (5,6,9), true, (165307/500000)⟩, ⟨areaIndex (3,5,9), true, (445281/1000000)⟩, ⟨areaIndex (2,1,9), true, (324749/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [11, 121, 7, 129, 98], ⟨areaIndex (4,1,9), true, (128373/1000000)⟩⟩, ⟨.polynomial 13, [18, 1, 156, 26, 10], ⟨areaIndex (0,1,7), true, (21953/125000)⟩⟩, ⟨.polynomial 52, [144, 61, 140, 17, 9, 159, 115], ⟨areaIndex (1,6,9), true, (75027/500000)⟩⟩, ⟨.polynomial 53, [134, 17, 37, 18, 4, 160, 112], ⟨areaIndex (1,6,8), true, (52651/500000)⟩⟩, ⟨.polynomial 54, [162, 146, 47, 170, 161, 147, 103], ⟨areaIndex (0,5,6), true, (26499/250000)⟩⟩, ⟨.polynomial 18, [163, 30, 133, 171, 160, 16, 103], ⟨areaIndex (0,4,7), true, (161157/1000000)⟩⟩, ⟨.polynomial 20, [163, 143, 156, 16, 20, 144, 116], ⟨areaIndex (4,6,8), true, (201551/1000000)⟩⟩, ⟨.polynomial 55, [150, 137, 128, 28, 14, 25, 103], ⟨areaIndex (3,1,7), true, (51039/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,1,7), true, (51039/250000)⟩, ⟨areaIndex (4,6,8), true, (201551/1000000)⟩, ⟨areaIndex (0,4,7), true, (161157/1000000)⟩, ⟨areaIndex (0,5,6), true, (26499/250000)⟩, ⟨areaIndex (1,6,8), true, (52651/500000)⟩, ⟨areaIndex (1,6,9), true, (75027/500000)⟩, ⟨areaIndex (0,1,7), true, (21953/125000)⟩, ⟨areaIndex (4,1,9), true, (128373/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [11, 133, 53, 19, 32, 137, 37], ⟨areaIndex (2,5,7), true, (210829/1000000)⟩⟩, ⟨.polynomial 57, [130, 29, 16, 137, 17, 134, 107], ⟨areaIndex (4,7,9), true, (737/6250)⟩⟩, ⟨.polynomial 22, [156, 33, 139, 34, 21, 55, 108], ⟨areaIndex (4,6,7), true, (133653/1000000)⟩⟩, ⟨.polynomial 23, [173, 126, 24, 141, 60, 33, 101], ⟨areaIndex (0,7,9), true, (163113/1000000)⟩⟩, ⟨.polynomial 24, [161, 127, 155, 142, 24, 34, 102], ⟨areaIndex (2,7,9), true, (27441/200000)⟩⟩, ⟨.polynomial 25, [178, 170, 17], ⟨areaIndex (0,2,4), true, (52427/125000)⟩⟩, ⟨.polynomial 26, [171, 164, 7], ⟨areaIndex (0,4,8), true, (387551/1000000)⟩⟩, ⟨.polynomial 28, [170, 13, 15], ⟨areaIndex (0,5,1), true, (389779/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,1), true, (389779/1000000)⟩, ⟨areaIndex (0,4,8), true, (387551/1000000)⟩, ⟨areaIndex (0,2,4), true, (52427/125000)⟩, ⟨areaIndex (2,7,9), true, (27441/200000)⟩, ⟨areaIndex (0,7,9), true, (163113/1000000)⟩, ⟨areaIndex (4,6,7), true, (133653/1000000)⟩, ⟨areaIndex (4,7,9), true, (737/6250)⟩, ⟨areaIndex (2,5,7), true, (210829/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [36, 3, 6], ⟨areaIndex (2,4,9), true, (136033/250000)⟩⟩, ⟨.polynomial 31, [8, 4, 39], ⟨areaIndex (2,5,9), true, (237159/500000)⟩⟩, ⟨.polynomial 32, [160, 156, 15], ⟨areaIndex (2,1,9), true, (168027/500000)⟩⟩, ⟨.polynomial 33, [153, 11, 144], ⟨areaIndex (3,4,1), true, (534231/1000000)⟩⟩, ⟨.polynomial 58, [154, 150, 10], ⟨areaIndex (3,4,9), true, (89599/200000)⟩⟩, ⟨.polynomial 59, [146, 10, 44], ⟨areaIndex (4,1,6), true, (358689/1000000)⟩⟩, ⟨.polynomial 36, [22, 67, 45], ⟨areaIndex (5,1,6), true, (179243/500000)⟩⟩, ⟨.polynomial 60, [8, 136], ⟨areaIndex (2,4,8), true, (6451/50000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,4,8), true, (6451/50000)⟩, ⟨areaIndex (5,1,6), true, (179243/500000)⟩, ⟨areaIndex (4,1,6), true, (358689/1000000)⟩, ⟨areaIndex (3,4,9), true, (89599/200000)⟩, ⟨areaIndex (3,4,1), true, (534231/1000000)⟩, ⟨areaIndex (2,1,9), true, (168027/500000)⟩, ⟨areaIndex (2,5,9), true, (237159/500000)⟩, ⟨areaIndex (2,4,9), true, (136033/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [8], ⟨areaIndex (0,3,1), true, (389779/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [138, 29, 182, 190, 180, 16, 153], ⟨areaIndex (5,6,7), true, (109057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [137, 50, 177, 191, 188, 175, 44], ⟨areaIndex (3,5,6), true, (334561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [135, 0, 22, 187, 12, 160, 154], ⟨areaIndex (4,6,8), true, (205431/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [135, 159, 181, 188, 16, 158, 143], ⟨areaIndex (6,7,9), true, (102879/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [132, 29, 27, 184, 15, 175, 40], ⟨areaIndex (2,4,7), true, (290823/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [133, 30, 28, 185, 46, 166, 10], ⟨areaIndex (3,4,7), true, (239303/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [134, 31, 29, 186, 193, 163], ⟨areaIndex (3,5,7), true, (232767/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,5,7), true, (232767/1000000)⟩, ⟨areaIndex (3,4,7), true, (239303/1000000)⟩, ⟨areaIndex (2,4,7), true, (290823/1000000)⟩, ⟨areaIndex (6,7,9), true, (102879/1000000)⟩, ⟨areaIndex (4,6,8), true, (205431/1000000)⟩, ⟨areaIndex (3,5,6), true, (334561/1000000)⟩, ⟨areaIndex (5,6,7), true, (109057/1000000)⟩, ⟨areaIndex (0,3,1), true, (389779/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [135, 32, 30, 187, 189, 75, 10], ⟨areaIndex (4,6,7), true, (140461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [134, 29, 183, 186, 200, 45, 180], ⟨areaIndex (2,3,6), true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [133, 159, 59, 4, 181, 167, 35], ⟨areaIndex (3,7,8), true, (52417/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [134, 160, 60, 5, 17, 161, 156], ⟨areaIndex (5,7,9), true, (133459/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [134, 13, 178, 39, 134], ⟨areaIndex (2,5,6), false, (191001/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, true⟩, [135, 14, 179, 40, 18, 158], ⟨areaIndex (1,6,9), true, (77457/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [133, 61, 62, 180, 185, 39, 3], ⟨areaIndex (3,6,8), true, (103657/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [132, 1, 177, 181, 50, 22], ⟨areaIndex (2,4,6), true, (15051/62500)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,4,6), true, (15051/62500)⟩, ⟨areaIndex (3,6,8), true, (103657/1000000)⟩, ⟨areaIndex (1,6,9), true, (77457/500000)⟩, ⟨areaIndex (2,5,6), false, (191001/500000)⟩, ⟨areaIndex (5,7,9), true, (133459/1000000)⟩, ⟨areaIndex (3,7,8), true, (52417/500000)⟩, ⟨areaIndex (2,3,6), true, (118809/1000000)⟩, ⟨areaIndex (4,6,7), true, (140461/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [133, 2, 178, 182, 42, 20, 19], ⟨areaIndex (3,4,6), true, (264741/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [134, 3, 179, 183, 190, 173, 47], ⟨areaIndex (3,5,6), true, (169303/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [135, 4, 180, 184, 141, 41], ⟨areaIndex (4,1,6), false, (12947/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [134, 33, 173, 12, 9, 3, 181], ⟨areaIndex (2,6,7), true, (22781/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [133, 8, 174, 12, 19, 28, 196], ⟨areaIndex (0,1,7), true, (36451/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [134, 9, 175, 13, 57, 188, 26], ⟨areaIndex (2,1,7), true, (180463/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [135, 10, 176, 14, 177, 23, 8], ⟨areaIndex (1,6,7), true, (4529/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 0, 14, 172, 173, 168, 52], ⟨areaIndex (5,7,9), true, (13567/100000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (5,7,9), true, (13567/100000)⟩, ⟨areaIndex (1,6,7), true, (4529/31250)⟩, ⟨areaIndex (2,1,7), true, (180463/500000)⟩, ⟨areaIndex (0,1,7), true, (36451/200000)⟩, ⟨areaIndex (2,6,7), true, (22781/200000)⟩, ⟨areaIndex (4,1,6), false, (12947/25000)⟩, ⟨areaIndex (3,5,6), true, (169303/500000)⟩, ⟨areaIndex (3,4,6), true, (264741/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [76, 1, 22, 48, 197, 60, 14], ⟨areaIndex (2,3,7), true, (89683/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [77, 2, 23, 49, 195, 60, 9], ⟨areaIndex (2,4,7), true, (305627/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [78, 3, 24, 50, 186, 30, 9], ⟨areaIndex (3,4,7), true, (247807/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [79, 4, 25, 51, 183, 9], ⟨areaIndex (3,5,7), true, (29933/125000)⟩⟩, ⟨.polynomial 38, [217, 203, 8], ⟨areaIndex (0,2,7), true, (59981/200000)⟩⟩, ⟨.polynomial 40, [47, 8, 178], ⟨areaIndex (0,4,1), true, (109103/250000)⟩⟩, ⟨.polynomial 41, [211, 204, 26], ⟨areaIndex (0,4,8), true, (391431/1000000)⟩⟩, ⟨.polynomial 43, [21, 197, 186], ⟨areaIndex (2,3,1), true, (304809/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,1), true, (304809/1000000)⟩, ⟨areaIndex (0,4,8), true, (391431/1000000)⟩, ⟨areaIndex (0,4,1), true, (109103/250000)⟩, ⟨areaIndex (0,2,7), true, (59981/200000)⟩, ⟨areaIndex (3,5,7), true, (29933/125000)⟩, ⟨areaIndex (3,4,7), true, (247807/1000000)⟩, ⟨areaIndex (2,4,7), true, (305627/1000000)⟩, ⟨areaIndex (2,3,7), true, (89683/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 0, [6, 10, 181], ⟨areaIndex (2,4,1), true, (759553/1000000)⟩⟩, ⟨.polynomial 0, [156, 11, 182], ⟨areaIndex (2,4,7), false, (422569/1000000)⟩⟩, ⟨.polynomial 44, [8, 45, 48], ⟨areaIndex (2,4,9), true, (35047/62500)⟩⟩, ⟨.polynomial 45, [157, 13, 59], ⟨areaIndex (2,5,7), false, (351407/1000000)⟩⟩, ⟨.polynomial 46, [51, 47, 12], ⟨areaIndex (2,5,9), true, (60463/125000)⟩⟩, ⟨.polynomial 47, [203, 199, 23], ⟨areaIndex (2,1,9), true, (170457/500000)⟩⟩, ⟨.polynomial 61, [62, 36, 15], ⟨areaIndex (5,1,6), true, (18757/50000)⟩⟩, ⟨.polynomial 49, [37, 15, 34], ⟨areaIndex (5,6,9), true, (173803/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (5,6,9), true, (173803/500000)⟩, ⟨areaIndex (5,1,6), true, (18757/50000)⟩, ⟨areaIndex (2,1,9), true, (170457/500000)⟩, ⟨areaIndex (2,5,9), true, (60463/125000)⟩, ⟨areaIndex (2,5,7), false, (351407/1000000)⟩, ⟨areaIndex (2,4,9), true, (35047/62500)⟩, ⟨areaIndex (2,4,7), false, (422569/1000000)⟩, ⟨areaIndex (2,4,1), true, (759553/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 62, [8, 40, 211, 7, 158], ⟨areaIndex (2,3,4), true, (132601/1000000)⟩⟩, ⟨.polynomial 4, [8, 203, 6, 207, 158], ⟨areaIndex (2,4,6), true, (251669/1000000)⟩⟩, ⟨.polynomial 50, [209, 204, 5, 208, 159], ⟨areaIndex (2,5,6), true, (224487/1000000)⟩⟩, ⟨.polynomial 51, [199, 28, 149, 198, 107], ⟨areaIndex (3,1,8), true, (32903/250000)⟩⟩, ⟨.polynomial 12, [11, 189, 6, 197, 166], ⟨areaIndex (4,1,9), true, (135267/1000000)⟩⟩, ⟨.polynomial 63, [211, 5, 207, 6, 32], ⟨areaIndex (1,6,9), true, (35191/200000)⟩⟩, ⟨.polynomial 64, [17, 195, 64, 24, 12], ⟨areaIndex (0,1,7), true, (203651/1000000)⟩⟩, ⟨.polynomial 65, [62, 196, 25, 199, 13], ⟨areaIndex (5,1,7), true, (125833/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (5,1,7), true, (125833/1000000)⟩, ⟨areaIndex (0,1,7), true, (203651/1000000)⟩, ⟨areaIndex (1,6,9), true, (35191/200000)⟩, ⟨areaIndex (4,1,9), true, (135267/1000000)⟩, ⟨areaIndex (3,1,8), true, (32903/250000)⟩, ⟨areaIndex (2,5,6), true, (224487/1000000)⟩, ⟨areaIndex (2,4,6), true, (251669/1000000)⟩, ⟨areaIndex (2,3,4), true, (132601/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 66, [26, 46, 28, 0, 12], ⟨areaIndex (1,6,7), true, (76399/500000)⟩⟩, ⟨.polynomial 53, [204, 18, 34, 19, 5, 230, 182], ⟨areaIndex (1,6,8), true, (113699/1000000)⟩⟩, ⟨.polynomial 18, [232, 28, 202, 240, 229, 17, 172], ⟨areaIndex (0,4,7), true, (170611/1000000)⟩⟩, ⟨.polynomial 20, [232, 212, 225, 16, 20, 213, 185], ⟨areaIndex (4,6,8), true, (53827/250000)⟩⟩, ⟨.polynomial 55, [219, 206, 197, 27, 14, 24, 172], ⟨areaIndex (3,1,7), true, (54071/250000)⟩⟩, ⟨.polynomial 56, [10, 202, 51, 20, 33, 206, 34], ⟨areaIndex (2,5,7), true, (113713/500000)⟩⟩, ⟨.polynomial 57, [199, 28, 16, 206, 17, 203, 176], ⟨areaIndex (4,7,9), true, (3941/31250)⟩⟩, ⟨.polynomial 22, [225, 6, 208, 35, 22, 53, 177], ⟨areaIndex (4,6,7), true, (146787/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (4,6,7), true, (146787/1000000)⟩, ⟨areaIndex (4,7,9), true, (3941/31250)⟩, ⟨areaIndex (2,5,7), true, (113713/500000)⟩, ⟨areaIndex (3,1,7), true, (54071/250000)⟩, ⟨areaIndex (4,6,8), true, (53827/250000)⟩, ⟨areaIndex (0,4,7), true, (170611/1000000)⟩, ⟨areaIndex (1,6,8), true, (113699/1000000)⟩, ⟨areaIndex (1,6,7), true, (76399/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 24, [229, 195, 223, 210, 24, 32, 170], ⟨areaIndex (2,7,9), true, (70439/500000)⟩⟩, ⟨.polynomial 67, [192, 6, 23], ⟨areaIndex (0,2,4), false, (169443/250000)⟩⟩, ⟨.polynomial 68, [7, 11, 207], ⟨areaIndex (0,4,1), true, (233631/500000)⟩⟩, ⟨.polynomial 26, [240, 233, 7], ⟨areaIndex (0,4,8), true, (100327/250000)⟩⟩, ⟨.polynomial 28, [239, 13, 12], ⟨areaIndex (0,5,1), true, (105621/250000)⟩⟩, ⟨.polynomial 30, [35, 4, 6], ⟨areaIndex (2,4,9), true, (572617/1000000)⟩⟩, ⟨.polynomial 69, [8, 40, 14], ⟨areaIndex (2,5,1), true, (142837/200000)⟩⟩, ⟨.polynomial 31, [9, 6, 39], ⟨areaIndex (2,5,9), true, (251987/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,5,9), true, (251987/500000)⟩, ⟨areaIndex (2,5,1), true, (142837/200000)⟩, ⟨areaIndex (2,4,9), true, (572617/1000000)⟩, ⟨areaIndex (0,5,1), true, (105621/250000)⟩, ⟨areaIndex (0,4,8), true, (100327/250000)⟩, ⟨areaIndex (0,4,1), true, (233631/500000)⟩, ⟨areaIndex (0,2,4), false, (169443/250000)⟩, ⟨areaIndex (2,7,9), true, (70439/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [230, 226, 18], ⟨areaIndex (2,1,9), true, (72391/200000)⟩⟩, ⟨.polynomial 33, [38, 12, 214], ⟨areaIndex (3,4,1), true, (557091/1000000)⟩⟩, ⟨.polynomial 58, [39, 220, 11], ⟨areaIndex (3,4,9), true, (466919/1000000)⟩⟩, ⟨.polynomial 59, [216, 11, 18], ⟨areaIndex (4,1,6), true, (78517/200000)⟩⟩, ⟨.polynomial 36, [20, 66, 19], ⟨areaIndex (5,1,6), true, (48461/125000)⟩⟩, ⟨.polynomial 37, [8], ⟨areaIndex (0,3,1), true, (105621/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [12, 28, 251, 259, 249, 16, 222], ⟨areaIndex (5,6,7), true, (22289/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [206, 51, 246, 260, 253, 241, 223], ⟨areaIndex (4,5,6), true, (130807/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,5,6), true, (130807/1000000)⟩, ⟨areaIndex (5,6,7), true, (22289/200000)⟩, ⟨areaIndex (0,3,1), true, (105621/250000)⟩, ⟨areaIndex (5,1,6), true, (48461/125000)⟩, ⟨areaIndex (4,1,6), true, (78517/200000)⟩, ⟨areaIndex (3,4,9), true, (466919/1000000)⟩, ⟨areaIndex (3,4,1), true, (557091/1000000)⟩, ⟨areaIndex (2,1,9), true, (72391/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [205, 55, 253, 256, 2, 13], ⟨areaIndex (0,1,6), true, (20043/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [200, 25, 26, 252, 254, 1, 5], ⟨areaIndex (4,6,7), true, (459/3125)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [199, 24, 248, 1, 265, 42, 245], ⟨areaIndex (2,3,6), true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [198, 224, 53, 49, 246, 232, 31], ⟨areaIndex (3,7,8), true, (106463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [199, 225, 54, 50, 13, 229], ⟨areaIndex (5,1,7), true, (31659/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [200, 226, 55, 51, 13, 227, 222], ⟨areaIndex (5,7,9), true, (68303/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [200, 9, 244, 35, 200], ⟨areaIndex (2,5,6), false, (441/1250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, true⟩, [201, 10, 245, 36, 14, 224], ⟨areaIndex (1,6,9), true, (11171/62500)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,6,9), true, (11171/62500)⟩, ⟨areaIndex (2,5,6), false, (441/1250)⟩, ⟨areaIndex (5,7,9), true, (68303/500000)⟩, ⟨areaIndex (5,1,7), true, (31659/250000)⟩, ⟨areaIndex (3,7,8), true, (106463/1000000)⟩, ⟨areaIndex (2,3,6), true, (2979/25000)⟩, ⟨areaIndex (4,6,7), true, (459/3125)⟩, ⟨areaIndex (0,1,6), true, (20043/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [199, 31, 60, 246, 251, 36, 4], ⟨areaIndex (3,6,8), true, (2623/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [198, 1, 243, 247, 48, 19], ⟨areaIndex (2,4,6), true, (25393/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [199, 2, 244, 248, 41, 16, 15], ⟨areaIndex (3,4,6), true, (6931/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [200, 3, 245, 249, 206, 38], ⟨areaIndex (4,1,6), false, (258283/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [199, 29, 238, 57, 52, 51, 19], ⟨areaIndex (2,1,7), true, (375097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [200, 30, 239, 58, 10, 3, 247], ⟨areaIndex (2,6,7), true, (57871/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [199, 8, 240, 58, 241, 17, 6], ⟨areaIndex (1,6,7), true, (156661/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 0, 13, 236, 237, 232, 47], ⟨areaIndex (5,7,9), true, (69419/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,7,9), true, (69419/500000)⟩, ⟨areaIndex (1,6,7), true, (156661/1000000)⟩, ⟨areaIndex (2,6,7), true, (57871/500000)⟩, ⟨areaIndex (2,1,7), true, (375097/1000000)⟩, ⟨areaIndex (4,1,6), false, (258283/500000)⟩, ⟨areaIndex (3,4,6), true, (6931/25000)⟩, ⟨areaIndex (2,4,6), true, (25393/100000)⟩, ⟨areaIndex (3,6,8), true, (2623/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [140, 1, 17, 11, 258, 55, 6], ⟨areaIndex (2,4,7), true, (80363/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [141, 2, 18, 12, 249, 23, 6], ⟨areaIndex (3,4,7), true, (2077/8000)⟩⟩, ⟨.polynomial 38, [279, 265, 4], ⟨areaIndex (0,2,7), true, (150871/500000)⟩⟩, ⟨.polynomial 43, [16, 257, 246], ⟨areaIndex (2,3,1), true, (7629/25000)⟩⟩, ⟨.polynomial 0, [3, 7, 241], ⟨areaIndex (2,4,1), true, (789549/1000000)⟩⟩, ⟨.polynomial 0, [216, 8, 242], ⟨areaIndex (2,4,7), false, (204199/500000)⟩⟩, ⟨.polynomial 44, [5, 37, 39], ⟨areaIndex (2,4,9), true, (294221/500000)⟩⟩, ⟨.polynomial 45, [41, 10, 18], ⟨areaIndex (2,5,1), true, (729159/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,5,1), true, (729159/1000000)⟩, ⟨areaIndex (2,4,9), true, (294221/500000)⟩, ⟨areaIndex (2,4,7), false, (204199/500000)⟩, ⟨areaIndex (2,4,1), true, (789549/1000000)⟩, ⟨areaIndex (2,3,1), true, (7629/25000)⟩, ⟨areaIndex (0,2,7), true, (150871/500000)⟩, ⟨areaIndex (3,4,7), true, (2077/8000)⟩, ⟨areaIndex (2,4,7), true, (80363/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 45, [218, 11, 19], ⟨areaIndex (2,5,7), false, (66351/200000)⟩⟩, ⟨.polynomial 46, [43, 40, 9], ⟨areaIndex (2,5,9), true, (253571/500000)⟩⟩, ⟨.polynomial 47, [264, 260, 18], ⟨areaIndex (2,1,9), true, (5699/15625)⟩⟩, ⟨.polynomial 4, [6, 261, 4, 265, 216], ⟨areaIndex (2,4,6), true, (52533/200000)⟩⟩, ⟨.polynomial 50, [4, 262, 2, 266, 217], ⟨areaIndex (2,5,6), true, (29457/125000)⟩⟩, ⟨.polynomial 51, [257, 20, 207, 256, 165], ⟨areaIndex (3,1,8), true, (133043/1000000)⟩⟩, ⟨.polynomial 70, [11, 254, 281, 13, 5], ⟨areaIndex (0,4,7), true, (87349/500000)⟩⟩, ⟨.polynomial 64, [12, 252, 0, 18, 9], ⟨areaIndex (0,1,7), true, (45833/200000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,1,7), true, (45833/200000)⟩, ⟨areaIndex (0,4,7), true, (87349/500000)⟩, ⟨areaIndex (3,1,8), true, (133043/1000000)⟩, ⟨areaIndex (2,5,6), true, (29457/125000)⟩, ⟨areaIndex (2,4,6), true, (52533/200000)⟩, ⟨areaIndex (2,1,9), true, (5699/15625)⟩, ⟨areaIndex (2,5,9), true, (253571/500000)⟩, ⟨areaIndex (2,5,7), false, (66351/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 65, [50, 253, 19, 256, 10], ⟨areaIndex (5,1,7), true, (27441/200000)⟩⟩, ⟨.polynomial 66, [20, 34, 19, 0, 8], ⟨areaIndex (1,6,7), true, (10867/62500)⟩⟩, ⟨.polynomial 53, [261, 46, 25, 47, 4, 287, 239], ⟨areaIndex (1,6,8), true, (119561/1000000)⟩⟩, ⟨.polynomial 71, [277, 3, 260, 16, 14, 286, 229], ⟨areaIndex (0,4,7), true, (178591/1000000)⟩⟩, ⟨.polynomial 72, [3, 270, 20, 274, 253, 22, 29], ⟨areaIndex (1,7,9), true, (25819/250000)⟩⟩, ⟨.polynomial 56, [8, 258, 38, 16, 23, 262, 25], ⟨areaIndex (2,5,7), true, (120219/500000)⟩⟩, ⟨.polynomial 57, [255, 21, 11, 262, 12, 259, 232], ⟨areaIndex (4,7,9), true, (133151/1000000)⟩⟩, ⟨.polynomial 73, [277, 23, 273, 6, 12, 40, 14], ⟨areaIndex (1,6,9), true, (99953/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (1,6,9), true, (99953/500000)⟩, ⟨areaIndex (4,7,9), true, (133151/1000000)⟩, ⟨areaIndex (2,5,7), true, (120219/500000)⟩, ⟨areaIndex (1,7,9), true, (25819/250000)⟩, ⟨areaIndex (0,4,7), true, (178591/1000000)⟩, ⟨areaIndex (1,6,8), true, (119561/1000000)⟩, ⟨areaIndex (1,6,7), true, (10867/62500)⟩, ⟨areaIndex (5,1,7), true, (27441/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [285, 3, 16, 266, 20, 24, 226], ⟨areaIndex (2,7,9), true, (73991/500000)⟩⟩, ⟨.polynomial 67, [248, 5, 19], ⟨areaIndex (0,2,4), false, (655621/1000000)⟩⟩, ⟨.polynomial 68, [6, 10, 263], ⟨areaIndex (0,4,1), true, (125189/250000)⟩⟩, ⟨.polynomial 28, [294, 11, 10], ⟨areaIndex (0,5,1), true, (45937/100000)⟩⟩, ⟨.polynomial 69, [6, 31, 11], ⟨areaIndex (2,5,1), true, (37637/50000)⟩⟩, ⟨.polynomial 69, [239, 7, 12], ⟨areaIndex (2,1,7), false, (91169/200000)⟩⟩, ⟨.polynomial 31, [8, 5, 30], ⟨areaIndex (2,5,9), true, (263629/500000)⟩⟩, ⟨.polynomial 74, [285, 33, 13], ⟨areaIndex (2,1,7), true, (191307/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,1,7), true, (191307/500000)⟩, ⟨areaIndex (2,5,9), true, (263629/500000)⟩, ⟨areaIndex (2,1,7), false, (91169/200000)⟩, ⟨areaIndex (2,5,1), true, (37637/50000)⟩, ⟨areaIndex (0,5,1), true, (45937/100000)⟩, ⟨areaIndex (0,4,1), true, (125189/250000)⟩, ⟨areaIndex (0,2,4), false, (655621/1000000)⟩, ⟨areaIndex (2,7,9), true, (73991/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [286, 282, 8], ⟨areaIndex (2,1,9), true, (192953/500000)⟩⟩, ⟨.polynomial 36, [16, 50, 15], ⟨areaIndex (5,1,6), true, (211261/500000)⟩⟩, ⟨.polynomial 37, [6], ⟨areaIndex (0,3,1), true, (45937/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [9, 23, 304, 312, 302, 13, 275], ⟨areaIndex (5,6,7), true, (56957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [257, 41, 305, 308, 1, 9], ⟨areaIndex (0,1,6), true, (54071/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [250, 18, 299, 0, 316, 33, 296], ⟨areaIndex (2,3,6), true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [249, 275, 6, 37, 249], ⟨areaIndex (2,4,7), false, (400881/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [250, 276, 7, 38, 297, 249], ⟨areaIndex (2,5,7), false, (308523/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,5,7), false, (308523/1000000)⟩, ⟨areaIndex (2,4,7), false, (400881/1000000)⟩, ⟨areaIndex (2,3,6), true, (119203/1000000)⟩, ⟨areaIndex (0,1,6), true, (54071/500000)⟩, ⟨areaIndex (5,6,7), true, (56957/500000)⟩, ⟨areaIndex (0,3,1), true, (45937/100000)⟩, ⟨areaIndex (5,1,6), true, (211261/500000)⟩, ⟨areaIndex (2,1,9), true, (192953/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 1,9, true⟩, [250, 6, 294, 27, 7, 273], ⟨areaIndex (1,6,9), true, (41201/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [251, 24, 9, 19, 251], ⟨areaIndex (5,1,7), false, (52609/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [12, 24, 44, 296, 37, 41], ⟨areaIndex (2,4,6), true, (266053/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,7, true⟩, [13, 25, 45, 297, 4, 280], ⟨areaIndex (4,6,7), false, (38739/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, true⟩, [14, 26, 46, 298, 254, 2], ⟨areaIndex (5,1,6), false, (494747/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [250, 4, 295, 299, 16, 14], ⟨areaIndex (2,5,6), true, (121993/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [249, 23, 288, 44, 42, 41, 13], ⟨areaIndex (2,1,7), true, (387351/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [250, 24, 289, 45, 9, 4, 297], ⟨areaIndex (2,6,7), true, (58691/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,6,7), true, (58691/500000)⟩, ⟨areaIndex (2,1,7), true, (387351/1000000)⟩, ⟨areaIndex (2,5,6), true, (121993/500000)⟩, ⟨areaIndex (5,1,6), false, (494747/1000000)⟩, ⟨areaIndex (4,6,7), false, (38739/200000)⟩, ⟨areaIndex (2,4,6), true, (266053/1000000)⟩, ⟨areaIndex (5,1,7), false, (52609/250000)⟩, ⟨areaIndex (1,6,9), true, (41201/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [3, 30, 12, 31, 306, 43, 5], ⟨areaIndex (2,4,7), true, (337569/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [4, 31, 13, 32, 20, 3], ⟨areaIndex (2,5,7), true, (240979/1000000)⟩⟩, ⟨.polynomial 0, [1, 3, 287], ⟨areaIndex (2,4,1), true, (2556/3125)⟩⟩, ⟨.polynomial 0, [262, 4, 288], ⟨areaIndex (2,4,7), false, (24759/62500)⟩⟩, ⟨.polynomial 0, [263, 3, 289], ⟨areaIndex (2,1,7), false, (222963/500000)⟩⟩, ⟨.polynomial 45, [3, 6, 36], ⟨areaIndex (2,5,1), true, (153107/200000)⟩⟩, ⟨.polynomial 75, [1, 308, 6], ⟨areaIndex (1,6,7), false, (29443/125000)⟩⟩, ⟨.polynomial 76, [4, 7, 6, 309, 2], ⟨areaIndex (2,4,6), true, (35713/125000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,4,6), true, (35713/125000)⟩, ⟨areaIndex (1,6,7), false, (29443/125000)⟩, ⟨areaIndex (2,5,1), true, (153107/200000)⟩, ⟨areaIndex (2,1,7), false, (222963/500000)⟩, ⟨areaIndex (2,4,7), false, (24759/62500)⟩, ⟨areaIndex (2,4,1), true, (2556/3125)⟩, ⟨areaIndex (2,5,7), true, (240979/1000000)⟩, ⟨areaIndex (2,4,7), true, (337569/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 77, [2, 8, 6, 310, 3], ⟨areaIndex (2,5,6), true, (25177/100000)⟩⟩, ⟨.polynomial 78, [3, 21, 0, 40, 12], ⟨areaIndex (2,5,7), true, (246083/1000000)⟩⟩, ⟨.polynomial 65, [0, 295, 11, 298, 6], ⟨areaIndex (5,1,7), true, (74353/500000)⟩⟩, ⟨.polynomial 66, [12, 23, 11, 0, 4], ⟨areaIndex (2,5,7), true, (261437/1000000)⟩⟩, ⟨.polynomial 66, [13, 24, 12, 1, 20], ⟨areaIndex (1,6,7), true, (49899/250000)⟩⟩, ⟨.polynomial 79, [301, 0, 298, 25, 17], ⟨areaIndex (5,1,7), true, (150527/1000000)⟩⟩, ⟨.polynomial 22, [320, 1, 303, 14, 11, 26, 272], ⟨areaIndex (4,6,7), true, (84527/500000)⟩⟩, ⟨.polynomial 69, [273, 3, 1], ⟨areaIndex (2,1,7), false, (105381/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,1,7), false, (105381/250000)⟩, ⟨areaIndex (4,6,7), true, (84527/500000)⟩, ⟨areaIndex (5,1,7), true, (150527/1000000)⟩, ⟨areaIndex (1,6,7), true, (49899/250000)⟩, ⟨areaIndex (2,5,7), true, (261437/1000000)⟩, ⟨areaIndex (5,1,7), true, (74353/500000)⟩, ⟨areaIndex (2,5,7), true, (246083/1000000)⟩, ⟨areaIndex (2,5,6), true, (25177/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 74, [318, 0, 16], ⟨areaIndex (1,6,7), false, (105571/500000)⟩⟩, ⟨.polynomial 59, [302, 2, 4], ⟨areaIndex (4,1,6), true, (9233/20000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (4,1,6), true, (9233/20000)⟩, ⟨areaIndex (1,6,7), false, (105571/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (4,1,6), true, (9233/20000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (35713/125000)⟩, ⟨areaIndex (2,6,7), true, (58691/500000)⟩, ⟨areaIndex (4,6,7), true, (84527/500000)⟩, ⟨areaIndex (1,6,7), false, (105571/500000)⟩]
def zeroTest : BaryTest := ⟨(2,4,1),6,6,7,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-2455572413/1100000000000) := by decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCQS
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
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate33 (⟨areaIndex (2,4,1), false, (220/251)⟩) (by decide +kernel), hstate33 (⟨areaIndex (4,1,6), true, (9233/20000)⟩) (by decide +kernel), hstate33 (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel), hstate33 (⟨areaIndex (2,4,6), true, (35713/125000)⟩) (by decide +kernel), hstate33 (⟨areaIndex (2,6,7), true, (58691/500000)⟩) (by decide +kernel), hstate33 (⟨areaIndex (4,6,7), true, (84527/500000)⟩) (by decide +kernel), hstate33 (⟨areaIndex (1,6,7), false, (105571/500000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc hEHQ hACP hAEP hAPR hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rppmmmmp
