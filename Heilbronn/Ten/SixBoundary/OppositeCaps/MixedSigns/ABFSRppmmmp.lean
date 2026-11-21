module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSBoundsRppmmm

/-! The scalar contradiction of the AB/FS route Rppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rppmmmp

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

def facts : List SFact := [Bracket.fact (4,0,7) false, Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩⟩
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
  have hf13 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,8,1) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb15 := (Bracket.fact (5,6,0) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb16 := (Bracket.fact (6,9,3) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb17 := (Bracket.fact (7,9,4) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (0,5,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 6) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb19 := (Bracket.fact (2,9,7) false) :: tb18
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

def seeds : List Endpoint := [⟨areaIndex (2,7,9), false, (21605027/50200000)⟩, ⟨areaIndex (2,1,7), false, (5972380859/12600200000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (52510538899/63001000000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (0,5,9), false, (41580/63001)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,7), false, (8150874617/12600200000)⟩, ⟨areaIndex (0,3,4), false, (52018935319/63001000000)⟩, ⟨areaIndex (0,2,7), false, (425813280099/1000000000000)⟩, ⟨areaIndex (0,2,4), false, (171290018310129/251000000000000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (714547923/6300100000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,5,1), true, (717351/1000000)⟩, ⟨areaIndex (3,4,6), true, (104026940909/500000000000)⟩, ⟨areaIndex (3,4,1), true, (5111841/10040000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (347/500)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,9), true, (347/500)⟩, ⟨areaIndex (2,4,7), true, (232255287/1575025000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (10490461101/63001000000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (10982064681/63001000000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (717351/1000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,7,9) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((21605027/50200000))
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
    cap_seed hs (2,5,1) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,3,4) true (52018935319/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52018935319/63001000000))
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
    cap_seed hs (0,2,4) true (171290018310129/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((171290018310129/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (714547923/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-714547923/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (717351/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-717351/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (104026940909/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-104026940909/500000000000))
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (232255287/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-232255287/1575025000))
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10982064681/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10982064681/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (717351/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-717351/1000000))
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
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,5,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨2,0,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨5,2,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨7,2,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C29

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 25, 13], ⟨areaIndex (2,5,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [50, 42, 47, 46, 10], ⟨areaIndex (0,2,5), true, (161381/500000)⟩⟩, ⟨.polynomial 2, [0, 30, 50, 33, 5], ⟨areaIndex (0,2,9), true, (113449/1000000)⟩⟩, ⟨.polynomial 3, [38, 29, 37, 30, 3], ⟨areaIndex (2,4,6), true, (18183/100000)⟩⟩, ⟨.polynomial 4, [37, 31, 36, 34, 5], ⟨areaIndex (2,5,6), true, (77207/500000)⟩⟩, ⟨.polynomial 5, [38, 31, 0, 33, 7], ⟨areaIndex (2,1,6), true, (20957/200000)⟩⟩, ⟨.polynomial 6, [38, 32, 37, 33, 6], ⟨areaIndex (2,5,6), true, (170061/1000000)⟩⟩, ⟨.polynomial 7, [52, 23, 48, 29, 14], ⟨areaIndex (3,5,7), true, (40433/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,5,7), true, (40433/200000)⟩, ⟨areaIndex (2,5,6), true, (170061/1000000)⟩, ⟨areaIndex (2,1,6), true, (20957/200000)⟩, ⟨areaIndex (2,5,6), true, (77207/500000)⟩, ⟨areaIndex (2,4,6), true, (18183/100000)⟩, ⟨areaIndex (0,2,9), true, (113449/1000000)⟩, ⟨areaIndex (0,2,5), true, (161381/500000)⟩, ⟨areaIndex (2,5,7), false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [41, 25, 37, 29, 13], ⟨areaIndex (5,1,7), true, (2259/20000)⟩⟩, ⟨.polynomial 9, [38, 23, 36, 0, 8], ⟨areaIndex (1,6,7), true, (3827/40000)⟩⟩, ⟨.polynomial 10, [7, 25, 50, 41, 16], ⟨areaIndex (2,1,9), true, (56889/500000)⟩⟩, ⟨.polynomial 11, [45, 26, 0, 29, 13], ⟨areaIndex (4,1,9), true, (49883/500000)⟩⟩, ⟨.polynomial 12, [57, 37, 4, 9, 53, 50, 14], ⟨areaIndex (0,3,7), true, (330713/1000000)⟩⟩, ⟨.polynomial 13, [56, 39, 33, 10, 55, 44, 17], ⟨areaIndex (0,5,6), true, (26703/250000)⟩⟩, ⟨.polynomial 14, [12, 31, 55, 50, 60, 35, 22], ⟨areaIndex (2,5,7), true, (8567/50000)⟩⟩, ⟨.polynomial 15, [60, 32, 56, 39, 2, 36, 23], ⟨areaIndex (3,5,7), true, (102863/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,7), true, (102863/500000)⟩, ⟨areaIndex (2,5,7), true, (8567/50000)⟩, ⟨areaIndex (0,5,6), true, (26703/250000)⟩, ⟨areaIndex (0,3,7), true, (330713/1000000)⟩, ⟨areaIndex (4,1,9), true, (49883/500000)⟩, ⟨areaIndex (2,1,9), true, (56889/500000)⟩, ⟨areaIndex (1,6,7), true, (3827/40000)⟩, ⟨areaIndex (5,1,7), true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [1, 4, 41, 37, 47, 33, 21], ⟨areaIndex (5,7,9), true, (33113/250000)⟩⟩, ⟨.polynomial 17, [64, 59, 13], ⟨areaIndex (0,2,4), true, (36783/100000)⟩⟩, ⟨.polynomial 18, [65, 4, 11], ⟨areaIndex (0,2,5), true, (369873/1000000)⟩⟩, ⟨.polynomial 19, [13, 46, 9], ⟨areaIndex (2,1,7), true, (14673/50000)⟩⟩, ⟨.polynomial 20, [45, 31], ⟨areaIndex (0,7,9), true, (162869/1000000)⟩⟩, ⟨.polynomial 21, [67, 21], ⟨areaIndex (0,2,9), true, (161623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 7,9, false⟩, [33, 49, 61, 69, 1, 47], ⟨areaIndex (6,7,9), true, (48253/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [33, 46, 65, 67, 64, 7, 42], ⟨areaIndex (5,6,7), true, (3303/31250)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (5,6,7), true, (3303/31250)⟩, ⟨areaIndex (6,7,9), true, (48253/500000)⟩, ⟨areaIndex (0,2,9), true, (161623/1000000)⟩, ⟨areaIndex (0,7,9), true, (162869/1000000)⟩, ⟨areaIndex (2,1,7), true, (14673/50000)⟩, ⟨areaIndex (0,2,5), true, (369873/1000000)⟩, ⟨areaIndex (0,2,4), true, (36783/100000)⟩, ⟨areaIndex (5,7,9), true, (33113/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [30, 7, 3, 65, 6, 61, 58], ⟨areaIndex (2,4,7), true, (281243/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,5, false⟩, [31, 8, 4, 66, 6, 56], ⟨areaIndex (2,5,7), true, (172021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [31, 43, 6, 1, 57, 44, 41], ⟨areaIndex (5,7,9), true, (4899/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,5, true⟩, [29, 0, 52, 1, 29], ⟨areaIndex (2,5,7), false, (317221/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [30, 1, 53, 2, 30], ⟨areaIndex (2,7,9), false, (2121/5000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 5,9, true⟩, [31, 2, 54, 3, 31], ⟨areaIndex (5,7,9), false, (18873/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,2, false⟩, [1, 7, 56, 57, 76, 8], ⟨areaIndex (0,2,6), true, (483/5000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [2, 8, 57, 58, 6, 65], ⟨areaIndex (2,4,6), true, (13363/62500)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,4,6), true, (13363/62500)⟩, ⟨areaIndex (0,2,6), true, (483/5000)⟩, ⟨areaIndex (5,7,9), false, (18873/62500)⟩, ⟨areaIndex (2,7,9), false, (2121/5000)⟩, ⟨areaIndex (2,5,7), false, (317221/1000000)⟩, ⟨areaIndex (5,7,9), true, (4899/31250)⟩, ⟨areaIndex (2,5,7), true, (172021/1000000)⟩, ⟨areaIndex (2,4,7), true, (281243/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [3, 9, 58, 59, 6, 63], ⟨areaIndex (2,5,6), true, (189863/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 5,9, true⟩, [4, 10, 59, 60, 35, 3], ⟨areaIndex (5,6,9), false, (244513/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,4, false⟩, [0, 11, 7, 10, 71, 2, 68], ⟨areaIndex (2,4,7), true, (295683/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [1, 12, 8, 11, 2, 66], ⟨areaIndex (2,5,7), true, (105431/500000)⟩⟩, ⟨.polynomial 22, [5, 75, 63], ⟨areaIndex (0,2,7), true, (1413/5000)⟩⟩, ⟨.polynomial 23, [39, 4, 63], ⟨areaIndex (5,6,9), false, (235063/500000)⟩⟩, ⟨.polynomial 0, [40, 2, 11], ⟨areaIndex (2,7,9), false, (385359/1000000)⟩⟩, ⟨.polynomial 24, [66, 65, 16], ⟨areaIndex (2,7,9), true, (141253/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,7,9), true, (141253/500000)⟩, ⟨areaIndex (2,7,9), false, (385359/1000000)⟩, ⟨areaIndex (5,6,9), false, (235063/500000)⟩, ⟨areaIndex (0,2,7), true, (1413/5000)⟩, ⟨areaIndex (2,5,7), true, (105431/500000)⟩, ⟨areaIndex (2,4,7), true, (295683/1000000)⟩, ⟨areaIndex (5,6,9), false, (244513/500000)⟩, ⟨areaIndex (2,5,6), true, (189863/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 25, [3, 66, 18, 67, 1], ⟨areaIndex (0,2,6), true, (21441/200000)⟩⟩, ⟨.polynomial 3, [6, 67, 75, 68, 2], ⟨areaIndex (2,4,6), true, (238843/1000000)⟩⟩, ⟨.polynomial 6, [6, 68, 73, 69, 3], ⟨areaIndex (2,5,6), true, (218373/1000000)⟩⟩, ⟨.polynomial 26, [0, 16, 74, 19, 5], ⟨areaIndex (2,5,7), true, (114423/500000)⟩⟩, ⟨.polynomial 27, [71, 17, 4, 20, 16], ⟨areaIndex (6,7,9), true, (140089/1000000)⟩⟩, ⟨.polynomial 28, [2, 47, 71], ⟨areaIndex (5,6,9), false, (27601/62500)⟩⟩, ⟨.polynomial 29, [22, 19, 1], ⟨areaIndex (5,6,9), true, (402553/1000000)⟩⟩, ⟨.polynomial 29, [23, 1, 20], ⟨areaIndex (6,7,9), false, (11197/62500)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (6,7,9), false, (11197/62500)⟩, ⟨areaIndex (5,6,9), true, (402553/1000000)⟩, ⟨areaIndex (5,6,9), false, (27601/62500)⟩, ⟨areaIndex (6,7,9), true, (140089/1000000)⟩, ⟨areaIndex (2,5,7), true, (114423/500000)⟩, ⟨areaIndex (2,5,6), true, (218373/1000000)⟩, ⟨areaIndex (2,4,6), true, (238843/1000000)⟩, ⟨areaIndex (0,2,6), true, (21441/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [60, 6, 90, 7, 89, 4, 67], ⟨areaIndex (5,6,7), true, (13939/125000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,6,7), true, (13939/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (5,6,9), true, (402553/1000000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (218373/1000000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (13939/125000)⟩, ⟨areaIndex (6,7,9), false, (11197/62500)⟩]
def zeroTest : BaryTest := ⟨(2,5,9),6,6,7,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-52962296257/23625000000000) := by decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS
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
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate6 (⟨areaIndex (2,5,9), false, (189/251)⟩) (by decide +kernel), hstate6 (⟨areaIndex (5,6,9), true, (402553/1000000)⟩) (by decide +kernel), hstate6 (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel), hstate6 (⟨areaIndex (2,5,6), true, (218373/1000000)⟩) (by decide +kernel), hstate6 (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel), hstate6 (⟨areaIndex (5,6,7), true, (13939/125000)⟩) (by decide +kernel), hstate6 (⟨areaIndex (6,7,9), false, (11197/62500)⟩) (by decide +kernel), List.forall_mem_nil _⟩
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
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc hEHQ hACP hAEP hAPR hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rppmmmp
