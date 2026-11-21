module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSBoundsRppmmm

/-! The scalar contradiction of the AB/FS route Rppmmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rppmmmmmm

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

def facts : List SFact := [Bracket.fact (4,0,7) false, Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (5,6,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (4,7,9) false, Bracket.fact (3,6,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,7,9) false, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,7,9) false :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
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
  have hf16 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb18 := (Bracket.fact (5,6,0) false) :: tb17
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
  have hf19 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 6) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb20 := (Bracket.fact (2,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide)⟩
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
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb21 := (Bracket.fact (4,0,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (5,1,9), false, (17628597/50200000)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (282649/1000000)⟩, ⟨areaIndex (2,1,9), false, (24394781887/50000000000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,7), false, (22752684653729/50200000000000)⟩, ⟨areaIndex (2,5,1), false, (52510538899/63001000000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,1,9), false, (85541967/251000000)⟩, ⟨areaIndex (0,5,9), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,9), false, (51921703943/63001000000)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (52018935319/63001000000)⟩, ⟨areaIndex (0,2,9), false, (130252073/251000000)⟩, ⟨areaIndex (0,2,7), false, (425813280099/1000000000000)⟩, ⟨areaIndex (0,2,1), false, (99844731/251000000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (171290018310129/251000000000000)⟩, ⟨areaIndex (7,8,9), true, (93/1000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,8,9), true, (33470567339/250000000000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (66187/250000)⟩, ⟨areaIndex (3,5,1), true, (717351/1000000)⟩, ⟨areaIndex (3,4,9), true, (76001395197959/251000000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (104026940909/500000000000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,7,8), true, (93941318429/500000000000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,9), true, (1068321947/3150050000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (10490461101/63001000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (7073880723/62500000000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,8,9), true, (347/500)⟩, ⟨areaIndex (0,7,9), true, (93/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (10982064681/63001000000)⟩, ⟨areaIndex (0,3,9), true, (347/500)⟩, ⟨areaIndex (0,3,8), true, (6432894513131017/63001000000000000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (717351/1000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (17628597/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((17628597/50200000))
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
    cap_seed hs (3,4,5) true (282649/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((282649/1000000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (85541967/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((85541967/251000000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,3,9) true (51921703943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51921703943/63001000000))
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
    cap_seed hs (0,2,1) true (99844731/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((99844731/251000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,8,9) false (33470567339/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-33470567339/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (66187/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-66187/250000))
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
    floor_seed hs (3,4,9) true (76001395197959/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-76001395197959/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (104026940909/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-104026940909/500000000000))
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,7,8) false (93941318429/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 7 8 true
              [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-93941318429/500000000000))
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
    floor_seed hs (2,3,7) true (7073880723/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-7073880723/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10982064681/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10982064681/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (6432894513131017/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-6432894513131017/63001000000000000))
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
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 7 9 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 3 9 0 2 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 7 8 0 2 3 9
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,5,9)
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    signed_clause hs C80.terms (by simpa [C80.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 78, 72], ⟨areaIndex (3,5,6), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [17, 65, 41], ⟨areaIndex (0,3,7), false, (638141/1000000)⟩⟩, ⟨.polynomial 2, [63, 51, 42], ⟨areaIndex (2,3,9), true, (149591/500000)⟩⟩, ⟨.polynomial 3, [10, 57, 38], ⟨areaIndex (2,4,7), false, (100899/200000)⟩⟩, ⟨.polynomial 4, [7, 59, 55], ⟨areaIndex (1,6,9), false, (37737/125000)⟩⟩, ⟨.polynomial 5, [55, 54, 29], ⟨areaIndex (2,8,9), true, (186941/500000)⟩⟩, ⟨.polynomial 6, [89, 77, 86, 85, 4], ⟨areaIndex (0,2,5), true, (20449/62500)⟩⟩, ⟨.polynomial 7, [86, 81, 85, 82, 25], ⟨areaIndex (0,5,6), true, (100431/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,5,6), true, (100431/1000000)⟩, ⟨areaIndex (0,2,5), true, (20449/62500)⟩, ⟨areaIndex (2,8,9), true, (186941/500000)⟩, ⟨areaIndex (1,6,9), false, (37737/125000)⟩, ⟨areaIndex (2,4,7), false, (100899/200000)⟩, ⟨areaIndex (2,3,9), true, (149591/500000)⟩, ⟨areaIndex (0,3,7), false, (638141/1000000)⟩, ⟨areaIndex (3,5,6), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 59, 65, 63, 11], ⟨areaIndex (2,4,6), true, (49233/250000)⟩⟩, ⟨.polynomial 9, [88, 55, 86, 57, 27], ⟨areaIndex (3,5,8), true, (96071/1000000)⟩⟩, ⟨.polynomial 10, [87, 55, 86, 56, 28], ⟨areaIndex (3,8,9), true, (28903/250000)⟩⟩, ⟨.polynomial 11, [73, 1, 71, 55, 19], ⟨areaIndex (3,1,8), true, (24839/200000)⟩⟩, ⟨.polynomial 12, [58, 48, 57, 49, 14], ⟨areaIndex (4,8,9), true, (32557/250000)⟩⟩, ⟨.polynomial 13, [92, 46, 84, 57, 26], ⟨areaIndex (3,5,7), true, (40433/200000)⟩⟩, ⟨.polynomial 14, [70, 49, 68, 53, 21], ⟨areaIndex (5,1,7), true, (2259/20000)⟩⟩, ⟨.polynomial 15, [73, 47, 68, 54, 21], ⟨areaIndex (4,1,9), true, (59389/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,1,9), true, (59389/500000)⟩, ⟨areaIndex (5,1,7), true, (2259/20000)⟩, ⟨areaIndex (3,5,7), true, (40433/200000)⟩, ⟨areaIndex (4,8,9), true, (32557/250000)⟩, ⟨areaIndex (3,1,8), true, (24839/200000)⟩, ⟨areaIndex (3,8,9), true, (28903/250000)⟩, ⟨areaIndex (3,5,8), true, (96071/1000000)⟩, ⟨areaIndex (2,4,6), true, (49233/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [96, 1, 87, 70, 21], ⟨areaIndex (0,1,7), true, (15847/125000)⟩⟩, ⟨.polynomial 17, [57, 10, 66, 96, 14, 88, 28], ⟨areaIndex (2,3,7), true, (5917/31250)⟩⟩, ⟨.polynomial 18, [76, 89, 53, 11, 72, 93, 31], ⟨areaIndex (2,4,7), true, (43517/200000)⟩⟩, ⟨.polynomial 18, [77, 90, 54, 12, 73, 94, 15], ⟨areaIndex (0,5,1), true, (284649/1000000)⟩⟩, ⟨.polynomial 19, [75, 90, 71, 0, 73, 12, 42], ⟨areaIndex (1,6,9), true, (116579/1000000)⟩⟩, ⟨.polynomial 20, [46, 100, 61, 13, 62, 92, 32], ⟨areaIndex (3,6,7), true, (154549/1000000)⟩⟩, ⟨.polynomial 21, [81, 91, 61, 103, 78, 96, 29], ⟨areaIndex (0,5,6), true, (13051/125000)⟩⟩, ⟨.polynomial 22, [98, 77, 61, 105, 94, 81, 29], ⟨areaIndex (0,4,7), true, (146163/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,7), true, (146163/1000000)⟩, ⟨areaIndex (0,5,6), true, (13051/125000)⟩, ⟨areaIndex (3,6,7), true, (154549/1000000)⟩, ⟨areaIndex (1,6,9), true, (116579/1000000)⟩, ⟨areaIndex (0,5,1), true, (284649/1000000)⟩, ⟨areaIndex (2,4,7), true, (43517/200000)⟩, ⟨areaIndex (2,3,7), true, (5917/31250)⟩, ⟨areaIndex (0,1,7), true, (15847/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [98, 18, 90, 81, 97, 75, 43], ⟨areaIndex (4,6,8), true, (35557/200000)⟩⟩, ⟨.polynomial 24, [92, 19, 90, 76, 91, 74, 44], ⟨areaIndex (6,7,8), true, (16709/125000)⟩⟩, ⟨.polynomial 25, [19, 61, 97, 84, 106, 65, 41], ⟨areaIndex (2,5,7), true, (85943/500000)⟩⟩, ⟨.polynomial 26, [86, 54, 66, 79, 85, 58, 33], ⟨areaIndex (4,6,7), true, (27449/250000)⟩⟩, ⟨.polynomial 27, [107, 53, 5, 68, 106, 57, 27], ⟨areaIndex (0,7,9), true, (24641/200000)⟩⟩, ⟨.polynomial 28, [110, 103, 20], ⟨areaIndex (0,2,4), true, (95733/250000)⟩⟩, ⟨.polynomial 29, [108, 97, 8], ⟨areaIndex (0,3,7), true, (340549/1000000)⟩⟩, ⟨.polynomial 30, [47, 2, 71], ⟨areaIndex (0,3,7), false, (9499/15625)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,7), false, (9499/15625)⟩, ⟨areaIndex (0,3,7), true, (340549/1000000)⟩, ⟨areaIndex (0,2,4), true, (95733/250000)⟩, ⟨areaIndex (0,7,9), true, (24641/200000)⟩, ⟨areaIndex (4,6,7), true, (27449/250000)⟩, ⟨areaIndex (2,5,7), true, (85943/500000)⟩, ⟨areaIndex (6,7,8), true, (16709/125000)⟩, ⟨areaIndex (4,6,8), true, (35557/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [106, 98, 7], ⟨areaIndex (0,4,8), true, (72757/200000)⟩⟩, ⟨.polynomial 32, [9, 4, 67], ⟨areaIndex (0,4,9), true, (5662/15625)⟩⟩, ⟨.polynomial 33, [105, 17, 19], ⟨areaIndex (0,5,1), true, (166363/500000)⟩⟩, ⟨.polynomial 34, [102, 101, 9], ⟨areaIndex (0,7,8), true, (39959/125000)⟩⟩, ⟨.polynomial 35, [18, 85, 76], ⟨areaIndex (2,3,9), true, (23459/62500)⟩⟩, ⟨.polynomial 36, [18, 86, 71], ⟨areaIndex (2,4,9), true, (80717/200000)⟩⟩, ⟨.polynomial 37, [11, 87, 67], ⟨areaIndex (2,5,9), true, (178943/500000)⟩⟩, ⟨.polynomial 38, [94, 90, 18], ⟨areaIndex (2,1,9), true, (302579/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,1,9), true, (302579/1000000)⟩, ⟨areaIndex (2,5,9), true, (178943/500000)⟩, ⟨areaIndex (2,4,9), true, (80717/200000)⟩, ⟨areaIndex (2,3,9), true, (23459/62500)⟩, ⟨areaIndex (0,7,8), true, (39959/125000)⟩, ⟨areaIndex (0,5,1), true, (166363/500000)⟩, ⟨areaIndex (0,4,9), true, (5662/15625)⟩, ⟨areaIndex (0,4,8), true, (72757/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [18, 80, 65], ⟨areaIndex (3,6,9), true, (340549/1000000)⟩⟩, ⟨.polynomial 40, [76, 13, 68], ⟨areaIndex (4,1,6), true, (73949/250000)⟩⟩, ⟨.polynomial 41, [14, 76, 67], ⟨areaIndex (4,6,9), true, (73949/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [63, 95, 110, 124, 111, 3, 69], ⟨areaIndex (1,6,9), true, (138773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [62, 91, 118, 122, 115, 30, 82], ⟨areaIndex (5,6,7), true, (21059/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [13, 23, 112, 123, 121, 16], ⟨areaIndex (0,6,9), true, (125013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [62, 5, 0, 124, 121, 94, 82], ⟨areaIndex (4,5,6), true, (32807/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [63, 6, 1, 125, 14, 93, 34], ⟨areaIndex (4,6,8), true, (209093/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,6,8), true, (209093/1000000)⟩, ⟨areaIndex (4,5,6), true, (32807/250000)⟩, ⟨areaIndex (0,6,9), true, (125013/1000000)⟩, ⟨areaIndex (5,6,7), true, (21059/200000)⟩, ⟨areaIndex (1,6,9), true, (138773/1000000)⟩, ⟨areaIndex (4,6,9), true, (73949/250000)⟩, ⟨areaIndex (4,1,6), true, (73949/250000)⟩, ⟨areaIndex (3,6,9), true, (340549/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [64, 88, 19, 17, 123, 96, 84], ⟨areaIndex (4,5,7), true, (6671/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [65, 89, 20, 18, 112, 38], ⟨areaIndex (7,8,9), true, (95597/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [64, 2, 116, 124, 16, 113], ⟨areaIndex (0,6,9), true, (130469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [65, 3, 117, 125, 68, 99, 41], ⟨areaIndex (3,5,6), false, (632867/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [66, 4, 118, 126, 68, 97, 41], ⟨areaIndex (3,6,9), false, (568889/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 38, 36, 124, 23, 112, 111], ⟨areaIndex (2,4,7), true, (277879/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 39, 37, 125, 128, 7, 12], ⟨areaIndex (4,6,7), true, (128919/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [64, 5, 26, 19, 138, 115, 18], ⟨areaIndex (2,3,7), true, (7839/40000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,7), true, (7839/40000)⟩, ⟨areaIndex (4,6,7), true, (128919/1000000)⟩, ⟨areaIndex (2,4,7), true, (277879/1000000)⟩, ⟨areaIndex (3,6,9), false, (568889/1000000)⟩, ⟨areaIndex (3,5,6), false, (632867/1000000)⟩, ⟨areaIndex (0,6,9), true, (130469/1000000)⟩, ⟨areaIndex (7,8,9), true, (95597/1000000)⟩, ⟨areaIndex (4,5,7), true, (6671/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 0,4, true⟩, [63, 91, 110, 2, 26, 71], ⟨areaIndex (0,4,7), false, (49097/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,1, false⟩, [60, 13, 108, 112, 78, 67], ⟨areaIndex (0,1,6), false, (155551/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,9, false⟩, [61, 14, 109, 113, 77, 126], ⟨areaIndex (0,6,9), false, (151687/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [62, 15, 110, 114, 117, 21], ⟨areaIndex (2,4,6), true, (41843/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [63, 16, 111, 115, 116, 21], ⟨areaIndex (2,5,6), true, (25063/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [64, 17, 112, 116, 121, 49, 50], ⟨areaIndex (3,6,8), true, (12907/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [65, 18, 113, 117, 69, 46], ⟨areaIndex (4,1,6), false, (519709/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [66, 19, 114, 118, 69, 95], ⟨areaIndex (5,1,6), false, (498011/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (5,1,6), false, (498011/1000000)⟩, ⟨areaIndex (4,1,6), false, (519709/1000000)⟩, ⟨areaIndex (3,6,8), true, (12907/125000)⟩, ⟨areaIndex (2,5,6), true, (25063/125000)⟩, ⟨areaIndex (2,4,6), true, (41843/200000)⟩, ⟨areaIndex (0,6,9), false, (151687/500000)⟩, ⟨areaIndex (0,1,6), false, (155551/500000)⟩, ⟨areaIndex (0,4,7), false, (49097/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,9, true⟩, [67, 20, 115, 119, 68, 64], ⟨areaIndex (5,6,9), false, (106573/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,6, true⟩, [12, 90, 105, 43, 143, 6], ⟨areaIndex (0,6,7), false, (94491/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [13, 91, 106, 44, 142, 15], ⟨areaIndex (0,7,9), true, (134781/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [14, 92, 107, 45, 112, 24], ⟨areaIndex (4,7,9), true, (19571/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 95, 13, 103, 104, 100, 98], ⟨areaIndex (5,7,9), true, (31571/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [5, 96, 24, 54, 128, 127, 9], ⟨areaIndex (2,4,7), true, (71931/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [6, 97, 25, 55, 126, 9], ⟨areaIndex (2,5,7), true, (192207/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 96, 2, 26, 36, 140, 139], ⟨areaIndex (0,1,7), true, (67419/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,1,7), true, (67419/500000)⟩, ⟨areaIndex (2,5,7), true, (192207/1000000)⟩, ⟨areaIndex (2,4,7), true, (71931/250000)⟩, ⟨areaIndex (5,7,9), true, (31571/250000)⟩, ⟨areaIndex (4,7,9), true, (19571/200000)⟩, ⟨areaIndex (0,7,9), true, (134781/1000000)⟩, ⟨areaIndex (0,6,7), false, (94491/500000)⟩, ⟨areaIndex (5,6,9), false, (106573/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [153, 49, 11], ⟨areaIndex (0,2,5), true, (49739/125000)⟩⟩, ⟨.polynomial 43, [154, 22, 124], ⟨areaIndex (0,2,9), true, (316469/1000000)⟩⟩, ⟨.polynomial 44, [50, 2, 109], ⟨areaIndex (0,4,1), true, (374001/1000000)⟩⟩, ⟨.polynomial 45, [149, 141, 27], ⟨areaIndex (0,4,8), true, (395093/1000000)⟩⟩, ⟨.polynomial 46, [52, 9, 8], ⟨areaIndex (0,4,9), true, (378799/1000000)⟩⟩, ⟨.polynomial 47, [148, 5, 62], ⟨areaIndex (0,5,1), true, (85197/250000)⟩⟩, ⟨.polynomial 2, [22, 127, 118], ⟨areaIndex (2,3,9), true, (15279/40000)⟩⟩, ⟨.polynomial 48, [9, 128, 11], ⟨areaIndex (2,4,9), true, (478579/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,4,9), true, (478579/1000000)⟩, ⟨areaIndex (2,3,9), true, (15279/40000)⟩, ⟨areaIndex (0,5,1), true, (85197/250000)⟩, ⟨areaIndex (0,4,9), true, (378799/1000000)⟩, ⟨areaIndex (0,4,8), true, (395093/1000000)⟩, ⟨areaIndex (0,4,1), true, (374001/1000000)⟩, ⟨areaIndex (0,2,9), true, (316469/1000000)⟩, ⟨areaIndex (0,2,5), true, (49739/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [9, 129, 11], ⟨areaIndex (2,5,9), true, (411491/1000000)⟩⟩, ⟨.polynomial 4, [136, 132, 37], ⟨areaIndex (2,1,9), true, (324773/1000000)⟩⟩, ⟨.polynomial 5, [132, 131, 32], ⟨areaIndex (2,8,9), true, (376479/1000000)⟩⟩, ⟨.polynomial 50, [38, 14, 108], ⟨areaIndex (5,6,9), true, (324579/1000000)⟩⟩, ⟨.polynomial 51, [167, 147, 10, 161, 100], ⟨areaIndex (0,2,8), true, (117523/1000000)⟩⟩, ⟨.polynomial 52, [159, 148, 8, 151, 99], ⟨areaIndex (0,6,9), true, (132499/1000000)⟩⟩, ⟨.polynomial 8, [144, 137, 6, 141, 89], ⟨areaIndex (2,4,6), true, (22351/100000)⟩⟩, ⟨.polynomial 53, [143, 138, 6, 142, 90], ⟨areaIndex (2,5,6), true, (105361/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,5,6), true, (105361/500000)⟩, ⟨areaIndex (2,4,6), true, (22351/100000)⟩, ⟨areaIndex (0,6,9), true, (132499/1000000)⟩, ⟨areaIndex (0,2,8), true, (117523/1000000)⟩, ⟨areaIndex (5,6,9), true, (324579/1000000)⟩, ⟨areaIndex (2,8,9), true, (376479/1000000)⟩, ⟨areaIndex (2,1,9), true, (324773/1000000)⟩, ⟨areaIndex (2,5,9), true, (411491/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [132, 26, 78, 130, 36], ⟨areaIndex (3,1,8), true, (131157/1000000)⟩⟩, ⟨.polynomial 15, [147, 121, 7, 128, 95], ⟨areaIndex (4,1,9), true, (3139/25000)⟩⟩, ⟨.polynomial 55, [145, 49, 141, 132, 85], ⟨areaIndex (2,3,6), true, (33389/250000)⟩⟩, ⟨.polynomial 56, [15, 119, 154, 128, 103], ⟨areaIndex (4,8,9), true, (66993/500000)⟩⟩, ⟨.polynomial 57, [168, 117, 6, 132, 39], ⟨areaIndex (0,7,9), true, (135113/1000000)⟩⟩, ⟨.polynomial 58, [148, 69, 145, 18, 147, 167, 116], ⟨areaIndex (1,6,7), true, (27227/250000)⟩⟩, ⟨.polynomial 59, [149, 17, 145, 19, 12, 168, 117], ⟨areaIndex (1,6,9), true, (146849/1000000)⟩⟩, ⟨.polynomial 17, [135, 22, 144, 174, 16, 166, 106], ⟨areaIndex (2,3,7), true, (210977/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,3,7), true, (210977/1000000)⟩, ⟨areaIndex (1,6,9), true, (146849/1000000)⟩, ⟨areaIndex (1,6,7), true, (27227/250000)⟩, ⟨areaIndex (0,7,9), true, (135113/1000000)⟩, ⟨areaIndex (4,8,9), true, (66993/500000)⟩, ⟨areaIndex (2,3,6), true, (33389/250000)⟩, ⟨areaIndex (4,1,9), true, (3139/25000)⟩, ⟨areaIndex (3,1,8), true, (131157/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 20, [121, 175, 136, 73, 55, 167, 107], ⟨areaIndex (3,6,7), true, (81891/500000)⟩⟩, ⟨.polynomial 60, [134, 4, 5, 168, 133, 61, 40], ⟨areaIndex (5,8,9), true, (69703/500000)⟩⟩, ⟨.polynomial 61, [173, 153, 51, 180, 172, 154, 105], ⟨areaIndex (0,5,6), true, (13257/125000)⟩⟩, ⟨.polynomial 22, [174, 153, 50, 181, 170, 157, 105], ⟨areaIndex (0,4,7), true, (29539/200000)⟩⟩, ⟨.polynomial 23, [174, 17, 166, 20, 24, 151, 119], ⟨areaIndex (4,6,8), true, (56011/250000)⟩⟩, ⟨.polynomial 24, [168, 18, 65, 152, 167, 150, 120], ⟨areaIndex (6,7,8), true, (70713/500000)⟩⟩, ⟨.polynomial 62, [182, 91, 66, 23, 17, 142, 118], ⟨areaIndex (2,7,8), true, (100281/500000)⟩⟩, ⟨.polynomial 63, [15, 138, 58, 161, 155, 142, 40], ⟨areaIndex (2,5,7), true, (40083/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,5,7), true, (40083/200000)⟩, ⟨areaIndex (2,7,8), true, (100281/500000)⟩, ⟨areaIndex (6,7,8), true, (70713/500000)⟩, ⟨areaIndex (4,6,8), true, (56011/250000)⟩, ⟨areaIndex (0,4,7), true, (29539/200000)⟩, ⟨areaIndex (0,5,6), true, (13257/125000)⟩, ⟨areaIndex (5,8,9), true, (69703/500000)⟩, ⟨areaIndex (3,6,7), true, (81891/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [136, 34, 22, 55, 23, 139, 110], ⟨areaIndex (4,7,9), true, (14951/125000)⟩⟩, ⟨.polynomial 27, [184, 130, 6, 145, 183, 36, 53], ⟨areaIndex (0,7,9), true, (139557/1000000)⟩⟩, ⟨.polynomial 28, [187, 180, 19], ⟨areaIndex (0,2,4), true, (40951/100000)⟩⟩, ⟨.polynomial 29, [185, 174, 10], ⟨areaIndex (0,3,7), true, (174891/500000)⟩⟩, ⟨.polynomial 65, [182, 50, 45], ⟨areaIndex (0,4,1), false, (737811/1000000)⟩⟩, ⟨.polynomial 31, [183, 175, 8], ⟨areaIndex (0,4,8), true, (102511/250000)⟩⟩, ⟨.polynomial 32, [10, 4, 5], ⟨areaIndex (0,4,9), true, (20343/50000)⟩⟩, ⟨.polynomial 66, [182, 5, 42], ⟨areaIndex (0,5,9), true, (358841/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,5,9), true, (358841/1000000)⟩, ⟨areaIndex (0,4,9), true, (20343/50000)⟩, ⟨areaIndex (0,4,8), true, (102511/250000)⟩, ⟨areaIndex (0,4,1), false, (737811/1000000)⟩, ⟨areaIndex (0,3,7), true, (174891/500000)⟩, ⟨areaIndex (0,2,4), true, (40951/100000)⟩, ⟨areaIndex (0,7,9), true, (139557/1000000)⟩, ⟨areaIndex (4,7,9), true, (14951/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [179, 178, 10], ⟨areaIndex (0,7,8), true, (163713/500000)⟩⟩, ⟨.polynomial 67, [22, 168, 155], ⟨areaIndex (2,3,1), true, (79889/250000)⟩⟩, ⟨.polynomial 35, [18, 163, 154], ⟨areaIndex (2,3,9), true, (396977/1000000)⟩⟩, ⟨.polynomial 36, [45, 164, 10], ⟨areaIndex (2,4,9), true, (125083/250000)⟩⟩, ⟨.polynomial 37, [12, 165, 47], ⟨areaIndex (2,5,9), true, (419699/1000000)⟩⟩, ⟨.polynomial 68, [172, 169, 23], ⟨areaIndex (2,1,7), true, (73727/250000)⟩⟩, ⟨.polynomial 38, [173, 169, 23], ⟨areaIndex (2,1,9), true, (332849/1000000)⟩⟩, ⟨.polynomial 39, [22, 159, 144], ⟨areaIndex (3,6,9), true, (174891/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,6,9), true, (174891/500000)⟩, ⟨areaIndex (2,1,9), true, (332849/1000000)⟩, ⟨areaIndex (2,1,7), true, (73727/250000)⟩, ⟨areaIndex (2,5,9), true, (419699/1000000)⟩, ⟨areaIndex (2,4,9), true, (125083/250000)⟩, ⟨areaIndex (2,3,9), true, (396977/1000000)⟩, ⟨areaIndex (2,3,1), true, (79889/250000)⟩, ⟨areaIndex (0,7,8), true, (163713/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [65, 15, 145], ⟨areaIndex (4,6,9), true, (341527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [144, 34, 195, 202, 192, 17, 72], ⟨areaIndex (5,6,7), true, (10951/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [142, 174, 189, 203, 197, 181, 73], ⟨areaIndex (4,5,6), true, (134551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [139, 3, 37, 201, 202, 166], ⟨areaIndex (3,5,6), true, (334333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [140, 4, 38, 202, 14, 170, 32], ⟨areaIndex (4,6,8), true, (29023/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [141, 165, 19, 17, 200, 173, 161], ⟨areaIndex (4,5,7), true, (107341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [142, 166, 20, 18, 189, 115], ⟨areaIndex (7,8,9), true, (97891/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [18, 162, 55, 27, 15, 163, 159], ⟨areaIndex (5,7,9), true, (31627/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,7,9), true, (31627/250000)⟩, ⟨areaIndex (7,8,9), true, (97891/1000000)⟩, ⟨areaIndex (4,5,7), true, (107341/1000000)⟩, ⟨areaIndex (4,6,8), true, (29023/125000)⟩, ⟨areaIndex (3,5,6), true, (334333/1000000)⟩, ⟨areaIndex (4,5,6), true, (134551/1000000)⟩, ⟨areaIndex (5,6,7), true, (10951/100000)⟩, ⟨areaIndex (4,6,9), true, (341527/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [142, 3, 194, 202, 17, 191], ⟨areaIndex (0,6,9), true, (33991/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [140, 1, 23, 200, 203, 6, 8], ⟨areaIndex (4,6,7), true, (68403/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,4, true⟩, [137, 165, 12, 60, 23, 21], ⟨areaIndex (0,4,7), false, (367829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [138, 166, 13, 61, 138], ⟨areaIndex (2,4,7), false, (488587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [139, 167, 14, 62, 191, 138], ⟨areaIndex (2,5,7), false, (102147/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [140, 168, 15, 63, 189, 172], ⟨areaIndex (5,1,7), true, (115191/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [137, 39, 185, 189, 20, 19], ⟨areaIndex (2,3,6), true, (136581/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [138, 40, 186, 190, 193, 19], ⟨areaIndex (2,4,6), true, (227657/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,4,6), true, (227657/1000000)⟩, ⟨areaIndex (2,3,6), true, (136581/1000000)⟩, ⟨areaIndex (5,1,7), true, (115191/1000000)⟩, ⟨areaIndex (2,5,7), false, (102147/250000)⟩, ⟨areaIndex (2,4,7), false, (488587/1000000)⟩, ⟨areaIndex (0,4,7), false, (367829/1000000)⟩, ⟨areaIndex (4,6,7), true, (68403/500000)⟩, ⟨areaIndex (0,6,9), true, (33991/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [139, 41, 187, 191, 192, 19], ⟨areaIndex (2,5,6), true, (212287/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [140, 42, 188, 192, 197, 48, 126], ⟨areaIndex (3,6,8), true, (104583/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [141, 43, 189, 193, 145, 48], ⟨areaIndex (4,1,6), false, (32401/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [142, 44, 190, 194, 7, 174, 34], ⟨areaIndex (4,6,7), false, (130899/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 46, 10, 175, 176, 172, 56], ⟨areaIndex (5,7,9), true, (134543/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [77, 47, 19, 7, 200, 199, 5], ⟨areaIndex (2,4,7), true, (296647/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [78, 48, 20, 8, 198, 5], ⟨areaIndex (2,5,7), true, (201709/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [79, 49, 21, 9, 187, 19], ⟨areaIndex (3,5,7), true, (235073/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,5,7), true, (235073/1000000)⟩, ⟨areaIndex (2,5,7), true, (201709/1000000)⟩, ⟨areaIndex (2,4,7), true, (296647/1000000)⟩, ⟨areaIndex (5,7,9), true, (134543/1000000)⟩, ⟨areaIndex (4,6,7), false, (130899/500000)⟩, ⟨areaIndex (4,1,6), false, (32401/62500)⟩, ⟨areaIndex (3,6,8), true, (104583/1000000)⟩, ⟨areaIndex (2,5,6), true, (212287/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [79, 169, 3, 22, 66, 213, 212], ⟨areaIndex (0,1,7), true, (68123/500000)⟩⟩, ⟨.polynomial 42, [226, 46, 8], ⟨areaIndex (0,2,5), true, (411343/1000000)⟩⟩, ⟨.polynomial 43, [227, 17, 197], ⟨areaIndex (0,2,9), true, (80491/250000)⟩⟩, ⟨.polynomial 44, [47, 2, 182], ⟨areaIndex (0,4,1), true, (376941/1000000)⟩⟩, ⟨.polynomial 45, [222, 214, 23], ⟨areaIndex (0,4,8), true, (52273/125000)⟩⟩, ⟨.polynomial 69, [14, 204, 191], ⟨areaIndex (2,3,1), true, (322581/1000000)⟩⟩, ⟨.polynomial 48, [8, 199, 45], ⟨areaIndex (2,4,9), true, (101851/200000)⟩⟩, ⟨.polynomial 49, [8, 200, 10], ⟨areaIndex (2,5,9), true, (107313/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,5,9), true, (107313/250000)⟩, ⟨areaIndex (2,4,9), true, (101851/200000)⟩, ⟨areaIndex (2,3,1), true, (322581/1000000)⟩, ⟨areaIndex (0,4,8), true, (52273/125000)⟩, ⟨areaIndex (0,4,1), true, (376941/1000000)⟩, ⟨areaIndex (0,2,9), true, (80491/250000)⟩, ⟨areaIndex (0,2,5), true, (411343/1000000)⟩, ⟨areaIndex (0,1,7), true, (68123/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [49, 201, 25], ⟨areaIndex (2,8,9), true, (391453/1000000)⟩⟩, ⟨.polynomial 70, [23, 48, 178], ⟨areaIndex (4,6,9), true, (174707/500000)⟩⟩, ⟨.polynomial 50, [32, 13, 179], ⟨areaIndex (5,6,9), true, (337053/1000000)⟩⟩, ⟨.polynomial 51, [238, 218, 8, 232, 171], ⟨areaIndex (0,2,8), true, (29551/250000)⟩⟩, ⟨.polynomial 71, [6, 207, 41, 211, 159], ⟨areaIndex (2,3,6), true, (68579/500000)⟩⟩, ⟨.polynomial 8, [215, 208, 6, 212, 160], ⟨areaIndex (2,4,6), true, (229357/1000000)⟩⟩, ⟨.polynomial 53, [214, 209, 6, 213, 161], ⟨areaIndex (2,5,6), true, (53527/250000)⟩⟩, ⟨.polynomial 54, [203, 21, 149, 201, 107], ⟨areaIndex (3,1,8), true, (132661/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,1,8), true, (132661/1000000)⟩, ⟨areaIndex (2,5,6), true, (53527/250000)⟩, ⟨areaIndex (2,4,6), true, (229357/1000000)⟩, ⟨areaIndex (2,3,6), true, (68579/500000)⟩, ⟨areaIndex (0,2,8), true, (29551/250000)⟩, ⟨areaIndex (5,6,9), true, (337053/1000000)⟩, ⟨areaIndex (4,6,9), true, (174707/500000)⟩, ⟨areaIndex (2,8,9), true, (391453/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 15, [218, 192, 41, 199, 166], ⟨areaIndex (4,1,9), true, (126757/1000000)⟩⟩, ⟨.polynomial 16, [241, 27, 232, 43, 28], ⟨areaIndex (0,1,7), true, (145781/1000000)⟩⟩, ⟨.polynomial 56, [13, 64, 225, 199, 174], ⟨areaIndex (4,8,9), true, (35037/250000)⟩⟩, ⟨.polynomial 58, [218, 63, 215, 15, 45, 237, 186], ⟨areaIndex (1,6,7), true, (22337/200000)⟩⟩, ⟨.polynomial 59, [219, 53, 215, 16, 45, 238, 187], ⟨areaIndex (1,6,9), true, (76087/500000)⟩⟩, ⟨.polynomial 17, [205, 19, 214, 244, 50, 236, 176], ⟨areaIndex (2,3,7), true, (26873/125000)⟩⟩, ⟨.polynomial 20, [191, 245, 206, 67, 46, 237, 177], ⟨areaIndex (3,6,7), true, (33063/200000)⟩⟩, ⟨.polynomial 60, [204, 61, 4, 238, 203, 54, 36], ⟨areaIndex (5,8,9), true, (153503/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (5,8,9), true, (153503/1000000)⟩, ⟨areaIndex (3,6,7), true, (33063/200000)⟩, ⟨areaIndex (2,3,7), true, (26873/125000)⟩, ⟨areaIndex (1,6,9), true, (76087/500000)⟩, ⟨areaIndex (1,6,7), true, (22337/200000)⟩, ⟨areaIndex (4,8,9), true, (35037/250000)⟩, ⟨areaIndex (0,1,7), true, (145781/1000000)⟩, ⟨areaIndex (4,1,9), true, (126757/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 72, [14, 245, 48, 19, 213, 234, 177], ⟨areaIndex (3,4,6), true, (239717/1000000)⟩⟩, ⟨.polynomial 61, [244, 224, 46, 251, 243, 225, 176], ⟨areaIndex (0,5,6), true, (13301/125000)⟩⟩, ⟨.polynomial 22, [245, 52, 44, 252, 241, 228, 176], ⟨areaIndex (0,4,7), true, (15109/100000)⟩⟩, ⟨.polynomial 23, [245, 18, 237, 20, 22, 222, 190], ⟨areaIndex (4,6,8), true, (236363/1000000)⟩⟩, ⟨.polynomial 24, [239, 19, 59, 223, 238, 221, 191], ⟨areaIndex (6,7,8), true, (291/2000)⟩⟩, ⟨.polynomial 62, [253, 162, 60, 58, 17, 213, 189], ⟨areaIndex (2,7,8), true, (210193/1000000)⟩⟩, ⟨.polynomial 63, [15, 209, 52, 232, 226, 213, 35], ⟨areaIndex (2,5,7), true, (41433/200000)⟩⟩, ⟨.polynomial 64, [207, 33, 56, 49, 23, 210, 181], ⟨areaIndex (4,7,9), true, (123861/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,7,9), true, (123861/1000000)⟩, ⟨areaIndex (2,5,7), true, (41433/200000)⟩, ⟨areaIndex (2,7,8), true, (210193/1000000)⟩, ⟨areaIndex (6,7,8), true, (291/2000)⟩, ⟨areaIndex (4,6,8), true, (236363/1000000)⟩, ⟨areaIndex (0,4,7), true, (15109/100000)⟩, ⟨areaIndex (0,5,6), true, (13301/125000)⟩, ⟨areaIndex (3,4,6), true, (239717/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 27, [255, 201, 6, 216, 254, 35, 124], ⟨areaIndex (0,7,9), true, (70411/500000)⟩⟩, ⟨.polynomial 29, [255, 244, 10], ⟨areaIndex (0,3,7), true, (70263/200000)⟩⟩, ⟨.polynomial 73, [7, 16, 213], ⟨areaIndex (0,4,1), true, (389871/1000000)⟩⟩, ⟨.polynomial 74, [253, 113, 39], ⟨areaIndex (0,4,7), false, (17889/50000)⟩⟩, ⟨.polynomial 31, [254, 246, 8], ⟨areaIndex (0,4,8), true, (422363/1000000)⟩⟩, ⟨.polynomial 32, [10, 4, 5], ⟨areaIndex (0,4,9), true, (415773/1000000)⟩⟩, ⟨.polynomial 34, [249, 248, 9], ⟨areaIndex (0,7,8), true, (663/2000)⟩⟩, ⟨.polynomial 67, [26, 238, 225], ⟨areaIndex (2,3,1), true, (161579/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,3,1), true, (161579/500000)⟩, ⟨areaIndex (0,7,8), true, (663/2000)⟩, ⟨areaIndex (0,4,9), true, (415773/1000000)⟩, ⟨areaIndex (0,4,8), true, (422363/1000000)⟩, ⟨areaIndex (0,4,7), false, (17889/50000)⟩, ⟨areaIndex (0,4,1), true, (389871/1000000)⟩, ⟨areaIndex (0,3,7), true, (70263/200000)⟩, ⟨areaIndex (0,7,9), true, (70411/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 35, [18, 233, 224], ⟨areaIndex (2,3,9), true, (50123/125000)⟩⟩, ⟨.polynomial 36, [43, 234, 9], ⟨areaIndex (2,4,9), true, (128377/250000)⟩⟩, ⟨.polynomial 37, [11, 235, 45], ⟨areaIndex (2,5,9), true, (108677/250000)⟩⟩, ⟨.polynomial 68, [242, 239, 23], ⟨areaIndex (2,1,7), true, (59537/200000)⟩⟩, ⟨.polynomial 38, [243, 239, 23], ⟨areaIndex (2,1,9), true, (169087/500000)⟩⟩, ⟨.polynomial 39, [22, 229, 214], ⟨areaIndex (3,6,9), true, (70263/200000)⟩⟩, ⟨.polynomial 40, [225, 60, 26], ⟨areaIndex (4,1,6), true, (341491/1000000)⟩⟩, ⟨.polynomial 41, [61, 15, 216], ⟨areaIndex (4,6,9), true, (353667/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,6,9), true, (353667/1000000)⟩, ⟨areaIndex (4,1,6), true, (341491/1000000)⟩, ⟨areaIndex (3,6,9), true, (70263/200000)⟩, ⟨areaIndex (2,1,9), true, (169087/500000)⟩, ⟨areaIndex (2,1,7), true, (59537/200000)⟩, ⟨areaIndex (2,5,9), true, (108677/250000)⟩, ⟨areaIndex (2,4,9), true, (128377/250000)⟩, ⟨areaIndex (2,3,9), true, (50123/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [212, 244, 259, 273, 267, 251, 66], ⟨areaIndex (4,5,6), true, (33723/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [211, 24, 267, 271, 264, 49, 67], ⟨areaIndex (5,6,7), true, (110617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [210, 4, 65, 272, 273, 237], ⟨areaIndex (3,5,6), true, (335667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [211, 5, 66, 273, 14, 241, 32], ⟨areaIndex (4,6,8), true, (238721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [212, 236, 19, 18, 271, 244, 232], ⟨areaIndex (4,5,7), true, (26847/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [213, 237, 20, 19, 260, 186], ⟨areaIndex (7,8,9), true, (98069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [212, 2, 264, 272, 16, 261], ⟨areaIndex (0,6,9), true, (27413/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [210, 58, 22, 270, 273, 6, 7], ⟨areaIndex (4,6,7), true, (138669/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,6,7), true, (138669/1000000)⟩, ⟨areaIndex (0,6,9), true, (27413/200000)⟩, ⟨areaIndex (7,8,9), true, (98069/1000000)⟩, ⟨areaIndex (4,5,7), true, (26847/250000)⟩, ⟨areaIndex (4,6,8), true, (238721/1000000)⟩, ⟨areaIndex (3,5,6), true, (335667/1000000)⟩, ⟨areaIndex (5,6,7), true, (110617/1000000)⟩, ⟨areaIndex (4,5,6), true, (33723/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [207, 9, 255, 42, 259, 206], ⟨areaIndex (2,5,6), false, (50331/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [208, 236, 13, 59, 208], ⟨areaIndex (2,4,7), false, (48581/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [209, 237, 14, 60, 261, 208], ⟨areaIndex (2,5,7), false, (20271/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [210, 238, 15, 61, 263, 249, 43], ⟨areaIndex (3,7,8), true, (106423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [211, 239, 16, 62, 260, 243], ⟨areaIndex (5,1,7), true, (115583/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [208, 40, 256, 260, 21, 20], ⟨areaIndex (2,3,6), true, (138031/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [209, 41, 257, 261, 264, 20], ⟨areaIndex (2,4,6), true, (28771/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [210, 42, 258, 262, 263, 20], ⟨areaIndex (2,5,6), true, (53787/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,5,6), true, (53787/250000)⟩, ⟨areaIndex (2,4,6), true, (28771/125000)⟩, ⟨areaIndex (2,3,6), true, (138031/1000000)⟩, ⟨areaIndex (5,1,7), true, (115583/1000000)⟩, ⟨areaIndex (3,7,8), true, (106423/1000000)⟩, ⟨areaIndex (2,5,7), false, (20271/50000)⟩, ⟨areaIndex (2,4,7), false, (48581/100000)⟩, ⟨areaIndex (2,5,6), false, (50331/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [211, 43, 259, 263, 268, 48, 197], ⟨areaIndex (3,6,8), true, (10487/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [212, 44, 260, 264, 216, 48], ⟨areaIndex (4,1,6), false, (129547/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [213, 45, 261, 265, 8, 245, 34], ⟨areaIndex (4,6,7), false, (259269/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 47, 11, 246, 247, 243, 56], ⟨areaIndex (5,7,9), true, (171/1250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [148, 48, 18, 7, 271, 270, 5], ⟨areaIndex (2,4,7), true, (5969/20000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [149, 49, 19, 8, 257, 18], ⟨areaIndex (3,5,7), true, (5931/25000)⟩⟩, ⟨.polynomial 42, [295, 44, 6], ⟨areaIndex (0,2,5), true, (103639/250000)⟩⟩, ⟨.polynomial 43, [296, 16, 266], ⟨areaIndex (0,2,9), true, (64613/200000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,2,9), true, (64613/200000)⟩, ⟨areaIndex (0,2,5), true, (103639/250000)⟩, ⟨areaIndex (3,5,7), true, (5931/25000)⟩, ⟨areaIndex (2,4,7), true, (5969/20000)⟩, ⟨areaIndex (5,7,9), true, (171/1250)⟩, ⟨areaIndex (4,6,7), false, (259269/1000000)⟩, ⟨areaIndex (4,1,6), false, (129547/250000)⟩, ⟨areaIndex (3,6,8), true, (10487/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [290, 282, 20], ⟨areaIndex (0,4,8), true, (424721/1000000)⟩⟩, ⟨.polynomial 69, [11, 272, 259], ⟨areaIndex (2,3,1), true, (324031/1000000)⟩⟩, ⟨.polynomial 48, [5, 267, 42], ⟨areaIndex (2,4,9), true, (515311/1000000)⟩⟩, ⟨.polynomial 49, [44, 268, 7], ⟨areaIndex (2,5,9), true, (87393/200000)⟩⟩, ⟨.polynomial 5, [46, 269, 22], ⟨areaIndex (2,8,9), true, (200631/500000)⟩⟩, ⟨.polynomial 70, [21, 45, 246], ⟨areaIndex (4,6,9), true, (35553/100000)⟩⟩, ⟨.polynomial 75, [17, 28, 58], ⟨areaIndex (5,1,6), true, (67577/200000)⟩⟩, ⟨.polynomial 50, [29, 11, 248], ⟨areaIndex (5,6,9), true, (340417/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (5,6,9), true, (340417/1000000)⟩, ⟨areaIndex (5,1,6), true, (67577/200000)⟩, ⟨areaIndex (4,6,9), true, (35553/100000)⟩, ⟨areaIndex (2,8,9), true, (200631/500000)⟩, ⟨areaIndex (2,5,9), true, (87393/200000)⟩, ⟨areaIndex (2,4,9), true, (515311/1000000)⟩, ⟨areaIndex (2,3,1), true, (324031/1000000)⟩, ⟨areaIndex (0,4,8), true, (424721/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 71, [6, 275, 39, 279, 227], ⟨areaIndex (2,3,6), true, (69099/500000)⟩⟩, ⟨.polynomial 8, [283, 276, 6, 280, 228], ⟨areaIndex (2,4,6), true, (14407/62500)⟩⟩, ⟨.polynomial 53, [282, 277, 6, 281, 229], ⟨areaIndex (2,5,6), true, (107789/500000)⟩⟩, ⟨.polynomial 54, [271, 18, 217, 269, 175], ⟨areaIndex (3,1,8), true, (132987/1000000)⟩⟩, ⟨.polynomial 15, [286, 260, 39, 267, 234], ⟨areaIndex (4,1,9), true, (63773/500000)⟩⟩, ⟨.polynomial 76, [284, 5, 280, 6, 28], ⟨areaIndex (1,6,9), true, (39167/250000)⟩⟩, ⟨.polynomial 16, [310, 25, 301, 42, 27], ⟨areaIndex (0,1,7), true, (147827/1000000)⟩⟩, ⟨.polynomial 56, [14, 63, 294, 268, 243], ⟨areaIndex (4,8,9), true, (148019/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,8,9), true, (148019/1000000)⟩, ⟨areaIndex (0,1,7), true, (147827/1000000)⟩, ⟨areaIndex (1,6,9), true, (39167/250000)⟩, ⟨areaIndex (4,1,9), true, (63773/500000)⟩, ⟨areaIndex (3,1,8), true, (132987/1000000)⟩, ⟨areaIndex (2,5,6), true, (107789/500000)⟩, ⟨areaIndex (2,4,6), true, (14407/62500)⟩, ⟨areaIndex (2,3,6), true, (69099/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 58, [287, 61, 284, 53, 44, 306, 255], ⟨areaIndex (1,6,7), true, (7143/62500)⟩⟩, ⟨.polynomial 17, [273, 18, 282, 312, 48, 304, 244], ⟨areaIndex (2,3,7), true, (216001/1000000)⟩⟩, ⟨.polynomial 20, [259, 313, 274, 64, 44, 305, 245], ⟨areaIndex (3,6,7), true, (165581/1000000)⟩⟩, ⟨.polynomial 60, [272, 58, 3, 306, 271, 52, 55], ⟨areaIndex (5,8,9), true, (161249/1000000)⟩⟩, ⟨.polynomial 72, [14, 313, 46, 19, 281, 302, 245], ⟨areaIndex (3,4,6), true, (243781/1000000)⟩⟩, ⟨.polynomial 61, [312, 292, 44, 319, 311, 293, 244], ⟨areaIndex (0,5,6), true, (26611/250000)⟩⟩, ⟨.polynomial 22, [313, 50, 41, 320, 309, 296, 244], ⟨areaIndex (0,4,7), true, (37919/250000)⟩⟩, ⟨.polynomial 23, [313, 18, 305, 20, 22, 290, 258], ⟨areaIndex (4,6,8), true, (120189/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,6,8), true, (120189/500000)⟩, ⟨areaIndex (0,4,7), true, (37919/250000)⟩, ⟨areaIndex (0,5,6), true, (26611/250000)⟩, ⟨areaIndex (3,4,6), true, (243781/1000000)⟩, ⟨areaIndex (5,8,9), true, (161249/1000000)⟩, ⟨areaIndex (3,6,7), true, (165581/1000000)⟩, ⟨areaIndex (2,3,7), true, (216001/1000000)⟩, ⟨areaIndex (1,6,7), true, (7143/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 24, [307, 19, 57, 291, 306, 289, 259], ⟨areaIndex (6,7,8), true, (36997/250000)⟩⟩, ⟨.polynomial 63, [14, 276, 47, 299, 293, 280, 31], ⟨areaIndex (2,5,7), true, (209003/1000000)⟩⟩, ⟨.polynomial 64, [274, 29, 53, 45, 22, 277, 248], ⟨areaIndex (4,7,9), true, (31407/250000)⟩⟩, ⟨.polynomial 77, [326, 45, 58, 60, 27, 39, 259], ⟨areaIndex (2,7,8), true, (8563/40000)⟩⟩, ⟨.polynomial 27, [323, 269, 6, 284, 322, 32, 192], ⟨areaIndex (0,7,9), true, (141159/1000000)⟩⟩, ⟨.polynomial 29, [323, 312, 10], ⟨areaIndex (0,3,7), true, (351581/1000000)⟩⟩, ⟨.polynomial 73, [7, 15, 281], ⟨areaIndex (0,4,1), true, (392503/1000000)⟩⟩, ⟨.polynomial 74, [321, 181, 36], ⟨areaIndex (0,4,7), false, (355251/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,4,7), false, (355251/1000000)⟩, ⟨areaIndex (0,4,1), true, (392503/1000000)⟩, ⟨areaIndex (0,3,7), true, (351581/1000000)⟩, ⟨areaIndex (0,7,9), true, (141159/1000000)⟩, ⟨areaIndex (2,7,8), true, (8563/40000)⟩, ⟨areaIndex (4,7,9), true, (31407/250000)⟩, ⟨areaIndex (2,5,7), true, (209003/1000000)⟩, ⟨areaIndex (6,7,8), true, (36997/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 31, [322, 314, 8], ⟨areaIndex (0,4,8), true, (213189/500000)⟩⟩, ⟨.polynomial 32, [10, 4, 6], ⟨areaIndex (0,4,9), true, (418463/1000000)⟩⟩, ⟨.polynomial 34, [317, 316, 9], ⟨areaIndex (0,7,8), true, (83497/250000)⟩⟩, ⟨.polynomial 67, [26, 306, 293], ⟨areaIndex (2,3,1), true, (162099/500000)⟩⟩, ⟨.polynomial 35, [18, 301, 292], ⟨areaIndex (2,3,9), true, (402001/1000000)⟩⟩, ⟨.polynomial 36, [40, 302, 10], ⟨areaIndex (2,4,9), true, (258539/500000)⟩⟩, ⟨.polynomial 37, [12, 303, 42], ⟨areaIndex (2,5,9), true, (438803/1000000)⟩⟩, ⟨.polynomial 68, [310, 307, 22], ⟨areaIndex (2,1,7), true, (4692/15625)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,1,7), true, (4692/15625)⟩, ⟨areaIndex (2,5,9), true, (438803/1000000)⟩, ⟨areaIndex (2,4,9), true, (258539/500000)⟩, ⟨areaIndex (2,3,9), true, (402001/1000000)⟩, ⟨areaIndex (2,3,1), true, (162099/500000)⟩, ⟨areaIndex (0,7,8), true, (83497/250000)⟩, ⟨areaIndex (0,4,9), true, (418463/1000000)⟩, ⟨areaIndex (0,4,8), true, (213189/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 38, [311, 307, 26], ⟨areaIndex (2,1,9), true, (85667/250000)⟩⟩, ⟨.polynomial 39, [22, 297, 282], ⟨areaIndex (3,6,9), true, (351581/1000000)⟩⟩, ⟨.polynomial 40, [293, 58, 25], ⟨areaIndex (4,1,6), true, (345957/1000000)⟩⟩, ⟨.polynomial 41, [59, 16, 284], ⟨areaIndex (4,6,9), true, (357297/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [280, 312, 327, 341, 335, 319, 63], ⟨areaIndex (4,5,6), true, (67459/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [279, 24, 335, 339, 332, 47, 64], ⟨areaIndex (5,6,7), true, (55433/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [278, 4, 63, 340, 341, 305], ⟨areaIndex (3,5,6), true, (335899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [279, 5, 64, 341, 14, 309, 31], ⟨areaIndex (4,6,8), true, (60357/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,6,8), true, (60357/250000)⟩, ⟨areaIndex (3,5,6), true, (335899/1000000)⟩, ⟨areaIndex (5,6,7), true, (55433/500000)⟩, ⟨areaIndex (4,5,6), true, (67459/500000)⟩, ⟨areaIndex (4,6,9), true, (357297/1000000)⟩, ⟨areaIndex (4,1,6), true, (345957/1000000)⟩, ⟨areaIndex (3,6,9), true, (351581/1000000)⟩, ⟨areaIndex (2,1,9), true, (85667/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [280, 304, 19, 18, 339, 312, 300], ⟨areaIndex (4,5,7), true, (107401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [281, 305, 20, 19, 328, 254], ⟨areaIndex (7,8,9), true, (24529/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [280, 2, 332, 340, 16, 329], ⟨areaIndex (0,6,9), true, (68699/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [278, 55, 22, 338, 341, 6, 7], ⟨areaIndex (4,6,7), true, (139207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [275, 9, 323, 42, 327, 274], ⟨areaIndex (2,5,6), false, (398401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [276, 304, 13, 56, 276], ⟨areaIndex (2,4,7), false, (483207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [277, 305, 14, 57, 329, 276], ⟨areaIndex (2,5,7), false, (8049/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [278, 306, 15, 58, 331, 317, 43], ⟨areaIndex (3,7,8), true, (21323/200000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,7,8), true, (21323/200000)⟩, ⟨areaIndex (2,5,7), false, (8049/20000)⟩, ⟨areaIndex (2,4,7), false, (483207/1000000)⟩, ⟨areaIndex (2,5,6), false, (398401/1000000)⟩, ⟨areaIndex (4,6,7), true, (139207/1000000)⟩, ⟨areaIndex (0,6,9), true, (68699/500000)⟩, ⟨areaIndex (7,8,9), true, (24529/250000)⟩, ⟨areaIndex (4,5,7), true, (107401/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [279, 307, 16, 59, 328, 311], ⟨areaIndex (5,1,7), true, (115949/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [276, 43, 324, 328, 21, 20], ⟨areaIndex (2,3,6), true, (17303/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [277, 44, 325, 329, 332, 20], ⟨areaIndex (2,4,6), true, (230849/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [278, 45, 326, 330, 331, 20], ⟨areaIndex (2,5,6), true, (26991/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [279, 46, 327, 331, 336, 48, 265], ⟨areaIndex (3,6,8), true, (26233/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [280, 47, 328, 332, 284, 48], ⟨areaIndex (4,1,6), false, (518037/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [281, 48, 329, 333, 8, 313, 35], ⟨areaIndex (4,6,7), false, (257321/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 46, 11, 314, 315, 311, 55], ⟨areaIndex (5,7,9), true, (137417/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (5,7,9), true, (137417/1000000)⟩, ⟨areaIndex (4,6,7), false, (257321/1000000)⟩, ⟨areaIndex (4,1,6), false, (518037/1000000)⟩, ⟨areaIndex (3,6,8), true, (26233/250000)⟩, ⟨areaIndex (2,5,6), true, (26991/125000)⟩, ⟨areaIndex (2,4,6), true, (230849/1000000)⟩, ⟨areaIndex (2,3,6), true, (17303/125000)⟩, ⟨areaIndex (5,1,7), true, (115949/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [216, 47, 18, 7, 339, 338, 5], ⟨areaIndex (2,4,7), true, (298919/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [217, 48, 19, 8, 325, 18], ⟨areaIndex (3,5,7), true, (2379/10000)⟩⟩, ⟨.polynomial 42, [363, 44, 6], ⟨areaIndex (0,2,5), true, (103843/250000)⟩⟩, ⟨.polynomial 43, [364, 16, 334], ⟨areaIndex (0,2,9), true, (161699/500000)⟩⟩, ⟨.polynomial 45, [358, 350, 20], ⟨areaIndex (0,4,8), true, (106857/250000)⟩⟩, ⟨.polynomial 78, [356, 40, 5], ⟨areaIndex (0,5,9), true, (46447/125000)⟩⟩, ⟨.polynomial 69, [12, 341, 328], ⟨areaIndex (2,3,1), true, (40553/125000)⟩⟩, ⟨.polynomial 48, [6, 336, 44], ⟨areaIndex (2,4,9), true, (517547/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,4,9), true, (517547/1000000)⟩, ⟨areaIndex (2,3,1), true, (40553/125000)⟩, ⟨areaIndex (0,5,9), true, (46447/125000)⟩, ⟨areaIndex (0,4,8), true, (106857/250000)⟩, ⟨areaIndex (0,2,9), true, (161699/500000)⟩, ⟨areaIndex (0,2,5), true, (103843/250000)⟩, ⟨areaIndex (3,5,7), true, (2379/10000)⟩, ⟨areaIndex (2,4,7), true, (298919/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 49, [46, 337, 8], ⟨areaIndex (2,5,9), true, (21971/50000)⟩⟩, ⟨.polynomial 5, [45, 338, 23], ⟨areaIndex (2,8,9), true, (405191/1000000)⟩⟩, ⟨.polynomial 70, [22, 47, 315], ⟨areaIndex (4,6,9), true, (71567/200000)⟩⟩, ⟨.polynomial 75, [18, 29, 58], ⟨areaIndex (5,1,6), true, (341103/1000000)⟩⟩, ⟨.polynomial 50, [30, 12, 317], ⟨areaIndex (5,6,9), true, (341283/1000000)⟩⟩, ⟨.polynomial 71, [6, 344, 40, 348, 296], ⟨areaIndex (2,3,6), true, (138467/1000000)⟩⟩, ⟨.polynomial 8, [352, 345, 6, 349, 297], ⟨areaIndex (2,4,6), true, (115469/500000)⟩⟩, ⟨.polynomial 53, [351, 346, 6, 350, 298], ⟨areaIndex (2,5,6), true, (108023/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,5,6), true, (108023/500000)⟩, ⟨areaIndex (2,4,6), true, (115469/500000)⟩, ⟨areaIndex (2,3,6), true, (138467/1000000)⟩, ⟨areaIndex (5,6,9), true, (341283/1000000)⟩, ⟨areaIndex (5,1,6), true, (341103/1000000)⟩, ⟨areaIndex (4,6,9), true, (71567/200000)⟩, ⟨areaIndex (2,8,9), true, (405191/1000000)⟩, ⟨areaIndex (2,5,9), true, (21971/50000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 54, [340, 19, 286, 338, 244], ⟨areaIndex (3,1,8), true, (133057/1000000)⟩⟩, ⟨.polynomial 15, [355, 329, 40, 336, 303], ⟨areaIndex (4,1,9), true, (32053/250000)⟩⟩, ⟨.polynomial 76, [353, 5, 349, 6, 29], ⟨areaIndex (1,6,9), true, (159291/1000000)⟩⟩, ⟨.polynomial 16, [379, 26, 370, 43, 28], ⟨areaIndex (0,1,7), true, (74887/500000)⟩⟩, ⟨.polynomial 56, [15, 64, 363, 337, 312], ⟨areaIndex (4,8,9), true, (15227/100000)⟩⟩, ⟨.polynomial 58, [356, 62, 353, 54, 45, 375, 324], ⟨areaIndex (1,6,7), true, (115081/1000000)⟩⟩, ⟨.polynomial 17, [342, 19, 351, 381, 49, 373, 313], ⟨areaIndex (2,3,7), true, (216259/1000000)⟩⟩, ⟨.polynomial 20, [328, 382, 343, 65, 45, 374, 314], ⟨areaIndex (3,6,7), true, (165623/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,6,7), true, (165623/1000000)⟩, ⟨areaIndex (2,3,7), true, (216259/1000000)⟩, ⟨areaIndex (1,6,7), true, (115081/1000000)⟩, ⟨areaIndex (4,8,9), true, (15227/100000)⟩, ⟨areaIndex (0,1,7), true, (74887/500000)⟩, ⟨areaIndex (1,6,9), true, (159291/1000000)⟩, ⟨areaIndex (4,1,9), true, (32053/250000)⟩, ⟨areaIndex (3,1,8), true, (133057/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [341, 59, 3, 375, 340, 53, 56], ⟨areaIndex (5,8,9), true, (164249/1000000)⟩⟩, ⟨.polynomial 72, [14, 382, 47, 20, 350, 371, 314], ⟨areaIndex (3,4,6), true, (15329/62500)⟩⟩, ⟨.polynomial 61, [381, 361, 45, 388, 380, 362, 313], ⟨areaIndex (0,5,6), true, (106447/1000000)⟩⟩, ⟨.polynomial 22, [382, 51, 42, 389, 378, 365, 313], ⟨areaIndex (0,4,7), true, (76111/500000)⟩⟩, ⟨.polynomial 23, [382, 18, 374, 20, 23, 359, 327], ⟨areaIndex (4,6,8), true, (15123/62500)⟩⟩, ⟨.polynomial 24, [376, 19, 58, 360, 375, 358, 328], ⟨areaIndex (6,7,8), true, (74569/500000)⟩⟩, ⟨.polynomial 63, [14, 345, 48, 368, 362, 349, 32], ⟨areaIndex (2,5,7), true, (209481/1000000)⟩⟩, ⟨.polynomial 64, [343, 30, 54, 46, 22, 346, 317], ⟨areaIndex (4,7,9), true, (63269/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (4,7,9), true, (63269/500000)⟩, ⟨areaIndex (2,5,7), true, (209481/1000000)⟩, ⟨areaIndex (6,7,8), true, (74569/500000)⟩, ⟨areaIndex (4,6,8), true, (15123/62500)⟩, ⟨areaIndex (0,4,7), true, (76111/500000)⟩, ⟨areaIndex (0,5,6), true, (106447/1000000)⟩, ⟨areaIndex (3,4,6), true, (15329/62500)⟩, ⟨areaIndex (5,8,9), true, (164249/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 77, [395, 46, 59, 61, 28, 40, 328], ⟨areaIndex (2,7,8), true, (215821/1000000)⟩⟩, ⟨.polynomial 27, [392, 338, 6, 353, 391, 33, 261], ⟨areaIndex (0,7,9), true, (113/800)⟩⟩, ⟨.polynomial 79, [393, 330, 28], ⟨areaIndex (3,5,9), true, (132393/500000)⟩⟩, ⟨.polynomial 29, [393, 382, 11], ⟨areaIndex (0,3,7), true, (351623/1000000)⟩⟩, ⟨.polynomial 73, [8, 16, 351], ⟨areaIndex (0,4,1), true, (98749/250000)⟩⟩, ⟨.polynomial 74, [391, 251, 38], ⟨areaIndex (0,4,7), false, (353303/1000000)⟩⟩, ⟨.polynomial 31, [392, 384, 9], ⟨areaIndex (0,4,8), true, (6687/15625)⟩⟩, ⟨.polynomial 32, [11, 5, 7], ⟨areaIndex (0,4,9), true, (42001/100000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,4,9), true, (42001/100000)⟩, ⟨areaIndex (0,4,8), true, (6687/15625)⟩, ⟨areaIndex (0,4,7), false, (353303/1000000)⟩, ⟨areaIndex (0,4,1), true, (98749/250000)⟩, ⟨areaIndex (0,3,7), true, (351623/1000000)⟩, ⟨areaIndex (3,5,9), true, (132393/500000)⟩, ⟨areaIndex (0,7,9), true, (113/800)⟩, ⟨areaIndex (2,7,8), true, (215821/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 34, [387, 386, 10], ⟨areaIndex (0,7,8), true, (167569/500000)⟩⟩, ⟨.polynomial 67, [27, 376, 363], ⟨areaIndex (2,3,1), true, (324467/1000000)⟩⟩, ⟨.polynomial 35, [19, 371, 362], ⟨areaIndex (2,3,9), true, (402259/1000000)⟩⟩, ⟨.polynomial 36, [42, 372, 11], ⟨areaIndex (2,4,9), true, (518457/1000000)⟩⟩, ⟨.polynomial 37, [13, 373, 44], ⟨areaIndex (2,5,9), true, (219949/500000)⟩⟩, ⟨.polynomial 68, [380, 377, 23], ⟨areaIndex (2,1,7), true, (301081/1000000)⟩⟩, ⟨.polynomial 38, [381, 377, 27], ⟨areaIndex (2,1,9), true, (345291/1000000)⟩⟩, ⟨.polynomial 39, [23, 367, 352], ⟨areaIndex (3,6,9), true, (351623/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,6,9), true, (351623/1000000)⟩, ⟨areaIndex (2,1,9), true, (345291/1000000)⟩, ⟨areaIndex (2,1,7), true, (301081/1000000)⟩, ⟨areaIndex (2,5,9), true, (219949/500000)⟩, ⟨areaIndex (2,4,9), true, (518457/1000000)⟩, ⟨areaIndex (2,3,9), true, (402259/1000000)⟩, ⟨areaIndex (2,3,1), true, (324467/1000000)⟩, ⟨areaIndex (0,7,8), true, (167569/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 40, [363, 60, 26], ⟨areaIndex (4,1,6), true, (43411/125000)⟩⟩, ⟨.polynomial 41, [61, 17, 354], ⟨areaIndex (4,6,9), true, (71749/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [350, 382, 397, 411, 405, 389, 65], ⟨areaIndex (4,5,6), true, (5397/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [349, 25, 405, 409, 402, 49, 66], ⟨areaIndex (5,6,7), true, (55471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [348, 4, 65, 410, 411, 17], ⟨areaIndex (3,5,6), true, (16797/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [349, 5, 66, 411, 14, 379, 32], ⟨areaIndex (4,6,8), true, (242603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [350, 374, 20, 18, 409, 382, 370], ⟨areaIndex (4,5,7), true, (26851/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [351, 375, 21, 19, 398, 324], ⟨areaIndex (7,8,9), true, (98129/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (7,8,9), true, (98129/1000000)⟩, ⟨areaIndex (4,5,7), true, (26851/250000)⟩, ⟨areaIndex (4,6,8), true, (242603/1000000)⟩, ⟨areaIndex (3,5,6), true, (16797/50000)⟩, ⟨areaIndex (5,6,7), true, (55471/500000)⟩, ⟨areaIndex (4,5,6), true, (5397/40000)⟩, ⟨areaIndex (4,6,9), true, (71749/200000)⟩, ⟨areaIndex (4,1,6), true, (43411/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [350, 2, 402, 410, 16, 399], ⟨areaIndex (0,6,9), true, (137589/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [348, 57, 23, 408, 411, 6, 7], ⟨areaIndex (4,6,7), true, (139419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [345, 9, 393, 43, 397, 344], ⟨areaIndex (2,5,6), false, (24821/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [346, 374, 13, 58, 346], ⟨areaIndex (2,4,7), false, (241207/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [347, 375, 14, 59, 399, 346], ⟨areaIndex (2,5,7), false, (80309/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [348, 376, 15, 60, 401, 387, 44], ⟨areaIndex (3,7,8), true, (106661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [349, 377, 16, 61, 398, 381], ⟨areaIndex (5,1,7), true, (116061/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [346, 44, 394, 398, 21, 20], ⟨areaIndex (2,3,6), true, (34631/250000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,3,6), true, (34631/250000)⟩, ⟨areaIndex (5,1,7), true, (116061/1000000)⟩, ⟨areaIndex (3,7,8), true, (106661/1000000)⟩, ⟨areaIndex (2,5,7), false, (80309/200000)⟩, ⟨areaIndex (2,4,7), false, (241207/500000)⟩, ⟨areaIndex (2,5,6), false, (24821/62500)⟩, ⟨areaIndex (4,6,7), true, (139419/1000000)⟩, ⟨areaIndex (0,6,9), true, (137589/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [347, 45, 395, 399, 402, 20], ⟨areaIndex (2,4,6), true, (231111/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [348, 46, 396, 400, 401, 20], ⟨areaIndex (2,5,6), true, (216137/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [349, 47, 397, 401, 353, 48], ⟨areaIndex (4,1,6), false, (51791/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [350, 48, 398, 402, 7, 382, 35], ⟨areaIndex (4,6,7), false, (256657/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 46, 10, 383, 384, 380, 55], ⟨areaIndex (5,7,9), true, (137583/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [285, 47, 17, 6, 408, 407, 4], ⟨areaIndex (2,4,7), true, (11963/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [286, 48, 18, 7, 394, 17], ⟨areaIndex (3,5,7), true, (119047/500000)⟩⟩, ⟨.polynomial 42, [432, 44, 5], ⟨areaIndex (0,2,5), true, (12987/31250)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,2,5), true, (12987/31250)⟩, ⟨areaIndex (3,5,7), true, (119047/500000)⟩, ⟨areaIndex (2,4,7), true, (11963/40000)⟩, ⟨areaIndex (5,7,9), true, (137583/1000000)⟩, ⟨areaIndex (4,6,7), false, (256657/1000000)⟩, ⟨areaIndex (4,1,6), false, (51791/100000)⟩, ⟨areaIndex (2,5,6), true, (216137/1000000)⟩, ⟨areaIndex (2,4,6), true, (231111/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 43, [433, 15, 403], ⟨areaIndex (0,2,9), true, (323589/1000000)⟩⟩, ⟨.polynomial 45, [427, 419, 19], ⟨areaIndex (0,4,8), true, (428603/1000000)⟩⟩, ⟨.polynomial 78, [425, 40, 5], ⟨areaIndex (0,5,9), true, (371833/1000000)⟩⟩, ⟨.polynomial 69, [11, 410, 397], ⟨areaIndex (2,3,1), true, (81131/250000)⟩⟩, ⟨.polynomial 48, [6, 405, 44], ⟨areaIndex (2,4,9), true, (518613/1000000)⟩⟩, ⟨.polynomial 49, [46, 406, 8], ⟨areaIndex (2,5,9), true, (6876/15625)⟩⟩, ⟨.polynomial 5, [45, 407, 22], ⟨areaIndex (2,8,9), true, (8139/20000)⟩⟩, ⟨.polynomial 70, [21, 47, 384], ⟨areaIndex (4,6,9), true, (358957/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (4,6,9), true, (358957/1000000)⟩, ⟨areaIndex (2,8,9), true, (8139/20000)⟩, ⟨areaIndex (2,5,9), true, (6876/15625)⟩, ⟨areaIndex (2,4,9), true, (518613/1000000)⟩, ⟨areaIndex (2,3,1), true, (81131/250000)⟩, ⟨areaIndex (0,5,9), true, (371833/1000000)⟩, ⟨areaIndex (0,4,8), true, (428603/1000000)⟩, ⟨areaIndex (0,2,9), true, (323589/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 75, [17, 28, 58], ⟨areaIndex (5,1,6), true, (85521/250000)⟩⟩, ⟨.polynomial 50, [29, 12, 386], ⟨areaIndex (5,6,9), true, (13661/40000)⟩⟩, ⟨.polynomial 71, [6, 413, 39, 417, 365], ⟨areaIndex (2,3,6), true, (27707/200000)⟩⟩, ⟨.polynomial 8, [421, 414, 6, 418, 366], ⟨areaIndex (2,4,6), true, (231141/1000000)⟩⟩, ⟨.polynomial 53, [420, 415, 6, 419, 367], ⟨areaIndex (2,5,6), true, (216169/1000000)⟩⟩, ⟨.polynomial 15, [423, 397, 38, 404, 371], ⟨areaIndex (4,1,9), true, (128601/1000000)⟩⟩, ⟨.polynomial 76, [421, 4, 417, 5, 27], ⟨areaIndex (1,6,9), true, (32017/200000)⟩⟩, ⟨.polynomial 16, [447, 24, 438, 41, 26], ⟨areaIndex (0,1,7), true, (150373/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,1,7), true, (150373/1000000)⟩, ⟨areaIndex (1,6,9), true, (32017/200000)⟩, ⟨areaIndex (4,1,9), true, (128601/1000000)⟩, ⟨areaIndex (2,5,6), true, (216169/1000000)⟩, ⟨areaIndex (2,4,6), true, (231141/1000000)⟩, ⟨areaIndex (2,3,6), true, (27707/200000)⟩, ⟨areaIndex (5,6,9), true, (13661/40000)⟩, ⟨areaIndex (5,1,6), true, (85521/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 56, [14, 63, 431, 405, 380], ⟨areaIndex (4,8,9), true, (153953/1000000)⟩⟩, ⟨.polynomial 58, [424, 61, 421, 52, 43, 443, 392], ⟨areaIndex (1,6,7), true, (28901/250000)⟩⟩, ⟨.polynomial 17, [410, 18, 419, 449, 47, 441, 381], ⟨areaIndex (2,3,7), true, (108163/500000)⟩⟩, ⟨.polynomial 20, [396, 450, 411, 64, 43, 442, 382], ⟨areaIndex (3,6,7), true, (16563/100000)⟩⟩, ⟨.polynomial 60, [409, 58, 3, 443, 408, 51, 54], ⟨areaIndex (5,8,9), true, (41481/250000)⟩⟩, ⟨.polynomial 72, [13, 450, 45, 19, 418, 439, 382], ⟨areaIndex (3,4,6), true, (245887/1000000)⟩⟩, ⟨.polynomial 61, [449, 429, 43, 456, 448, 430, 381], ⟨areaIndex (0,5,6), true, (6653/62500)⟩⟩, ⟨.polynomial 22, [450, 49, 40, 457, 446, 433, 381], ⟨areaIndex (0,4,7), true, (38097/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,4,7), true, (38097/250000)⟩, ⟨areaIndex (0,5,6), true, (6653/62500)⟩, ⟨areaIndex (3,4,6), true, (245887/1000000)⟩, ⟨areaIndex (5,8,9), true, (41481/250000)⟩, ⟨areaIndex (3,6,7), true, (16563/100000)⟩, ⟨areaIndex (2,3,7), true, (108163/500000)⟩, ⟨areaIndex (1,6,7), true, (28901/250000)⟩, ⟨areaIndex (4,8,9), true, (153953/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 23, [450, 17, 442, 19, 22, 427, 395], ⟨areaIndex (4,6,8), true, (48537/200000)⟩⟩, ⟨.polynomial 24, [444, 18, 56, 428, 443, 426, 396], ⟨areaIndex (6,7,8), true, (149659/1000000)⟩⟩, ⟨.polynomial 63, [13, 413, 46, 436, 430, 417, 31], ⟨areaIndex (2,5,7), true, (209657/1000000)⟩⟩, ⟨.polynomial 64, [411, 29, 52, 44, 21, 414, 385], ⟨areaIndex (4,7,9), true, (126967/1000000)⟩⟩, ⟨.polynomial 77, [463, 44, 57, 59, 27, 38, 396], ⟨areaIndex (2,7,8), true, (216531/1000000)⟩⟩, ⟨.polynomial 27, [460, 406, 6, 421, 459, 32, 329], ⟨areaIndex (0,7,9), true, (5651/40000)⟩⟩, ⟨.polynomial 79, [461, 398, 27], ⟨areaIndex (3,5,9), true, (265043/1000000)⟩⟩, ⟨.polynomial 29, [461, 450, 11], ⟨areaIndex (0,3,7), true, (35163/100000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,3,7), true, (35163/100000)⟩, ⟨areaIndex (3,5,9), true, (265043/1000000)⟩, ⟨areaIndex (0,7,9), true, (5651/40000)⟩, ⟨areaIndex (2,7,8), true, (216531/1000000)⟩, ⟨areaIndex (4,7,9), true, (126967/1000000)⟩, ⟨areaIndex (2,5,7), true, (209657/1000000)⟩, ⟨areaIndex (6,7,8), true, (149659/1000000)⟩, ⟨areaIndex (4,6,8), true, (48537/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [8, 16, 419], ⟨areaIndex (0,4,1), true, (395761/1000000)⟩⟩, ⟨.polynomial 74, [459, 319, 37], ⟨areaIndex (0,4,7), false, (352639/1000000)⟩⟩, ⟨.polynomial 31, [460, 452, 9], ⟨areaIndex (0,4,8), true, (85737/200000)⟩⟩, ⟨.polynomial 32, [11, 5, 7], ⟨areaIndex (0,4,9), true, (42063/100000)⟩⟩, ⟨.polynomial 34, [455, 454, 10], ⟨areaIndex (0,7,8), true, (335659/1000000)⟩⟩, ⟨.polynomial 67, [26, 444, 431], ⟨areaIndex (2,3,1), true, (64907/200000)⟩⟩, ⟨.polynomial 35, [19, 439, 430], ⟨areaIndex (2,3,9), true, (201163/500000)⟩⟩, ⟨.polynomial 36, [41, 440, 11], ⟨areaIndex (2,4,9), true, (259521/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,4,9), true, (259521/500000)⟩, ⟨areaIndex (2,3,9), true, (201163/500000)⟩, ⟨areaIndex (2,3,1), true, (64907/200000)⟩, ⟨areaIndex (0,7,8), true, (335659/1000000)⟩, ⟨areaIndex (0,4,9), true, (42063/100000)⟩, ⟨areaIndex (0,4,8), true, (85737/200000)⟩, ⟨areaIndex (0,4,7), false, (352639/1000000)⟩, ⟨areaIndex (0,4,1), true, (395761/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 37, [13, 441, 43], ⟨areaIndex (2,5,9), true, (5503/12500)⟩⟩, ⟨.polynomial 68, [448, 445, 23], ⟨areaIndex (2,1,7), true, (75401/250000)⟩⟩, ⟨.polynomial 38, [449, 445, 27], ⟨areaIndex (2,1,9), true, (69217/200000)⟩⟩, ⟨.polynomial 39, [23, 435, 420], ⟨areaIndex (3,6,9), true, (35163/100000)⟩⟩, ⟨.polynomial 40, [431, 58, 26], ⟨areaIndex (4,1,6), true, (348023/1000000)⟩⟩, ⟨.polynomial 41, [59, 17, 422], ⟨areaIndex (4,6,9), true, (179693/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [418, 450, 465, 479, 473, 457, 63], ⟨areaIndex (4,5,6), true, (134927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [417, 25, 473, 477, 470, 48, 64], ⟨areaIndex (5,6,7), true, (27741/250000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (5,6,7), true, (27741/250000)⟩, ⟨areaIndex (4,5,6), true, (134927/1000000)⟩, ⟨areaIndex (4,6,9), true, (179693/500000)⟩, ⟨areaIndex (4,1,6), true, (348023/1000000)⟩, ⟨areaIndex (3,6,9), true, (35163/100000)⟩, ⟨areaIndex (2,1,9), true, (69217/200000)⟩, ⟨areaIndex (2,1,7), true, (75401/250000)⟩, ⟨areaIndex (2,5,9), true, (5503/12500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [416, 4, 63, 478, 479, 17], ⟨areaIndex (3,5,6), true, (13439/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [417, 5, 64, 479, 14, 447, 32], ⟨areaIndex (4,6,8), true, (121551/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [418, 442, 20, 18, 477, 450, 438], ⟨areaIndex (4,5,7), true, (21481/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [419, 443, 21, 19, 466, 392], ⟨areaIndex (7,8,9), true, (24533/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [418, 2, 470, 478, 16, 467], ⟨areaIndex (0,6,9), true, (27533/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [416, 56, 23, 476, 479, 6, 7], ⟨areaIndex (4,6,7), true, (139511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [413, 9, 461, 42, 465, 412], ⟨areaIndex (2,5,6), false, (396437/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [414, 442, 13, 57, 414], ⟨areaIndex (2,4,7), false, (481891/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,4,7), false, (481891/1000000)⟩, ⟨areaIndex (2,5,6), false, (396437/1000000)⟩, ⟨areaIndex (4,6,7), true, (139511/1000000)⟩, ⟨areaIndex (0,6,9), true, (27533/200000)⟩, ⟨areaIndex (7,8,9), true, (24533/250000)⟩, ⟨areaIndex (4,5,7), true, (21481/200000)⟩, ⟨areaIndex (4,6,8), true, (121551/500000)⟩, ⟨areaIndex (3,5,6), true, (13439/40000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [415, 443, 14, 58, 467, 414], ⟨areaIndex (2,5,7), false, (100237/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [416, 444, 15, 59, 465, 448], ⟨areaIndex (5,1,7), true, (23227/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [413, 43, 461, 465, 20, 19], ⟨areaIndex (2,3,6), true, (2771/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [414, 44, 462, 466, 469, 19], ⟨areaIndex (2,4,6), true, (231223/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [415, 45, 463, 467, 468, 19], ⟨areaIndex (2,5,6), true, (108101/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [416, 46, 464, 468, 420, 47], ⟨areaIndex (4,1,6), false, (129459/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,7, true⟩, [417, 47, 465, 469, 6, 449, 34], ⟨areaIndex (4,6,7), false, (64063/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 45, 9, 450, 451, 447, 53], ⟨areaIndex (5,7,9), true, (137633/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (5,7,9), true, (137633/1000000)⟩, ⟨areaIndex (4,6,7), false, (64063/250000)⟩, ⟨areaIndex (4,1,6), false, (129459/250000)⟩, ⟨areaIndex (2,5,6), true, (108101/500000)⟩, ⟨areaIndex (2,4,6), true, (231223/1000000)⟩, ⟨areaIndex (2,3,6), true, (2771/20000)⟩, ⟨areaIndex (5,1,7), true, (23227/200000)⟩, ⟨areaIndex (2,5,7), false, (100237/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [352, 46, 16, 6, 475, 474, 4], ⟨areaIndex (2,4,7), true, (149567/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [353, 47, 17, 7, 461, 16], ⟨areaIndex (3,5,7), true, (29773/125000)⟩⟩, ⟨.polynomial 42, [499, 43, 5], ⟨areaIndex (0,2,5), true, (8313/20000)⟩⟩, ⟨.polynomial 45, [493, 485, 17], ⟨areaIndex (0,4,8), true, (214551/500000)⟩⟩, ⟨.polynomial 78, [491, 38, 4], ⟨areaIndex (0,5,9), true, (92977/250000)⟩⟩, ⟨.polynomial 69, [10, 476, 463], ⟨areaIndex (2,3,1), true, (6491/20000)⟩⟩, ⟨.polynomial 48, [5, 471, 42], ⟨areaIndex (2,4,9), true, (519101/1000000)⟩⟩, ⟨.polynomial 49, [44, 472, 7], ⟨areaIndex (2,5,9), true, (44029/100000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,5,9), true, (44029/100000)⟩, ⟨areaIndex (2,4,9), true, (519101/1000000)⟩, ⟨areaIndex (2,3,1), true, (6491/20000)⟩, ⟨areaIndex (0,5,9), true, (92977/250000)⟩, ⟨areaIndex (0,4,8), true, (214551/500000)⟩, ⟨areaIndex (0,2,5), true, (8313/20000)⟩, ⟨areaIndex (3,5,7), true, (29773/125000)⟩, ⟨areaIndex (2,4,7), true, (149567/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 5, [43, 473, 20], ⟨areaIndex (2,8,9), true, (407663/1000000)⟩⟩, ⟨.polynomial 70, [19, 45, 450], ⟨areaIndex (4,6,9), true, (179739/500000)⟩⟩, ⟨.polynomial 75, [16, 26, 56], ⟨areaIndex (5,1,6), true, (342703/1000000)⟩⟩, ⟨.polynomial 50, [27, 11, 452], ⟨areaIndex (5,6,9), true, (341597/1000000)⟩⟩, ⟨.polynomial 71, [6, 479, 37, 483, 431], ⟨areaIndex (2,3,6), true, (138553/1000000)⟩⟩, ⟨.polynomial 8, [487, 480, 6, 484, 432], ⟨areaIndex (2,4,6), true, (115617/500000)⟩⟩, ⟨.polynomial 53, [486, 481, 6, 485, 433], ⟨areaIndex (2,5,6), true, (54053/250000)⟩⟩, ⟨.polynomial 15, [489, 463, 36, 470, 437], ⟨areaIndex (4,1,9), true, (64359/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,1,9), true, (64359/500000)⟩, ⟨areaIndex (2,5,6), true, (54053/250000)⟩, ⟨areaIndex (2,4,6), true, (115617/500000)⟩, ⟨areaIndex (2,3,6), true, (138553/1000000)⟩, ⟨areaIndex (5,6,9), true, (341597/1000000)⟩, ⟨areaIndex (5,1,6), true, (342703/1000000)⟩, ⟨areaIndex (4,6,9), true, (179739/500000)⟩, ⟨areaIndex (2,8,9), true, (407663/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 76, [487, 4, 483, 5, 25], ⟨areaIndex (1,6,9), true, (160529/1000000)⟩⟩, ⟨.polynomial 16, [513, 23, 504, 39, 24], ⟨areaIndex (0,1,7), true, (150769/1000000)⟩⟩, ⟨.polynomial 56, [14, 61, 497, 471, 446], ⟨areaIndex (4,8,9), true, (154867/1000000)⟩⟩, ⟨.polynomial 58, [490, 59, 487, 50, 41, 509, 458], ⟨areaIndex (1,6,7), true, (57901/500000)⟩⟩, ⟨.polynomial 17, [476, 17, 485, 515, 45, 507, 447], ⟨areaIndex (2,3,7), true, (27043/125000)⟩⟩, ⟨.polynomial 20, [462, 516, 477, 62, 41, 508, 448], ⟨areaIndex (3,6,7), true, (165631/1000000)⟩⟩, ⟨.polynomial 60, [475, 56, 3, 509, 474, 49, 52], ⟨areaIndex (5,8,9), true, (83311/500000)⟩⟩, ⟨.polynomial 72, [13, 516, 43, 19, 484, 505, 448], ⟨areaIndex (3,4,6), true, (246151/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (3,4,6), true, (246151/1000000)⟩, ⟨areaIndex (5,8,9), true, (83311/500000)⟩, ⟨areaIndex (3,6,7), true, (165631/1000000)⟩, ⟨areaIndex (2,3,7), true, (27043/125000)⟩, ⟨areaIndex (1,6,7), true, (57901/500000)⟩, ⟨areaIndex (4,8,9), true, (154867/1000000)⟩, ⟨areaIndex (0,1,7), true, (150769/1000000)⟩, ⟨areaIndex (1,6,9), true, (160529/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 22, [515, 46, 37, 522, 511, 498, 446], ⟨areaIndex (0,4,7), true, (152497/1000000)⟩⟩, ⟨.polynomial 24, [508, 16, 52, 492, 507, 490, 460], ⟨areaIndex (6,7,8), true, (3747/25000)⟩⟩, ⟨.polynomial 63, [11, 477, 42, 500, 494, 481, 28], ⟨areaIndex (2,5,7), true, (52431/250000)⟩⟩, ⟨.polynomial 64, [475, 26, 48, 40, 19, 478, 449], ⟨areaIndex (4,7,9), true, (127101/1000000)⟩⟩, ⟨.polynomial 27, [523, 469, 69, 484, 522, 28, 392], ⟨areaIndex (0,7,9), true, (70641/500000)⟩⟩, ⟨.polynomial 79, [524, 461, 24], ⟨areaIndex (3,5,9), true, (132559/500000)⟩⟩, ⟨.polynomial 73, [5, 12, 481], ⟨areaIndex (0,4,1), true, (198133/500000)⟩⟩, ⟨.polynomial 74, [521, 381, 32], ⟨areaIndex (0,4,7), false, (176117/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,4,7), false, (176117/500000)⟩, ⟨areaIndex (0,4,1), true, (198133/500000)⟩, ⟨areaIndex (3,5,9), true, (132559/500000)⟩, ⟨areaIndex (0,7,9), true, (70641/500000)⟩, ⟨areaIndex (4,7,9), true, (127101/1000000)⟩, ⟨areaIndex (2,5,7), true, (52431/250000)⟩, ⟨areaIndex (6,7,8), true, (3747/25000)⟩, ⟨areaIndex (0,4,7), true, (152497/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 32, [7, 3, 4], ⟨areaIndex (0,4,9), true, (5261/12500)⟩⟩, ⟨.polynomial 34, [516, 515, 7], ⟨areaIndex (0,7,8), true, (8397/25000)⟩⟩, ⟨.polynomial 67, [21, 505, 492], ⟨areaIndex (2,3,1), true, (324553/1000000)⟩⟩, ⟨.polynomial 35, [14, 500, 491], ⟨areaIndex (2,3,9), true, (50293/125000)⟩⟩, ⟨.polynomial 36, [35, 501, 8], ⟨areaIndex (2,4,9), true, (103847/200000)⟩⟩, ⟨.polynomial 37, [10, 502, 37], ⟨areaIndex (2,5,9), true, (440357/1000000)⟩⟩, ⟨.polynomial 68, [509, 506, 18], ⟨areaIndex (2,1,7), true, (150901/500000)⟩⟩, ⟨.polynomial 38, [510, 506, 22], ⟨areaIndex (2,1,9), true, (346529/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (2,1,9), true, (346529/1000000)⟩, ⟨areaIndex (2,1,7), true, (150901/500000)⟩, ⟨areaIndex (2,5,9), true, (440357/1000000)⟩, ⟨areaIndex (2,4,9), true, (103847/200000)⟩, ⟨areaIndex (2,3,9), true, (50293/125000)⟩, ⟨areaIndex (2,3,1), true, (324553/1000000)⟩, ⟨areaIndex (0,7,8), true, (8397/25000)⟩, ⟨areaIndex (0,4,9), true, (5261/12500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 39, [18, 496, 481], ⟨areaIndex (3,6,9), true, (351631/1000000)⟩⟩, ⟨.polynomial 40, [492, 51, 21], ⟨areaIndex (4,1,6), true, (348313/1000000)⟩⟩, ⟨.polynomial 41, [52, 14, 483], ⟨areaIndex (4,6,9), true, (89903/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [479, 511, 526, 540, 534, 518, 56], ⟨areaIndex (4,5,6), true, (8433/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [478, 20, 534, 538, 531, 42, 57], ⟨areaIndex (5,6,7), true, (4439/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [477, 4, 56, 539, 540, 15], ⟨areaIndex (3,5,6), true, (20999/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [478, 5, 57, 540, 42, 508, 27], ⟨areaIndex (4,6,8), true, (243383/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [477, 0, 529, 537, 14, 526], ⟨areaIndex (0,6,9), true, (4303/31250)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,6,9), true, (4303/31250)⟩, ⟨areaIndex (4,6,8), true, (243383/1000000)⟩, ⟨areaIndex (3,5,6), true, (20999/62500)⟩, ⟨areaIndex (5,6,7), true, (4439/40000)⟩, ⟨areaIndex (4,5,6), true, (8433/62500)⟩, ⟨areaIndex (4,6,9), true, (89903/250000)⟩, ⟨areaIndex (4,1,6), true, (348313/1000000)⟩, ⟨areaIndex (3,6,9), true, (351631/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [475, 48, 19, 535, 538, 4, 5], ⟨areaIndex (4,6,7), true, (17443/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [472, 7, 520, 35, 524, 471], ⟨areaIndex (2,5,6), false, (396161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [473, 501, 11, 49, 525, 472], ⟨areaIndex (2,5,7), false, (200361/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [474, 502, 12, 50, 523, 506], ⟨areaIndex (5,1,7), true, (116163/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [471, 35, 519, 523, 17, 16], ⟨areaIndex (2,3,6), true, (138557/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [472, 36, 520, 524, 527, 16], ⟨areaIndex (2,4,6), true, (11563/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [473, 37, 521, 525, 526, 16], ⟨areaIndex (2,5,6), true, (6757/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [474, 38, 522, 526, 478, 39], ⟨areaIndex (4,1,6), false, (258907/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (4,1,6), false, (258907/500000)⟩, ⟨areaIndex (2,5,6), true, (6757/31250)⟩, ⟨areaIndex (2,4,6), true, (11563/50000)⟩, ⟨areaIndex (2,3,6), true, (138557/1000000)⟩, ⟨areaIndex (5,1,7), true, (116163/1000000)⟩, ⟨areaIndex (2,5,7), false, (200361/500000)⟩, ⟨areaIndex (2,5,6), false, (396161/1000000)⟩, ⟨areaIndex (4,6,7), true, (17443/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 36, 7, 507, 508, 504, 44], ⟨areaIndex (5,7,9), true, (8603/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [409, 37, 12, 5, 532, 531, 3], ⟨areaIndex (2,4,7), true, (149579/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [410, 38, 13, 6, 518, 12], ⟨areaIndex (3,5,7), true, (238221/1000000)⟩⟩, ⟨.polynomial 42, [556, 100, 4], ⟨areaIndex (0,2,5), true, (51959/125000)⟩⟩, ⟨.polynomial 45, [550, 542, 13], ⟨areaIndex (0,4,8), true, (429383/1000000)⟩⟩, ⟨.polynomial 78, [548, 32, 4], ⟨areaIndex (0,5,9), true, (37193/100000)⟩⟩, ⟨.polynomial 69, [9, 533, 520], ⟨areaIndex (2,3,1), true, (324557/1000000)⟩⟩, ⟨.polynomial 48, [5, 528, 35], ⟨areaIndex (2,4,9), true, (519259/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,4,9), true, (519259/1000000)⟩, ⟨areaIndex (2,3,1), true, (324557/1000000)⟩, ⟨areaIndex (0,5,9), true, (37193/100000)⟩, ⟨areaIndex (0,4,8), true, (429383/1000000)⟩, ⟨areaIndex (0,2,5), true, (51959/125000)⟩, ⟨areaIndex (3,5,7), true, (238221/1000000)⟩, ⟨areaIndex (2,4,7), true, (149579/500000)⟩, ⟨areaIndex (5,7,9), true, (8603/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 49, [37, 529, 7], ⟨areaIndex (2,5,9), true, (110093/250000)⟩⟩, ⟨.polynomial 70, [16, 37, 506], ⟨areaIndex (4,6,9), true, (71929/200000)⟩⟩, ⟨.polynomial 75, [14, 21, 46], ⟨areaIndex (5,1,6), true, (17147/50000)⟩⟩, ⟨.polynomial 50, [22, 10, 508], ⟨areaIndex (5,6,9), true, (341623/1000000)⟩⟩, ⟨.polynomial 8, [542, 535, 4, 539, 487], ⟨areaIndex (2,4,6), true, (7227/31250)⟩⟩, ⟨.polynomial 53, [541, 536, 4, 540, 488], ⟨areaIndex (2,5,6), true, (216227/1000000)⟩⟩, ⟨.polynomial 15, [544, 518, 30, 525, 492], ⟨areaIndex (4,1,9), true, (8049/62500)⟩⟩, ⟨.polynomial 76, [542, 3, 538, 4, 21], ⟨areaIndex (1,6,9), true, (160703/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (1,6,9), true, (160703/1000000)⟩, ⟨areaIndex (4,1,9), true, (8049/62500)⟩, ⟨areaIndex (2,5,6), true, (216227/1000000)⟩, ⟨areaIndex (2,4,6), true, (7227/31250)⟩, ⟨areaIndex (5,6,9), true, (341623/1000000)⟩, ⟨areaIndex (5,1,6), true, (17147/50000)⟩, ⟨areaIndex (4,6,9), true, (71929/200000)⟩, ⟨areaIndex (2,5,9), true, (110093/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 16, [568, 20, 559, 33, 21], ⟨areaIndex (0,1,7), true, (3773/25000)⟩⟩, ⟨.polynomial 56, [12, 50, 552, 526, 501], ⟨areaIndex (4,8,9), true, (77631/500000)⟩⟩, ⟨.polynomial 58, [545, 49, 542, 43, 35, 564, 513], ⟨areaIndex (1,6,7), true, (14489/125000)⟩⟩, ⟨.polynomial 17, [531, 15, 540, 570, 39, 562, 502], ⟨areaIndex (2,3,7), true, (4327/20000)⟩⟩, ⟨.polynomial 60, [529, 47, 2, 563, 528, 42, 44], ⟨areaIndex (5,8,9), true, (83489/500000)⟩⟩, ⟨.polynomial 72, [11, 570, 36, 16, 538, 559, 502], ⟨areaIndex (3,4,6), true, (61571/250000)⟩⟩, ⟨.polynomial 22, [569, 39, 91, 576, 565, 552, 500], ⟨areaIndex (0,4,7), true, (152539/1000000)⟩⟩, ⟨.polynomial 63, [9, 530, 34, 553, 547, 534, 23], ⟨areaIndex (2,5,7), true, (839/4000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,5,7), true, (839/4000)⟩, ⟨areaIndex (0,4,7), true, (152539/1000000)⟩, ⟨areaIndex (3,4,6), true, (61571/250000)⟩, ⟨areaIndex (5,8,9), true, (83489/500000)⟩, ⟨areaIndex (2,3,7), true, (4327/20000)⟩, ⟨areaIndex (1,6,7), true, (14489/125000)⟩, ⟨areaIndex (4,8,9), true, (77631/500000)⟩, ⟨areaIndex (0,1,7), true, (3773/25000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 64, [528, 22, 40, 93, 15, 531, 502], ⟨areaIndex (4,7,9), true, (12717/100000)⟩⟩, ⟨.polynomial 27, [576, 522, 122, 537, 575, 24, 445], ⟨areaIndex (0,7,9), true, (35321/250000)⟩⟩, ⟨.polynomial 79, [577, 514, 20], ⟨areaIndex (3,5,9), true, (13257/50000)⟩⟩, ⟨.polynomial 73, [4, 10, 534], ⟨areaIndex (0,4,1), true, (396459/1000000)⟩⟩, ⟨.polynomial 32, [5, 2, 3], ⟨areaIndex (0,4,9), true, (420993/1000000)⟩⟩, ⟨.polynomial 35, [9, 550, 541], ⟨areaIndex (2,3,9), true, (8047/20000)⟩⟩, ⟨.polynomial 36, [28, 551, 5], ⟨areaIndex (2,4,9), true, (16229/31250)⟩⟩, ⟨.polynomial 37, [7, 552, 30], ⟨areaIndex (2,5,9), true, (220199/500000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (2,5,9), true, (220199/500000)⟩, ⟨areaIndex (2,4,9), true, (16229/31250)⟩, ⟨areaIndex (2,3,9), true, (8047/20000)⟩, ⟨areaIndex (0,4,9), true, (420993/1000000)⟩, ⟨areaIndex (0,4,1), true, (396459/1000000)⟩, ⟨areaIndex (3,5,9), true, (13257/50000)⟩, ⟨areaIndex (0,7,9), true, (35321/250000)⟩, ⟨areaIndex (4,7,9), true, (12717/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 68, [559, 556, 13], ⟨areaIndex (2,1,7), true, (37739/125000)⟩⟩, ⟨.polynomial 38, [560, 556, 17], ⟨areaIndex (2,1,9), true, (346703/1000000)⟩⟩, ⟨.polynomial 40, [541, 41, 15], ⟨areaIndex (4,1,6), true, (43557/125000)⟩⟩, ⟨.polynomial 41, [42, 10, 532], ⟨areaIndex (4,6,9), true, (179857/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [526, 14, 582, 586, 579, 33, 105], ⟨areaIndex (5,6,7), true, (110979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [525, 52, 45, 587, 588, 10], ⟨areaIndex (3,5,6), true, (335987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [526, 53, 46, 588, 33, 556, 20], ⟨areaIndex (4,6,8), true, (60887/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [525, 0, 577, 585, 10, 574], ⟨areaIndex (0,6,9), true, (13771/100000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,6,9), true, (13771/100000)⟩, ⟨areaIndex (4,6,8), true, (60887/250000)⟩, ⟨areaIndex (3,5,6), true, (335987/1000000)⟩, ⟨areaIndex (5,6,7), true, (110979/1000000)⟩, ⟨areaIndex (4,6,9), true, (179857/500000)⟩, ⟨areaIndex (4,1,6), true, (43557/125000)⟩, ⟨areaIndex (2,1,9), true, (346703/1000000)⟩, ⟨areaIndex (2,1,7), true, (37739/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [523, 39, 14, 583, 586, 52, 4], ⟨areaIndex (4,6,7), true, (69779/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [520, 6, 568, 28, 572, 519], ⟨areaIndex (2,5,6), false, (15841/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [521, 549, 9, 40, 573, 520], ⟨areaIndex (2,5,7), false, (400597/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [522, 550, 10, 41, 571, 554], ⟨areaIndex (5,1,7), true, (58089/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [519, 28, 567, 571, 37, 14], ⟨areaIndex (2,3,6), true, (138559/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [520, 29, 568, 572, 575, 14], ⟨areaIndex (2,4,6), true, (231277/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [521, 30, 569, 573, 574, 14], ⟨areaIndex (2,5,6), true, (27029/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [522, 31, 570, 574, 526, 32], ⟨areaIndex (4,1,6), false, (517801/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (4,1,6), false, (517801/1000000)⟩, ⟨areaIndex (2,5,6), true, (27029/125000)⟩, ⟨areaIndex (2,4,6), true, (231277/1000000)⟩, ⟨areaIndex (2,3,6), true, (138559/1000000)⟩, ⟨areaIndex (5,1,7), true, (58089/500000)⟩, ⟨areaIndex (2,5,7), false, (400597/1000000)⟩, ⟨areaIndex (2,5,6), false, (15841/40000)⟩, ⟨areaIndex (4,6,7), true, (69779/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 29, 7, 555, 556, 552, 36], ⟨areaIndex (5,7,9), true, (68827/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [457, 30, 12, 5, 580, 579, 3], ⟨areaIndex (2,4,7), true, (9349/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [458, 31, 13, 6, 566, 12], ⟨areaIndex (3,5,7), true, (119119/500000)⟩⟩, ⟨.polynomial 42, [604, 148, 4], ⟨areaIndex (0,2,5), true, (1299/3125)⟩⟩, ⟨.polynomial 45, [598, 590, 13], ⟨areaIndex (0,4,8), true, (107387/250000)⟩⟩, ⟨.polynomial 3, [3, 20, 560], ⟨areaIndex (2,4,1), true, (2169/3125)⟩⟩, ⟨.polynomial 48, [4, 575, 29], ⟨areaIndex (2,4,9), true, (259669/500000)⟩⟩, ⟨.polynomial 49, [31, 576, 6], ⟨areaIndex (2,5,9), true, (110101/250000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (2,5,9), true, (110101/250000)⟩, ⟨areaIndex (2,4,9), true, (259669/500000)⟩, ⟨areaIndex (2,4,1), true, (2169/3125)⟩, ⟨areaIndex (0,4,8), true, (107387/250000)⟩, ⟨areaIndex (0,2,5), true, (1299/3125)⟩, ⟨areaIndex (3,5,7), true, (119119/500000)⟩, ⟨areaIndex (2,4,7), true, (9349/31250)⟩, ⟨areaIndex (5,7,9), true, (68827/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 70, [15, 31, 553], ⟨areaIndex (4,6,9), true, (22483/62500)⟩⟩, ⟨.polynomial 75, [13, 20, 38], ⟨areaIndex (5,1,6), true, (343069/1000000)⟩⟩, ⟨.polynomial 50, [21, 9, 555], ⟨areaIndex (5,6,9), true, (341633/1000000)⟩⟩, ⟨.polynomial 8, [5, 582, 4, 586, 534], ⟨areaIndex (2,4,6), true, (46259/200000)⟩⟩, ⟨.polynomial 53, [588, 583, 4, 587, 535], ⟨areaIndex (2,5,6), true, (216233/1000000)⟩⟩, ⟨.polynomial 15, [7, 565, 27, 572, 539], ⟨areaIndex (4,1,9), true, (128819/1000000)⟩⟩, ⟨.polynomial 76, [589, 3, 585, 4, 20], ⟨areaIndex (1,6,9), true, (160791/1000000)⟩⟩, ⟨.polynomial 16, [615, 19, 606, 30, 20], ⟨areaIndex (0,1,7), true, (151003/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,1,7), true, (151003/1000000)⟩, ⟨areaIndex (1,6,9), true, (160791/1000000)⟩, ⟨areaIndex (4,1,9), true, (128819/1000000)⟩, ⟨areaIndex (2,5,6), true, (216233/1000000)⟩, ⟨areaIndex (2,4,6), true, (46259/200000)⟩, ⟨areaIndex (5,6,9), true, (341633/1000000)⟩, ⟨areaIndex (5,1,6), true, (343069/1000000)⟩, ⟨areaIndex (4,6,9), true, (22483/62500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 56, [11, 43, 599, 573, 548], ⟨areaIndex (4,8,9), true, (38867/250000)⟩⟩, ⟨.polynomial 58, [592, 42, 589, 37, 32, 611, 560], ⟨areaIndex (1,6,7), true, (2899/25000)⟩⟩, ⟨.polynomial 17, [578, 14, 587, 617, 36, 609, 549], ⟨areaIndex (2,3,7), true, (6761/31250)⟩⟩, ⟨.polynomial 72, [10, 616, 82, 14, 584, 605, 548], ⟨areaIndex (3,4,6), true, (6159/25000)⟩⟩, ⟨.polynomial 22, [615, 35, 137, 622, 611, 14, 546], ⟨areaIndex (0,4,7), true, (152571/1000000)⟩⟩, ⟨.polynomial 63, [8, 576, 32, 15, 593, 580, 21], ⟨areaIndex (2,5,7), true, (209779/1000000)⟩⟩, ⟨.polynomial 64, [574, 20, 36, 139, 14, 577, 548], ⟨areaIndex (4,7,9), true, (127197/1000000)⟩⟩, ⟨.polynomial 27, [622, 568, 168, 583, 621, 22, 491], ⟨areaIndex (0,7,9), true, (28257/200000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,7,9), true, (28257/200000)⟩, ⟨areaIndex (4,7,9), true, (127197/1000000)⟩, ⟨areaIndex (2,5,7), true, (209779/1000000)⟩, ⟨areaIndex (0,4,7), true, (152571/1000000)⟩, ⟨areaIndex (3,4,6), true, (6159/25000)⟩, ⟨areaIndex (2,3,7), true, (6761/31250)⟩, ⟨areaIndex (1,6,7), true, (2899/25000)⟩, ⟨areaIndex (4,8,9), true, (38867/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 73, [3, 8, 579], ⟨areaIndex (0,4,1), true, (198287/500000)⟩⟩, ⟨.polynomial 32, [4, 1, 2], ⟨areaIndex (0,4,9), true, (421053/1000000)⟩⟩, ⟨.polynomial 35, [7, 595, 586], ⟨areaIndex (2,3,9), true, (25147/62500)⟩⟩, ⟨.polynomial 36, [25, 596, 4], ⟨areaIndex (2,4,9), true, (103873/200000)⟩⟩, ⟨.polynomial 37, [6, 597, 27], ⟨areaIndex (2,5,9), true, (440433/1000000)⟩⟩, ⟨.polynomial 68, [604, 601, 11], ⟨areaIndex (2,1,7), true, (7549/25000)⟩⟩, ⟨.polynomial 38, [605, 601, 15], ⟨areaIndex (2,1,9), true, (346791/1000000)⟩⟩, ⟨.polynomial 40, [586, 38, 13], ⟨areaIndex (4,1,6), true, (174259/500000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (4,1,6), true, (174259/500000)⟩, ⟨areaIndex (2,1,9), true, (346791/1000000)⟩, ⟨areaIndex (2,1,7), true, (7549/25000)⟩, ⟨areaIndex (2,5,9), true, (440433/1000000)⟩, ⟨areaIndex (2,4,9), true, (103873/200000)⟩, ⟨areaIndex (2,3,9), true, (25147/62500)⟩, ⟨areaIndex (0,4,9), true, (421053/1000000)⟩, ⟨areaIndex (0,4,1), true, (198287/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 41, [39, 9, 577], ⟨areaIndex (4,6,9), true, (71951/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [571, 13, 627, 631, 624, 30, 150], ⟨areaIndex (5,6,7), true, (110981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [570, 97, 42, 632, 29, 600, 17], ⟨areaIndex (4,6,8), true, (243641/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [569, 0, 621, 629, 9, 618], ⟨areaIndex (0,6,9), true, (137717/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [567, 35, 12, 627, 630, 96, 3], ⟨areaIndex (4,6,7), true, (34891/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [564, 5, 612, 25, 616, 563], ⟨areaIndex (2,5,6), false, (197983/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [565, 593, 8, 36, 617, 564], ⟨areaIndex (2,5,7), false, (200271/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [566, 594, 9, 37, 615, 598], ⟨areaIndex (5,1,7), true, (23237/200000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (5,1,7), true, (23237/200000)⟩, ⟨areaIndex (2,5,7), false, (200271/500000)⟩, ⟨areaIndex (2,5,6), false, (197983/500000)⟩, ⟨areaIndex (4,6,7), true, (34891/250000)⟩, ⟨areaIndex (0,6,9), true, (137717/1000000)⟩, ⟨areaIndex (4,6,8), true, (243641/1000000)⟩, ⟨areaIndex (5,6,7), true, (110981/1000000)⟩, ⟨areaIndex (4,6,9), true, (71951/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [563, 25, 611, 615, 34, 12], ⟨areaIndex (2,4,6), true, (2313/10000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [564, 26, 612, 616, 617, 12], ⟨areaIndex (2,5,6), true, (216239/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [565, 27, 613, 617, 569, 28], ⟨areaIndex (4,1,6), false, (103559/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 25, 6, 598, 599, 595, 32], ⟨areaIndex (5,7,9), true, (17207/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [500, 26, 10, 4, 623, 38, 3], ⟨areaIndex (2,4,7), true, (149597/500000)⟩⟩, ⟨.polynomial 42, [646, 190, 3], ⟨areaIndex (0,2,5), true, (415687/1000000)⟩⟩, ⟨.polynomial 43, [647, 10, 617], ⟨areaIndex (0,2,9), true, (323717/1000000)⟩⟩, ⟨.polynomial 45, [641, 633, 12], ⟨areaIndex (0,4,8), true, (429641/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (0,4,8), true, (429641/1000000)⟩, ⟨areaIndex (0,2,9), true, (323717/1000000)⟩, ⟨areaIndex (0,2,5), true, (415687/1000000)⟩, ⟨areaIndex (2,4,7), true, (149597/500000)⟩, ⟨areaIndex (5,7,9), true, (17207/125000)⟩, ⟨areaIndex (4,1,6), false, (103559/200000)⟩, ⟨areaIndex (2,5,6), true, (216239/1000000)⟩, ⟨areaIndex (2,4,6), true, (2313/10000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 3, [3, 18, 603], ⟨areaIndex (2,4,1), true, (347077/500000)⟩⟩, ⟨.polynomial 49, [27, 618, 5], ⟨areaIndex (2,5,9), true, (88087/200000)⟩⟩, ⟨.polynomial 75, [10, 16, 32], ⟨areaIndex (5,1,6), true, (171563/500000)⟩⟩, ⟨.polynomial 50, [17, 7, 596], ⟨areaIndex (5,6,9), true, (341637/1000000)⟩⟩, ⟨.polynomial 15, [3, 604, 21, 611, 578], ⟨areaIndex (4,1,9), true, (3221/25000)⟩⟩, ⟨.polynomial 76, [628, 1, 624, 2, 15], ⟨areaIndex (1,6,9), true, (160829/1000000)⟩⟩, ⟨.polynomial 16, [654, 14, 645, 24, 15], ⟨areaIndex (0,1,7), true, (472/3125)⟩⟩, ⟨.polynomial 58, [630, 34, 627, 30, 25, 649, 598], ⟨areaIndex (1,6,7), true, (57993/500000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (1,6,7), true, (57993/500000)⟩, ⟨areaIndex (0,1,7), true, (472/3125)⟩, ⟨areaIndex (1,6,9), true, (160829/1000000)⟩, ⟨areaIndex (4,1,9), true, (3221/25000)⟩, ⟨areaIndex (5,6,9), true, (341637/1000000)⟩, ⟨areaIndex (5,1,6), true, (171563/500000)⟩, ⟨areaIndex (2,5,9), true, (88087/200000)⟩, ⟨areaIndex (2,4,1), true, (347077/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 17, [616, 10, 625, 655, 29, 647, 587], ⟨areaIndex (2,3,7), true, (216353/1000000)⟩⟩, ⟨.polynomial 63, [15, 612, 23, 8, 629, 616, 14], ⟨areaIndex (2,5,7), true, (209801/1000000)⟩⟩, ⟨.polynomial 64, [610, 13, 27, 175, 8, 613, 584], ⟨areaIndex (4,7,9), true, (25443/200000)⟩⟩, ⟨.polynomial 27, [658, 604, 204, 619, 657, 15, 527], ⟨areaIndex (0,7,9), true, (70643/500000)⟩⟩, ⟨.polynomial 33, [651, 5, 20], ⟨areaIndex (0,5,1), true, (14409/40000)⟩⟩, ⟨.polynomial 66, [652, 1, 17], ⟨areaIndex (0,5,9), true, (185971/500000)⟩⟩, ⟨.polynomial 35, [5, 631, 622], ⟨areaIndex (2,3,9), true, (402353/1000000)⟩⟩, ⟨.polynomial 37, [5, 632, 19], ⟨areaIndex (2,5,9), true, (440457/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (2,5,9), true, (440457/1000000)⟩, ⟨areaIndex (2,3,9), true, (402353/1000000)⟩, ⟨areaIndex (0,5,9), true, (185971/500000)⟩, ⟨areaIndex (0,5,1), true, (14409/40000)⟩, ⟨areaIndex (0,7,9), true, (70643/500000)⟩, ⟨areaIndex (4,7,9), true, (25443/200000)⟩, ⟨areaIndex (2,5,7), true, (209801/1000000)⟩, ⟨areaIndex (2,3,7), true, (216353/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 68, [639, 636, 8], ⟨areaIndex (2,1,7), true, (150993/500000)⟩⟩, ⟨.polynomial 38, [640, 636, 11], ⟨areaIndex (2,1,9), true, (346829/1000000)⟩⟩, ⟨.polynomial 41, [29, 7, 611], ⟨areaIndex (4,6,9), true, (359779/1000000)⟩⟩, ⟨.polynomial 80, [6], ⟨areaIndex (0,3,1), true, (14409/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [599, 24, 8, 659, 662, 128, 1], ⟨areaIndex (4,6,7), true, (139567/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,5, true⟩, [596, 624, 4, 24, 597, 637, 590], ⟨areaIndex (3,5,7), false, (518851/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [593, 16, 641, 645, 597, 17], ⟨areaIndex (4,1,6), false, (517791/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 15, 2, 626, 627, 623, 19], ⟨areaIndex (5,7,9), true, (137657/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (5,7,9), true, (137657/1000000)⟩, ⟨areaIndex (4,1,6), false, (517791/1000000)⟩, ⟨areaIndex (3,5,7), false, (518851/1000000)⟩, ⟨areaIndex (4,6,7), true, (139567/1000000)⟩, ⟨areaIndex (0,3,1), true, (14409/40000)⟩, ⟨areaIndex (4,6,9), true, (359779/1000000)⟩, ⟨areaIndex (2,1,9), true, (346829/1000000)⟩, ⟨areaIndex (2,1,7), true, (150993/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-323717/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-14409/40000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-429641/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-185971/500000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-402353/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-440457/1000000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-346829/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-341637/1000000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-137657/1000000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-150993/500000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (2,7,9,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[5, 12]), (-1,[1, 5]), (1,[8, 13]), (-1,[9, 12]), (1,[1, 9]), ((-449/1000),[])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (323761/250000)
end CoordinateRelation30
def factor30 : Polynomial := [((-776193/1000000),[2]), ((776193/1000000),[1]), ((323761/250000),[2, 9]), ((-323761/250000),[1, 9])]
def factor31 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347077/500000),[])]
def factor33 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-138559/1000000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,9), true, (323717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((323717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,9), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (14409/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((14409/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (429641/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((429641/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (185971/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((185971/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,9), true, (402353/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((402353/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (440457/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((440457/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,9), true, (346829/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((346829/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (341637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((341637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (137657/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((137657/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (150993/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((150993/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have he := p.projected_budgets.2.t6
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,7,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (518851/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((518851/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,1), true, (347077/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347077/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (138559/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((138559/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((38581/250000),(334253/1000000)), ((263461/1000000),(232511/500000)), ((92499/125000),(216457/250000)), ((288723/500000),(10473/12500)), ((734889/1000000),(216457/250000)), ((602631/1000000),(10473/12500)), ((11279/50000),(14449/40000)), ((242253/1000000),(439639/1000000)), ((210259/500000),(489887/1000000)), ((20513/31250),(94373/125000)), ((896789/1000000),1), ((38581/250000),(209421/500000)), ((292323/1000000),(420451/1000000)), ((218717/250000),1)]

def box0 : Box := [((31/251),(215261/500000)), ((4233/20000),(528279/1000000)), ((145603/200000),(220/251)), ((276573/500000),(220/251)), ((717351/1000000),(220/251)), ((534489/1000000),(220/251)), ((30951/200000),(213471/500000)), ((43301/200000),(132807/250000)), ((347863/1000000),(110777/200000)), ((598619/1000000),(156699/200000)), ((863283/1000000),1), ((31/251),(223427/500000)), ((31/251),(452143/1000000)), ((851521/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(4233/20000)⟩, ⟨1,0,false,(215261/500000)⟩, ⟨1,2,true,(145603/200000)⟩, ⟨1,13,true,(851521/1000000)⟩, ⟨2,5,true,(534489/1000000)⟩, ⟨3,3,true,(276573/500000)⟩, ⟨3,11,false,(223427/500000)⟩, ⟨4,12,false,(452143/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(215261/500000)), ((4233/20000),(237071/500000)), ((145603/200000),(873747/1000000)), ((276573/500000),(220/251)), ((724979/1000000),(220/251)), ((546431/1000000),(220/251)), ((30951/200000),(213471/500000)), ((43301/200000),(132807/250000)), ((347863/1000000),(110777/200000)), ((598619/1000000),(156699/200000)), ((438763/500000),1), ((69941/500000),(223427/500000)), ((241151/1000000),(218019/500000)), ((851521/1000000),1)]
def cutGroup1 : List Cut := [⟨5,11,true,(69941/500000)⟩, ⟨6,1,false,(237071/500000)⟩, ⟨7,12,false,(218019/500000)⟩, ⟨8,4,true,(724979/1000000)⟩, ⟨8,5,true,(546431/1000000)⟩, ⟨9,12,true,(241151/1000000)⟩, ⟨10,2,false,(873747/1000000)⟩, ⟨10,10,true,(438763/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(215261/500000)), ((4233/20000),(237071/500000)), ((145603/200000),(873747/1000000)), ((276573/500000),(220/251)), ((724979/1000000),(220/251)), ((546431/1000000),(853623/1000000)), ((202789/1000000),(93199/250000)), ((1369/6250),(11557/25000)), ((347863/1000000),(110777/200000)), ((598619/1000000),(773291/1000000)), ((438763/500000),1), ((69941/500000),(223427/500000)), ((241151/1000000),(218019/500000)), ((851521/1000000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(853623/1000000)⟩, ⟨12,7,false,(11557/25000)⟩, ⟨13,9,false,(156667/200000)⟩, ⟨14,6,false,(402479/1000000)⟩, ⟨15,9,false,(773291/1000000)⟩, ⟨16,7,true,(1369/6250)⟩, ⟨17,6,true,(202789/1000000)⟩, ⟨18,6,false,(93199/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((70231/500000),(215261/500000)), ((4233/20000),(237071/500000)), ((145603/200000),(173919/200000)), ((276573/500000),(853623/1000000)), ((724979/1000000),(873747/1000000)), ((276573/500000),(853623/1000000)), ((202789/1000000),(93199/250000)), ((1369/6250),(11557/25000)), ((355803/1000000),(518727/1000000)), ((598619/1000000),(773291/1000000)), ((438763/500000),1), ((70231/500000),(223427/500000)), ((241151/1000000),(218019/500000)), ((851521/1000000),1)]
def cutGroup3 : List Cut := [⟨19,8,false,(518727/1000000)⟩, ⟨20,8,true,(355803/1000000)⟩, ⟨21,3,false,(853623/1000000)⟩, ⟨21,5,true,(276573/500000)⟩, ⟨22,4,false,(873747/1000000)⟩, ⟨23,0,true,(70231/500000)⟩, ⟨24,11,true,(70231/500000)⟩, ⟨25,2,false,(173919/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((141349/1000000),(405011/1000000)), ((119401/500000),(237071/500000)), ((145603/200000),(173919/200000)), ((276573/500000),(53251/62500)), ((724979/1000000),(173919/200000)), ((276573/500000),(53251/62500)), ((202789/1000000),(93199/250000)), ((1369/6250),(11557/25000)), ((19607/50000),(518727/1000000)), ((149839/250000),(773291/1000000)), ((438763/500000),1), ((70231/500000),(223427/500000)), ((241151/1000000),(218019/500000)), ((851521/1000000),1)]
def cutGroup4 : List Cut := [⟨26,4,false,(173919/200000)⟩, ⟨27,3,false,(53251/62500)⟩, ⟨28,5,false,(53251/62500)⟩, ⟨29,8,true,(19607/50000)⟩, ⟨30,9,true,(149839/250000)⟩, ⟨31,0,true,(141349/1000000)⟩, ⟨0,1,true,(119401/500000)⟩, ⟨1,0,false,(405011/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((141349/1000000),(405011/1000000)), ((119401/500000),(233621/500000)), ((147293/200000),(173919/200000)), ((570103/1000000),(53251/62500)), ((724979/1000000),(173919/200000)), ((111141/200000),(53251/62500)), ((202789/1000000),(93199/250000)), ((1369/6250),(11557/25000)), ((19607/50000),(518727/1000000)), ((149839/250000),(773291/1000000)), ((438763/500000),1), ((147433/1000000),(3379/8000)), ((241151/1000000),(218019/500000)), ((173709/200000),1)]
def cutGroup5 : List Cut := [⟨1,2,true,(147293/200000)⟩, ⟨1,13,true,(173709/200000)⟩, ⟨2,5,true,(555593/1000000)⟩, ⟨3,3,true,(570103/1000000)⟩, ⟨3,11,false,(3379/8000)⟩, ⟨5,11,true,(147433/1000000)⟩, ⟨6,1,false,(233621/500000)⟩, ⟨32,5,true,(111141/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((141349/1000000),(405011/1000000)), ((119401/500000),(233621/500000)), ((147293/200000),(108501/125000)), ((570103/1000000),(53251/62500)), ((91673/125000),(173919/200000)), ((563579/1000000),(849029/1000000)), ((202789/1000000),(93199/250000)), ((55053/250000),(11557/25000)), ((19607/50000),(518727/1000000)), ((149839/250000),(773291/1000000)), ((44561/50000),1), ((147433/1000000),(3379/8000)), ((15849/62500),(214569/500000)), ((173709/200000),1)]
def cutGroup6 : List Cut := [⟨7,12,false,(214569/500000)⟩, ⟨8,4,true,(91673/125000)⟩, ⟨8,5,true,(563579/1000000)⟩, ⟨9,12,true,(15849/62500)⟩, ⟨10,2,false,(108501/125000)⟩, ⟨10,10,true,(44561/50000)⟩, ⟨11,5,false,(849029/1000000)⟩, ⟨33,7,true,(55053/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((141349/1000000),(363693/1000000)), ((119401/500000),(233621/500000)), ((147293/200000),(108501/125000)), ((570103/1000000),(53251/62500)), ((91673/125000),(173919/200000)), ((563579/1000000),(849029/1000000)), ((215089/1000000),(182633/500000)), ((117791/500000),(89081/200000)), ((19607/50000),(511969/1000000)), ((1271/2000),(757579/1000000)), ((44561/50000),1), ((147433/1000000),(3379/8000)), ((15849/62500),(214569/500000)), ((173709/200000),1)]
def cutGroup7 : List Cut := [⟨12,7,false,(89081/200000)⟩, ⟨15,9,false,(757579/1000000)⟩, ⟨16,7,true,(117791/500000)⟩, ⟨17,6,true,(215089/1000000)⟩, ⟨18,6,false,(182633/500000)⟩, ⟨19,8,false,(511969/1000000)⟩, ⟨34,0,false,(363693/1000000)⟩, ⟨34,9,true,(1271/2000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((29561/200000),(363693/1000000)), ((119401/500000),(233621/500000)), ((147293/200000),(6939/8000)), ((570103/1000000),(848483/1000000)), ((91673/125000),(6939/8000)), ((570103/1000000),(849029/1000000)), ((215089/1000000),(182633/500000)), ((117791/500000),(89081/200000)), ((19607/50000),(511969/1000000)), ((1271/2000),(757579/1000000)), ((44561/50000),1), ((29561/200000),(3379/8000)), ((15849/62500),(214569/500000)), ((173709/200000),1)]
def cutGroup8 : List Cut := [⟨21,3,false,(849029/1000000)⟩, ⟨21,5,true,(570103/1000000)⟩, ⟨22,4,false,(108501/125000)⟩, ⟨23,0,true,(29561/200000)⟩, ⟨24,11,true,(29561/200000)⟩, ⟨25,2,false,(6939/8000)⟩, ⟨26,4,false,(6939/8000)⟩, ⟨27,3,false,(848483/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((73977/500000),(363693/1000000)), ((263461/1000000),(233621/500000)), ((92499/125000),(6939/8000)), ((288723/500000),(848483/1000000)), ((91673/125000),(6939/8000)), ((570103/1000000),(848483/1000000)), ((215089/1000000),(182633/500000)), ((117791/500000),(89081/200000)), ((408461/1000000),(511969/1000000)), ((1271/2000),(757579/1000000)), ((44561/50000),1), ((29561/200000),(209421/500000)), ((15849/62500),(214569/500000)), ((218717/250000),1)]
def cutGroup9 : List Cut := [⟨28,5,false,(848483/1000000)⟩, ⟨29,8,true,(408461/1000000)⟩, ⟨31,0,true,(73977/500000)⟩, ⟨0,1,true,(263461/1000000)⟩, ⟨1,2,true,(92499/125000)⟩, ⟨1,13,true,(218717/250000)⟩, ⟨3,3,true,(288723/500000)⟩, ⟨3,11,false,(209421/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((73977/500000),(363693/1000000)), ((263461/1000000),(232511/500000)), ((92499/125000),(866089/1000000)), ((288723/500000),(848483/1000000)), ((734889/1000000),(6939/8000)), ((570103/1000000),(847459/1000000)), ((215089/1000000),(182633/500000)), ((117791/500000),(89081/200000)), ((408461/1000000),(511969/1000000)), ((1271/2000),(757579/1000000)), ((896789/1000000),1), ((30799/200000),(209421/500000)), ((257703/1000000),(213459/500000)), ((218717/250000),1)]
def cutGroup10 : List Cut := [⟨5,11,true,(30799/200000)⟩, ⟨6,1,false,(232511/500000)⟩, ⟨7,12,false,(213459/500000)⟩, ⟨8,4,true,(734889/1000000)⟩, ⟨9,12,true,(257703/1000000)⟩, ⟨10,2,false,(866089/1000000)⟩, ⟨10,10,true,(896789/1000000)⟩, ⟨11,5,false,(847459/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((73977/500000),(363693/1000000)), ((263461/1000000),(232511/500000)), ((92499/125000),(866089/1000000)), ((288723/500000),(848483/1000000)), ((734889/1000000),(6939/8000)), ((602631/1000000),(847459/1000000)), ((11279/50000),(14449/40000)), ((242253/1000000),(439639/1000000)), ((408461/1000000),(489887/1000000)), ((1271/2000),(94373/125000)), ((896789/1000000),1), ((30799/200000),(209421/500000)), ((257703/1000000),(420451/1000000)), ((218717/250000),1)]
def cutGroup11 : List Cut := [⟨12,7,false,(439639/1000000)⟩, ⟨12,12,false,(420451/1000000)⟩, ⟨15,5,true,(602631/1000000)⟩, ⟨15,9,false,(94373/125000)⟩, ⟨16,7,true,(242253/1000000)⟩, ⟨17,6,true,(11279/50000)⟩, ⟨18,6,false,(14449/40000)⟩, ⟨19,8,false,(489887/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((38581/250000),(334253/1000000)), ((263461/1000000),(232511/500000)), ((92499/125000),(216457/250000)), ((288723/500000),(847459/1000000)), ((734889/1000000),(866089/1000000)), ((602631/1000000),(847459/1000000)), ((11279/50000),(14449/40000)), ((242253/1000000),(439639/1000000)), ((408461/1000000),(489887/1000000)), ((20513/31250),(94373/125000)), ((896789/1000000),1), ((38581/250000),(209421/500000)), ((292323/1000000),(420451/1000000)), ((218717/250000),1)]
def cutGroup12 : List Cut := [⟨19,12,true,(292323/1000000)⟩, ⟨34,0,false,(334253/1000000)⟩, ⟨34,9,true,(20513/31250)⟩, ⟨21,3,false,(847459/1000000)⟩, ⟨22,4,false,(866089/1000000)⟩, ⟨23,0,true,(38581/250000)⟩, ⟨24,11,true,(38581/250000)⟩, ⟨25,2,false,(216457/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨26,4,false,(216457/250000)⟩, ⟨27,3,false,(10473/12500)⟩, ⟨28,5,false,(10473/12500)⟩, ⟨29,8,true,(210259/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCQS hHQR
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
  exact coordinate_bounds p hbox hs hstate73


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,5,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,7,9) false, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,7,9) false :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1515829783/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-75462275331/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    apply Bracket.fact_intro (0,5,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((2813306187/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    apply Bracket.fact_intro (0,5,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 false
            [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((44693377841/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,5,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-61868295791/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-96518192607/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-4590112881/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-267587432743/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-14059742337/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-136502130371/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((476465077/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-376523522183/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-26911675253/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-1231156387/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,1,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-254429552049/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1303963473/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-76970067203/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-45513240679/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((15770263387/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-106717105013/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (6,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((8735969109/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (7,8,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (7,8,9), false, (19908482603/100000000000)⟩, ⟨areaIndex (1,7,9), false, (44735828687/250000000000)⟩, ⟨areaIndex (5,1,9), false, (45578621669/200000000000)⟩, ⟨areaIndex (4,7,9), false, (13897399573/62500000000)⟩, ⟨areaIndex (3,1,9), false, (597430013113/1000000000000)⟩, ⟨areaIndex (3,4,7), false, (7412441307/15625000000)⟩, ⟨areaIndex (3,4,1), false, (10473/12500)⟩, ⟨areaIndex (3,4,5), false, (3303543719/12500000000)⟩, ⟨areaIndex (2,1,9), false, (438162133699/1000000000000)⟩, ⟨areaIndex (2,1,7), false, (48577199933/125000000000)⟩, ⟨areaIndex (2,5,9), false, (114701/200000)⟩, ⟨areaIndex (2,5,7), false, (21694132319/62500000000)⟩, ⟨areaIndex (2,5,1), false, (5005208119/6250000000)⟩, ⟨areaIndex (2,4,9), false, (179968188387/250000000000)⟩, ⟨areaIndex (2,4,7), false, (232691611977/500000000000)⟩, ⟨areaIndex (2,4,1), false, (10473/12500)⟩, ⟨areaIndex (2,3,9), false, (602367/1000000)⟩, ⟨areaIndex (0,5,9), false, (24249970719/50000000000)⟩, ⟨areaIndex (0,5,8), false, (211419/250000)⟩, ⟨areaIndex (0,5,1), false, (36987955703/62500000000)⟩, ⟨areaIndex (0,4,8), false, (170879/250000)⟩, ⟨areaIndex (0,4,1), false, (170879/250000)⟩, ⟨areaIndex (0,3,9), false, (199273909963/250000000000)⟩, ⟨areaIndex (0,3,7), false, (148917391967/250000000000)⟩, ⟨areaIndex (0,3,5), false, (216457/250000)⟩, ⟨areaIndex (0,3,4), false, (192568181259/250000000000)⟩, ⟨areaIndex (0,2,9), false, (114535906249/250000000000)⟩, ⟨areaIndex (0,2,7), false, (359395370493/1000000000000)⟩, ⟨areaIndex (0,2,5), false, (299496303959/500000000000)⟩, ⟨areaIndex (0,2,4), false, (284216016957/500000000000)⟩, ⟨areaIndex (0,2,3), false, (201342976851/1000000000000)⟩, ⟨areaIndex (7,8,9), true, (93/1000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,9), true, (27264383219/250000000000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,8), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (39252794643/250000000000)⟩, ⟨areaIndex (4,5,1), true, (2027/12500)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (54087744593/500000000000)⟩, ⟨areaIndex (3,1,7), true, (6101400689/31250000000)⟩, ⟨areaIndex (3,5,9), true, (157219/500000)⟩, ⟨areaIndex (3,4,9), true, (187281978219/500000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (152579137119/500000000000)⟩, ⟨areaIndex (3,4,6), true, (140852603553/500000000000)⟩, ⟨areaIndex (3,4,5), true, (33543/250000)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,7,8), true, (136502130371/500000000000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,9), true, (49377247857/100000000000)⟩, ⟨areaIndex (2,4,7), true, (4590112881/15625000000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (1244791881/6250000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (564045961/3125000000)⟩, ⟨areaIndex (2,3,4), true, (7939016331/50000000000)⟩, ⟨areaIndex (0,8,9), true, (347/500)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (57431818741/250000000000)⟩, ⟨areaIndex (0,3,9), true, (347/500)⟩, ⟨areaIndex (0,3,8), true, (34599016409/250000000000)⟩, ⟨areaIndex (0,3,7), true, (1515829783/4000000000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (738286306941/1000000000000)⟩, ⟨areaIndex (0,2,9), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (7,8,9) true (19908482603/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 true
              [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((19908482603/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,7,9) true (44735828687/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((44735828687/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (45578621669/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((45578621669/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,9) false (13897399573/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 false
              [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12])] ((13897399573/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (597430013113/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((597430013113/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (7412441307/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((7412441307/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (10473/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((10473/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (3303543719/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((3303543719/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (438162133699/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((438162133699/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (48577199933/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((48577199933/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (114701/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((114701/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,7) true (21694132319/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
              [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((21694132319/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (5005208119/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((5005208119/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (179968188387/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((179968188387/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (232691611977/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((232691611977/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (10473/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((10473/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (602367/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((602367/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (24249970719/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((24249970719/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (211419/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((211419/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (36987955703/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((36987955703/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (170879/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((170879/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (170879/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((170879/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (199273909963/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((199273909963/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (148917391967/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((148917391967/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (216457/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((216457/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (192568181259/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((192568181259/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (114535906249/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((114535906249/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (359395370493/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((359395370493/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (299496303959/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((299496303959/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (284216016957/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((284216016957/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (201342976851/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((201342976851/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,9) true (27264383219/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-27264383219/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (39252794643/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-39252794643/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (2027/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-2027/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,6,7) false (54087744593/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 7 true
              [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7])] ((-54087744593/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,7) false (6101400689/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 true
              [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5])] ((-6101400689/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,9) true (157219/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-157219/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (187281978219/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-187281978219/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (152579137119/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-152579137119/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (140852603553/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-140852603553/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (33543/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-33543/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,7,8) false (136502130371/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
              [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-136502130371/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (49377247857/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-49377247857/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,7) true (4590112881/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-4590112881/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (1244791881/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-1244791881/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (564045961/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-564045961/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (7939016331/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-7939016331/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (57431818741/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-57431818741/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (34599016409/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-34599016409/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (1515829783/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1515829783/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (738286306941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-738286306941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨0,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 0 5 1 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 4 5 0 3 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 4 6 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨6,2,5,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨7,0,3,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 2 6 4 5 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 6 9 0 4 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 6 9 4 5 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [26, 79, 53], ⟨areaIndex (0,6,9), false, (17009/62500)⟩⟩, ⟨.polynomial 1, [76, 71, 50], ⟨areaIndex (0,3,4), true, (93541/200000)⟩⟩, ⟨.polynomial 2, [65, 53, 44], ⟨areaIndex (2,3,9), true, (183247/500000)⟩⟩, ⟨.polynomial 2, [19, 54, 45], ⟨areaIndex (2,3,7), false, (416367/1000000)⟩⟩, ⟨.polynomial 3, [13, 60, 58], ⟨areaIndex (1,6,7), false, (101309/500000)⟩⟩, ⟨.polynomial 4, [61, 58, 38], ⟨areaIndex (2,1,9), true, (295057/1000000)⟩⟩, ⟨.polynomial 4, [14, 62, 59], ⟨areaIndex (1,6,9), false, (252163/1000000)⟩⟩, ⟨.polynomial 5, [59, 58, 38], ⟨areaIndex (2,8,9), true, (114751/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,8,9), true, (114751/250000)⟩, ⟨areaIndex (1,6,9), false, (252163/1000000)⟩, ⟨areaIndex (2,1,9), true, (295057/1000000)⟩, ⟨areaIndex (1,6,7), false, (101309/500000)⟩, ⟨areaIndex (2,3,7), false, (416367/1000000)⟩, ⟨areaIndex (2,3,9), true, (183247/500000)⟩, ⟨areaIndex (0,3,4), true, (93541/200000)⟩, ⟨areaIndex (0,6,9), false, (17009/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [56, 52, 45], ⟨areaIndex (3,4,1), true, (593403/1000000)⟩⟩, ⟨.polynomial 7, [52, 51, 41], ⟨areaIndex (3,6,9), true, (11767/40000)⟩⟩, ⟨.polynomial 8, [90, 79, 88, 86, 33], ⟨areaIndex (0,2,5), true, (180159/500000)⟩⟩, ⟨.polynomial 9, [87, 81, 86, 82, 36], ⟨areaIndex (0,5,6), true, (58437/500000)⟩⟩, ⟨.polynomial 10, [10, 80, 84, 83, 36], ⟨areaIndex (0,4,9), true, (334847/1000000)⟩⟩, ⟨.polynomial 11, [89, 79, 86, 1, 31], ⟨areaIndex (0,3,6), true, (25079/250000)⟩⟩, ⟨.polynomial 12, [84, 79, 1, 80, 13], ⟨areaIndex (0,4,8), true, (87897/250000)⟩⟩, ⟨.polynomial 13, [75, 68, 73, 71, 23], ⟨areaIndex (2,4,6), true, (31513/125000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,4,6), true, (31513/125000)⟩, ⟨areaIndex (0,4,8), true, (87897/250000)⟩, ⟨areaIndex (0,3,6), true, (25079/250000)⟩, ⟨areaIndex (0,4,9), true, (334847/1000000)⟩, ⟨areaIndex (0,5,6), true, (58437/500000)⟩, ⟨areaIndex (0,2,5), true, (180159/500000)⟩, ⟨areaIndex (3,6,9), true, (11767/40000)⟩, ⟨areaIndex (3,4,1), true, (593403/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [80, 52, 76, 63, 22], ⟨areaIndex (2,4,8), true, (129907/1000000)⟩⟩, ⟨.polynomial 15, [64, 55, 63, 56, 24], ⟨areaIndex (4,8,9), true, (164533/1000000)⟩⟩, ⟨.polynomial 16, [75, 55, 73, 59, 33], ⟨areaIndex (5,1,7), true, (16379/125000)⟩⟩, ⟨.polynomial 17, [79, 54, 13, 60, 31], ⟨areaIndex (4,1,9), true, (140339/1000000)⟩⟩, ⟨.polynomial 18, [98, 1, 89, 75, 31], ⟨areaIndex (0,1,7), true, (90037/500000)⟩⟩, ⟨.polynomial 19, [76, 63, 72, 65, 17], ⟨areaIndex (1,7,9), true, (105927/1000000)⟩⟩, ⟨.polynomial 20, [3, 54, 56, 0, 17], ⟨areaIndex (5,7,9), true, (54381/500000)⟩⟩, ⟨.polynomial 21, [100, 65, 95, 74, 39], ⟨areaIndex (0,7,9), true, (75111/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,7,9), true, (75111/500000)⟩, ⟨areaIndex (5,7,9), true, (54381/500000)⟩, ⟨areaIndex (1,7,9), true, (105927/1000000)⟩, ⟨areaIndex (0,1,7), true, (90037/500000)⟩, ⟨areaIndex (4,1,9), true, (140339/1000000)⟩, ⟨areaIndex (5,1,7), true, (16379/125000)⟩, ⟨areaIndex (4,8,9), true, (164533/1000000)⟩, ⟨areaIndex (2,4,8), true, (129907/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [82, 66, 75, 70, 40], ⟨areaIndex (4,7,9), true, (134063/1000000)⟩⟩, ⟨.polynomial 23, [67, 14, 76, 101, 22, 94, 42], ⟨areaIndex (2,3,7), true, (35117/125000)⟩⟩, ⟨.polynomial 23, [68, 15, 77, 102, 23, 95, 22], ⟨areaIndex (0,5,9), true, (65449/200000)⟩⟩, ⟨.polynomial 24, [87, 96, 64, 16, 82, 98, 41], ⟨areaIndex (0,5,1), true, (87103/250000)⟩⟩, ⟨.polynomial 25, [84, 1, 81, 0, 22, 16, 56], ⟨areaIndex (1,6,9), true, (162473/1000000)⟩⟩, ⟨.polynomial 25, [85, 2, 82, 1, 23, 17, 22], ⟨areaIndex (0,2,5), true, (385943/1000000)⟩⟩, ⟨.polynomial 26, [21, 99, 67, 106, 74, 101, 35], ⟨areaIndex (0,5,1), true, (35561/100000)⟩⟩, ⟨.polynomial 27, [63, 107, 73, 19, 21, 100, 48], ⟨areaIndex (3,6,7), true, (55097/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,6,7), true, (55097/250000)⟩, ⟨areaIndex (0,5,1), true, (35561/100000)⟩, ⟨areaIndex (0,2,5), true, (385943/1000000)⟩, ⟨areaIndex (1,6,9), true, (162473/1000000)⟩, ⟨areaIndex (0,5,1), true, (87103/250000)⟩, ⟨areaIndex (0,5,9), true, (65449/200000)⟩, ⟨areaIndex (2,3,7), true, (35117/125000)⟩, ⟨areaIndex (4,7,9), true, (134063/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 28, [64, 1, 10, 20, 3, 101, 49], ⟨areaIndex (1,6,7), true, (124869/1000000)⟩⟩, ⟨.polynomial 29, [94, 12, 74, 111, 93, 102, 45], ⟨areaIndex (0,4,7), true, (11367/62500)⟩⟩, ⟨.polynomial 30, [104, 26, 100, 92, 19, 87, 60], ⟨areaIndex (4,6,8), true, (264777/1000000)⟩⟩, ⟨.polynomial 31, [109, 73, 77, 106, 11, 85, 57], ⟨areaIndex (4,5,7), true, (96303/1000000)⟩⟩, ⟨.polynomial 32, [6, 73, 105, 96, 114, 77, 57], ⟨areaIndex (2,5,7), true, (213129/1000000)⟩⟩, ⟨.polynomial 33, [113, 74, 106, 28, 111, 78, 58], ⟨areaIndex (3,5,7), true, (33887/125000)⟩⟩, ⟨.polynomial 34, [1, 108, 107, 22, 116, 78, 66], ⟨areaIndex (4,6,7), true, (29073/200000)⟩⟩, ⟨.polynomial 35, [86, 90, 22, 81, 101, 14, 39], ⟨areaIndex (2,3,4), true, (83377/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,4), true, (83377/500000)⟩, ⟨areaIndex (4,6,7), true, (29073/200000)⟩, ⟨areaIndex (3,5,7), true, (33887/125000)⟩, ⟨areaIndex (2,5,7), true, (213129/1000000)⟩, ⟨areaIndex (4,5,7), true, (96303/1000000)⟩, ⟨areaIndex (4,6,8), true, (264777/1000000)⟩, ⟨areaIndex (0,4,7), true, (11367/62500)⟩, ⟨areaIndex (1,6,7), true, (124869/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [119, 110, 24], ⟨areaIndex (0,2,4), true, (54763/125000)⟩⟩, ⟨.polynomial 37, [27, 111, 90], ⟨areaIndex (0,3,4), true, (475021/1000000)⟩⟩, ⟨.polynomial 38, [28, 109, 10], ⟨areaIndex (0,3,7), true, (51713/125000)⟩⟩, ⟨.polynomial 39, [9, 22, 80], ⟨areaIndex (0,4,1), true, (227473/500000)⟩⟩, ⟨.polynomial 40, [114, 110, 9], ⟨areaIndex (0,4,8), true, (450777/1000000)⟩⟩, ⟨.polynomial 41, [11, 21, 20], ⟨areaIndex (0,4,9), true, (466157/1000000)⟩⟩, ⟨.polynomial 42, [115, 25, 27], ⟨areaIndex (0,5,1), true, (202053/500000)⟩⟩, ⟨.polynomial 43, [116, 23, 24], ⟨areaIndex (0,5,9), true, (21999/62500)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,5,9), true, (21999/62500)⟩, ⟨areaIndex (0,5,1), true, (202053/500000)⟩, ⟨areaIndex (0,4,9), true, (466157/1000000)⟩, ⟨areaIndex (0,4,8), true, (450777/1000000)⟩, ⟨areaIndex (0,4,1), true, (227473/500000)⟩, ⟨areaIndex (0,3,7), true, (51713/125000)⟩, ⟨areaIndex (0,3,4), true, (475021/1000000)⟩, ⟨areaIndex (0,2,4), true, (54763/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [107, 99, 23], ⟨areaIndex (2,4,9), true, (52083/100000)⟩⟩, ⟨.polynomial 45, [105, 103, 16], ⟨areaIndex (2,1,7), true, (310869/1000000)⟩⟩, ⟨.polynomial 46, [106, 103, 21], ⟨areaIndex (2,1,9), true, (348473/1000000)⟩⟩, ⟨.polynomial 47, [19, 93, 83], ⟨areaIndex (3,6,9), true, (101597/250000)⟩⟩, ⟨.polynomial 48, [89, 13, 19], ⟨areaIndex (4,1,6), true, (181617/500000)⟩⟩, ⟨.polynomial 49, [90, 56, 54], ⟨areaIndex (4,1,9), false, (154151/500000)⟩⟩, ⟨.polynomial 50, [15, 29, 86], ⟨areaIndex (4,6,9), true, (93107/250000)⟩⟩, ⟨.polynomial 51, [89, 32, 87], ⟨areaIndex (5,6,9), true, (147381/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,6,9), true, (147381/500000)⟩, ⟨areaIndex (4,6,9), true, (93107/250000)⟩, ⟨areaIndex (4,1,9), false, (154151/500000)⟩, ⟨areaIndex (4,1,6), true, (181617/500000)⟩, ⟨areaIndex (3,6,9), true, (101597/250000)⟩, ⟨areaIndex (2,1,9), true, (348473/1000000)⟩, ⟨areaIndex (2,1,7), true, (310869/1000000)⟩, ⟨areaIndex (2,4,9), true, (52083/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 52, [9], ⟨areaIndex (0,3,1), true, (202053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [86, 41, 127, 136, 10, 114, 98], ⟨areaIndex (5,1,6), true, (178239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [85, 112, 125, 137, 16, 18, 106], ⟨areaIndex (3,4,6), true, (141169/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,7, true⟩, [86, 113, 126, 138, 38, 9], ⟨areaIndex (1,6,7), true, (397/3125)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,9, true⟩, [85, 1, 130, 46, 132, 14], ⟨areaIndex (0,6,9), true, (289/2000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [86, 2, 131, 47, 130, 23, 25], ⟨areaIndex (5,6,7), true, (28733/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [84, 10, 1, 48, 138, 107], ⟨areaIndex (3,5,6), true, (415977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [85, 11, 2, 49, 134, 113, 101], ⟨areaIndex (4,5,6), true, (42543/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,5,6), true, (42543/250000)⟩, ⟨areaIndex (3,5,6), true, (415977/1000000)⟩, ⟨areaIndex (5,6,7), true, (28733/250000)⟩, ⟨areaIndex (0,6,9), true, (289/2000)⟩, ⟨areaIndex (1,6,7), true, (397/3125)⟩, ⟨areaIndex (3,4,6), true, (141169/500000)⟩, ⟨areaIndex (5,1,6), true, (178239/500000)⟩, ⟨areaIndex (0,3,1), true, (202053/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [86, 12, 3, 50, 19, 111, 46], ⟨areaIndex (4,6,8), true, (28441/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [87, 107, 41, 22, 136, 115, 103], ⟨areaIndex (4,5,7), true, (116711/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [87, 103, 45, 32, 18, 104, 101], ⟨areaIndex (5,7,9), true, (128237/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [87, 2, 133, 137, 21, 132], ⟨areaIndex (0,6,9), true, (39463/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [87, 49, 47, 137, 27, 129, 128], ⟨areaIndex (2,4,7), true, (32983/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [86, 2, 45, 138, 139, 5, 14], ⟨areaIndex (4,6,7), true, (42621/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,2, true⟩, [86, 112, 121, 44, 100, 96], ⟨areaIndex (0,2,7), false, (347763/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [86, 18, 127, 55, 20, 51], ⟨areaIndex (1,6,9), true, (166653/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,6,9), true, (166653/1000000)⟩, ⟨areaIndex (0,2,7), false, (347763/1000000)⟩, ⟨areaIndex (4,6,7), true, (42621/250000)⟩, ⟨areaIndex (2,4,7), true, (32983/100000)⟩, ⟨areaIndex (0,6,9), true, (39463/250000)⟩, ⟨areaIndex (5,7,9), true, (128237/1000000)⟩, ⟨areaIndex (4,5,7), true, (116711/1000000)⟩, ⟨areaIndex (4,6,8), true, (28441/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [87, 109, 22, 3, 129, 113], ⟨areaIndex (5,1,7), true, (137201/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,3, false⟩, [81, 1, 126, 129, 103, 16, 145], ⟨areaIndex (0,3,6), true, (293/2500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [82, 2, 127, 130, 134, 25], ⟨areaIndex (2,4,6), true, (257847/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,9, true⟩, [83, 3, 128, 131, 91, 79], ⟨areaIndex (3,6,9), false, (473467/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [84, 4, 129, 132, 91, 56], ⟨areaIndex (4,1,6), false, (45239/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,9, true⟩, [85, 5, 130, 133, 90, 23], ⟨areaIndex (4,6,9), false, (119931/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [86, 6, 131, 134, 90, 113], ⟨areaIndex (5,1,6), false, (22057/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,9, true⟩, [87, 7, 132, 135, 89, 81], ⟨areaIndex (5,6,9), false, (378423/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (5,6,9), false, (378423/1000000)⟩, ⟨areaIndex (5,1,6), false, (22057/50000)⟩, ⟨areaIndex (4,6,9), false, (119931/250000)⟩, ⟨areaIndex (4,1,6), false, (45239/100000)⟩, ⟨areaIndex (3,6,9), false, (473467/1000000)⟩, ⟨areaIndex (2,4,6), true, (257847/1000000)⟩, ⟨areaIndex (0,3,6), true, (293/2500)⟩, ⟨areaIndex (5,1,7), true, (137201/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [4, 112, 122, 48, 152, 12], ⟨areaIndex (0,7,9), true, (167323/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [5, 113, 123, 49, 5], ⟨areaIndex (3,6,7), false, (287467/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [6, 114, 124, 50, 128, 27], ⟨areaIndex (4,7,9), true, (73363/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 23, 13, 120, 121, 118, 27], ⟨areaIndex (5,7,9), true, (134477/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [7, 24, 14, 121, 7], ⟨areaIndex (1,6,7), false, (94453/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 1,6, false⟩, [7, 117, 2, 15, 32, 13], ⟨areaIndex (1,6,7), true, (64821/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,4, false⟩, [7, 0, 24, 13, 147, 146, 11], ⟨areaIndex (2,4,7), true, (173169/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,3, false⟩, [7, 119, 3, 25, 163, 13, 159], ⟨areaIndex (0,3,7), true, (445017/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,7), true, (445017/1000000)⟩, ⟨areaIndex (2,4,7), true, (173169/500000)⟩, ⟨areaIndex (1,6,7), true, (64821/500000)⟩, ⟨areaIndex (1,6,7), false, (94453/500000)⟩, ⟨areaIndex (5,7,9), true, (134477/1000000)⟩, ⟨areaIndex (4,7,9), true, (73363/500000)⟩, ⟨areaIndex (3,6,7), false, (287467/1000000)⟩, ⟨areaIndex (0,7,9), true, (167323/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [8, 120, 4, 26, 145, 144, 37], ⟨areaIndex (2,1,7), true, (31829/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,6, true⟩, [9, 121, 5, 27, 26, 37], ⟨areaIndex (3,6,7), true, (112827/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 5,1, true⟩, [10, 122, 6, 28, 11, 125], ⟨areaIndex (5,1,7), false, (85251/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 5,9, true⟩, [11, 123, 7, 29, 11], ⟨areaIndex (5,7,9), false, (170491/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 1,6, false⟩, [12, 124, 8, 30, 34, 20], ⟨areaIndex (1,6,7), true, (138221/1000000)⟩⟩, ⟨.polynomial 53, [59, 12, 10], ⟨areaIndex (0,4,9), true, (495921/1000000)⟩⟩, ⟨.polynomial 54, [7, 5, 131], ⟨areaIndex (2,4,1), true, (189407/250000)⟩⟩, ⟨.polynomial 54, [110, 6, 132], ⟨areaIndex (2,4,7), false, (8531/20000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,4,7), false, (8531/20000)⟩, ⟨areaIndex (2,4,1), true, (189407/250000)⟩, ⟨areaIndex (0,4,9), true, (495921/1000000)⟩, ⟨areaIndex (1,6,7), true, (138221/1000000)⟩, ⟨areaIndex (5,7,9), false, (170491/1000000)⟩, ⟨areaIndex (5,1,7), false, (85251/500000)⟩, ⟨areaIndex (3,6,7), true, (112827/500000)⟩, ⟨areaIndex (2,1,7), true, (31829/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 3, [152, 150, 3], ⟨areaIndex (2,1,7), true, (324221/1000000)⟩⟩, ⟨.polynomial 4, [153, 150, 25], ⟨areaIndex (2,1,9), true, (352653/1000000)⟩⟩, ⟨.polynomial 7, [8, 140, 130], ⟨areaIndex (3,6,9), true, (205827/500000)⟩⟩, ⟨.polynomial 55, [29, 16, 131], ⟨areaIndex (4,6,9), true, (41021/100000)⟩⟩, ⟨.polynomial 56, [27, 38, 7], ⟨areaIndex (5,1,6), true, (195177/500000)⟩⟩, ⟨.polynomial 57, [39, 17, 133], ⟨areaIndex (5,6,9), true, (342409/1000000)⟩⟩, ⟨.polynomial 58, [45, 172, 28, 58, 127], ⟨areaIndex (0,1,6), true, (29503/250000)⟩⟩, ⟨.polynomial 59, [0, 157, 170, 159, 18], ⟨areaIndex (0,2,6), true, (51941/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,2,6), true, (51941/500000)⟩, ⟨areaIndex (0,1,6), true, (29503/250000)⟩, ⟨areaIndex (5,6,9), true, (342409/1000000)⟩, ⟨areaIndex (5,1,6), true, (195177/500000)⟩, ⟨areaIndex (4,6,9), true, (41021/100000)⟩, ⟨areaIndex (3,6,9), true, (205827/500000)⟩, ⟨areaIndex (2,1,9), true, (352653/1000000)⟩, ⟨areaIndex (2,1,7), true, (324221/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 60, [30, 136, 171, 5, 22], ⟨areaIndex (0,6,9), true, (42773/250000)⟩⟩, ⟨.polynomial 61, [161, 3, 158, 4, 98], ⟨areaIndex (2,5,6), true, (270249/1000000)⟩⟩, ⟨.polynomial 62, [0, 138, 159, 44, 26], ⟨areaIndex (2,6,7), true, (4733/50000)⟩⟩, ⟨.polynomial 63, [19, 139, 174, 149, 25], ⟨areaIndex (0,7,9), true, (21757/125000)⟩⟩, ⟨.polynomial 64, [177, 25, 0, 42, 16], ⟨areaIndex (0,4,7), true, (49797/250000)⟩⟩, ⟨.polynomial 65, [165, 0, 2, 65, 12, 179, 138], ⟨areaIndex (1,6,7), true, (32279/200000)⟩⟩, ⟨.polynomial 66, [166, 16, 163, 66, 12, 180, 139], ⟨areaIndex (1,6,9), true, (106633/500000)⟩⟩, ⟨.polynomial 67, [152, 4, 148, 5, 45, 167, 20], ⟨areaIndex (2,4,6), true, (60219/200000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,4,6), true, (60219/200000)⟩, ⟨areaIndex (1,6,9), true, (106633/500000)⟩, ⟨areaIndex (1,6,7), true, (32279/200000)⟩, ⟨areaIndex (0,4,7), true, (49797/250000)⟩, ⟨areaIndex (0,7,9), true, (21757/125000)⟩, ⟨areaIndex (2,6,7), true, (4733/50000)⟩, ⟨areaIndex (2,5,6), true, (270249/1000000)⟩, ⟨areaIndex (0,6,9), true, (42773/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [6, 149, 50, 17, 5, 153, 35], ⟨areaIndex (2,5,7), true, (140983/500000)⟩⟩, ⟨.polynomial 69, [184, 145, 47, 8, 182, 13, 33], ⟨areaIndex (0,4,7), true, (52509/250000)⟩⟩, ⟨.polynomial 70, [155, 146, 151, 12, 48, 3, 36], ⟨areaIndex (5,1,7), true, (149701/1000000)⟩⟩, ⟨.polynomial 71, [44, 1, 19], ⟨areaIndex (0,2,4), false, (564277/1000000)⟩⟩, ⟨.polynomial 72, [128, 10, 172], ⟨areaIndex (5,1,6), false, (87517/200000)⟩⟩, ⟨.polynomial 73, [0, 2, 7], ⟨areaIndex (5,6,7), false, (126489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [2, 6, 188, 14, 187, 5, 52], ⟨areaIndex (5,6,7), true, (128509/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,6,7), true, (128509/1000000)⟩, ⟨areaIndex (5,6,7), false, (126489/1000000)⟩, ⟨areaIndex (5,1,6), false, (87517/200000)⟩, ⟨areaIndex (0,2,4), false, (564277/1000000)⟩, ⟨areaIndex (5,1,7), true, (149701/1000000)⟩, ⟨areaIndex (0,4,7), true, (52509/250000)⟩, ⟨areaIndex (2,5,7), true, (140983/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCQS hHQR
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
  exact false_of_endpoints (index := areaIndex (5,6,7))
    (l := 0) (u := 1) (low := (128509/1000000)) (high := (126489/1000000))
    hstate14 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc hEHQ hACP hAEP hAPR hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCQS hHQR
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rppmmmmmm
