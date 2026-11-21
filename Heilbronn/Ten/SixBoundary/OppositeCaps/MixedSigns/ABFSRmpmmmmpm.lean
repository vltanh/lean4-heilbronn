module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSBoundsRmpmmm

/-! The scalar contradiction of the AB/FS route Rmpmmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmmmmpm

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

def facts : List SFact := [Bracket.fact (0,5,7) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-131895466649/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((1813020349/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-19426162067/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((75673510379/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-155097762883/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-9688101587/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2797972289/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-94256047841/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-16099/62500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-277459081/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-75618070001/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-7190985483/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-44077303923/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((2572395399/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb15 := (Bracket.fact (3,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,2,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 1) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,9)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,7,9)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,2,9) false
    exact h
  let tb16 := (Bracket.fact (7,2,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (6,8,1) true) :: tb16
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
  have hf19 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,5,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (243477630971/500000000000)⟩, ⟨areaIndex (3,8,9), false, (261585858971/500000000000)⟩, ⟨areaIndex (3,1,9), false, (41060977581/62500000000)⟩, ⟨areaIndex (3,1,8), false, (13468427871/25000000000)⟩, ⟨areaIndex (3,5,9), false, (147123/200000)⟩, ⟨areaIndex (3,5,1), false, (430041/500000)⟩, ⟨areaIndex (3,4,1), false, (203530746231/250000000000)⟩, ⟨areaIndex (2,1,9), false, (31016112563/62500000000)⟩, ⟨areaIndex (2,5,1), false, (50992428737/62500000000)⟩, ⟨areaIndex (2,3,5), false, (147123/200000)⟩, ⟨areaIndex (0,1,9), false, (22610360521/62500000000)⟩, ⟨areaIndex (0,1,8), false, (46697/62500)⟩, ⟨areaIndex (0,5,8), false, (109197/125000)⟩, ⟨areaIndex (0,5,1), false, (20081624577/31250000000)⟩, ⟨areaIndex (0,4,8), false, (664643/1000000)⟩, ⟨areaIndex (0,3,7), false, (176036120541/250000000000)⟩, ⟨areaIndex (0,3,1), false, (20081624577/31250000000)⟩, ⟨areaIndex (0,3,5), false, (430041/500000)⟩, ⟨areaIndex (0,3,4), false, (74469747521/100000000000)⟩, ⟨areaIndex (0,2,9), false, (63390218659/125000000000)⟩, ⟨areaIndex (0,2,1), false, (595900417/1562500000)⟩, ⟨areaIndex (0,2,5), false, (167789285251/250000000000)⟩, ⟨areaIndex (0,2,4), false, (3144121841/5000000000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (109419/1000000)⟩, ⟨areaIndex (3,5,1), true, (180141/250000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (212922239299/1000000000000)⟩, ⟨areaIndex (3,4,1), true, (256522369029/500000000000)⟩, ⟨areaIndex (3,4,5), true, (69959/500000)⟩, ⟨areaIndex (2,8,9), true, (8423082049/31250000000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,8), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,8), true, (57345070297/250000000000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,9), true, (341425594363/1000000000000)⟩, ⟨areaIndex (2,4,1), true, (13103480709/25000000000)⟩, ⟨areaIndex (2,4,5), true, (106484875993/500000000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (52531/250000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,8), true, (16049659333/31250000000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (25530252479/100000000000)⟩, ⟨areaIndex (0,3,8), true, (435957361/3906250000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (180141/250000)⟩, ⟨areaIndex (0,3,4), true, (100452467521/250000000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (243477630971/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((243477630971/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (261585858971/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((261585858971/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (41060977581/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((41060977581/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (13468427871/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((13468427871/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (147123/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((147123/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (430041/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((430041/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (203530746231/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((203530746231/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31016112563/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31016112563/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (50992428737/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((50992428737/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (147123/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((147123/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (22610360521/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((22610360521/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (46697/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((46697/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (109197/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((109197/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (20081624577/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((20081624577/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (664643/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((664643/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (176036120541/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((176036120541/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (20081624577/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((20081624577/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (430041/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((430041/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (74469747521/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((74469747521/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (63390218659/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((63390218659/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (595900417/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((595900417/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (167789285251/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((167789285251/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (3144121841/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((3144121841/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,7) true (109419/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 7 false
              [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-109419/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (180141/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-180141/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (212922239299/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-212922239299/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (256522369029/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-256522369029/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (69959/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-69959/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (8423082049/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-8423082049/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (57345070297/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-57345070297/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (341425594363/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-341425594363/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (13103480709/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-13103480709/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (106484875993/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-106484875993/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (52531/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-52531/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (16049659333/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-16049659333/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (25530252479/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-25530252479/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (435957361/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-435957361/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (180141/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-180141/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (100452467521/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-100452467521/250000000000))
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
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,9) 7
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
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (1,5,4,6,0) false (1485961/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,4,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 2 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (2,3,5,1)
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C68

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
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
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.1
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 6 0 false (66/125) (387/1000) (38/125) (1485961/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,6) false (387/1000) (75057460019/500000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,6) false (75057460019/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 4 6 true
              [(1,[7]), (-1,[]), (-1,[4, 7]), (-1,[3, 6]), (1,[3, 4]), (1,[6])] ((-75057460019/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [39, 33, 27], ⟨areaIndex (3,4,9), true, (199461/500000)⟩⟩, ⟨.polynomial 1, [37, 34, 25], ⟨areaIndex (3,5,9), true, (295419/1000000)⟩⟩, ⟨.polynomial 2, [77, 64, 74, 72, 17], ⟨areaIndex (0,2,5), true, (74447/250000)⟩⟩, ⟨.polynomial 3, [73, 68, 71, 69, 21], ⟨areaIndex (0,5,6), true, (121869/1000000)⟩⟩, ⟨.polynomial 4, [53, 47, 51, 50, 11], ⟨areaIndex (2,5,6), true, (91171/500000)⟩⟩, ⟨.polynomial 5, [51, 47, 50, 48, 12], ⟨areaIndex (2,6,8), true, (102797/1000000)⟩⟩, ⟨.polynomial 6, [76, 44, 73, 47, 24], ⟨areaIndex (3,5,8), true, (22191/200000)⟩⟩, ⟨.polynomial 7, [62, 45, 60, 47, 10], ⟨areaIndex (2,3,4), true, (136727/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,4), true, (136727/1000000)⟩, ⟨areaIndex (3,5,8), true, (22191/200000)⟩, ⟨areaIndex (2,6,8), true, (102797/1000000)⟩, ⟨areaIndex (2,5,6), true, (91171/500000)⟩, ⟨areaIndex (0,5,6), true, (121869/1000000)⟩, ⟨areaIndex (0,2,5), true, (74447/250000)⟩, ⟨areaIndex (3,5,9), true, (295419/1000000)⟩, ⟨areaIndex (3,4,9), true, (199461/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 1, 61, 45, 17], ⟨areaIndex (3,1,8), true, (133179/1000000)⟩⟩, ⟨.polynomial 9, [6, 35, 71, 58, 22], ⟨areaIndex (2,5,7), true, (143533/1000000)⟩⟩, ⟨.polynomial 10, [80, 42, 73, 51, 15], ⟨areaIndex (0,4,5), true, (279129/1000000)⟩⟩, ⟨.polynomial 11, [81, 37, 73, 48, 24], ⟨areaIndex (3,5,7), true, (104281/500000)⟩⟩, ⟨.polynomial 12, [67, 37, 56, 49, 20], ⟨areaIndex (3,1,9), true, (4347/15625)⟩⟩, ⟨.polynomial 13, [59, 73, 56, 76, 57, 9, 34], ⟨areaIndex (1,6,9), true, (127981/1000000)⟩⟩, ⟨.polynomial 14, [49, 75, 48, 77, 5, 10, 31], ⟨areaIndex (1,6,8), true, (26143/250000)⟩⟩, ⟨.polynomial 15, [56, 74, 47, 83, 52, 80, 21], ⟨areaIndex (0,5,6), true, (65083/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,6), true, (65083/500000)⟩, ⟨areaIndex (1,6,8), true, (26143/250000)⟩, ⟨areaIndex (1,6,9), true, (127981/1000000)⟩, ⟨areaIndex (3,1,9), true, (4347/15625)⟩, ⟨areaIndex (3,5,7), true, (104281/500000)⟩, ⟨areaIndex (0,4,5), true, (279129/1000000)⟩, ⟨areaIndex (2,5,7), true, (143533/1000000)⟩, ⟨areaIndex (3,1,8), true, (133179/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [44, 84, 3, 81, 15, 75, 22], ⟨areaIndex (0,6,9), true, (109221/1000000)⟩⟩, ⟨.polynomial 17, [87, 61, 15, 91, 77, 72, 25], ⟨areaIndex (0,3,9), true, (375487/1000000)⟩⟩, ⟨.polynomial 18, [58, 61, 46, 72, 17, 64, 20], ⟨areaIndex (2,4,6), true, (16859/100000)⟩⟩, ⟨.polynomial 19, [84, 61, 76, 69, 83, 62, 38], ⟨areaIndex (4,6,8), true, (20401/125000)⟩⟩, ⟨.polynomial 20, [83, 53, 46, 2, 82, 7, 24], ⟨areaIndex (0,1,7), true, (23583/200000)⟩⟩, ⟨.polynomial 21, [91, 44, 84, 54, 90, 45, 26], ⟨areaIndex (0,7,9), true, (553/4000)⟩⟩, ⟨.polynomial 22, [78, 45, 71, 55, 77, 46, 27], ⟨areaIndex (2,7,9), true, (12793/100000)⟩⟩, ⟨.polynomial 23, [96, 88, 4], ⟨areaIndex (0,2,4), true, (35459/100000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,2,4), true, (35459/100000)⟩, ⟨areaIndex (2,7,9), true, (12793/100000)⟩, ⟨areaIndex (0,7,9), true, (553/4000)⟩, ⟨areaIndex (0,1,7), true, (23583/200000)⟩, ⟨areaIndex (4,6,8), true, (20401/125000)⟩, ⟨areaIndex (2,4,6), true, (16859/100000)⟩, ⟨areaIndex (0,3,9), true, (375487/1000000)⟩, ⟨areaIndex (0,6,9), true, (109221/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [89, 81, 4], ⟨areaIndex (0,4,8), true, (43651/125000)⟩⟩, ⟨.polynomial 25, [87, 4, 51], ⟨areaIndex (0,5,1), true, (60783/200000)⟩⟩, ⟨.polynomial 26, [16, 3, 50], ⟨areaIndex (2,5,9), true, (364463/1000000)⟩⟩, ⟨.polynomial 27, [73, 21, 12], ⟨areaIndex (2,1,8), true, (300369/1000000)⟩⟩, ⟨.polynomial 28, [74, 71, 14], ⟨areaIndex (2,1,9), true, (313981/1000000)⟩⟩, ⟨.polynomial 29, [17, 62, 53], ⟨areaIndex (3,5,9), true, (197281/500000)⟩⟩, ⟨.polynomial 30, [5, 52], ⟨areaIndex (2,4,8), true, (67277/500000)⟩⟩, ⟨.polynomial 31, [1, 32], ⟨areaIndex (5,8,9), true, (192779/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (5,8,9), true, (192779/1000000)⟩, ⟨areaIndex (2,4,8), true, (67277/500000)⟩, ⟨areaIndex (3,5,9), true, (197281/500000)⟩, ⟨areaIndex (2,1,9), true, (313981/1000000)⟩, ⟨areaIndex (2,1,8), true, (300369/1000000)⟩, ⟨areaIndex (2,5,9), true, (364463/1000000)⟩, ⟨areaIndex (0,5,1), true, (60783/200000)⟩, ⟨areaIndex (0,4,8), true, (43651/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [6], ⟨areaIndex (0,3,1), true, (60783/200000)⟩⟩, ⟨.polynomial 33, [65], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [56, 15, 99, 107, 8, 83, 66], ⟨areaIndex (5,1,6), true, (21691/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [57, 16, 100, 108, 93, 6, 63], ⟨areaIndex (1,6,9), true, (15319/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [55, 79, 19, 109, 107, 28, 35], ⟨areaIndex (3,4,6), true, (233423/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 80, 20, 110, 107, 93, 7], ⟨areaIndex (3,5,6), true, (84389/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [57, 81, 21, 111, 99, 86, 6], ⟨areaIndex (5,6,8), true, (129747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 2, 104, 107, 101, 27, 70], ⟨areaIndex (5,6,7), true, (107431/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,6,7), true, (107431/1000000)⟩, ⟨areaIndex (5,6,8), true, (129747/500000)⟩, ⟨areaIndex (3,5,6), true, (84389/250000)⟩, ⟨areaIndex (3,4,6), true, (233423/1000000)⟩, ⟨areaIndex (1,6,9), true, (15319/100000)⟩, ⟨areaIndex (5,1,6), true, (21691/62500)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (0,3,1), true, (60783/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 2, 24, 108, 15, 78, 70], ⟨areaIndex (4,6,8), true, (193553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [57, 76, 100, 109, 30, 82, 73], ⟨areaIndex (4,5,6), true, (180193/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 77, 101, 110, 20, 75, 65], ⟨areaIndex (6,7,9), true, (24887/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [57, 2, 100, 108, 60, 84, 36], ⟨areaIndex (3,5,6), false, (292143/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [57, 70, 23, 106, 20, 96, 95], ⟨areaIndex (2,4,7), true, (139249/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [57, 6, 102, 29, 115, 112], ⟨areaIndex (0,3,6), true, (4667/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [57, 31, 103, 105, 121, 101, 99], ⟨areaIndex (2,3,6), true, (116151/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [55, 12, 93, 42, 55], ⟨areaIndex (2,5,6), false, (375823/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,5,6), false, (375823/1000000)⟩, ⟨areaIndex (2,3,6), true, (116151/1000000)⟩, ⟨areaIndex (0,3,6), true, (4667/50000)⟩, ⟨areaIndex (2,4,7), true, (139249/500000)⟩, ⟨areaIndex (3,5,6), false, (292143/500000)⟩, ⟨areaIndex (6,7,9), true, (24887/250000)⟩, ⟨areaIndex (4,5,6), true, (180193/1000000)⟩, ⟨areaIndex (4,6,8), true, (193553/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [56, 13, 94, 43, 101, 41, 39], ⟨areaIndex (3,6,8), true, (52013/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,1, false⟩, [56, 13, 92, 95, 69, 59], ⟨areaIndex (0,1,6), false, (306231/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [57, 14, 93, 96, 99, 23], ⟨areaIndex (2,5,6), true, (99179/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [58, 15, 94, 97, 23, 93], ⟨areaIndex (2,6,8), true, (53401/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 16, 95, 98, 44, 92, 51], ⟨areaIndex (3,4,6), true, (51277/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [60, 17, 96, 99, 109, 90, 23], ⟨areaIndex (3,5,6), true, (68069/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [61, 18, 97, 100, 62, 79], ⟨areaIndex (5,1,6), false, (98531/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [59, 79, 88, 43, 22, 29, 113], ⟨areaIndex (0,1,7), true, (146329/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,1,7), true, (146329/1000000)⟩, ⟨areaIndex (5,1,6), false, (98531/200000)⟩, ⟨areaIndex (3,5,6), true, (68069/200000)⟩, ⟨areaIndex (3,4,6), true, (51277/200000)⟩, ⟨areaIndex (2,6,8), true, (53401/500000)⟩, ⟨areaIndex (2,5,6), true, (99179/500000)⟩, ⟨areaIndex (0,1,6), false, (306231/1000000)⟩, ⟨areaIndex (3,6,8), true, (52013/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [60, 80, 89, 44, 111, 105, 27], ⟨areaIndex (2,1,7), true, (42673/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [61, 81, 90, 45, 10, 6, 100], ⟨areaIndex (2,6,7), true, (54623/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [62, 82, 91, 46, 93, 23, 22], ⟨areaIndex (1,6,7), true, (17773/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 85, 88, 90, 124, 43, 118], ⟨areaIndex (0,6,7), true, (50049/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [5, 1, 20, 86, 109, 9], ⟨areaIndex (2,5,7), true, (94391/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [6, 2, 21, 87, 102, 101, 8], ⟨areaIndex (3,4,7), true, (243269/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [7, 3, 22, 88, 99, 8], ⟨areaIndex (3,5,7), true, (110689/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [8, 4, 23, 89, 95, 21], ⟨areaIndex (4,5,7), true, (18971/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,5,7), true, (18971/200000)⟩, ⟨areaIndex (3,5,7), true, (110689/500000)⟩, ⟨areaIndex (3,4,7), true, (243269/1000000)⟩, ⟨areaIndex (2,5,7), true, (94391/500000)⟩, ⟨areaIndex (0,6,7), true, (50049/500000)⟩, ⟨areaIndex (1,6,7), true, (17773/125000)⟩, ⟨areaIndex (2,6,7), true, (54623/500000)⟩, ⟨areaIndex (2,1,7), true, (42673/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 34, [9, 14], ⟨areaIndex (0,5,1), false, (310269/500000)⟩⟩, ⟨.polynomial 35, [138, 5, 7], ⟨areaIndex (0,2,7), true, (37793/125000)⟩⟩, ⟨.polynomial 36, [131, 123, 25], ⟨areaIndex (0,4,8), true, (379553/1000000)⟩⟩, ⟨.polynomial 37, [129, 11, 93], ⟨areaIndex (0,5,1), true, (332329/1000000)⟩⟩, ⟨.polynomial 38, [21, 114, 103], ⟨areaIndex (2,3,1), true, (302151/1000000)⟩⟩, ⟨.polynomial 39, [24, 46, 96], ⟨areaIndex (2,4,9), true, (124857/250000)⟩⟩, ⟨.polynomial 40, [78, 13, 96], ⟨areaIndex (2,5,7), false, (76299/200000)⟩⟩, ⟨.polynomial 41, [10, 48, 95], ⟨areaIndex (2,5,9), true, (25607/62500)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,5,9), true, (25607/62500)⟩, ⟨areaIndex (2,5,7), false, (76299/200000)⟩, ⟨areaIndex (2,4,9), true, (124857/250000)⟩, ⟨areaIndex (2,3,1), true, (302151/1000000)⟩, ⟨areaIndex (0,5,1), true, (332329/1000000)⟩, ⟨areaIndex (0,4,8), true, (379553/1000000)⟩, ⟨areaIndex (0,2,7), true, (37793/125000)⟩, ⟨areaIndex (0,5,1), false, (310269/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [118, 14, 13], ⟨areaIndex (2,1,7), true, (34443/100000)⟩⟩, ⟨.polynomial 43, [119, 21, 58], ⟨areaIndex (2,1,8), true, (152187/500000)⟩⟩, ⟨.polynomial 44, [120, 117, 38], ⟨areaIndex (2,1,9), true, (33919/100000)⟩⟩, ⟨.polynomial 0, [13, 108, 102], ⟨areaIndex (3,4,9), true, (429269/1000000)⟩⟩, ⟨.polynomial 1, [13, 109, 100], ⟨areaIndex (3,5,9), true, (203689/500000)⟩⟩, ⟨.polynomial 45, [13, 106, 103], ⟨areaIndex (4,5,1), true, (56171/200000)⟩⟩, ⟨.polynomial 46, [38, 102, 35], ⟨areaIndex (5,6,9), true, (299979/1000000)⟩⟩, ⟨.polynomial 47, [130, 122, 9, 125, 86], ⟨areaIndex (2,4,6), true, (191819/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,4,6), true, (191819/1000000)⟩, ⟨areaIndex (5,6,9), true, (299979/1000000)⟩, ⟨areaIndex (4,5,1), true, (56171/200000)⟩, ⟨areaIndex (3,5,9), true, (203689/500000)⟩, ⟨areaIndex (3,4,9), true, (429269/1000000)⟩, ⟨areaIndex (2,1,9), true, (33919/100000)⟩, ⟨areaIndex (2,1,8), true, (152187/500000)⟩, ⟨areaIndex (2,1,7), true, (34443/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [129, 123, 8, 126, 87], ⟨areaIndex (2,5,6), true, (103419/500000)⟩⟩, ⟨.polynomial 7, [12, 119, 134, 121, 84], ⟨areaIndex (2,3,4), true, (140723/1000000)⟩⟩, ⟨.polynomial 8, [13, 75, 135, 119, 91], ⟨areaIndex (3,1,8), true, (136671/1000000)⟩⟩, ⟨.polynomial 48, [124, 0, 121, 120, 49], ⟨areaIndex (3,5,8), true, (59733/500000)⟩⟩, ⟨.polynomial 49, [121, 35, 0, 119, 40], ⟨areaIndex (3,1,8), true, (18413/125000)⟩⟩, ⟨.polynomial 10, [155, 7, 17, 126, 90], ⟨areaIndex (0,4,5), true, (289359/1000000)⟩⟩, ⟨.polynomial 50, [135, 46, 5, 112, 31], ⟨areaIndex (2,5,7), true, (95191/500000)⟩⟩, ⟨.polynomial 51, [9, 47, 45, 113, 32], ⟨areaIndex (4,5,7), true, (4763/50000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,5,7), true, (4763/50000)⟩, ⟨areaIndex (2,5,7), true, (95191/500000)⟩, ⟨areaIndex (0,4,5), true, (289359/1000000)⟩, ⟨areaIndex (3,1,8), true, (18413/125000)⟩, ⟨areaIndex (3,5,8), true, (59733/500000)⟩, ⟨areaIndex (3,1,8), true, (136671/1000000)⟩, ⟨areaIndex (2,3,4), true, (140723/1000000)⟩, ⟨areaIndex (2,5,6), true, (103419/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [19, 113, 13, 125, 96], ⟨areaIndex (3,1,9), true, (66801/200000)⟩⟩, ⟨.polynomial 52, [135, 10, 132, 54, 41], ⟨areaIndex (1,6,9), true, (160113/1000000)⟩⟩, ⟨.polynomial 53, [24, 116, 152, 17, 19], ⟨areaIndex (0,1,7), true, (157669/1000000)⟩⟩, ⟨.polynomial 14, [126, 152, 42, 23, 6, 75, 108], ⟨areaIndex (1,6,8), true, (59011/500000)⟩⟩, ⟨.polynomial 15, [133, 151, 14, 46, 129, 157, 58], ⟨areaIndex (0,5,6), true, (2947/20000)⟩⟩, ⟨.polynomial 54, [9, 166, 154, 46, 160, 12, 110], ⟨areaIndex (2,6,8), true, (21823/200000)⟩⟩, ⟨.polynomial 55, [122, 147, 5, 63, 18, 20, 60], ⟨areaIndex (2,8,9), true, (139769/500000)⟩⟩, ⟨.polynomial 19, [160, 0, 152, 25, 28, 138, 114], ⟨areaIndex (4,6,8), true, (106229/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,6,8), true, (106229/500000)⟩, ⟨areaIndex (2,8,9), true, (139769/500000)⟩, ⟨areaIndex (2,6,8), true, (21823/200000)⟩, ⟨areaIndex (0,5,6), true, (2947/20000)⟩, ⟨areaIndex (1,6,8), true, (59011/500000)⟩, ⟨areaIndex (0,1,7), true, (157669/1000000)⟩, ⟨areaIndex (1,6,9), true, (160113/1000000)⟩, ⟨areaIndex (3,1,9), true, (66801/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [133, 161, 28, 43, 63, 54, 113], ⟨areaIndex (4,1,6), true, (240651/1000000)⟩⟩, ⟨.polynomial 57, [138, 5, 19, 48, 134, 1, 63], ⟨areaIndex (5,6,8), true, (137877/500000)⟩⟩, ⟨.polynomial 21, [168, 121, 30, 131, 65, 122, 103], ⟨areaIndex (0,7,9), true, (14671/100000)⟩⟩, ⟨.polynomial 22, [155, 122, 148, 132, 30, 123, 104], ⟨areaIndex (2,7,9), true, (130433/1000000)⟩⟩, ⟨.polynomial 23, [173, 165, 20], ⟨areaIndex (0,2,4), true, (377819/1000000)⟩⟩, ⟨.polynomial 24, [166, 158, 5], ⟨areaIndex (0,4,8), true, (199229/500000)⟩⟩, ⟨.polynomial 25, [164, 11, 128], ⟨areaIndex (0,5,1), true, (343669/1000000)⟩⟩, ⟨.polynomial 58, [10, 160, 5], ⟨areaIndex (0,5,8), true, (64513/125000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,8), true, (64513/125000)⟩, ⟨areaIndex (0,5,1), true, (343669/1000000)⟩, ⟨areaIndex (0,4,8), true, (199229/500000)⟩, ⟨areaIndex (0,2,4), true, (377819/1000000)⟩, ⟨areaIndex (2,7,9), true, (130433/1000000)⟩, ⟨areaIndex (0,7,9), true, (14671/100000)⟩, ⟨areaIndex (5,6,8), true, (137877/500000)⟩, ⟨areaIndex (4,1,6), true, (240651/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 59, [24, 150, 7], ⟨areaIndex (2,4,1), true, (52547/100000)⟩⟩, ⟨.polynomial 60, [60, 5, 132], ⟨areaIndex (2,4,9), true, (501931/1000000)⟩⟩, ⟨.polynomial 26, [19, 6, 130], ⟨areaIndex (2,5,9), true, (82763/200000)⟩⟩, ⟨.polynomial 27, [153, 13, 15], ⟨areaIndex (2,1,8), true, (320137/1000000)⟩⟩, ⟨.polynomial 28, [154, 151, 18], ⟨areaIndex (2,1,9), true, (346113/1000000)⟩⟩, ⟨.polynomial 61, [21, 138, 135], ⟨areaIndex (4,5,1), true, (14063/50000)⟩⟩, ⟨.polynomial 30, [8, 132], ⟨areaIndex (2,4,8), true, (153531/1000000)⟩⟩, ⟨.polynomial 32, [8], ⟨areaIndex (0,3,1), true, (343669/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,1), true, (343669/1000000)⟩, ⟨areaIndex (2,4,8), true, (153531/1000000)⟩, ⟨areaIndex (4,5,1), true, (14063/50000)⟩, ⟨areaIndex (2,1,9), true, (346113/1000000)⟩, ⟨areaIndex (2,1,8), true, (320137/1000000)⟩, ⟨areaIndex (2,5,9), true, (82763/200000)⟩, ⟨areaIndex (2,4,9), true, (501931/1000000)⟩, ⟨areaIndex (2,4,1), true, (52547/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [2], ⟨areaIndex (3,4,1), false, (35937/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [135, 33, 178, 186, 10, 162, 3], ⟨areaIndex (5,1,6), true, (361339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [136, 34, 179, 187, 23, 41, 143], ⟨areaIndex (1,6,7), true, (18739/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [133, 62, 180, 69, 177, 52, 27], ⟨areaIndex (5,6,7), true, (21863/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [133, 62, 23, 70, 4, 13], ⟨areaIndex (0,1,6), true, (48087/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [134, 63, 24, 71, 15, 155, 147], ⟨areaIndex (4,6,8), true, (213873/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [134, 153, 1, 72, 32, 159, 8], ⟨areaIndex (4,5,6), true, (7283/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [135, 154, 2, 73, 20, 152, 142], ⟨areaIndex (6,7,9), true, (100773/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (6,7,9), true, (100773/1000000)⟩, ⟨areaIndex (4,5,6), true, (7283/40000)⟩, ⟨areaIndex (4,6,8), true, (213873/1000000)⟩, ⟨areaIndex (0,1,6), true, (48087/500000)⟩, ⟨areaIndex (5,6,7), true, (21863/200000)⟩, ⟨areaIndex (1,6,7), true, (18739/125000)⟩, ⟨areaIndex (5,1,6), true, (361339/1000000)⟩, ⟨areaIndex (3,4,1), false, (35937/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [134, 2, 177, 185, 137, 161, 36], ⟨areaIndex (3,5,6), false, (116619/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [56, 147, 30, 183, 20, 173, 16], ⟨areaIndex (2,4,7), true, (28451/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [134, 24, 179, 29, 192, 189], ⟨areaIndex (0,3,6), true, (19107/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [134, 31, 180, 6, 198, 54, 176], ⟨areaIndex (2,3,6), true, (119033/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [132, 10, 170, 43, 132], ⟨areaIndex (2,5,6), false, (18077/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [133, 11, 171, 44, 178, 41, 40], ⟨areaIndex (3,6,8), true, (109783/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, true⟩, [134, 12, 172, 45, 17, 151], ⟨areaIndex (1,6,9), true, (10243/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [134, 0, 170, 173, 22, 21], ⟨areaIndex (2,4,6), true, (192537/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,4,6), true, (192537/1000000)⟩, ⟨areaIndex (1,6,9), true, (10243/62500)⟩, ⟨areaIndex (3,6,8), true, (109783/1000000)⟩, ⟨areaIndex (2,5,6), false, (18077/50000)⟩, ⟨areaIndex (2,3,6), true, (119033/1000000)⟩, ⟨areaIndex (0,3,6), true, (19107/200000)⟩, ⟨areaIndex (2,4,7), true, (28451/100000)⟩, ⟨areaIndex (3,5,6), false, (116619/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [135, 1, 171, 174, 177, 21], ⟨areaIndex (2,5,6), true, (207607/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [136, 2, 172, 175, 21, 34], ⟨areaIndex (2,6,8), true, (5619/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [137, 3, 173, 176, 48, 170, 54], ⟨areaIndex (3,4,6), true, (264571/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [138, 4, 174, 177, 187, 168, 54], ⟨areaIndex (3,5,6), true, (342747/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [136, 156, 165, 69, 63, 181, 23], ⟨areaIndex (2,1,7), true, (9123/25000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [137, 157, 166, 70, 9, 4, 176], ⟨areaIndex (2,6,7), true, (5539/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [134, 160, 163, 46, 199, 41, 17], ⟨areaIndex (0,6,7), true, (13/125)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [80, 20, 19, 161, 184, 6], ⟨areaIndex (2,5,7), true, (193181/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,5,7), true, (193181/1000000)⟩, ⟨areaIndex (0,6,7), true, (13/125)⟩, ⟨areaIndex (2,6,7), true, (5539/50000)⟩, ⟨areaIndex (2,1,7), true, (9123/25000)⟩, ⟨areaIndex (3,5,6), true, (342747/1000000)⟩, ⟨areaIndex (3,4,6), true, (264571/1000000)⟩, ⟨areaIndex (2,6,8), true, (5619/50000)⟩, ⟨areaIndex (2,5,6), true, (207607/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [81, 21, 20, 162, 177, 176, 5], ⟨areaIndex (3,4,7), true, (123121/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [82, 22, 21, 163, 174, 5], ⟨areaIndex (3,5,7), true, (224587/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [83, 23, 22, 164, 28, 19], ⟨areaIndex (4,5,7), true, (96779/1000000)⟩⟩, ⟨.polynomial 35, [212, 4, 5], ⟨areaIndex (0,2,7), true, (15389/50000)⟩⟩, ⟨.polynomial 36, [205, 197, 22], ⟨areaIndex (0,4,8), true, (399873/1000000)⟩⟩, ⟨.polynomial 38, [17, 187, 176], ⟨areaIndex (2,3,1), true, (305033/1000000)⟩⟩, ⟨.polynomial 62, [14, 188, 45], ⟨areaIndex (2,4,1), true, (131547/250000)⟩⟩, ⟨.polynomial 39, [21, 43, 170], ⟨areaIndex (2,4,9), true, (507943/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,4,9), true, (507943/1000000)⟩, ⟨areaIndex (2,4,1), true, (131547/250000)⟩, ⟨areaIndex (2,3,1), true, (305033/1000000)⟩, ⟨areaIndex (0,4,8), true, (399873/1000000)⟩, ⟨areaIndex (0,2,7), true, (15389/50000)⟩, ⟨areaIndex (4,5,7), true, (96779/1000000)⟩, ⟨areaIndex (3,5,7), true, (224587/1000000)⟩, ⟨areaIndex (3,4,7), true, (123121/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 40, [152, 11, 170], ⟨areaIndex (2,5,7), false, (357959/1000000)⟩⟩, ⟨.polynomial 41, [9, 45, 169], ⟨areaIndex (2,5,9), true, (208307/500000)⟩⟩, ⟨.polynomial 43, [192, 16, 54], ⟨areaIndex (2,1,8), true, (161701/500000)⟩⟩, ⟨.polynomial 44, [193, 190, 20], ⟨areaIndex (2,1,9), true, (5467/15625)⟩⟩, ⟨.polynomial 0, [11, 181, 175], ⟨areaIndex (3,4,9), true, (216121/500000)⟩⟩, ⟨.polynomial 1, [11, 182, 173], ⟨areaIndex (3,5,9), true, (410587/1000000)⟩⟩, ⟨.polynomial 45, [11, 179, 176], ⟨areaIndex (4,5,1), true, (282779/1000000)⟩⟩, ⟨.polynomial 46, [35, 175, 31], ⟨areaIndex (5,6,9), true, (18943/62500)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (5,6,9), true, (18943/62500)⟩, ⟨areaIndex (4,5,1), true, (282779/1000000)⟩, ⟨areaIndex (3,5,9), true, (410587/1000000)⟩, ⟨areaIndex (3,4,9), true, (216121/500000)⟩, ⟨areaIndex (2,1,9), true, (5467/15625)⟩, ⟨areaIndex (2,1,8), true, (161701/500000)⟩, ⟨areaIndex (2,5,9), true, (208307/500000)⟩, ⟨areaIndex (2,5,7), false, (357959/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 63, [40, 59, 29, 49, 169], ⟨areaIndex (0,1,6), true, (97051/1000000)⟩⟩, ⟨.polynomial 47, [10, 196, 9, 199, 160], ⟨areaIndex (2,4,6), true, (96899/500000)⟩⟩, ⟨.polynomial 4, [203, 197, 8, 200, 161], ⟨areaIndex (2,5,6), true, (208131/1000000)⟩⟩, ⟨.polynomial 5, [201, 60, 8, 198, 162], ⟨areaIndex (2,6,8), true, (3531/31250)⟩⟩, ⟨.polynomial 7, [14, 194, 209, 196, 159], ⟨areaIndex (2,3,4), true, (141221/1000000)⟩⟩, ⟨.polynomial 48, [198, 72, 195, 194, 44], ⟨areaIndex (3,5,8), true, (121911/1000000)⟩⟩, ⟨.polynomial 49, [195, 32, 0, 193, 37], ⟨areaIndex (3,1,8), true, (155109/1000000)⟩⟩, ⟨.polynomial 10, [229, 8, 56, 200, 164], ⟨areaIndex (0,4,5), true, (18301/62500)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,4,5), true, (18301/62500)⟩, ⟨areaIndex (3,1,8), true, (155109/1000000)⟩, ⟨areaIndex (3,5,8), true, (121911/1000000)⟩, ⟨areaIndex (2,3,4), true, (141221/1000000)⟩, ⟨areaIndex (2,6,8), true, (3531/31250)⟩, ⟨areaIndex (2,5,6), true, (208131/1000000)⟩, ⟨areaIndex (2,4,6), true, (96899/500000)⟩, ⟨areaIndex (0,1,6), true, (97051/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 50, [209, 44, 5, 186, 105], ⟨areaIndex (2,5,7), true, (604/3125)⟩⟩, ⟨.polynomial 51, [10, 45, 42, 187, 106], ⟨areaIndex (4,5,7), true, (24279/250000)⟩⟩, ⟨.polynomial 12, [20, 187, 14, 199, 170], ⟨areaIndex (3,1,9), true, (171891/500000)⟩⟩, ⟨.polynomial 52, [209, 11, 206, 49, 38], ⟨areaIndex (1,6,9), true, (5341/31250)⟩⟩, ⟨.polynomial 53, [24, 190, 226, 31, 19], ⟨areaIndex (0,1,7), true, (174771/1000000)⟩⟩, ⟨.polynomial 14, [200, 61, 39, 62, 6, 72, 182], ⟨areaIndex (1,6,8), true, (63123/500000)⟩⟩, ⟨.polynomial 15, [207, 13, 15, 43, 203, 231, 53], ⟨areaIndex (0,5,6), true, (37429/250000)⟩⟩, ⟨.polynomial 55, [195, 220, 4, 56, 18, 20, 54], ⟨areaIndex (2,8,9), true, (152013/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,8,9), true, (152013/500000)⟩, ⟨areaIndex (0,5,6), true, (37429/250000)⟩, ⟨areaIndex (1,6,8), true, (63123/500000)⟩, ⟨areaIndex (0,1,7), true, (174771/1000000)⟩, ⟨areaIndex (1,6,9), true, (5341/31250)⟩, ⟨areaIndex (3,1,9), true, (171891/500000)⟩, ⟨areaIndex (4,5,7), true, (24279/250000)⟩, ⟨areaIndex (2,5,7), true, (604/3125)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 19, [233, 0, 225, 24, 27, 211, 187], ⟨areaIndex (4,6,8), true, (222237/1000000)⟩⟩, ⟨.polynomial 56, [206, 234, 66, 38, 57, 50, 186], ⟨areaIndex (4,1,6), true, (256383/1000000)⟩⟩, ⟨.polynomial 57, [211, 4, 19, 44, 207, 1, 57], ⟨areaIndex (5,6,8), true, (29057/100000)⟩⟩, ⟨.polynomial 21, [241, 194, 68, 204, 59, 195, 176], ⟨areaIndex (0,7,9), true, (30447/200000)⟩⟩, ⟨.polynomial 22, [228, 195, 221, 205, 30, 196, 177], ⟨areaIndex (2,7,9), true, (26149/200000)⟩⟩, ⟨.polynomial 23, [246, 238, 19], ⟨areaIndex (0,2,4), true, (189899/500000)⟩⟩, ⟨.polynomial 24, [239, 231, 5], ⟨areaIndex (0,4,8), true, (408237/1000000)⟩⟩, ⟨.polynomial 25, [237, 10, 201], ⟨areaIndex (0,5,1), true, (360771/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,5,1), true, (360771/1000000)⟩, ⟨areaIndex (0,4,8), true, (408237/1000000)⟩, ⟨areaIndex (0,2,4), true, (189899/500000)⟩, ⟨areaIndex (2,7,9), true, (26149/200000)⟩, ⟨areaIndex (0,7,9), true, (30447/200000)⟩, ⟨areaIndex (5,6,8), true, (29057/100000)⟩, ⟨areaIndex (4,1,6), true, (256383/1000000)⟩, ⟨areaIndex (4,6,8), true, (222237/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 58, [9, 233, 5], ⟨areaIndex (0,5,8), true, (266643/500000)⟩⟩, ⟨.polynomial 64, [239, 5, 201], ⟨areaIndex (0,5,9), true, (67647/200000)⟩⟩, ⟨.polynomial 59, [24, 224, 8], ⟨areaIndex (2,4,1), true, (543181/1000000)⟩⟩, ⟨.polynomial 60, [57, 6, 206], ⟨areaIndex (2,4,9), true, (101651/200000)⟩⟩, ⟨.polynomial 26, [19, 7, 204], ⟨areaIndex (2,5,9), true, (16681/40000)⟩⟩, ⟨.polynomial 27, [227, 25, 15], ⟨areaIndex (2,1,8), true, (166119/500000)⟩⟩, ⟨.polynomial 28, [228, 225, 18], ⟨areaIndex (2,1,9), true, (22307/62500)⟩⟩, ⟨.polynomial 61, [21, 212, 209], ⟨areaIndex (4,5,1), true, (70779/250000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,5,1), true, (70779/250000)⟩, ⟨areaIndex (2,1,9), true, (22307/62500)⟩, ⟨areaIndex (2,1,8), true, (166119/500000)⟩, ⟨areaIndex (2,5,9), true, (16681/40000)⟩, ⟨areaIndex (2,4,9), true, (101651/200000)⟩, ⟨areaIndex (2,4,1), true, (543181/1000000)⟩, ⟨areaIndex (0,5,9), true, (67647/200000)⟩, ⟨areaIndex (0,5,8), true, (266643/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 30, [9, 206], ⟨areaIndex (2,4,8), true, (157299/1000000)⟩⟩, ⟨.polynomial 32, [9], ⟨areaIndex (0,3,1), true, (360771/1000000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (3,4,1), false, (179221/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [209, 33, 252, 260, 11, 236, 3], ⟨areaIndex (5,1,6), true, (45977/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [210, 34, 253, 261, 23, 55, 217], ⟨areaIndex (1,6,7), true, (9901/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [207, 58, 254, 66, 251, 51, 27], ⟨areaIndex (5,6,7), true, (2749/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [207, 58, 23, 67, 4, 14], ⟨areaIndex (0,1,6), true, (102873/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [207, 226, 0, 68, 31, 232, 7], ⟨areaIndex (4,5,6), true, (91667/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,5,6), true, (91667/500000)⟩, ⟨areaIndex (0,1,6), true, (102873/1000000)⟩, ⟨areaIndex (5,6,7), true, (2749/25000)⟩, ⟨areaIndex (1,6,7), true, (9901/62500)⟩, ⟨areaIndex (5,1,6), true, (45977/125000)⟩, ⟨areaIndex (3,4,1), false, (179221/250000)⟩, ⟨areaIndex (0,3,1), true, (360771/1000000)⟩, ⟨areaIndex (2,4,8), true, (157299/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [206, 23, 249, 257, 209, 233, 34], ⟨areaIndex (3,5,6), false, (582753/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [128, 219, 28, 255, 19, 245, 14], ⟨areaIndex (2,4,7), true, (287461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [206, 23, 251, 27, 264, 261], ⟨areaIndex (0,3,6), true, (95837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [206, 29, 252, 4, 270, 53, 248], ⟨areaIndex (2,3,6), true, (3731/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [204, 8, 242, 41, 249, 38, 37], ⟨areaIndex (3,6,8), true, (112139/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, true⟩, [205, 9, 243, 42, 14, 222], ⟨areaIndex (1,6,9), true, (10719/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [205, 0, 241, 244, 19, 18], ⟨areaIndex (2,4,6), true, (197041/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [206, 1, 242, 245, 248, 18], ⟨areaIndex (2,5,6), true, (13013/62500)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,5,6), true, (13013/62500)⟩, ⟨areaIndex (2,4,6), true, (197041/1000000)⟩, ⟨areaIndex (1,6,9), true, (10719/62500)⟩, ⟨areaIndex (3,6,8), true, (112139/1000000)⟩, ⟨areaIndex (2,3,6), true, (3731/31250)⟩, ⟨areaIndex (0,3,6), true, (95837/1000000)⟩, ⟨areaIndex (2,4,7), true, (287461/1000000)⟩, ⟨areaIndex (3,5,6), false, (582753/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [207, 2, 243, 246, 18, 32], ⟨areaIndex (2,6,8), true, (119237/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [208, 3, 244, 247, 44, 241, 52], ⟨areaIndex (3,4,6), true, (265439/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [209, 4, 245, 248, 258, 239, 52], ⟨areaIndex (3,5,6), true, (343349/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [207, 227, 236, 65, 61, 252, 20], ⟨areaIndex (2,1,7), true, (370047/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [208, 228, 237, 66, 8, 4, 247], ⟨areaIndex (2,6,7), true, (110901/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [205, 231, 234, 43, 270, 38, 14], ⟨areaIndex (0,6,7), true, (529/5000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [151, 17, 16, 232, 255, 6], ⟨areaIndex (2,5,7), true, (48551/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [152, 18, 17, 233, 248, 247, 5], ⟨areaIndex (3,4,7), true, (123447/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,4,7), true, (123447/500000)⟩, ⟨areaIndex (2,5,7), true, (48551/250000)⟩, ⟨areaIndex (0,6,7), true, (529/5000)⟩, ⟨areaIndex (2,6,7), true, (110901/1000000)⟩, ⟨areaIndex (2,1,7), true, (370047/1000000)⟩, ⟨areaIndex (3,5,6), true, (343349/1000000)⟩, ⟨areaIndex (3,4,6), true, (265439/1000000)⟩, ⟨areaIndex (2,6,8), true, (119237/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [153, 19, 18, 234, 245, 5], ⟨areaIndex (3,5,7), true, (56411/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [154, 20, 19, 235, 25, 17], ⟨areaIndex (4,5,7), true, (97799/1000000)⟩⟩, ⟨.polynomial 35, [283, 4, 5], ⟨areaIndex (0,2,7), true, (309701/1000000)⟩⟩, ⟨.polynomial 38, [15, 257, 246], ⟨areaIndex (2,3,1), true, (19087/62500)⟩⟩, ⟨.polynomial 62, [13, 258, 42], ⟨areaIndex (2,4,1), true, (68303/125000)⟩⟩, ⟨.polynomial 39, [19, 40, 240], ⟨areaIndex (2,4,9), true, (255603/500000)⟩⟩, ⟨.polynomial 40, [222, 10, 240], ⟨areaIndex (2,5,7), false, (5513/15625)⟩⟩, ⟨.polynomial 41, [8, 42, 239], ⟨areaIndex (2,5,9), true, (417949/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,5,9), true, (417949/1000000)⟩, ⟨areaIndex (2,5,7), false, (5513/15625)⟩, ⟨areaIndex (2,4,9), true, (255603/500000)⟩, ⟨areaIndex (2,4,1), true, (68303/125000)⟩, ⟨areaIndex (2,3,1), true, (19087/62500)⟩, ⟨areaIndex (0,2,7), true, (309701/1000000)⟩, ⟨areaIndex (4,5,7), true, (97799/1000000)⟩, ⟨areaIndex (3,5,7), true, (56411/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 43, [262, 15, 50], ⟨areaIndex (2,1,8), true, (338483/1000000)⟩⟩, ⟨.polynomial 44, [263, 260, 19], ⟨areaIndex (2,1,9), true, (5586/15625)⟩⟩, ⟨.polynomial 0, [10, 251, 245], ⟨areaIndex (3,4,9), true, (216447/500000)⟩⟩, ⟨.polynomial 1, [10, 252, 243], ⟨areaIndex (3,5,9), true, (102911/250000)⟩⟩, ⟨.polynomial 45, [10, 249, 246], ⟨areaIndex (4,5,1), true, (283799/1000000)⟩⟩, ⟨.polynomial 63, [35, 54, 26, 45, 238], ⟨areaIndex (0,1,6), true, (102999/1000000)⟩⟩, ⟨.polynomial 47, [9, 265, 8, 268, 229], ⟨areaIndex (2,4,6), true, (99101/500000)⟩⟩, ⟨.polynomial 4, [272, 266, 7, 269, 230], ⟨areaIndex (2,5,6), true, (104191/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,5,6), true, (104191/500000)⟩, ⟨areaIndex (2,4,6), true, (99101/500000)⟩, ⟨areaIndex (0,1,6), true, (102999/1000000)⟩, ⟨areaIndex (4,5,1), true, (283799/1000000)⟩, ⟨areaIndex (3,5,9), true, (102911/250000)⟩, ⟨areaIndex (3,4,9), true, (216447/500000)⟩, ⟨areaIndex (2,1,9), true, (5586/15625)⟩, ⟨areaIndex (2,1,8), true, (338483/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 5, [270, 56, 7, 267, 231], ⟨areaIndex (2,6,8), true, (120407/1000000)⟩⟩, ⟨.polynomial 7, [13, 263, 278, 265, 228], ⟨areaIndex (2,3,4), true, (141283/1000000)⟩⟩, ⟨.polynomial 48, [267, 67, 264, 263, 39], ⟨areaIndex (3,5,8), true, (99/800)⟩⟩, ⟨.polynomial 65, [265, 64, 8, 68, 40], ⟨areaIndex (3,8,9), true, (138261/1000000)⟩⟩, ⟨.polynomial 49, [265, 31, 1, 263, 35], ⟨areaIndex (3,1,8), true, (79203/500000)⟩⟩, ⟨.polynomial 10, [299, 8, 53, 270, 234], ⟨areaIndex (0,4,5), true, (74113/250000)⟩⟩, ⟨.polynomial 50, [279, 40, 6, 256, 175], ⟨areaIndex (2,5,7), true, (48559/250000)⟩⟩, ⟨.polynomial 51, [10, 41, 39, 257, 176], ⟨areaIndex (4,5,7), true, (3061/31250)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,5,7), true, (3061/31250)⟩, ⟨areaIndex (2,5,7), true, (48559/250000)⟩, ⟨areaIndex (0,4,5), true, (74113/250000)⟩, ⟨areaIndex (3,1,8), true, (79203/500000)⟩, ⟨areaIndex (3,8,9), true, (138261/1000000)⟩, ⟨areaIndex (3,5,8), true, (99/800)⟩, ⟨areaIndex (2,3,4), true, (141283/1000000)⟩, ⟨areaIndex (2,6,8), true, (120407/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 12, [20, 257, 14, 269, 240], ⟨areaIndex (3,1,9), true, (350549/1000000)⟩⟩, ⟨.polynomial 53, [22, 259, 295, 29, 18], ⟨areaIndex (0,1,7), true, (179169/1000000)⟩⟩, ⟨.polynomial 13, [280, 56, 277, 58, 16, 67, 255], ⟨areaIndex (1,6,9), true, (176607/1000000)⟩⟩, ⟨.polynomial 14, [270, 58, 38, 59, 6, 68, 252], ⟨areaIndex (1,6,8), true, (5291/40000)⟩⟩, ⟨.polynomial 15, [277, 14, 15, 41, 273, 301, 49], ⟨areaIndex (0,5,6), true, (947/6250)⟩⟩, ⟨.polynomial 55, [265, 290, 4, 52, 18, 20, 50], ⟨areaIndex (2,8,9), true, (158753/500000)⟩⟩, ⟨.polynomial 19, [303, 0, 295, 24, 63, 281, 257], ⟨areaIndex (4,6,8), true, (226841/1000000)⟩⟩, ⟨.polynomial 56, [276, 304, 63, 37, 53, 47, 256], ⟨areaIndex (4,1,6), true, (66539/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,1,6), true, (66539/250000)⟩, ⟨areaIndex (4,6,8), true, (226841/1000000)⟩, ⟨areaIndex (2,8,9), true, (158753/500000)⟩, ⟨areaIndex (0,5,6), true, (947/6250)⟩, ⟨areaIndex (1,6,8), true, (5291/40000)⟩, ⟨areaIndex (1,6,9), true, (176607/1000000)⟩, ⟨areaIndex (0,1,7), true, (179169/1000000)⟩, ⟨areaIndex (3,1,9), true, (350549/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 57, [281, 4, 19, 43, 277, 1, 53], ⟨areaIndex (5,6,8), true, (59643/200000)⟩⟩, ⟨.polynomial 21, [311, 264, 65, 274, 55, 265, 246], ⟨areaIndex (0,7,9), true, (155933/1000000)⟩⟩, ⟨.polynomial 22, [298, 265, 291, 275, 30, 266, 247], ⟨areaIndex (2,7,9), true, (4087/31250)⟩⟩, ⟨.polynomial 23, [316, 308, 20], ⟨areaIndex (0,2,4), true, (192101/500000)⟩⟩, ⟨.polynomial 24, [309, 301, 5], ⟨areaIndex (0,4,8), true, (412841/1000000)⟩⟩, ⟨.polynomial 25, [307, 11, 271], ⟨areaIndex (0,5,1), true, (365169/1000000)⟩⟩, ⟨.polynomial 58, [9, 303, 5], ⟨areaIndex (0,5,8), true, (108547/200000)⟩⟩, ⟨.polynomial 64, [309, 5, 271], ⟨areaIndex (0,5,9), true, (341933/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,5,9), true, (341933/1000000)⟩, ⟨areaIndex (0,5,8), true, (108547/200000)⟩, ⟨areaIndex (0,5,1), true, (365169/1000000)⟩, ⟨areaIndex (0,4,8), true, (412841/1000000)⟩, ⟨areaIndex (0,2,4), true, (192101/500000)⟩, ⟨areaIndex (2,7,9), true, (4087/31250)⟩, ⟨areaIndex (0,7,9), true, (155933/1000000)⟩, ⟨areaIndex (5,6,8), true, (59643/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 59, [25, 294, 8], ⟨areaIndex (2,4,1), true, (278679/500000)⟩⟩, ⟨.polynomial 60, [55, 6, 276], ⟨areaIndex (2,4,9), true, (102249/200000)⟩⟩, ⟨.polynomial 26, [19, 7, 274], ⟨areaIndex (2,5,9), true, (20901/50000)⟩⟩, ⟨.polynomial 27, [297, 26, 15], ⟨areaIndex (2,1,8), true, (172841/500000)⟩⟩, ⟨.polynomial 28, [298, 295, 17], ⟨areaIndex (2,1,9), true, (362607/1000000)⟩⟩, ⟨.polynomial 61, [21, 282, 279], ⟨areaIndex (4,5,1), true, (17747/62500)⟩⟩, ⟨.polynomial 30, [9, 276], ⟨areaIndex (2,4,8), true, (159073/1000000)⟩⟩, ⟨.polynomial 32, [9], ⟨areaIndex (0,3,1), true, (365169/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,3,1), true, (365169/1000000)⟩, ⟨areaIndex (2,4,8), true, (159073/1000000)⟩, ⟨areaIndex (4,5,1), true, (17747/62500)⟩, ⟨areaIndex (2,1,9), true, (362607/1000000)⟩, ⟨areaIndex (2,1,8), true, (172841/500000)⟩, ⟨areaIndex (2,5,9), true, (20901/50000)⟩, ⟨areaIndex (2,4,9), true, (102249/200000)⟩, ⟨areaIndex (2,4,1), true, (278679/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 33, [2], ⟨areaIndex (3,4,1), false, (44753/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [279, 34, 322, 330, 23, 53, 286], ⟨areaIndex (1,6,7), true, (161133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [276, 56, 323, 63, 320, 49, 26], ⟨areaIndex (5,6,7), true, (55101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [276, 56, 22, 64, 3, 13], ⟨areaIndex (0,1,6), true, (105021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [276, 295, 0, 65, 30, 301, 6], ⟨areaIndex (4,5,6), true, (46013/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [275, 22, 318, 326, 278, 302, 34], ⟨areaIndex (3,5,6), false, (116499/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [197, 288, 28, 324, 18, 314, 13], ⟨areaIndex (2,4,7), true, (58049/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [275, 22, 320, 26, 333, 330], ⟨areaIndex (0,3,6), true, (24017/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,3,6), true, (24017/250000)⟩, ⟨areaIndex (2,4,7), true, (58049/200000)⟩, ⟨areaIndex (3,5,6), false, (116499/200000)⟩, ⟨areaIndex (4,5,6), true, (46013/250000)⟩, ⟨areaIndex (0,1,6), true, (105021/1000000)⟩, ⟨areaIndex (5,6,7), true, (55101/500000)⟩, ⟨areaIndex (1,6,7), true, (161133/1000000)⟩, ⟨areaIndex (3,4,1), false, (44753/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [275, 28, 321, 4, 339, 52, 317], ⟨areaIndex (2,3,6), true, (29859/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [272, 30, 308, 311, 16, 15], ⟨areaIndex (2,4,6), true, (100129/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [273, 31, 309, 312, 315, 15], ⟨areaIndex (2,5,6), true, (41679/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [274, 32, 310, 313, 15, 29], ⟨areaIndex (2,6,8), true, (124283/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [275, 33, 311, 314, 42, 308, 49], ⟨areaIndex (3,4,6), true, (166/625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [276, 34, 312, 315, 325, 306, 49], ⟨areaIndex (3,5,6), true, (343547/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [277, 35, 313, 316, 323, 41, 42], ⟨areaIndex (3,6,8), true, (113739/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [275, 295, 304, 62, 59, 320, 18], ⟨areaIndex (2,1,7), true, (372071/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,1,7), true, (372071/1000000)⟩, ⟨areaIndex (3,6,8), true, (113739/1000000)⟩, ⟨areaIndex (3,5,6), true, (343547/1000000)⟩, ⟨areaIndex (3,4,6), true, (166/625)⟩, ⟨areaIndex (2,6,8), true, (124283/1000000)⟩, ⟨areaIndex (2,5,6), true, (41679/200000)⟩, ⟨areaIndex (2,4,6), true, (100129/500000)⟩, ⟨areaIndex (2,3,6), true, (29859/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [276, 296, 305, 63, 7, 5, 315], ⟨areaIndex (2,6,7), true, (11093/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [273, 299, 302, 41, 338, 36, 13], ⟨areaIndex (0,6,7), true, (53297/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [219, 16, 15, 300, 323, 7], ⟨areaIndex (2,5,7), true, (9729/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [220, 17, 16, 301, 316, 315, 6], ⟨areaIndex (3,4,7), true, (61777/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [221, 18, 17, 302, 313, 6], ⟨areaIndex (3,5,7), true, (45207/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [222, 19, 18, 303, 23, 16], ⟨areaIndex (4,5,7), true, (98261/1000000)⟩⟩, ⟨.polynomial 35, [351, 4, 5], ⟨areaIndex (0,2,7), true, (77631/250000)⟩⟩, ⟨.polynomial 38, [14, 325, 314], ⟨areaIndex (2,3,1), true, (76359/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,3,1), true, (76359/250000)⟩, ⟨areaIndex (0,2,7), true, (77631/250000)⟩, ⟨areaIndex (4,5,7), true, (98261/1000000)⟩, ⟨areaIndex (3,5,7), true, (45207/200000)⟩, ⟨areaIndex (3,4,7), true, (61777/250000)⟩, ⟨areaIndex (2,5,7), true, (9729/50000)⟩, ⟨areaIndex (0,6,7), true, (53297/500000)⟩, ⟨areaIndex (2,6,7), true, (11093/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 62, [14, 326, 40], ⟨areaIndex (2,4,1), true, (279707/500000)⟩⟩, ⟨.polynomial 39, [18, 38, 308], ⟨areaIndex (2,4,9), true, (514029/1000000)⟩⟩, ⟨.polynomial 40, [290, 10, 308], ⟨areaIndex (2,5,7), false, (43851/125000)⟩⟩, ⟨.polynomial 41, [8, 40, 307], ⟨areaIndex (2,5,9), true, (104591/250000)⟩⟩, ⟨.polynomial 43, [330, 16, 48], ⟨areaIndex (2,1,8), true, (174779/500000)⟩⟩, ⟨.polynomial 0, [9, 318, 312], ⟨areaIndex (3,4,9), true, (108277/250000)⟩⟩, ⟨.polynomial 1, [9, 319, 310], ⟨areaIndex (3,5,9), true, (82407/200000)⟩⟩, ⟨.polynomial 45, [9, 316, 313], ⟨areaIndex (4,5,1), true, (284261/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,5,1), true, (284261/1000000)⟩, ⟨areaIndex (3,5,9), true, (82407/200000)⟩, ⟨areaIndex (3,4,9), true, (108277/250000)⟩, ⟨areaIndex (2,1,8), true, (174779/500000)⟩, ⟨areaIndex (2,5,9), true, (104591/250000)⟩, ⟨areaIndex (2,5,7), false, (43851/125000)⟩, ⟨areaIndex (2,4,9), true, (514029/1000000)⟩, ⟨areaIndex (2,4,1), true, (279707/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 63, [32, 51, 24, 42, 305], ⟨areaIndex (0,1,6), true, (105119/1000000)⟩⟩, ⟨.polynomial 47, [8, 332, 7, 335, 296], ⟨areaIndex (2,4,6), true, (100583/500000)⟩⟩, ⟨.polynomial 4, [339, 333, 6, 336, 297], ⟨areaIndex (2,5,6), true, (208459/1000000)⟩⟩, ⟨.polynomial 5, [337, 53, 6, 334, 298], ⟨areaIndex (2,6,8), true, (125009/1000000)⟩⟩, ⟨.polynomial 7, [12, 330, 345, 332, 295], ⟨areaIndex (2,3,4), true, (141291/1000000)⟩⟩, ⟨.polynomial 48, [334, 64, 331, 330, 36], ⟨areaIndex (3,5,8), true, (124539/1000000)⟩⟩, ⟨.polynomial 65, [332, 61, 8, 65, 37], ⟨areaIndex (3,8,9), true, (70671/500000)⟩⟩, ⟨.polynomial 49, [332, 24, 1, 330, 33], ⟨areaIndex (3,1,8), true, (80291/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,1,8), true, (80291/500000)⟩, ⟨areaIndex (3,8,9), true, (70671/500000)⟩, ⟨areaIndex (3,5,8), true, (124539/1000000)⟩, ⟨areaIndex (2,3,4), true, (141291/1000000)⟩, ⟨areaIndex (2,6,8), true, (125009/1000000)⟩, ⟨areaIndex (2,5,6), true, (208459/1000000)⟩, ⟨areaIndex (2,4,6), true, (100583/500000)⟩, ⟨areaIndex (0,1,6), true, (105119/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 10, [366, 8, 50, 337, 301], ⟨areaIndex (0,4,5), true, (59511/200000)⟩⟩, ⟨.polynomial 50, [346, 38, 6, 323, 242], ⟨areaIndex (2,5,7), true, (6081/31250)⟩⟩, ⟨.polynomial 51, [10, 39, 37, 324, 243], ⟨areaIndex (4,5,7), true, (9833/100000)⟩⟩, ⟨.polynomial 12, [19, 324, 46, 336, 307], ⟨areaIndex (3,1,9), true, (355061/1000000)⟩⟩, ⟨.polynomial 53, [21, 326, 362, 28, 17], ⟨areaIndex (0,1,7), true, (180957/1000000)⟩⟩, ⟨.polynomial 13, [347, 53, 344, 55, 48, 64, 322], ⟨areaIndex (1,6,9), true, (89921/500000)⟩⟩, ⟨.polynomial 14, [337, 55, 31, 56, 6, 65, 319], ⟨areaIndex (1,6,8), true, (27053/200000)⟩⟩, ⟨.polynomial 15, [344, 14, 15, 39, 340, 368, 46], ⟨areaIndex (0,5,6), true, (19033/125000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,5,6), true, (19033/125000)⟩, ⟨areaIndex (1,6,8), true, (27053/200000)⟩, ⟨areaIndex (1,6,9), true, (89921/500000)⟩, ⟨areaIndex (0,1,7), true, (180957/1000000)⟩, ⟨areaIndex (3,1,9), true, (355061/1000000)⟩, ⟨areaIndex (4,5,7), true, (9833/100000)⟩, ⟨areaIndex (2,5,7), true, (6081/31250)⟩, ⟨areaIndex (0,4,5), true, (59511/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 55, [332, 357, 4, 49, 18, 19, 47], ⟨areaIndex (2,8,9), true, (326547/1000000)⟩⟩, ⟨.polynomial 19, [370, 0, 362, 23, 60, 348, 324], ⟨areaIndex (4,6,8), true, (229861/1000000)⟩⟩, ⟨.polynomial 56, [343, 371, 60, 37, 50, 45, 323], ⟨areaIndex (4,1,6), true, (33603/125000)⟩⟩, ⟨.polynomial 57, [348, 4, 19, 36, 344, 1, 50], ⟨areaIndex (5,6,8), true, (151447/500000)⟩⟩, ⟨.polynomial 21, [378, 331, 62, 341, 52, 332, 313], ⟨areaIndex (0,7,9), true, (39221/250000)⟩⟩, ⟨.polynomial 22, [365, 332, 358, 342, 29, 333, 314], ⟨areaIndex (2,7,9), true, (32697/250000)⟩⟩, ⟨.polynomial 23, [383, 375, 20], ⟨areaIndex (0,2,4), true, (193583/500000)⟩⟩, ⟨.polynomial 24, [376, 368, 5], ⟨areaIndex (0,4,8), true, (415861/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,4,8), true, (415861/1000000)⟩, ⟨areaIndex (0,2,4), true, (193583/500000)⟩, ⟨areaIndex (2,7,9), true, (32697/250000)⟩, ⟨areaIndex (0,7,9), true, (39221/250000)⟩, ⟨areaIndex (5,6,8), true, (151447/500000)⟩, ⟨areaIndex (4,1,6), true, (33603/125000)⟩, ⟨areaIndex (4,6,8), true, (229861/1000000)⟩, ⟨areaIndex (2,8,9), true, (326547/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 25, [374, 11, 338], ⟨areaIndex (0,5,1), true, (366957/1000000)⟩⟩, ⟨.polynomial 58, [9, 370, 5], ⟨areaIndex (0,5,8), true, (274079/500000)⟩⟩, ⟨.polynomial 64, [376, 5, 338], ⟨areaIndex (0,5,9), true, (85721/250000)⟩⟩, ⟨.polynomial 59, [25, 361, 8], ⟨areaIndex (2,4,1), true, (56299/100000)⟩⟩, ⟨.polynomial 60, [53, 6, 343], ⟨areaIndex (2,4,9), true, (514033/1000000)⟩⟩, ⟨.polynomial 26, [19, 7, 341], ⟨areaIndex (2,5,9), true, (20919/50000)⟩⟩, ⟨.polynomial 27, [364, 26, 15], ⟨areaIndex (2,1,8), true, (176637/500000)⟩⟩, ⟨.polynomial 28, [365, 362, 17], ⟨areaIndex (2,1,9), true, (182921/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,1,9), true, (182921/500000)⟩, ⟨areaIndex (2,1,8), true, (176637/500000)⟩, ⟨areaIndex (2,5,9), true, (20919/50000)⟩, ⟨areaIndex (2,4,9), true, (514033/1000000)⟩, ⟨areaIndex (2,4,1), true, (56299/100000)⟩, ⟨areaIndex (0,5,9), true, (85721/250000)⟩, ⟨areaIndex (0,5,8), true, (274079/500000)⟩, ⟨areaIndex (0,5,1), true, (366957/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 61, [21, 349, 346], ⟨areaIndex (4,5,1), true, (28433/100000)⟩⟩, ⟨.polynomial 30, [9, 343], ⟨areaIndex (2,4,8), true, (40059/250000)⟩⟩, ⟨.polynomial 32, [9], ⟨areaIndex (0,3,1), true, (366957/1000000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (3,4,1), false, (71567/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [346, 34, 389, 397, 23, 52, 353], ⟨areaIndex (1,6,7), true, (162411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [343, 56, 390, 61, 387, 48, 26], ⟨areaIndex (5,6,7), true, (110301/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [343, 56, 22, 62, 3, 13], ⟨areaIndex (0,1,6), true, (105951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [343, 362, 0, 63, 30, 368, 6], ⟨areaIndex (4,5,6), true, (576/3125)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,5,6), true, (576/3125)⟩, ⟨areaIndex (0,1,6), true, (105951/1000000)⟩, ⟨areaIndex (5,6,7), true, (110301/1000000)⟩, ⟨areaIndex (1,6,7), true, (162411/1000000)⟩, ⟨areaIndex (3,4,1), false, (71567/100000)⟩, ⟨areaIndex (0,3,1), true, (366957/1000000)⟩, ⟨areaIndex (2,4,8), true, (40059/250000)⟩, ⟨areaIndex (4,5,1), true, (28433/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [342, 22, 385, 393, 345, 369, 34], ⟨areaIndex (3,5,6), false, (116477/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [264, 355, 28, 391, 18, 381, 13], ⟨areaIndex (2,4,7), true, (145767/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [342, 22, 387, 26, 400, 397], ⟨areaIndex (0,3,6), true, (96163/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [342, 28, 388, 4, 406, 51, 384], ⟨areaIndex (2,3,6), true, (59721/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [339, 30, 375, 378, 16, 15], ⟨areaIndex (2,4,6), true, (50459/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [340, 31, 376, 379, 382, 15], ⟨areaIndex (2,5,6), true, (104231/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [341, 32, 377, 380, 15, 29], ⟨areaIndex (2,6,8), true, (637/5000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [342, 33, 378, 381, 42, 375, 49], ⟨areaIndex (3,4,6), true, (53129/200000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,4,6), true, (53129/200000)⟩, ⟨areaIndex (2,6,8), true, (637/5000)⟩, ⟨areaIndex (2,5,6), true, (104231/500000)⟩, ⟨areaIndex (2,4,6), true, (50459/250000)⟩, ⟨areaIndex (2,3,6), true, (59721/500000)⟩, ⟨areaIndex (0,3,6), true, (96163/1000000)⟩, ⟨areaIndex (2,4,7), true, (145767/500000)⟩, ⟨areaIndex (3,5,6), false, (116477/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [343, 34, 379, 382, 392, 373, 49], ⟨areaIndex (3,5,6), true, (17181/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [344, 35, 380, 383, 390, 41, 42], ⟨areaIndex (3,6,8), true, (28681/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [342, 362, 371, 61, 58, 387, 18], ⟨areaIndex (2,1,7), true, (373121/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [343, 363, 372, 62, 7, 5, 382], ⟨areaIndex (2,6,7), true, (5547/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [340, 366, 369, 41, 405, 36, 13], ⟨areaIndex (0,6,7), true, (106933/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [286, 16, 15, 367, 390, 7], ⟨areaIndex (2,5,7), true, (48683/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [287, 17, 16, 368, 383, 382, 6], ⟨areaIndex (3,4,7), true, (247191/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [288, 18, 17, 369, 380, 6], ⟨areaIndex (3,5,7), true, (226193/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,5,7), true, (226193/1000000)⟩, ⟨areaIndex (3,4,7), true, (247191/1000000)⟩, ⟨areaIndex (2,5,7), true, (48683/250000)⟩, ⟨areaIndex (0,6,7), true, (106933/1000000)⟩, ⟨areaIndex (2,6,7), true, (5547/50000)⟩, ⟨areaIndex (2,1,7), true, (373121/1000000)⟩, ⟨areaIndex (3,6,8), true, (28681/250000)⟩, ⟨areaIndex (3,5,6), true, (17181/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [289, 19, 18, 370, 23, 16], ⟨areaIndex (4,5,7), true, (98453/1000000)⟩⟩, ⟨.polynomial 35, [418, 4, 5], ⟨areaIndex (0,2,7), true, (310873/1000000)⟩⟩, ⟨.polynomial 38, [14, 392, 381], ⟨areaIndex (2,3,1), true, (152721/500000)⟩⟩, ⟨.polynomial 62, [14, 393, 40], ⟨areaIndex (2,4,1), true, (28183/50000)⟩⟩, ⟨.polynomial 39, [18, 38, 375], ⟨areaIndex (2,4,9), true, (257661/500000)⟩⟩, ⟨.polynomial 40, [357, 10, 375], ⟨areaIndex (2,5,7), false, (174879/500000)⟩⟩, ⟨.polynomial 41, [8, 40, 374], ⟨areaIndex (2,5,9), true, (10463/25000)⟩⟩, ⟨.polynomial 43, [397, 16, 48], ⟨areaIndex (2,1,8), true, (71133/200000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,1,8), true, (71133/200000)⟩, ⟨areaIndex (2,5,9), true, (10463/25000)⟩, ⟨areaIndex (2,5,7), false, (174879/500000)⟩, ⟨areaIndex (2,4,9), true, (257661/500000)⟩, ⟨areaIndex (2,4,1), true, (28183/50000)⟩, ⟨areaIndex (2,3,1), true, (152721/500000)⟩, ⟨areaIndex (0,2,7), true, (310873/1000000)⟩, ⟨areaIndex (4,5,7), true, (98453/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 0, [9, 385, 379], ⟨areaIndex (3,4,9), true, (433191/1000000)⟩⟩, ⟨.polynomial 1, [9, 386, 377], ⟨areaIndex (3,5,9), true, (412193/1000000)⟩⟩, ⟨.polynomial 45, [9, 383, 380], ⟨areaIndex (4,5,1), true, (284453/1000000)⟩⟩, ⟨.polynomial 63, [32, 51, 24, 42, 372], ⟨areaIndex (0,1,6), true, (13249/125000)⟩⟩, ⟨.polynomial 47, [8, 399, 7, 402, 363], ⟨areaIndex (2,4,6), true, (50551/250000)⟩⟩, ⟨.polynomial 4, [406, 400, 6, 403, 364], ⟨areaIndex (2,5,6), true, (208489/1000000)⟩⟩, ⟨.polynomial 5, [404, 53, 6, 401, 365], ⟨areaIndex (2,6,8), true, (15981/125000)⟩⟩, ⟨.polynomial 7, [12, 397, 412, 399, 362], ⟨areaIndex (2,3,4), true, (35323/250000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,3,4), true, (35323/250000)⟩, ⟨areaIndex (2,6,8), true, (15981/125000)⟩, ⟨areaIndex (2,5,6), true, (208489/1000000)⟩, ⟨areaIndex (2,4,6), true, (50551/250000)⟩, ⟨areaIndex (0,1,6), true, (13249/125000)⟩, ⟨areaIndex (4,5,1), true, (284453/1000000)⟩, ⟨areaIndex (3,5,9), true, (412193/1000000)⟩, ⟨areaIndex (3,4,9), true, (433191/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 48, [401, 64, 398, 397, 36], ⟨areaIndex (3,5,8), true, (12503/100000)⟩⟩, ⟨.polynomial 65, [399, 61, 8, 65, 37], ⟨areaIndex (3,8,9), true, (71669/500000)⟩⟩, ⟨.polynomial 49, [399, 24, 1, 397, 33], ⟨areaIndex (3,1,8), true, (161909/1000000)⟩⟩, ⟨.polynomial 10, [433, 8, 50, 404, 368], ⟨areaIndex (0,4,5), true, (298007/1000000)⟩⟩, ⟨.polynomial 50, [413, 38, 6, 390, 309], ⟨areaIndex (2,5,7), true, (194737/1000000)⟩⟩, ⟨.polynomial 51, [10, 39, 37, 391, 310], ⟨areaIndex (4,5,7), true, (98481/1000000)⟩⟩, ⟨.polynomial 12, [19, 391, 46, 403, 374], ⟨areaIndex (3,1,9), true, (357919/1000000)⟩⟩, ⟨.polynomial 53, [21, 393, 429, 28, 17], ⟨areaIndex (0,1,7), true, (11367/62500)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,1,7), true, (11367/62500)⟩, ⟨areaIndex (3,1,9), true, (357919/1000000)⟩, ⟨areaIndex (4,5,7), true, (98481/1000000)⟩, ⟨areaIndex (2,5,7), true, (194737/1000000)⟩, ⟨areaIndex (0,4,5), true, (298007/1000000)⟩, ⟨areaIndex (3,1,8), true, (161909/1000000)⟩, ⟨areaIndex (3,8,9), true, (71669/500000)⟩, ⟨areaIndex (3,5,8), true, (12503/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 13, [414, 53, 411, 55, 48, 64, 389], ⟨areaIndex (1,6,9), true, (90679/500000)⟩⟩, ⟨.polynomial 14, [404, 55, 31, 56, 6, 65, 386], ⟨areaIndex (1,6,8), true, (68441/500000)⟩⟩, ⟨.polynomial 15, [411, 14, 15, 39, 407, 435, 46], ⟨areaIndex (0,5,6), true, (152579/1000000)⟩⟩, ⟨.polynomial 55, [399, 424, 4, 49, 18, 19, 47], ⟨areaIndex (2,8,9), true, (165837/500000)⟩⟩, ⟨.polynomial 19, [437, 0, 429, 23, 60, 415, 391], ⟨areaIndex (4,6,8), true, (28949/125000)⟩⟩, ⟨.polynomial 56, [410, 438, 60, 37, 50, 45, 390], ⟨areaIndex (4,1,6), true, (269893/1000000)⟩⟩, ⟨.polynomial 57, [415, 4, 19, 36, 411, 1, 50], ⟨areaIndex (5,6,8), true, (61107/200000)⟩⟩, ⟨.polynomial 21, [445, 398, 62, 408, 52, 399, 380], ⟨areaIndex (0,7,9), true, (157271/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,7,9), true, (157271/1000000)⟩, ⟨areaIndex (5,6,8), true, (61107/200000)⟩, ⟨areaIndex (4,1,6), true, (269893/1000000)⟩, ⟨areaIndex (4,6,8), true, (28949/125000)⟩, ⟨areaIndex (2,8,9), true, (165837/500000)⟩, ⟨areaIndex (0,5,6), true, (152579/1000000)⟩, ⟨areaIndex (1,6,8), true, (68441/500000)⟩, ⟨areaIndex (1,6,9), true, (90679/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 66, [16, 399, 28, 409, 29, 403, 52], ⟨areaIndex (2,7,9), true, (65649/500000)⟩⟩, ⟨.polynomial 23, [450, 442, 20], ⟨areaIndex (0,2,4), true, (97051/250000)⟩⟩, ⟨.polynomial 24, [443, 435, 5], ⟨areaIndex (0,4,8), true, (52199/125000)⟩⟩, ⟨.polynomial 25, [441, 11, 405], ⟨areaIndex (0,5,1), true, (5748/15625)⟩⟩, ⟨.polynomial 58, [9, 437, 5], ⟨areaIndex (0,5,8), true, (275557/500000)⟩⟩, ⟨.polynomial 64, [443, 5, 405], ⟨areaIndex (0,5,9), true, (343271/1000000)⟩⟩, ⟨.polynomial 67, [35, 390, 419], ⟨areaIndex (2,3,5), true, (210127/1000000)⟩⟩, ⟨.polynomial 59, [26, 429, 9], ⟨areaIndex (2,4,1), true, (565097/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,4,1), true, (565097/1000000)⟩, ⟨areaIndex (2,3,5), true, (210127/1000000)⟩, ⟨areaIndex (0,5,9), true, (343271/1000000)⟩, ⟨areaIndex (0,5,8), true, (275557/500000)⟩, ⟨areaIndex (0,5,1), true, (5748/15625)⟩, ⟨areaIndex (0,4,8), true, (52199/125000)⟩, ⟨areaIndex (0,2,4), true, (97051/250000)⟩, ⟨areaIndex (2,7,9), true, (65649/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 60, [54, 7, 411], ⟨areaIndex (2,4,9), true, (64479/125000)⟩⟩, ⟨.polynomial 26, [20, 8, 409], ⟨areaIndex (2,5,9), true, (83807/200000)⟩⟩, ⟨.polynomial 27, [432, 27, 16], ⟨areaIndex (2,1,8), true, (35773/100000)⟩⟩, ⟨.polynomial 28, [433, 430, 18], ⟨areaIndex (2,1,9), true, (183679/500000)⟩⟩, ⟨.polynomial 61, [22, 417, 414], ⟨areaIndex (4,5,1), true, (284481/1000000)⟩⟩, ⟨.polynomial 30, [10, 411], ⟨areaIndex (2,4,8), true, (160903/1000000)⟩⟩, ⟨.polynomial 32, [10], ⟨areaIndex (0,3,1), true, (5748/15625)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (3,4,1), false, (715519/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,4,1), false, (715519/1000000)⟩, ⟨areaIndex (0,3,1), true, (5748/15625)⟩, ⟨areaIndex (2,4,8), true, (160903/1000000)⟩, ⟨areaIndex (4,5,1), true, (284481/1000000)⟩, ⟨areaIndex (2,1,9), true, (183679/500000)⟩, ⟨areaIndex (2,1,8), true, (35773/100000)⟩, ⟨areaIndex (2,5,9), true, (83807/200000)⟩, ⟨areaIndex (2,4,9), true, (64479/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [414, 35, 457, 465, 24, 53, 421], ⟨areaIndex (1,6,7), true, (81503/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [411, 57, 458, 62, 455, 49, 27], ⟨areaIndex (5,6,7), true, (110341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [411, 57, 23, 63, 3, 14], ⟨areaIndex (0,1,6), true, (106391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [411, 430, 0, 64, 31, 436, 6], ⟨areaIndex (4,5,6), true, (184429/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [410, 23, 453, 461, 413, 437, 35], ⟨areaIndex (3,5,6), false, (145579/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [332, 423, 29, 459, 19, 449, 13], ⟨areaIndex (2,4,7), true, (58401/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [410, 23, 455, 27, 468, 465], ⟨areaIndex (0,3,6), true, (96203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [410, 29, 456, 4, 474, 52, 452], ⟨areaIndex (2,3,6), true, (119443/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,3,6), true, (119443/1000000)⟩, ⟨areaIndex (0,3,6), true, (96203/1000000)⟩, ⟨areaIndex (2,4,7), true, (58401/200000)⟩, ⟨areaIndex (3,5,6), false, (145579/250000)⟩, ⟨areaIndex (4,5,6), true, (184429/1000000)⟩, ⟨areaIndex (0,1,6), true, (106391/1000000)⟩, ⟨areaIndex (5,6,7), true, (110341/1000000)⟩, ⟨areaIndex (1,6,7), true, (81503/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [407, 31, 443, 446, 16, 15], ⟨areaIndex (2,4,6), true, (25321/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [408, 32, 444, 447, 450, 15], ⟨areaIndex (2,5,6), true, (41717/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [409, 33, 445, 448, 15, 30], ⟨areaIndex (2,6,8), true, (32299/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [410, 34, 446, 449, 43, 443, 50], ⟨areaIndex (3,4,6), true, (132831/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [411, 35, 447, 450, 21, 441, 50], ⟨areaIndex (3,5,6), true, (343651/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [412, 36, 448, 451, 458, 42, 43], ⟨areaIndex (3,6,8), true, (115347/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [410, 430, 439, 62, 59, 455, 18], ⟨areaIndex (2,1,7), true, (373603/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [411, 431, 440, 63, 7, 5, 450], ⟨areaIndex (2,6,7), true, (22191/200000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,6,7), true, (22191/200000)⟩, ⟨areaIndex (2,1,7), true, (373603/1000000)⟩, ⟨areaIndex (3,6,8), true, (115347/1000000)⟩, ⟨areaIndex (3,5,6), true, (343651/1000000)⟩, ⟨areaIndex (3,4,6), true, (132831/500000)⟩, ⟨areaIndex (2,6,8), true, (32299/250000)⟩, ⟨areaIndex (2,5,6), true, (41717/200000)⟩, ⟨areaIndex (2,4,6), true, (25321/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [408, 434, 437, 42, 473, 37, 13], ⟨areaIndex (0,6,7), true, (53543/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [354, 16, 15, 435, 458, 7], ⟨areaIndex (2,5,7), true, (194811/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [355, 17, 16, 436, 451, 450, 6], ⟨areaIndex (3,4,7), true, (9889/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [356, 18, 17, 437, 448, 6], ⟨areaIndex (3,5,7), true, (113129/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [357, 19, 18, 438, 23, 16], ⟨areaIndex (4,5,7), true, (98531/1000000)⟩⟩, ⟨.polynomial 35, [486, 4, 5], ⟨areaIndex (0,2,7), true, (311041/1000000)⟩⟩, ⟨.polynomial 38, [14, 460, 449], ⟨areaIndex (2,3,1), true, (305443/1000000)⟩⟩, ⟨.polynomial 62, [14, 461, 41], ⟨areaIndex (2,4,1), true, (565461/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,4,1), true, (565461/1000000)⟩, ⟨areaIndex (2,3,1), true, (305443/1000000)⟩, ⟨areaIndex (0,2,7), true, (311041/1000000)⟩, ⟨areaIndex (4,5,7), true, (98531/1000000)⟩, ⟨areaIndex (3,5,7), true, (113129/500000)⟩, ⟨areaIndex (3,4,7), true, (9889/40000)⟩, ⟨areaIndex (2,5,7), true, (194811/1000000)⟩, ⟨areaIndex (0,6,7), true, (53543/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 39, [18, 39, 443], ⟨areaIndex (2,4,9), true, (516303/1000000)⟩⟩, ⟨.polynomial 40, [425, 10, 443], ⟨areaIndex (2,5,7), false, (87319/250000)⟩⟩, ⟨.polynomial 41, [8, 41, 442], ⟨areaIndex (2,5,9), true, (419109/1000000)⟩⟩, ⟨.polynomial 43, [465, 16, 49], ⟨areaIndex (2,1,8), true, (179539/500000)⟩⟩, ⟨.polynomial 0, [9, 453, 447], ⟨areaIndex (3,4,9), true, (17329/40000)⟩⟩, ⟨.polynomial 1, [9, 454, 445], ⟨areaIndex (3,5,9), true, (206129/500000)⟩⟩, ⟨.polynomial 45, [9, 451, 448], ⟨areaIndex (4,5,1), true, (284531/1000000)⟩⟩, ⟨.polynomial 63, [32, 52, 24, 43, 440], ⟨areaIndex (0,1,6), true, (13301/125000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,1,6), true, (13301/125000)⟩, ⟨areaIndex (4,5,1), true, (284531/1000000)⟩, ⟨areaIndex (3,5,9), true, (206129/500000)⟩, ⟨areaIndex (3,4,9), true, (17329/40000)⟩, ⟨areaIndex (2,1,8), true, (179539/500000)⟩, ⟨areaIndex (2,5,9), true, (419109/1000000)⟩, ⟨areaIndex (2,5,7), false, (87319/250000)⟩, ⟨areaIndex (2,4,9), true, (516303/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 47, [8, 467, 7, 470, 431], ⟨areaIndex (2,4,6), true, (8109/40000)⟩⟩, ⟨.polynomial 4, [474, 468, 6, 471, 432], ⟨areaIndex (2,5,6), true, (208599/1000000)⟩⟩, ⟨.polynomial 5, [472, 54, 6, 469, 433], ⟨areaIndex (2,6,8), true, (16181/125000)⟩⟩, ⟨.polynomial 48, [468, 64, 465, 464, 35], ⟨areaIndex (3,5,8), true, (31329/250000)⟩⟩, ⟨.polynomial 65, [466, 61, 7, 65, 36], ⟨areaIndex (3,8,9), true, (144551/1000000)⟩⟩, ⟨.polynomial 49, [466, 23, 1, 464, 32], ⟨areaIndex (3,1,8), true, (32549/200000)⟩⟩, ⟨.polynomial 10, [500, 7, 50, 471, 435], ⟨areaIndex (0,4,5), true, (298221/1000000)⟩⟩, ⟨.polynomial 50, [480, 37, 5, 457, 376], ⟨areaIndex (2,5,7), true, (97407/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,5,7), true, (97407/500000)⟩, ⟨areaIndex (0,4,5), true, (298221/1000000)⟩, ⟨areaIndex (3,1,8), true, (32549/200000)⟩, ⟨areaIndex (3,8,9), true, (144551/1000000)⟩, ⟨areaIndex (3,5,8), true, (31329/250000)⟩, ⟨areaIndex (2,6,8), true, (16181/125000)⟩, ⟨areaIndex (2,5,6), true, (208599/1000000)⟩, ⟨areaIndex (2,4,6), true, (8109/40000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 51, [9, 38, 36, 458, 377], ⟨areaIndex (4,5,7), true, (49271/500000)⟩⟩, ⟨.polynomial 12, [18, 458, 45, 470, 441], ⟨areaIndex (3,1,9), true, (179629/500000)⟩⟩, ⟨.polynomial 53, [20, 460, 496, 27, 16], ⟨areaIndex (0,1,7), true, (22787/125000)⟩⟩, ⟨.polynomial 13, [481, 53, 478, 55, 47, 64, 456], ⟨areaIndex (1,6,9), true, (91027/500000)⟩⟩, ⟨.polynomial 14, [471, 55, 30, 56, 6, 65, 453], ⟨areaIndex (1,6,8), true, (68899/500000)⟩⟩, ⟨.polynomial 15, [478, 13, 14, 38, 474, 502, 45], ⟨areaIndex (0,5,6), true, (152719/1000000)⟩⟩, ⟨.polynomial 55, [466, 491, 4, 48, 17, 18, 46], ⟨areaIndex (2,8,9), true, (167231/500000)⟩⟩, ⟨.polynomial 19, [504, 0, 496, 22, 60, 482, 458], ⟨areaIndex (4,6,8), true, (232601/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (4,6,8), true, (232601/1000000)⟩, ⟨areaIndex (2,8,9), true, (167231/500000)⟩, ⟨areaIndex (0,5,6), true, (152719/1000000)⟩, ⟨areaIndex (1,6,8), true, (68899/500000)⟩, ⟨areaIndex (1,6,9), true, (91027/500000)⟩, ⟨areaIndex (0,1,7), true, (22787/125000)⟩, ⟨areaIndex (3,1,9), true, (179629/500000)⟩, ⟨areaIndex (4,5,7), true, (49271/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 56, [477, 505, 60, 36, 49, 44, 457], ⟨areaIndex (4,1,6), true, (10817/40000)⟩⟩, ⟨.polynomial 57, [482, 4, 18, 35, 478, 1, 49], ⟨areaIndex (5,6,8), true, (61411/200000)⟩⟩, ⟨.polynomial 21, [512, 465, 62, 475, 51, 466, 447], ⟨areaIndex (0,7,9), true, (157469/1000000)⟩⟩, ⟨.polynomial 66, [83, 466, 27, 476, 28, 470, 51], ⟨areaIndex (2,7,9), true, (3289/25000)⟩⟩, ⟨.polynomial 23, [517, 509, 19], ⟨areaIndex (0,2,4), true, (15549/40000)⟩⟩, ⟨.polynomial 24, [510, 502, 5], ⟨areaIndex (0,4,8), true, (418601/1000000)⟩⟩, ⟨.polynomial 25, [508, 11, 472], ⟨areaIndex (0,5,1), true, (46037/125000)⟩⟩, ⟨.polynomial 58, [9, 504, 5], ⟨areaIndex (0,5,8), true, (276387/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,5,8), true, (276387/500000)⟩, ⟨areaIndex (0,5,1), true, (46037/125000)⟩, ⟨areaIndex (0,4,8), true, (418601/1000000)⟩, ⟨areaIndex (0,2,4), true, (15549/40000)⟩, ⟨areaIndex (2,7,9), true, (3289/25000)⟩, ⟨areaIndex (0,7,9), true, (157469/1000000)⟩, ⟨areaIndex (5,6,8), true, (61411/200000)⟩, ⟨areaIndex (4,1,6), true, (10817/40000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 64, [510, 5, 472], ⟨areaIndex (0,5,9), true, (343469/1000000)⟩⟩, ⟨.polynomial 67, [34, 457, 486], ⟨areaIndex (2,3,5), true, (13133/62500)⟩⟩, ⟨.polynomial 59, [25, 496, 9], ⟨areaIndex (2,4,1), true, (11323/20000)⟩⟩, ⟨.polynomial 60, [53, 7, 478], ⟨areaIndex (2,4,9), true, (103313/200000)⟩⟩, ⟨.polynomial 26, [20, 8, 476], ⟨areaIndex (2,5,9), true, (209687/500000)⟩⟩, ⟨.polynomial 27, [499, 26, 16], ⟨areaIndex (2,1,8), true, (180123/500000)⟩⟩, ⟨.polynomial 28, [500, 497, 18], ⟨areaIndex (2,1,9), true, (184027/500000)⟩⟩, ⟨.polynomial 61, [22, 484, 481], ⟨areaIndex (4,5,1), true, (142271/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (4,5,1), true, (142271/500000)⟩, ⟨areaIndex (2,1,9), true, (184027/500000)⟩, ⟨areaIndex (2,1,8), true, (180123/500000)⟩, ⟨areaIndex (2,5,9), true, (209687/500000)⟩, ⟨areaIndex (2,4,9), true, (103313/200000)⟩, ⟨areaIndex (2,4,1), true, (11323/20000)⟩, ⟨areaIndex (2,3,5), true, (13133/62500)⟩, ⟨areaIndex (0,5,9), true, (343469/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 30, [10, 478], ⟨areaIndex (2,4,8), true, (40323/250000)⟩⟩, ⟨.polynomial 32, [10], ⟨areaIndex (0,3,1), true, (46037/125000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (3,4,1), false, (357729/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [481, 34, 524, 532, 24, 52, 488], ⟨areaIndex (1,6,7), true, (163287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [478, 56, 525, 61, 522, 48, 27], ⟨areaIndex (5,6,7), true, (110357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [478, 56, 23, 62, 3, 14], ⟨areaIndex (0,1,6), true, (10659/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [478, 497, 0, 63, 31, 503, 6], ⟨areaIndex (4,5,6), true, (184479/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [477, 23, 520, 528, 480, 504, 35], ⟨areaIndex (3,5,6), false, (145569/250000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,5,6), false, (145569/250000)⟩, ⟨areaIndex (4,5,6), true, (184479/1000000)⟩, ⟨areaIndex (0,1,6), true, (10659/100000)⟩, ⟨areaIndex (5,6,7), true, (110357/1000000)⟩, ⟨areaIndex (1,6,7), true, (163287/1000000)⟩, ⟨areaIndex (3,4,1), false, (357729/500000)⟩, ⟨areaIndex (0,3,1), true, (46037/125000)⟩, ⟨areaIndex (2,4,8), true, (40323/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [399, 490, 29, 526, 19, 516, 13], ⟨areaIndex (2,4,7), true, (292241/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [477, 23, 522, 27, 535, 532], ⟨areaIndex (0,3,6), true, (96221/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [473, 30, 509, 512, 15, 14], ⟨areaIndex (2,4,6), true, (202903/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [474, 31, 510, 513, 516, 14], ⟨areaIndex (2,5,6), true, (208649/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [475, 32, 511, 514, 14, 29], ⟨areaIndex (2,6,8), true, (13019/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [476, 33, 512, 515, 109, 509, 48], ⟨areaIndex (3,4,6), true, (66417/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [477, 34, 513, 516, 20, 507, 48], ⟨areaIndex (3,5,6), true, (21479/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [478, 35, 514, 517, 524, 41, 42], ⟨areaIndex (3,6,8), true, (115731/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (3,6,8), true, (115731/1000000)⟩, ⟨areaIndex (3,5,6), true, (21479/62500)⟩, ⟨areaIndex (3,4,6), true, (66417/250000)⟩, ⟨areaIndex (2,6,8), true, (13019/100000)⟩, ⟨areaIndex (2,5,6), true, (208649/1000000)⟩, ⟨areaIndex (2,4,6), true, (202903/1000000)⟩, ⟨areaIndex (0,3,6), true, (96221/1000000)⟩, ⟨areaIndex (2,4,7), true, (292241/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [476, 496, 505, 60, 57, 521, 17], ⟨areaIndex (2,1,7), true, (373823/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [477, 497, 506, 61, 73, 5, 516], ⟨areaIndex (2,6,7), true, (110963/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [474, 500, 503, 41, 539, 36, 12], ⟨areaIndex (0,6,7), true, (21431/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [420, 15, 14, 501, 524, 7], ⟨areaIndex (2,5,7), true, (97423/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [421, 16, 15, 502, 517, 516, 6], ⟨areaIndex (3,4,7), true, (123619/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [422, 17, 16, 503, 514, 6], ⟨areaIndex (3,5,7), true, (56571/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [423, 18, 17, 504, 22, 15], ⟨areaIndex (4,5,7), true, (98563/1000000)⟩⟩, ⟨.polynomial 35, [552, 4, 5], ⟨areaIndex (0,2,7), true, (155559/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,2,7), true, (155559/500000)⟩, ⟨areaIndex (4,5,7), true, (98563/1000000)⟩, ⟨areaIndex (3,5,7), true, (56571/250000)⟩, ⟨areaIndex (3,4,7), true, (123619/500000)⟩, ⟨areaIndex (2,5,7), true, (97423/500000)⟩, ⟨areaIndex (0,6,7), true, (21431/200000)⟩, ⟨areaIndex (2,6,7), true, (110963/1000000)⟩, ⟨areaIndex (2,1,7), true, (373823/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 62, [13, 526, 39], ⟨areaIndex (2,4,1), true, (70791/125000)⟩⟩, ⟨.polynomial 39, [16, 37, 508], ⟨areaIndex (2,4,9), true, (516801/1000000)⟩⟩, ⟨.polynomial 40, [490, 9, 508], ⟨areaIndex (2,5,7), false, (5454/15625)⟩⟩, ⟨.polynomial 41, [7, 39, 507], ⟨areaIndex (2,5,9), true, (209703/500000)⟩⟩, ⟨.polynomial 43, [530, 15, 47], ⟨areaIndex (2,1,8), true, (90247/250000)⟩⟩, ⟨.polynomial 0, [8, 518, 512], ⟨areaIndex (3,4,9), true, (216619/500000)⟩⟩, ⟨.polynomial 1, [8, 519, 510], ⟨areaIndex (3,5,9), true, (103071/250000)⟩⟩, ⟨.polynomial 45, [8, 516, 513], ⟨areaIndex (4,5,1), true, (284563/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (4,5,1), true, (284563/1000000)⟩, ⟨areaIndex (3,5,9), true, (103071/250000)⟩, ⟨areaIndex (3,4,9), true, (216619/500000)⟩, ⟨areaIndex (2,1,8), true, (90247/250000)⟩, ⟨areaIndex (2,5,9), true, (209703/500000)⟩, ⟨areaIndex (2,5,7), false, (5454/15625)⟩, ⟨areaIndex (2,4,9), true, (516801/1000000)⟩, ⟨areaIndex (2,4,1), true, (70791/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 63, [30, 50, 22, 41, 505], ⟨areaIndex (0,1,6), true, (53299/500000)⟩⟩, ⟨.polynomial 47, [8, 532, 7, 535, 496], ⟨areaIndex (2,4,6), true, (202981/1000000)⟩⟩, ⟨.polynomial 4, [539, 533, 6, 536, 497], ⟨areaIndex (2,5,6), true, (41731/200000)⟩⟩, ⟨.polynomial 5, [537, 52, 6, 534, 498], ⟨areaIndex (2,6,8), true, (130329/1000000)⟩⟩, ⟨.polynomial 48, [533, 62, 530, 529, 33], ⟨areaIndex (3,5,8), true, (12549/100000)⟩⟩, ⟨.polynomial 65, [531, 59, 7, 63, 34], ⟨areaIndex (3,8,9), true, (145247/1000000)⟩⟩, ⟨.polynomial 49, [531, 22, 1, 529, 30], ⟨areaIndex (3,1,8), true, (163259/1000000)⟩⟩, ⟨.polynomial 10, [565, 7, 48, 536, 500], ⟨areaIndex (0,4,5), true, (298317/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,4,5), true, (298317/1000000)⟩, ⟨areaIndex (3,1,8), true, (163259/1000000)⟩, ⟨areaIndex (3,8,9), true, (145247/1000000)⟩, ⟨areaIndex (3,5,8), true, (12549/100000)⟩, ⟨areaIndex (2,6,8), true, (130329/1000000)⟩, ⟨areaIndex (2,5,6), true, (41731/200000)⟩, ⟨areaIndex (2,4,6), true, (202981/1000000)⟩, ⟨areaIndex (0,1,6), true, (53299/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 50, [545, 35, 5, 522, 441], ⟨areaIndex (2,5,7), true, (194847/1000000)⟩⟩, ⟨.polynomial 51, [9, 36, 34, 523, 442], ⟨areaIndex (4,5,7), true, (12321/125000)⟩⟩, ⟨.polynomial 12, [83, 523, 43, 535, 506], ⟨areaIndex (3,1,9), true, (5623/15625)⟩⟩, ⟨.polynomial 53, [19, 525, 561, 26, 16], ⟨areaIndex (0,1,7), true, (18249/100000)⟩⟩, ⟨.polynomial 13, [546, 51, 543, 53, 45, 62, 521], ⟨areaIndex (1,6,9), true, (22797/125000)⟩⟩, ⟨.polynomial 14, [536, 53, 29, 54, 6, 63, 518], ⟨areaIndex (1,6,8), true, (138317/1000000)⟩⟩, ⟨.polynomial 15, [543, 13, 14, 36, 539, 567, 43], ⟨areaIndex (0,5,6), true, (7639/50000)⟩⟩, ⟨.polynomial 55, [531, 556, 4, 46, 17, 18, 44], ⟨areaIndex (2,8,9), true, (335987/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (2,8,9), true, (335987/1000000)⟩, ⟨areaIndex (0,5,6), true, (7639/50000)⟩, ⟨areaIndex (1,6,8), true, (138317/1000000)⟩, ⟨areaIndex (1,6,9), true, (22797/125000)⟩, ⟨areaIndex (0,1,7), true, (18249/100000)⟩, ⟨areaIndex (3,1,9), true, (5623/15625)⟩, ⟨areaIndex (4,5,7), true, (12321/125000)⟩, ⟨areaIndex (2,5,7), true, (194847/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 19, [569, 0, 561, 22, 58, 547, 523], ⟨areaIndex (4,6,8), true, (233157/1000000)⟩⟩, ⟨.polynomial 56, [542, 570, 58, 35, 47, 42, 522], ⟨areaIndex (4,1,6), true, (270671/1000000)⟩⟩, ⟨.polynomial 57, [547, 4, 18, 34, 543, 1, 47], ⟨areaIndex (5,6,8), true, (307901/1000000)⟩⟩, ⟨.polynomial 21, [577, 530, 60, 540, 49, 531, 512], ⟨areaIndex (0,7,9), true, (157561/1000000)⟩⟩, ⟨.polynomial 66, [148, 531, 27, 541, 93, 535, 49], ⟨areaIndex (2,7,9), true, (32921/250000)⟩⟩, ⟨.polynomial 23, [582, 574, 19], ⟨areaIndex (0,2,4), true, (388981/1000000)⟩⟩, ⟨.polynomial 24, [575, 567, 5], ⟨areaIndex (0,4,8), true, (419157/1000000)⟩⟩, ⟨.polynomial 25, [573, 11, 537], ⟨areaIndex (0,5,1), true, (36849/100000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,5,1), true, (36849/100000)⟩, ⟨areaIndex (0,4,8), true, (419157/1000000)⟩, ⟨areaIndex (0,2,4), true, (388981/1000000)⟩, ⟨areaIndex (2,7,9), true, (32921/250000)⟩, ⟨areaIndex (0,7,9), true, (157561/1000000)⟩, ⟨areaIndex (5,6,8), true, (307901/1000000)⟩, ⟨areaIndex (4,1,6), true, (270671/1000000)⟩, ⟨areaIndex (4,6,8), true, (233157/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 58, [9, 569, 5], ⟨areaIndex (0,5,8), true, (553681/1000000)⟩⟩, ⟨.polynomial 64, [575, 5, 537], ⟨areaIndex (0,5,9), true, (343561/1000000)⟩⟩, ⟨.polynomial 59, [24, 560, 8], ⟨areaIndex (2,4,1), true, (141663/250000)⟩⟩, ⟨.polynomial 60, [50, 6, 542], ⟨areaIndex (2,4,9), true, (20677/40000)⟩⟩, ⟨.polynomial 26, [19, 7, 540], ⟨areaIndex (2,5,9), true, (419531/1000000)⟩⟩, ⟨.polynomial 27, [563, 25, 15], ⟨areaIndex (2,1,8), true, (180823/500000)⟩⟩, ⟨.polynomial 28, [564, 561, 17], ⟨areaIndex (2,1,9), true, (46047/125000)⟩⟩, ⟨.polynomial 61, [21, 548, 545], ⟨areaIndex (4,5,1), true, (35571/125000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (4,5,1), true, (35571/125000)⟩, ⟨areaIndex (2,1,9), true, (46047/125000)⟩, ⟨areaIndex (2,1,8), true, (180823/500000)⟩, ⟨areaIndex (2,5,9), true, (419531/1000000)⟩, ⟨areaIndex (2,4,9), true, (20677/40000)⟩, ⟨areaIndex (2,4,1), true, (141663/250000)⟩, ⟨areaIndex (0,5,9), true, (343561/1000000)⟩, ⟨areaIndex (0,5,8), true, (553681/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 30, [9, 542], ⟨areaIndex (2,4,8), true, (80753/500000)⟩⟩, ⟨.polynomial 32, [9], ⟨areaIndex (0,3,1), true, (36849/100000)⟩⟩, ⟨.polynomial 33, [2], ⟨areaIndex (3,4,1), false, (89429/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [545, 33, 588, 596, 23, 50, 552], ⟨areaIndex (1,6,7), true, (163419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [542, 54, 589, 58, 586, 46, 26], ⟨areaIndex (5,6,7), true, (27591/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [542, 54, 22, 59, 3, 13], ⟨areaIndex (0,1,6), true, (2667/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [542, 561, 0, 60, 30, 567, 6], ⟨areaIndex (4,5,6), true, (369/2000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [541, 22, 584, 592, 544, 568, 34], ⟨areaIndex (3,5,6), false, (145563/250000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,5,6), false, (145563/250000)⟩, ⟨areaIndex (4,5,6), true, (369/2000)⟩, ⟨areaIndex (0,1,6), true, (2667/25000)⟩, ⟨areaIndex (5,6,7), true, (27591/250000)⟩, ⟨areaIndex (1,6,7), true, (163419/1000000)⟩, ⟨areaIndex (3,4,1), false, (89429/125000)⟩, ⟨areaIndex (0,3,1), true, (36849/100000)⟩, ⟨areaIndex (2,4,8), true, (80753/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [463, 554, 28, 590, 18, 580, 13], ⟨areaIndex (2,4,7), true, (146177/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [541, 22, 586, 26, 599, 596], ⟨areaIndex (0,3,6), true, (96229/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [537, 29, 573, 576, 15, 14], ⟨areaIndex (2,4,6), true, (40613/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [538, 30, 574, 577, 580, 14], ⟨areaIndex (2,5,6), true, (104339/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [539, 31, 575, 578, 14, 28], ⟨areaIndex (2,6,8), true, (65369/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [540, 32, 576, 579, 173, 573, 47], ⟨areaIndex (3,4,6), true, (26567/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [541, 33, 577, 580, 84, 571, 47], ⟨areaIndex (3,5,6), true, (343669/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [542, 34, 578, 581, 588, 40, 41], ⟨areaIndex (3,6,8), true, (115957/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (3,6,8), true, (115957/1000000)⟩, ⟨areaIndex (3,5,6), true, (343669/1000000)⟩, ⟨areaIndex (3,4,6), true, (26567/100000)⟩, ⟨areaIndex (2,6,8), true, (65369/500000)⟩, ⟨areaIndex (2,5,6), true, (104339/500000)⟩, ⟨areaIndex (2,4,6), true, (40613/200000)⟩, ⟨areaIndex (0,3,6), true, (96229/1000000)⟩, ⟨areaIndex (2,4,7), true, (146177/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [540, 560, 569, 58, 121, 585, 17], ⟨areaIndex (2,1,7), true, (14957/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [541, 561, 570, 59, 137, 5, 580], ⟨areaIndex (2,6,7), true, (110967/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [538, 564, 567, 40, 603, 35, 12], ⟨areaIndex (0,6,7), true, (53593/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [484, 15, 14, 565, 588, 7], ⟨areaIndex (2,5,7), true, (194861/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [485, 16, 15, 566, 581, 580, 6], ⟨areaIndex (3,4,7), true, (61811/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [486, 17, 16, 567, 578, 6], ⟨areaIndex (3,5,7), true, (45259/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [487, 18, 17, 568, 22, 15], ⟨areaIndex (4,5,7), true, (98577/1000000)⟩⟩, ⟨.polynomial 35, [616, 4, 5], ⟨areaIndex (0,2,7), true, (311153/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,2,7), true, (311153/1000000)⟩, ⟨areaIndex (4,5,7), true, (98577/1000000)⟩, ⟨areaIndex (3,5,7), true, (45259/200000)⟩, ⟨areaIndex (3,4,7), true, (61811/250000)⟩, ⟨areaIndex (2,5,7), true, (194861/1000000)⟩, ⟨areaIndex (0,6,7), true, (53593/500000)⟩, ⟨areaIndex (2,6,7), true, (110967/1000000)⟩, ⟨areaIndex (2,1,7), true, (14957/40000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 62, [13, 590, 38], ⟨areaIndex (2,4,1), true, (35421/62500)⟩⟩, ⟨.polynomial 39, [16, 36, 572], ⟨areaIndex (2,4,9), true, (258519/500000)⟩⟩, ⟨.polynomial 40, [554, 9, 572], ⟨areaIndex (2,5,7), false, (174477/500000)⟩⟩, ⟨.polynomial 41, [7, 38, 571], ⟨areaIndex (2,5,9), true, (83909/200000)⟩⟩, ⟨.polynomial 43, [594, 15, 46], ⟨areaIndex (2,1,8), true, (72411/200000)⟩⟩, ⟨.polynomial 0, [8, 582, 576], ⟨areaIndex (3,4,9), true, (108311/250000)⟩⟩, ⟨.polynomial 1, [8, 583, 574], ⟨areaIndex (3,5,9), true, (82459/200000)⟩⟩, ⟨.polynomial 45, [8, 580, 577], ⟨areaIndex (4,5,1), true, (284577/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (4,5,1), true, (284577/1000000)⟩, ⟨areaIndex (3,5,9), true, (82459/200000)⟩, ⟨areaIndex (3,4,9), true, (108311/250000)⟩, ⟨areaIndex (2,1,8), true, (72411/200000)⟩, ⟨areaIndex (2,5,9), true, (83909/200000)⟩, ⟨areaIndex (2,5,7), false, (174477/500000)⟩, ⟨areaIndex (2,4,9), true, (258519/500000)⟩, ⟨areaIndex (2,4,1), true, (35421/62500)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 63, [30, 49, 22, 40, 569], ⟨areaIndex (0,1,6), true, (26671/250000)⟩⟩, ⟨.polynomial 47, [8, 596, 7, 599, 560], ⟨areaIndex (2,4,6), true, (101551/500000)⟩⟩, ⟨.polynomial 4, [603, 597, 6, 600, 561], ⟨areaIndex (2,5,6), true, (208681/1000000)⟩⟩, ⟨.polynomial 5, [601, 51, 6, 598, 562], ⟨areaIndex (2,6,8), true, (65407/500000)⟩⟩, ⟨.polynomial 48, [597, 61, 594, 593, 33], ⟨areaIndex (3,5,8), true, (25119/200000)⟩⟩, ⟨.polynomial 49, [594, 21, 0, 592, 29], ⟨areaIndex (3,1,8), true, (81781/500000)⟩⟩, ⟨.polynomial 10, [628, 6, 46, 599, 563], ⟨areaIndex (0,4,5), true, (7459/25000)⟩⟩, ⟨.polynomial 50, [608, 34, 4, 585, 504], ⟨areaIndex (2,5,7), true, (97431/500000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (2,5,7), true, (97431/500000)⟩, ⟨areaIndex (0,4,5), true, (7459/25000)⟩, ⟨areaIndex (3,1,8), true, (81781/500000)⟩, ⟨areaIndex (3,5,8), true, (25119/200000)⟩, ⟨areaIndex (2,6,8), true, (65407/500000)⟩, ⟨areaIndex (2,5,6), true, (208681/1000000)⟩, ⟨areaIndex (2,4,6), true, (101551/500000)⟩, ⟨areaIndex (0,1,6), true, (26671/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 51, [8, 35, 33, 586, 505], ⟨areaIndex (4,5,7), true, (98579/1000000)⟩⟩, ⟨.polynomial 12, [146, 586, 42, 598, 569], ⟨areaIndex (3,1,9), true, (360157/1000000)⟩⟩, ⟨.polynomial 53, [18, 588, 624, 25, 15], ⟨areaIndex (0,1,7), true, (9129/50000)⟩⟩, ⟨.polynomial 13, [609, 49, 606, 51, 44, 60, 584], ⟨areaIndex (1,6,9), true, (91261/500000)⟩⟩, ⟨.polynomial 14, [599, 51, 28, 52, 6, 61, 581], ⟨areaIndex (1,6,8), true, (138603/1000000)⟩⟩, ⟨.polynomial 15, [606, 12, 13, 35, 602, 630, 42], ⟨areaIndex (0,5,6), true, (19101/125000)⟩⟩, ⟨.polynomial 55, [594, 619, 4, 45, 16, 17, 43], ⟨areaIndex (2,8,9), true, (336821/1000000)⟩⟩, ⟨.polynomial 19, [632, 0, 624, 21, 56, 610, 586], ⟨areaIndex (4,6,8), true, (46691/200000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (4,6,8), true, (46691/200000)⟩, ⟨areaIndex (2,8,9), true, (336821/1000000)⟩, ⟨areaIndex (0,5,6), true, (19101/125000)⟩, ⟨areaIndex (1,6,8), true, (138603/1000000)⟩, ⟨areaIndex (1,6,9), true, (91261/500000)⟩, ⟨areaIndex (0,1,7), true, (9129/50000)⟩, ⟨areaIndex (3,1,9), true, (360157/1000000)⟩, ⟨areaIndex (4,5,7), true, (98579/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 56, [605, 633, 56, 34, 46, 41, 585], ⟨areaIndex (4,1,6), true, (270783/1000000)⟩⟩, ⟨.polynomial 57, [610, 4, 17, 33, 606, 1, 46], ⟨areaIndex (5,6,8), true, (7709/25000)⟩⟩, ⟨.polynomial 21, [640, 593, 58, 603, 48, 594, 575], ⟨areaIndex (0,7,9), true, (157603/1000000)⟩⟩, ⟨.polynomial 66, [211, 594, 26, 604, 156, 598, 48], ⟨areaIndex (2,7,9), true, (65871/500000)⟩⟩, ⟨.polynomial 23, [645, 637, 18], ⟨areaIndex (0,2,4), true, (194551/500000)⟩⟩, ⟨.polynomial 24, [638, 630, 5], ⟨areaIndex (0,4,8), true, (83891/200000)⟩⟩, ⟨.polynomial 25, [636, 11, 600], ⟨areaIndex (0,5,1), true, (18429/50000)⟩⟩, ⟨.polynomial 64, [637, 4, 599], ⟨areaIndex (0,5,9), true, (343603/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (0,5,9), true, (343603/1000000)⟩, ⟨areaIndex (0,5,1), true, (18429/50000)⟩, ⟨areaIndex (0,4,8), true, (83891/200000)⟩, ⟨areaIndex (0,2,4), true, (194551/500000)⟩, ⟨areaIndex (2,7,9), true, (65871/500000)⟩, ⟨areaIndex (0,7,9), true, (157603/1000000)⟩, ⟨areaIndex (5,6,8), true, (7709/25000)⟩, ⟨areaIndex (4,1,6), true, (270783/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 59, [22, 622, 7], ⟨areaIndex (2,4,1), true, (113377/200000)⟩⟩, ⟨.polynomial 60, [48, 5, 604], ⟨areaIndex (2,4,9), true, (64637/125000)⟩⟩, ⟨.polynomial 26, [18, 6, 602], ⟨areaIndex (2,5,9), true, (104901/250000)⟩⟩, ⟨.polynomial 27, [625, 23, 14], ⟨areaIndex (2,1,8), true, (362417/1000000)⟩⟩, ⟨.polynomial 28, [626, 623, 16], ⟨areaIndex (2,1,9), true, (184261/500000)⟩⟩, ⟨.polynomial 61, [20, 610, 607], ⟨areaIndex (4,5,1), true, (284579/1000000)⟩⟩, ⟨.polynomial 30, [8, 604], ⟨areaIndex (2,4,8), true, (161621/1000000)⟩⟩, ⟨.polynomial 32, [8], ⟨areaIndex (0,3,1), true, (18429/50000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,3,1), true, (18429/50000)⟩, ⟨areaIndex (2,4,8), true, (161621/1000000)⟩, ⟨areaIndex (4,5,1), true, (284579/1000000)⟩, ⟨areaIndex (2,1,9), true, (184261/500000)⟩, ⟨areaIndex (2,1,8), true, (362417/1000000)⟩, ⟨areaIndex (2,5,9), true, (104901/250000)⟩, ⟨areaIndex (2,4,9), true, (64637/125000)⟩, ⟨areaIndex (2,4,1), true, (113377/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 33, [2], ⟨areaIndex (3,4,1), false, (715421/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [607, 31, 650, 658, 22, 48, 614], ⟨areaIndex (1,6,7), true, (4087/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [604, 52, 651, 56, 648, 44, 25], ⟨areaIndex (5,6,7), true, (110367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [604, 52, 21, 57, 3, 12], ⟨areaIndex (0,1,6), true, (53361/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [604, 623, 0, 58, 29, 629, 6], ⟨areaIndex (4,5,6), true, (18451/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [605, 624, 1, 59, 18, 622, 612], ⟨areaIndex (6,7,9), true, (102349/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [525, 616, 27, 652, 17, 642, 13], ⟨areaIndex (2,4,7), true, (292407/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [603, 21, 648, 25, 661, 658], ⟨areaIndex (0,3,6), true, (12029/125000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,3,6), true, (12029/125000)⟩, ⟨areaIndex (2,4,7), true, (292407/1000000)⟩, ⟨areaIndex (6,7,9), true, (102349/1000000)⟩, ⟨areaIndex (4,5,6), true, (18451/100000)⟩, ⟨areaIndex (0,1,6), true, (53361/500000)⟩, ⟨areaIndex (5,6,7), true, (110367/1000000)⟩, ⟨areaIndex (1,6,7), true, (4087/25000)⟩, ⟨areaIndex (3,4,1), false, (715421/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [599, 28, 635, 638, 15, 14], ⟨areaIndex (2,4,6), true, (10157/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [600, 29, 636, 639, 642, 14], ⟨areaIndex (2,5,6), true, (52173/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [601, 30, 637, 640, 14, 27], ⟨areaIndex (2,6,8), true, (131039/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [602, 31, 638, 641, 235, 635, 45], ⟨areaIndex (3,4,6), true, (265671/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [603, 32, 639, 642, 146, 633, 45], ⟨areaIndex (3,5,6), true, (343671/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [601, 621, 630, 55, 182, 646, 16], ⟨areaIndex (2,1,7), true, (373971/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [602, 622, 631, 56, 198, 4, 641], ⟨areaIndex (2,6,7), true, (110969/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [599, 625, 628, 38, 664, 33, 11], ⟨areaIndex (0,6,7), true, (67/625)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (0,6,7), true, (67/625)⟩, ⟨areaIndex (2,6,7), true, (110969/1000000)⟩, ⟨areaIndex (2,1,7), true, (373971/1000000)⟩, ⟨areaIndex (3,5,6), true, (343671/1000000)⟩, ⟨areaIndex (3,4,6), true, (265671/1000000)⟩, ⟨areaIndex (2,6,8), true, (131039/1000000)⟩, ⟨areaIndex (2,5,6), true, (52173/250000)⟩, ⟨areaIndex (2,4,6), true, (10157/50000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [545, 14, 13, 626, 649, 6], ⟨areaIndex (2,5,7), true, (48717/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [546, 15, 14, 627, 642, 641, 5], ⟨areaIndex (3,4,7), true, (123623/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [547, 16, 15, 628, 639, 5], ⟨areaIndex (3,5,7), true, (2263/10000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [548, 17, 16, 629, 21, 14], ⟨areaIndex (4,5,7), true, (98583/1000000)⟩⟩, ⟨.polynomial 35, [677, 4, 5], ⟨areaIndex (0,2,7), true, (311169/1000000)⟩⟩, ⟨.polynomial 62, [12, 651, 36], ⟨areaIndex (2,4,1), true, (566923/1000000)⟩⟩, ⟨.polynomial 39, [15, 34, 633], ⟨areaIndex (2,4,9), true, (517149/1000000)⟩⟩, ⟨.polynomial 40, [615, 9, 633], ⟨areaIndex (2,5,7), false, (87227/250000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (2,5,7), false, (87227/250000)⟩, ⟨areaIndex (2,4,9), true, (517149/1000000)⟩, ⟨areaIndex (2,4,1), true, (566923/1000000)⟩, ⟨areaIndex (0,2,7), true, (311169/1000000)⟩, ⟨areaIndex (4,5,7), true, (98583/1000000)⟩, ⟨areaIndex (3,5,7), true, (2263/10000)⟩, ⟨areaIndex (3,4,7), true, (123623/500000)⟩, ⟨areaIndex (2,5,7), true, (48717/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 43, [654, 13, 43], ⟨areaIndex (2,1,8), true, (181321/500000)⟩⟩, ⟨.polynomial 0, [7, 642, 636], ⟨areaIndex (3,4,9), true, (216623/500000)⟩⟩, ⟨.polynomial 45, [6, 639, 636], ⟨areaIndex (4,5,1), true, (284583/1000000)⟩⟩, ⟨.polynomial 46, [24, 635, 21], ⟨areaIndex (5,6,9), true, (76429/250000)⟩⟩, ⟨.polynomial 63, [28, 46, 20, 37, 629], ⟨areaIndex (0,1,6), true, (106723/1000000)⟩⟩, ⟨.polynomial 47, [7, 656, 6, 659, 620], ⟨areaIndex (2,4,6), true, (203157/1000000)⟩⟩, ⟨.polynomial 51, [3, 27, 25, 640, 559], ⟨areaIndex (4,5,7), true, (12323/125000)⟩⟩, ⟨.polynomial 12, [200, 640, 34, 652, 623], ⟨areaIndex (3,1,9), true, (180143/500000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (3,1,9), true, (180143/500000)⟩, ⟨areaIndex (4,5,7), true, (12323/125000)⟩, ⟨areaIndex (2,4,6), true, (203157/1000000)⟩, ⟨areaIndex (0,1,6), true, (106723/1000000)⟩, ⟨areaIndex (5,6,9), true, (76429/250000)⟩, ⟨areaIndex (4,5,1), true, (284583/1000000)⟩, ⟨areaIndex (3,4,9), true, (216623/500000)⟩, ⟨areaIndex (2,1,8), true, (181321/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 53, [11, 642, 678, 18, 8], ⟨areaIndex (0,1,7), true, (182621/1000000)⟩⟩, ⟨.polynomial 13, [663, 41, 660, 42, 36, 51, 638], ⟨areaIndex (1,6,9), true, (182589/1000000)⟩⟩, ⟨.polynomial 15, [659, 5, 7, 26, 655, 683, 33], ⟨areaIndex (0,5,6), true, (7641/50000)⟩⟩, ⟨.polynomial 16, [647, 27, 3, 684, 9, 6, 34], ⟨areaIndex (0,6,9), true, (2328/15625)⟩⟩, ⟨.polynomial 55, [648, 673, 4, 37, 10, 11, 35], ⟨areaIndex (2,8,9), true, (337269/1000000)⟩⟩, ⟨.polynomial 19, [686, 0, 678, 14, 47, 664, 640], ⟨areaIndex (4,6,8), true, (58403/250000)⟩⟩, ⟨.polynomial 21, [692, 645, 47, 655, 38, 646, 627], ⟨areaIndex (0,7,9), true, (78811/500000)⟩⟩, ⟨.polynomial 66, [263, 646, 17, 656, 208, 650, 38], ⟨areaIndex (2,7,9), true, (16471/125000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (2,7,9), true, (16471/125000)⟩, ⟨areaIndex (0,7,9), true, (78811/500000)⟩, ⟨areaIndex (4,6,8), true, (58403/250000)⟩, ⟨areaIndex (2,8,9), true, (337269/1000000)⟩, ⟨areaIndex (0,6,9), true, (2328/15625)⟩, ⟨areaIndex (0,5,6), true, (7641/50000)⟩, ⟨areaIndex (1,6,9), true, (182589/1000000)⟩, ⟨areaIndex (0,1,7), true, (182621/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 68, [697, 4, 667], ⟨areaIndex (0,2,9), true, (20937/62500)⟩⟩, ⟨.polynomial 24, [690, 682, 3], ⟨areaIndex (0,4,8), true, (104903/250000)⟩⟩, ⟨.polynomial 25, [688, 9, 652], ⟨areaIndex (0,5,1), true, (368621/1000000)⟩⟩, ⟨.polynomial 64, [689, 4, 651], ⟨areaIndex (0,5,9), true, (171811/500000)⟩⟩, ⟨.polynomial 26, [27, 4, 652], ⟨areaIndex (2,5,9), true, (104909/250000)⟩⟩, ⟨.polynomial 28, [675, 672, 11], ⟨areaIndex (2,1,9), true, (368589/1000000)⟩⟩, ⟨.polynomial 61, [15, 659, 656], ⟨areaIndex (4,5,1), true, (35573/125000)⟩⟩, ⟨.polynomial 32, [4], ⟨areaIndex (0,3,1), true, (368621/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (0,3,1), true, (368621/1000000)⟩, ⟨areaIndex (4,5,1), true, (35573/125000)⟩, ⟨areaIndex (2,1,9), true, (368589/1000000)⟩, ⟨areaIndex (2,5,9), true, (104909/250000)⟩, ⟨areaIndex (0,5,9), true, (171811/500000)⟩, ⟨areaIndex (0,5,1), true, (368621/1000000)⟩, ⟨areaIndex (0,4,8), true, (104903/250000)⟩, ⟨areaIndex (0,2,9), true, (20937/62500)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 33, [1], ⟨areaIndex (3,4,1), false, (89427/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [655, 19, 698, 706, 16, 35, 662], ⟨areaIndex (1,6,7), true, (40877/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [652, 38, 699, 42, 696, 31, 19], ⟨areaIndex (5,6,7), true, (3449/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [652, 38, 16, 43, 3, 8], ⟨areaIndex (0,1,6), true, (5337/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [652, 671, 0, 44, 13, 669, 659], ⟨areaIndex (6,7,9), true, (6397/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, true⟩, [645, 663, 39, 36, 646, 642], ⟨areaIndex (3,5,7), false, (451663/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [645, 20, 681, 684, 687, 9], ⟨areaIndex (2,5,6), true, (104349/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [643, 663, 672, 36, 224, 688, 9], ⟨areaIndex (2,1,7), true, (46749/125000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (2,1,7), true, (46749/125000)⟩, ⟨areaIndex (2,5,6), true, (104349/500000)⟩, ⟨areaIndex (3,5,7), false, (451663/1000000)⟩, ⟨areaIndex (6,7,9), true, (6397/62500)⟩, ⟨areaIndex (0,1,6), true, (5337/50000)⟩, ⟨areaIndex (5,6,7), true, (3449/31250)⟩, ⟨areaIndex (1,6,7), true, (40877/250000)⟩, ⟨areaIndex (3,4,1), false, (89427/125000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [644, 664, 673, 37, 240, 1, 683], ⟨areaIndex (2,6,7), true, (11097/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [586, 7, 6, 667, 690, 2], ⟨areaIndex (2,5,7), true, (194871/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (2,5,7), true, (194871/1000000)⟩, ⟨areaIndex (2,6,7), true, (11097/100000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-20937/62500),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-368621/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-104903/250000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-171811/500000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-104909/250000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-368589/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((89427/125000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-76429/250000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-11097/100000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-6397/62500),[])]
def factor15 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-46749/125000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (8520561/6250000)
end CoordinateRelation30
def factor30 : Polynomial := [((-22790669/25000000),[2]), ((22790669/25000000),[1]), ((8520561/6250000),[2, 9]), ((-8520561/6250000),[1, 9])]
def factor31 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-305443/1000000),[])]
def factor33 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor34 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((89427/125000),[])]
def factor35 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-194871/1000000),[])]
def factor36 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,9), true, (20937/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((20937/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (368621/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((368621/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (104903/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((104903/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (171811/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((171811/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (104909/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((104909/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,9), true, (368589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((368589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (89427/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((89427/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (76429/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((76429/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (11097/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((11097/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,9), true, (6397/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((6397/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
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
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (46749/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((46749/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (2789/5000) (3049/10000) (8520561/6250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (2789/5000) (311169/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (311169/1000000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (451663/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((451663/1000000):ℚ):ℝ) at hU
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
  · have he := hb (⟨areaIndex (2,3,1), true, (305443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((305443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,1), true, (35573/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((35573/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (194871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((194871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((32007/200000),(396727/1000000)), ((33203/125000),(482527/1000000)), ((147053/200000),(168987/200000)), ((9002/15625),(759783/1000000)), ((147053/200000),(168987/200000)), ((592193/1000000),(207343/250000)), ((223761/1000000),(75167/200000)), ((50163/200000),(55431/125000)), ((435187/1000000),(569423/1000000)), ((699701/1000000),(52073/62500)), ((113569/125000),1), ((32007/200000),(347023/1000000)), ((145063/500000),(85587/200000)), ((432159/500000),1)]

def box0 : Box := [((15803/125000),(111247/250000)), ((208067/1000000),(12761/25000)), ((180141/250000),(430041/500000)), ((136509/250000),(791067/1000000)), ((180141/250000),(430041/500000)), ((138753/250000),(109197/125000)), ((78411/500000),(23149/50000)), ((6857/31250),(16253/31250)), ((327437/1000000),(122229/200000)), ((616873/1000000),(427643/500000)), ((27587/31250),1), ((71317/500000),(74291/200000)), ((124467/1000000),(220223/500000)), ((142997/200000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(208067/1000000)⟩, ⟨1,0,false,(111247/250000)⟩, ⟨1,5,true,(138753/250000)⟩, ⟨2,3,true,(136509/250000)⟩, ⟨2,11,false,(74291/200000)⟩, ⟨3,12,false,(466731/1000000)⟩, ⟨4,11,true,(71317/500000)⟩, ⟨5,12,false,(220223/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((15803/125000),(111247/250000)), ((208067/1000000),(12761/25000)), ((180141/250000),(428289/500000)), ((136509/250000),(777621/1000000)), ((180141/250000),(430041/500000)), ((138753/250000),(423169/500000)), ((78411/500000),(23149/50000)), ((6857/31250),(16253/31250)), ((327437/1000000),(122229/200000)), ((616873/1000000),(427643/500000)), ((88851/100000),1), ((71317/500000),(74291/200000)), ((127429/500000),(220223/500000)), ((415029/500000),1)]
def cutGroup1 : List Cut := [⟨6,12,true,(127429/500000)⟩, ⟨6,13,true,(795841/1000000)⟩, ⟨7,2,false,(428289/500000)⟩, ⟨7,10,true,(88851/100000)⟩, ⟨8,3,false,(777621/1000000)⟩, ⟨9,5,false,(858721/1000000)⟩, ⟨9,13,true,(415029/500000)⟩, ⟨10,5,false,(423169/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((15803/125000),(111247/250000)), ((208067/1000000),(12761/25000)), ((180141/250000),(428289/500000)), ((136509/250000),(777621/1000000)), ((180141/250000),(430041/500000)), ((138753/250000),(423169/500000)), ((190109/1000000),(25119/62500)), ((110983/500000),(61859/125000)), ((337863/1000000),(122229/200000)), ((321263/500000),(423169/500000)), ((88851/100000),1), ((71317/500000),(74291/200000)), ((127429/500000),(220223/500000)), ((415029/500000),1)]
def cutGroup2 : List Cut := [⟨11,7,false,(61859/125000)⟩, ⟨12,9,false,(423169/500000)⟩, ⟨13,6,false,(438207/1000000)⟩, ⟨14,8,true,(337863/1000000)⟩, ⟨15,9,true,(321263/500000)⟩, ⟨16,7,true,(110983/500000)⟩, ⟨17,6,true,(190109/1000000)⟩, ⟨18,6,false,(25119/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((28681/200000),(111247/250000)), ((208067/1000000),(12761/25000)), ((180141/250000),(853363/1000000)), ((136509/250000),(777621/1000000)), ((180141/250000),(428289/500000)), ((138753/250000),(423169/500000)), ((190109/1000000),(25119/62500)), ((110983/500000),(61859/125000)), ((202957/500000),(120467/200000)), ((129367/200000),(423169/500000)), ((88851/100000),1), ((28681/200000),(74291/200000)), ((127429/500000),(220223/500000)), ((415029/500000),1)]
def cutGroup3 : List Cut := [⟨19,8,true,(44387/125000)⟩, ⟨20,8,true,(202957/500000)⟩, ⟨21,8,false,(120467/200000)⟩, ⟨21,9,true,(129367/200000)⟩, ⟨22,4,false,(428289/500000)⟩, ⟨23,0,true,(28681/200000)⟩, ⟨24,11,true,(28681/200000)⟩, ⟨25,2,false,(853363/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((144119/1000000),(412651/1000000)), ((128133/500000),(12761/25000)), ((180141/250000),(853363/1000000)), ((136509/250000),(777621/1000000)), ((180141/250000),(853363/1000000)), ((280559/500000),(844613/1000000)), ((190109/1000000),(25119/62500)), ((110983/500000),(61859/125000)), ((202957/500000),(120467/200000)), ((83587/125000),(423169/500000)), ((88851/100000),1), ((28681/200000),(74291/200000)), ((127429/500000),(220223/500000)), ((415029/500000),1)]
def cutGroup4 : List Cut := [⟨26,4,false,(853363/1000000)⟩, ⟨27,5,false,(844613/1000000)⟩, ⟨28,5,true,(280559/500000)⟩, ⟨29,0,false,(5343/12500)⟩, ⟨30,9,true,(83587/125000)⟩, ⟨31,0,true,(144119/1000000)⟩, ⟨0,1,true,(128133/500000)⟩, ⟨1,0,false,(412651/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((144119/1000000),(412651/1000000)), ((128133/500000),(491727/1000000)), ((180141/250000),(853363/1000000)), ((563017/1000000),(777621/1000000)), ((731213/1000000),(853363/1000000)), ((576081/1000000),(844613/1000000)), ((190109/1000000),(25119/62500)), ((110983/500000),(61859/125000)), ((202957/500000),(120467/200000)), ((83587/125000),(423169/500000)), ((88851/100000),1), ((155753/1000000),(358009/1000000)), ((11119/40000),(433727/1000000)), ((415029/500000),1)]
def cutGroup5 : List Cut := [⟨1,5,true,(576081/1000000)⟩, ⟨2,3,true,(563017/1000000)⟩, ⟨2,11,false,(358009/1000000)⟩, ⟨4,11,true,(155753/1000000)⟩, ⟨32,1,false,(491727/1000000)⟩, ⟨5,12,false,(433727/1000000)⟩, ⟨33,4,true,(731213/1000000)⟩, ⟨6,12,true,(11119/40000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((144119/1000000),(412651/1000000)), ((128133/500000),(491727/1000000)), ((180141/250000),(850451/1000000)), ((563017/1000000),(153327/200000)), ((731213/1000000),(853363/1000000)), ((576081/1000000),(83837/100000)), ((190109/1000000),(25119/62500)), ((110983/500000),(468679/1000000)), ((202957/500000),(120467/200000)), ((83587/125000),(423169/500000)), ((14002/15625),1), ((155753/1000000),(358009/1000000)), ((11119/40000),(433727/1000000)), ((424707/500000),1)]
def cutGroup6 : List Cut := [⟨7,2,false,(850451/1000000)⟩, ⟨7,10,true,(14002/15625)⟩, ⟨8,3,false,(769451/1000000)⟩, ⟨34,3,false,(153327/200000)⟩, ⟨9,5,false,(168401/200000)⟩, ⟨9,13,true,(424707/500000)⟩, ⟨10,5,false,(83837/100000)⟩, ⟨11,7,false,(468679/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((144119/1000000),(412651/1000000)), ((128133/500000),(491727/1000000)), ((180141/250000),(850451/1000000)), ((563017/1000000),(153327/200000)), ((731213/1000000),(853363/1000000)), ((576081/1000000),(83837/100000)), ((212219/1000000),(192423/500000)), ((23933/100000),(461919/1000000)), ((425317/1000000),(583549/1000000)), ((83587/125000),(83837/100000)), ((14002/15625),1), ((155753/1000000),(358009/1000000)), ((11119/40000),(433727/1000000)), ((424707/500000),1)]
def cutGroup7 : List Cut := [⟨12,9,false,(83837/100000)⟩, ⟨35,8,false,(600041/1000000)⟩, ⟨36,7,false,(461919/1000000)⟩, ⟨16,7,true,(23933/100000)⟩, ⟨17,6,true,(212219/1000000)⟩, ⟨18,6,false,(192423/500000)⟩, ⟨20,8,true,(425317/1000000)⟩, ⟨21,8,false,(583549/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((39129/250000),(412651/1000000)), ((128133/500000),(491727/1000000)), ((731213/1000000),(847571/1000000)), ((563017/1000000),(153327/200000)), ((731213/1000000),(847571/1000000)), ((576081/1000000),(836727/1000000)), ((212219/1000000),(192423/500000)), ((23933/100000),(461919/1000000)), ((425317/1000000),(583549/1000000)), ((679671/1000000),(83837/100000)), ((14002/15625),1), ((39129/250000),(358009/1000000)), ((11119/40000),(433727/1000000)), ((424707/500000),1)]
def cutGroup8 : List Cut := [⟨21,9,true,(679671/1000000)⟩, ⟨22,2,true,(731213/1000000)⟩, ⟨22,4,false,(850451/1000000)⟩, ⟨23,0,true,(39129/250000)⟩, ⟨24,11,true,(39129/250000)⟩, ⟨25,2,false,(847571/1000000)⟩, ⟨26,4,false,(847571/1000000)⟩, ⟨27,5,false,(836727/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((157279/1000000),(396727/1000000)), ((33203/125000),(491727/1000000)), ((731213/1000000),(847571/1000000)), ((9002/15625),(153327/200000)), ((731213/1000000),(847571/1000000)), ((592193/1000000),(836727/1000000)), ((212219/1000000),(192423/500000)), ((23933/100000),(461919/1000000)), ((425317/1000000),(583549/1000000)), ((679671/1000000),(83837/100000)), ((14002/15625),1), ((39129/250000),(347023/1000000)), ((11119/40000),(433727/1000000)), ((424707/500000),1)]
def cutGroup9 : List Cut := [⟨28,5,true,(36067/62500)⟩, ⟨31,0,true,(157279/1000000)⟩, ⟨0,1,true,(33203/125000)⟩, ⟨1,0,false,(401813/1000000)⟩, ⟨1,5,true,(592193/1000000)⟩, ⟨2,3,true,(9002/15625)⟩, ⟨2,11,false,(347023/1000000)⟩, ⟨3,0,false,(396727/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((157279/1000000),(396727/1000000)), ((33203/125000),(482527/1000000)), ((731213/1000000),(105843/125000)), ((9002/15625),(95089/125000)), ((147053/200000),(847571/1000000)), ((592193/1000000),(836727/1000000)), ((212219/1000000),(192423/500000)), ((23933/100000),(461919/1000000)), ((425317/1000000),(583549/1000000)), ((679671/1000000),(83837/100000)), ((113569/125000),1), ((2497/15625),(347023/1000000)), ((145063/500000),(85587/200000)), ((424707/500000),1)]
def cutGroup10 : List Cut := [⟨4,11,true,(2497/15625)⟩, ⟨32,1,false,(482527/1000000)⟩, ⟨5,12,false,(85587/200000)⟩, ⟨33,4,true,(147053/200000)⟩, ⟨6,12,true,(145063/500000)⟩, ⟨7,2,false,(105843/125000)⟩, ⟨7,10,true,(113569/125000)⟩, ⟨8,3,false,(95089/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((157279/1000000),(396727/1000000)), ((33203/125000),(482527/1000000)), ((731213/1000000),(105843/125000)), ((9002/15625),(759783/1000000)), ((147053/200000),(847571/1000000)), ((592193/1000000),(207343/250000)), ((223761/1000000),(192423/500000)), ((50163/200000),(55431/125000)), ((425317/1000000),(583549/1000000)), ((679671/1000000),(52073/62500)), ((113569/125000),1), ((2497/15625),(347023/1000000)), ((145063/500000),(85587/200000)), ((432159/500000),1)]
def cutGroup11 : List Cut := [⟨34,3,false,(759783/1000000)⟩, ⟨9,5,false,(207343/250000)⟩, ⟨9,13,true,(432159/500000)⟩, ⟨11,7,false,(451577/1000000)⟩, ⟨12,9,false,(52073/62500)⟩, ⟨36,7,false,(55431/125000)⟩, ⟨16,7,true,(50163/200000)⟩, ⟨17,6,true,(223761/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((32007/200000),(396727/1000000)), ((33203/125000),(482527/1000000)), ((147053/200000),(105843/125000)), ((9002/15625),(759783/1000000)), ((147053/200000),(105843/125000)), ((592193/1000000),(207343/250000)), ((223761/1000000),(75167/200000)), ((50163/200000),(55431/125000)), ((435187/1000000),(569423/1000000)), ((699701/1000000),(52073/62500)), ((113569/125000),1), ((32007/200000),(347023/1000000)), ((145063/500000),(85587/200000)), ((432159/500000),1)]
def cutGroup12 : List Cut := [⟨18,6,false,(75167/200000)⟩, ⟨20,8,true,(435187/1000000)⟩, ⟨21,8,false,(569423/1000000)⟩, ⟨21,9,true,(699701/1000000)⟩, ⟨22,2,true,(147053/200000)⟩, ⟨22,4,false,(105843/125000)⟩, ⟨23,0,true,(32007/200000)⟩, ⟨24,11,true,(32007/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨25,2,false,(168987/200000)⟩, ⟨26,4,false,(168987/200000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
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
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCQS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  exact coordinate_bounds p hbox hs hstate80


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,5,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-395416611059/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-6015097707/62500000000))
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
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((5151415479/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-37112271037/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-100456072227/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-283022305959/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-286271400083/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-123010234467/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-267935207917/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((142842547/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-35943/100000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-28316454867/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-5708288429/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,1,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4924225401/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-165571374767/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-68600414209/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((2727753469/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-80241014263/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,7,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-199913558973/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,5,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (16587271031/40000000000)⟩, ⟨areaIndex (4,5,1), false, (16855235231/40000000000)⟩, ⟨areaIndex (3,1,8), false, (94943532503/200000000000)⟩, ⟨areaIndex (3,5,9), false, (554809/1000000)⟩, ⟨areaIndex (3,5,1), false, (168987/200000)⟩, ⟨areaIndex (3,4,9), false, (602944044837/1000000000000)⟩, ⟨areaIndex (3,4,1), false, (155641128783/200000000000)⟩, ⟨areaIndex (2,1,9), false, (3517171873/7812500000)⟩, ⟨areaIndex (2,5,1), false, (24471813993/31250000000)⟩, ⟨areaIndex (2,4,9), false, (2813514499/3906250000)⟩, ⟨areaIndex (2,4,1), false, (101360936433/125000000000)⟩, ⟨areaIndex (2,3,1), false, (120116080673/250000000000)⟩, ⟨areaIndex (2,3,4), false, (440150649513/1000000000000)⟩, ⟨areaIndex (0,1,8), false, (669337/1000000)⟩, ⟨areaIndex (0,5,9), false, (93204028337/200000000000)⟩, ⟨areaIndex (0,5,8), false, (167993/200000)⟩, ⟨areaIndex (0,5,1), false, (113109251619/200000000000)⟩, ⟨areaIndex (0,4,8), false, (149937/250000)⟩, ⟨areaIndex (0,3,1), false, (113109251619/200000000000)⟩, ⟨areaIndex (0,3,5), false, (168987/200000)⟩, ⟨areaIndex (0,3,4), false, (8793571517/12500000000)⟩, ⟨areaIndex (0,2,9), false, (185074363/390625000)⟩, ⟨areaIndex (0,2,5), false, (78288004827/125000000000)⟩, ⟨areaIndex (0,2,4), false, (35744457657/62500000000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,9), true, (20809150799/200000000000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,8), true, (165571374767/500000000000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (509678748141/1000000000000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (113250099101/1000000000000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (147053/200000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (267229313101/1000000000000)⟩, ⟨areaIndex (3,4,6), true, (54695439213/200000000000)⟩, ⟨areaIndex (3,4,1), true, (23144764769/40000000000)⟩, ⟨areaIndex (3,4,5), true, (31013/200000)⟩, ⟨areaIndex (2,8,9), true, (37695770667/100000000000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,8), true, (32951023127/100000000000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,8), true, (37532636077/125000000000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,9), true, (47871320819/100000000000)⟩, ⟨areaIndex (2,4,1), true, (116888240749/200000000000)⟩, ⟨areaIndex (2,4,5), true, (30265195317/125000000000)⟩, ⟨areaIndex (2,3,9), true, (54611500671/250000000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (126369/500000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,8), true, (36540656391/62500000000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (3706428483/12500000000)⟩, ⟨areaIndex (0,3,9), true, (458904114217/1000000000000)⟩, ⟨areaIndex (0,3,8), true, (3635002983/25000000000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (147053/200000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (68156599487/200000000000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (16587271031/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((16587271031/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (16855235231/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((16855235231/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (94943532503/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((94943532503/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (554809/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((554809/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (168987/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((168987/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (602944044837/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((602944044837/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (155641128783/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((155641128783/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (3517171873/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((3517171873/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (24471813993/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((24471813993/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (2813514499/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((2813514499/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (101360936433/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((101360936433/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (120116080673/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((120116080673/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (440150649513/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((440150649513/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (669337/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((669337/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (93204028337/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((93204028337/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (167993/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((167993/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (113109251619/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((113109251619/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (149937/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((149937/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (113109251619/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((113109251619/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (168987/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((168987/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (8793571517/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((8793571517/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (185074363/390625000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((185074363/390625000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (78288004827/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((78288004827/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (35744457657/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((35744457657/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,9) true (20809150799/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-20809150799/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (165571374767/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-165571374767/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (509678748141/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-509678748141/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,8) true (113250099101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 8 false
              [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10])] ((-113250099101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (147053/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-147053/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (267229313101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-267229313101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (54695439213/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-54695439213/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (23144764769/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23144764769/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31013/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31013/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (37695770667/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-37695770667/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (32951023127/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-32951023127/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (37532636077/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-37532636077/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (47871320819/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-47871320819/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (116888240749/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-116888240749/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (30265195317/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-30265195317/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,9) true (54611500671/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-54611500671/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (126369/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-126369/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (36540656391/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-36540656391/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (3706428483/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-3706428483/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (458904114217/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-458904114217/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (3635002983/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-3635002983/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (147053/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-147053/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (68156599487/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-68156599487/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 6 9 2 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (1,6,3,4,5) true (1485961/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 6 3 4 5 true (38/125) (261/500) (393/1000) (1485961/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,6,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,6,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (6,3,4) true (261/500) (54695439213/200000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (6,3,4) true (54695439213/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 3 4 false
              [(-1,[2, 3]), (1,[2, 7]), (1,[3, 6]), (-1,[7])] ((-54695439213/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,5) true (393/1000) (31013/200000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,5) true (31013/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31013/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 73, 66], ⟨areaIndex (2,4,6), false, (48239/125000)⟩⟩, ⟨.polynomial 1, [67, 62, 34], ⟨areaIndex (0,4,8), true, (1197/4000)⟩⟩, ⟨.polynomial 2, [52, 50, 27], ⟨areaIndex (2,1,9), true, (58009/200000)⟩⟩, ⟨.polynomial 2, [10, 53, 51], ⟨areaIndex (1,6,9), false, (132099/500000)⟩⟩, ⟨.polynomial 3, [47, 42, 36], ⟨areaIndex (3,4,9), true, (453229/1000000)⟩⟩, ⟨.polynomial 4, [8, 43, 31], ⟨areaIndex (3,5,7), false, (368809/1000000)⟩⟩, ⟨.polynomial 5, [78, 72, 76, 73, 26], ⟨areaIndex (0,5,6), true, (341/2500)⟩⟩, ⟨.polynomial 6, [79, 68, 76, 0, 22], ⟨areaIndex (0,3,6), true, (52509/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,6), true, (52509/500000)⟩, ⟨areaIndex (0,5,6), true, (341/2500)⟩, ⟨areaIndex (3,5,7), false, (368809/1000000)⟩, ⟨areaIndex (3,4,9), true, (453229/1000000)⟩, ⟨areaIndex (1,6,9), false, (132099/500000)⟩, ⟨areaIndex (2,1,9), true, (58009/200000)⟩, ⟨areaIndex (0,4,8), true, (1197/4000)⟩, ⟨areaIndex (2,4,6), false, (48239/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [75, 69, 74, 72, 25], ⟨areaIndex (0,5,6), true, (136637/1000000)⟩⟩, ⟨.polynomial 8, [68, 57, 66, 59, 16], ⟨areaIndex (2,3,6), true, (2569/25000)⟩⟩, ⟨.polynomial 9, [65, 58, 64, 60, 17], ⟨areaIndex (2,4,6), true, (219621/1000000)⟩⟩, ⟨.polynomial 10, [64, 59, 62, 61, 18], ⟨areaIndex (2,5,6), true, (100499/500000)⟩⟩, ⟨.polynomial 11, [71, 54, 70, 57, 14], ⟨areaIndex (2,3,4), true, (42003/250000)⟩⟩, ⟨.polynomial 11, [72, 55, 71, 58, 25], ⟨areaIndex (3,1,8), true, (181207/1000000)⟩⟩, ⟨.polynomial 12, [88, 45, 79, 67, 30], ⟨areaIndex (2,5,7), true, (85081/500000)⟩⟩, ⟨.polynomial 13, [87, 46, 80, 56, 9], ⟨areaIndex (0,5,1), true, (370813/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,1), true, (370813/1000000)⟩, ⟨areaIndex (2,5,7), true, (85081/500000)⟩, ⟨areaIndex (3,1,8), true, (181207/1000000)⟩, ⟨areaIndex (2,3,4), true, (42003/250000)⟩, ⟨areaIndex (2,5,6), true, (100499/500000)⟩, ⟨areaIndex (2,4,6), true, (219621/1000000)⟩, ⟨areaIndex (2,3,6), true, (2569/25000)⟩, ⟨areaIndex (0,5,6), true, (136637/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [88, 47, 81, 57, 32], ⟨areaIndex (3,5,7), true, (120909/500000)⟩⟩, ⟨.polynomial 14, [63, 48, 0, 54, 21], ⟨areaIndex (4,5,7), true, (24229/250000)⟩⟩, ⟨.polynomial 15, [77, 47, 15, 59, 26], ⟨areaIndex (3,1,9), true, (152731/500000)⟩⟩, ⟨.polynomial 16, [69, 82, 67, 3, 16, 10, 41], ⟨areaIndex (1,6,9), true, (19971/125000)⟩⟩, ⟨.polynomial 17, [52, 92, 58, 87, 15, 85, 34], ⟨areaIndex (3,4,7), true, (296351/1000000)⟩⟩, ⟨.polynomial 18, [61, 85, 60, 5, 7, 12, 40], ⟨areaIndex (1,6,8), true, (134469/1000000)⟩⟩, ⟨.polynomial 19, [68, 84, 59, 14, 63, 88, 28], ⟨areaIndex (0,5,6), true, (2881/20000)⟩⟩, ⟨.polynomial 20, [57, 15, 4, 89, 18, 85, 29], ⟨areaIndex (0,6,9), true, (64159/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,6,9), true, (64159/500000)⟩, ⟨areaIndex (0,5,6), true, (2881/20000)⟩, ⟨areaIndex (1,6,8), true, (134469/1000000)⟩, ⟨areaIndex (3,4,7), true, (296351/1000000)⟩, ⟨areaIndex (1,6,9), true, (19971/125000)⟩, ⟨areaIndex (3,1,9), true, (152731/500000)⟩, ⟨areaIndex (4,5,7), true, (24229/250000)⟩, ⟨areaIndex (3,5,7), true, (120909/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [69, 72, 58, 14, 19, 74, 23], ⟨areaIndex (3,1,9), true, (161477/500000)⟩⟩, ⟨.polynomial 22, [91, 72, 86, 79, 23, 73, 46], ⟨areaIndex (4,6,8), true, (113349/500000)⟩⟩, ⟨.polynomial 23, [10, 64, 57, 94, 91, 1, 29], ⟨areaIndex (0,1,7), true, (3019/15625)⟩⟩, ⟨.polynomial 24, [99, 62, 11, 6, 98, 9, 31], ⟨areaIndex (0,4,7), true, (242989/1000000)⟩⟩, ⟨.polynomial 25, [88, 63, 81, 7, 87, 10, 32], ⟨areaIndex (2,4,7), true, (4738/15625)⟩⟩, ⟨.polynomial 26, [59, 77, 78, 56, 81, 9, 37], ⟨areaIndex (6,8,9), true, (47837/200000)⟩⟩, ⟨.polynomial 27, [102, 54, 14, 68, 101, 56, 34], ⟨areaIndex (0,7,9), true, (38113/250000)⟩⟩, ⟨.polynomial 28, [91, 55, 84, 69, 90, 57, 35], ⟨areaIndex (2,7,9), true, (67457/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,7,9), true, (67457/500000)⟩, ⟨areaIndex (0,7,9), true, (38113/250000)⟩, ⟨areaIndex (6,8,9), true, (47837/200000)⟩, ⟨areaIndex (2,4,7), true, (4738/15625)⟩, ⟨areaIndex (0,4,7), true, (242989/1000000)⟩, ⟨areaIndex (0,1,7), true, (3019/15625)⟩, ⟨areaIndex (4,6,8), true, (113349/500000)⟩, ⟨areaIndex (3,1,9), true, (161477/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [105, 98, 21], ⟨areaIndex (0,2,4), true, (405621/1000000)⟩⟩, ⟨.polynomial 30, [106, 9, 81], ⟨areaIndex (0,2,9), true, (157159/500000)⟩⟩, ⟨.polynomial 31, [26, 100, 78], ⟨areaIndex (0,3,4), true, (94299/200000)⟩⟩, ⟨.polynomial 32, [101, 96, 9], ⟨areaIndex (0,4,8), true, (206349/500000)⟩⟩, ⟨.polynomial 33, [8, 5, 68], ⟨areaIndex (0,4,9), true, (488441/1000000)⟩⟩, ⟨.polynomial 34, [102, 10, 68], ⟨areaIndex (0,5,1), true, (23701/62500)⟩⟩, ⟨.polynomial 35, [99, 14, 8], ⟨areaIndex (0,8,9), true, (460503/1000000)⟩⟩, ⟨.polynomial 36, [29, 89, 79], ⟨areaIndex (2,3,1), true, (7219/25000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,1), true, (7219/25000)⟩, ⟨areaIndex (0,8,9), true, (460503/1000000)⟩, ⟨areaIndex (0,5,1), true, (23701/62500)⟩, ⟨areaIndex (0,4,9), true, (488441/1000000)⟩, ⟨areaIndex (0,4,8), true, (206349/500000)⟩, ⟨areaIndex (0,3,4), true, (94299/200000)⟩, ⟨areaIndex (0,2,9), true, (157159/500000)⟩, ⟨areaIndex (0,2,4), true, (405621/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [11, 8, 72], ⟨areaIndex (2,4,9), true, (265573/500000)⟩⟩, ⟨.polynomial 38, [26, 9, 67], ⟨areaIndex (2,5,9), true, (99519/250000)⟩⟩, ⟨.polynomial 39, [92, 90, 22], ⟨areaIndex (2,1,9), true, (43221/125000)⟩⟩, ⟨.polynomial 40, [22, 81, 75], ⟨areaIndex (3,4,9), true, (482351/1000000)⟩⟩, ⟨.polynomial 41, [27, 82, 70], ⟨areaIndex (3,5,9), true, (213909/500000)⟩⟩, ⟨.polynomial 42, [27, 80, 76], ⟨areaIndex (4,5,1), true, (70729/250000)⟩⟩, ⟨.polynomial 43, [8], ⟨areaIndex (0,3,1), true, (23701/62500)⟩⟩, ⟨.polynomial 44, [1], ⟨areaIndex (3,4,1), false, (179271/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,1), false, (179271/250000)⟩, ⟨areaIndex (0,3,1), true, (23701/62500)⟩, ⟨areaIndex (4,5,1), true, (70729/250000)⟩, ⟨areaIndex (3,5,9), true, (213909/500000)⟩, ⟨areaIndex (3,4,9), true, (482351/1000000)⟩, ⟨areaIndex (2,1,9), true, (43221/125000)⟩, ⟨areaIndex (2,5,9), true, (99519/250000)⟩, ⟨areaIndex (2,4,9), true, (265573/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,9, true⟩, [71, 37, 114, 121, 14, 11], ⟨areaIndex (0,6,9), true, (65269/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [72, 38, 115, 122, 11, 102, 3], ⟨areaIndex (5,1,6), true, (386743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [71, 98, 1, 123, 15, 37, 6], ⟨areaIndex (3,4,6), true, (289283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [72, 99, 2, 124, 123, 111, 6], ⟨areaIndex (3,5,6), true, (381819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [72, 1, 118, 44, 117, 35, 34], ⟨areaIndex (5,6,7), true, (56629/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [72, 1, 30, 45, 6, 15], ⟨areaIndex (0,1,6), true, (13973/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 2, 31, 46, 18, 96, 90], ⟨areaIndex (4,6,8), true, (59367/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [73, 95, 1, 47, 24, 93, 79], ⟨areaIndex (6,7,9), true, (12847/125000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (6,7,9), true, (12847/125000)⟩, ⟨areaIndex (4,6,8), true, (59367/250000)⟩, ⟨areaIndex (0,1,6), true, (13973/125000)⟩, ⟨areaIndex (5,6,7), true, (56629/500000)⟩, ⟨areaIndex (3,5,6), true, (381819/1000000)⟩, ⟨areaIndex (3,4,6), true, (289283/1000000)⟩, ⟨areaIndex (5,1,6), true, (386743/1000000)⟩, ⟨areaIndex (0,6,9), true, (65269/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [73, 1, 117, 122, 19, 17], ⟨areaIndex (0,6,9), true, (36787/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [72, 85, 118, 34, 129, 126], ⟨areaIndex (0,3,6), true, (106343/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [72, 84, 27, 123, 25, 114, 17], ⟨areaIndex (2,4,7), true, (83107/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [72, 37, 120, 5, 134, 19, 117], ⟨areaIndex (2,3,6), true, (120199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [71, 100, 110, 0, 116, 106, 14], ⟨areaIndex (4,5,6), true, (2039/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [70, 93, 29, 2, 18, 95], ⟨areaIndex (1,7,9), true, (19381/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [70, 12, 112, 50, 70], ⟨areaIndex (2,5,6), false, (75839/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, true⟩, [71, 13, 113, 51, 20, 92], ⟨areaIndex (1,6,9), true, (90903/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,6,9), true, (90903/500000)⟩, ⟨areaIndex (2,5,6), false, (75839/250000)⟩, ⟨areaIndex (1,7,9), true, (19381/200000)⟩, ⟨areaIndex (4,5,6), true, (2039/10000)⟩, ⟨areaIndex (2,3,6), true, (120199/1000000)⟩, ⟨areaIndex (2,4,7), true, (83107/250000)⟩, ⟨areaIndex (0,3,6), true, (106343/1000000)⟩, ⟨areaIndex (0,6,9), true, (36787/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [71, 0, 112, 114, 119, 23], ⟨areaIndex (2,4,6), true, (230453/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [72, 1, 113, 115, 118, 23], ⟨areaIndex (2,5,6), true, (56399/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [73, 2, 114, 116, 53, 111, 22], ⟨areaIndex (3,4,6), true, (39721/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [74, 3, 115, 117, 127, 108, 22], ⟨areaIndex (3,5,6), true, (388583/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [75, 4, 116, 118, 78, 102], ⟨areaIndex (4,1,6), false, (209117/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [76, 5, 117, 119, 77, 98], ⟨areaIndex (5,1,6), false, (440349/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,4, true⟩, [75, 102, 108, 49, 57, 79], ⟨areaIndex (2,4,7), false, (94431/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,5, true⟩, [76, 103, 109, 50, 117, 74], ⟨areaIndex (3,5,7), false, (359741/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,5,7), false, (359741/1000000)⟩, ⟨areaIndex (2,4,7), false, (94431/200000)⟩, ⟨areaIndex (5,1,6), false, (440349/1000000)⟩, ⟨areaIndex (4,1,6), false, (209117/500000)⟩, ⟨areaIndex (3,5,6), true, (388583/1000000)⟩, ⟨areaIndex (3,4,6), true, (39721/125000)⟩, ⟨areaIndex (2,5,6), true, (56399/250000)⟩, ⟨areaIndex (2,4,6), true, (230453/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [75, 98, 110, 55, 12, 6, 120], ⟨areaIndex (2,6,7), true, (23957/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [76, 99, 111, 56, 113, 23, 9], ⟨areaIndex (1,6,7), true, (36189/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [74, 12, 106, 109, 140, 20, 17], ⟨areaIndex (0,6,7), true, (27339/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [5, 1, 22, 106, 128, 9], ⟨areaIndex (2,5,7), true, (113071/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [6, 2, 23, 107, 122, 121, 9], ⟨areaIndex (3,4,7), true, (59673/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [7, 3, 24, 108, 118, 9], ⟨areaIndex (3,5,7), true, (271177/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [8, 4, 25, 109, 82, 118], ⟨areaIndex (3,1,7), false, (42953/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [9, 5, 26, 110, 33, 18], ⟨areaIndex (4,5,7), true, (115829/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,5,7), true, (115829/1000000)⟩, ⟨areaIndex (3,1,7), false, (42953/100000)⟩, ⟨areaIndex (3,5,7), true, (271177/1000000)⟩, ⟨areaIndex (3,4,7), true, (59673/200000)⟩, ⟨areaIndex (2,5,7), true, (113071/500000)⟩, ⟨areaIndex (0,6,7), true, (27339/250000)⟩, ⟨areaIndex (1,6,7), true, (36189/200000)⟩, ⟨areaIndex (2,6,7), true, (23957/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 1,6, true⟩, [10, 6, 27, 111, 10], ⟨areaIndex (1,6,7), false, (234091/1000000)⟩⟩, ⟨.polynomial 45, [31, 82], ⟨areaIndex (4,1,6), true, (17317/62500)⟩⟩, ⟨.polynomial 46, [22, 132, 122], ⟨areaIndex (2,3,1), true, (306199/1000000)⟩⟩, ⟨.polynomial 47, [18, 133, 1], ⟨areaIndex (2,4,1), true, (24021/40000)⟩⟩, ⟨.polynomial 48, [25, 52, 116], ⟨areaIndex (2,4,9), true, (280171/500000)⟩⟩, ⟨.polynomial 49, [19, 135, 35], ⟨areaIndex (2,5,1), true, (705339/1000000)⟩⟩, ⟨.polynomial 50, [10, 54, 112], ⟨areaIndex (2,5,9), true, (56757/125000)⟩⟩, ⟨.polynomial 51, [137, 14, 13], ⟨areaIndex (2,1,7), true, (39373/100000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,1,7), true, (39373/100000)⟩, ⟨areaIndex (2,5,9), true, (56757/125000)⟩, ⟨areaIndex (2,5,1), true, (705339/1000000)⟩, ⟨areaIndex (2,4,9), true, (280171/500000)⟩, ⟨areaIndex (2,4,1), true, (24021/40000)⟩, ⟨areaIndex (2,3,1), true, (306199/1000000)⟩, ⟨areaIndex (4,1,6), true, (17317/62500)⟩, ⟨areaIndex (1,6,7), false, (234091/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [138, 136, 24], ⟨areaIndex (2,1,9), true, (183903/500000)⟩⟩, ⟨.polynomial 3, [12, 127, 121], ⟨areaIndex (3,4,9), true, (96873/200000)⟩⟩, ⟨.polynomial 4, [12, 128, 116], ⟨areaIndex (3,5,9), true, (457177/1000000)⟩⟩, ⟨.polynomial 52, [11, 126, 122], ⟨areaIndex (4,5,1), true, (301829/1000000)⟩⟩, ⟨.polynomial 53, [123, 39, 18], ⟨areaIndex (5,1,6), true, (387203/1000000)⟩⟩, ⟨.polynomial 54, [40, 119, 37], ⟨areaIndex (5,6,9), true, (154517/500000)⟩⟩, ⟨.polynomial 55, [47, 71, 36, 56, 113], ⟨areaIndex (0,1,6), true, (112379/1000000)⟩⟩, ⟨.polynomial 10, [9, 143, 8, 145, 102], ⟨areaIndex (2,5,6), true, (119751/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,5,6), true, (119751/500000)⟩, ⟨areaIndex (0,1,6), true, (112379/1000000)⟩, ⟨areaIndex (5,6,9), true, (154517/500000)⟩, ⟨areaIndex (5,1,6), true, (387203/1000000)⟩, ⟨areaIndex (4,5,1), true, (301829/1000000)⟩, ⟨areaIndex (3,5,9), true, (457177/1000000)⟩, ⟨areaIndex (3,4,9), true, (96873/200000)⟩, ⟨areaIndex (2,1,9), true, (183903/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [13, 138, 154, 141, 98], ⟨areaIndex (2,3,4), true, (173341/1000000)⟩⟩, ⟨.polynomial 56, [169, 5, 59, 143, 101], ⟨areaIndex (0,4,5), true, (332247/1000000)⟩⟩, ⟨.polynomial 13, [170, 129, 163, 139, 26], ⟨areaIndex (0,5,1), true, (1188/3125)⟩⟩, ⟨.polynomial 57, [52, 7, 0, 144, 103], ⟨areaIndex (0,4,1), true, (395801/1000000)⟩⟩, ⟨.polynomial 58, [5, 27, 25, 150, 19], ⟨areaIndex (0,2,6), true, (100949/1000000)⟩⟩, ⟨.polynomial 59, [5, 141, 151, 33, 31], ⟨areaIndex (2,3,6), true, (132649/1000000)⟩⟩, ⟨.polynomial 60, [152, 8, 150, 9, 98], ⟨areaIndex (2,5,6), true, (245081/1000000)⟩⟩, ⟨.polynomial 60, [153, 9, 151, 10, 40], ⟨areaIndex (1,6,9), true, (42689/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,6,9), true, (42689/200000)⟩, ⟨areaIndex (2,5,6), true, (245081/1000000)⟩, ⟨areaIndex (2,3,6), true, (132649/1000000)⟩, ⟨areaIndex (0,2,6), true, (100949/1000000)⟩, ⟨areaIndex (0,4,1), true, (395801/1000000)⟩, ⟨areaIndex (0,5,1), true, (1188/3125)⟩, ⟨areaIndex (0,4,5), true, (332247/1000000)⟩, ⟨areaIndex (2,3,4), true, (173341/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [16, 136, 72, 139, 33], ⟨areaIndex (1,7,9), true, (52063/500000)⟩⟩, ⟨.polynomial 62, [17, 52, 32, 136, 24], ⟨areaIndex (2,5,7), true, (119041/500000)⟩⟩, ⟨.polynomial 63, [29, 137, 28, 141, 27], ⟨areaIndex (4,5,7), true, (61657/500000)⟩⟩, ⟨.polynomial 64, [136, 182, 18, 179, 20, 60, 115], ⟨areaIndex (0,3,9), true, (576261/1000000)⟩⟩, ⟨.polynomial 17, [140, 180, 146, 10, 18, 173, 122], ⟨areaIndex (3,4,7), true, (61939/200000)⟩⟩, ⟨.polynomial 19, [155, 14, 17, 51, 150, 175, 61], ⟨areaIndex (0,5,6), true, (8221/50000)⟩⟩, ⟨.polynomial 65, [155, 37, 145, 8, 1, 160, 31], ⟨areaIndex (2,4,6), true, (16071/62500)⟩⟩, ⟨.polynomial 66, [152, 159, 140, 9, 20, 161, 48], ⟨areaIndex (3,1,9), true, (406233/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,1,9), true, (406233/1000000)⟩, ⟨areaIndex (2,4,6), true, (16071/62500)⟩, ⟨areaIndex (0,5,6), true, (8221/50000)⟩, ⟨areaIndex (3,4,7), true, (61939/200000)⟩, ⟨areaIndex (0,3,9), true, (576261/1000000)⟩, ⟨areaIndex (4,5,7), true, (61657/500000)⟩, ⟨areaIndex (2,5,7), true, (119041/500000)⟩, ⟨areaIndex (1,7,9), true, (52063/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [43, 133, 12, 160, 178, 23, 27], ⟨areaIndex (0,1,6), false, (226897/1000000)⟩⟩, ⟨.polynomial 23, [14, 151, 144, 5, 178, 1, 116], ⟨areaIndex (0,1,7), true, (45683/200000)⟩⟩, ⟨.polynomial 68, [17, 9, 30, 152, 31, 146, 66], ⟨areaIndex (2,7,9), true, (28553/200000)⟩⟩, ⟨.polynomial 69, [5, 2, 45], ⟨areaIndex (0,5,1), false, (251413/500000)⟩⟩, ⟨.polynomial 34, [181, 2, 147], ⟨areaIndex (0,5,1), true, (82883/200000)⟩⟩, ⟨.polynomial 70, [14, 167, 24], ⟨areaIndex (2,5,1), true, (181321/250000)⟩⟩, ⟨.polynomial 71, [126, 12, 149], ⟨areaIndex (2,1,7), false, (452017/1000000)⟩⟩, ⟨.polynomial 38, [13, 4, 145], ⟨areaIndex (2,5,9), true, (473847/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,5,9), true, (473847/1000000)⟩, ⟨areaIndex (2,1,7), false, (452017/1000000)⟩, ⟨areaIndex (2,5,1), true, (181321/250000)⟩, ⟨areaIndex (0,5,1), true, (82883/200000)⟩, ⟨areaIndex (0,5,1), false, (251413/500000)⟩, ⟨areaIndex (2,7,9), true, (28553/200000)⟩, ⟨areaIndex (0,1,7), true, (45683/200000)⟩, ⟨areaIndex (0,1,6), false, (226897/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [170, 168, 16], ⟨areaIndex (2,1,9), true, (79889/200000)⟩⟩, ⟨.polynomial 42, [14, 156, 152], ⟨areaIndex (4,5,1), true, (154657/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [145, 11, 188, 21, 5, 4, 0], ⟨areaIndex (5,1,6), true, (42421/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [7, 154, 9, 188, 195, 164], ⟨areaIndex (3,5,7), true, (271981/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,7, true⟩, [132, 1, 174, 21, 18, 5], ⟨areaIndex (2,6,7), false, (125201/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, true⟩, [133, 2, 175, 22, 4, 154], ⟨areaIndex (1,6,9), true, (113713/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [133, 0, 174, 176, 8, 6], ⟨areaIndex (2,5,6), true, (247711/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [130, 153, 165, 3, 25, 0, 175], ⟨areaIndex (2,6,7), true, (125579/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,6,7), true, (125579/1000000)⟩, ⟨areaIndex (2,5,6), true, (247711/1000000)⟩, ⟨areaIndex (1,6,9), true, (113713/500000)⟩, ⟨areaIndex (2,6,7), false, (125201/1000000)⟩, ⟨areaIndex (3,5,7), true, (271981/1000000)⟩, ⟨areaIndex (5,1,6), true, (42421/100000)⟩, ⟨areaIndex (4,5,1), true, (154657/500000)⟩, ⟨areaIndex (2,1,9), true, (79889/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCQS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 0) (u := 3) (low := (125579/1000000)) (high := (125201/1000000))
    hstate15 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc hEHQ hACP hAEP hAPR hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCQS hEQS
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmmmmpm
