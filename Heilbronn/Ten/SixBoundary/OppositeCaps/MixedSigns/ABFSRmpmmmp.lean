module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSBoundsRmpmmm

/-! The scalar contradiction of the AB/FS route Rmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmmmp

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩⟩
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
  have hf14 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,8,1) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb16 := (Bracket.fact (5,6,0) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb17 := (Bracket.fact (7,8,1) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb18 := (Bracket.fact (6,9,3) false) :: tb17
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
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (243477630971/500000000000)⟩, ⟨areaIndex (3,1,8), false, (13468427871/25000000000)⟩, ⟨areaIndex (3,5,1), false, (430041/500000)⟩, ⟨areaIndex (3,4,1), false, (203530746231/250000000000)⟩, ⟨areaIndex (2,7,9), false, (243339/500000)⟩, ⟨areaIndex (2,1,7), false, (53160510309/100000000000)⟩, ⟨areaIndex (2,5,9), false, (147123/200000)⟩, ⟨areaIndex (2,5,1), false, (50992428737/62500000000)⟩, ⟨areaIndex (2,3,9), false, (147123/200000)⟩, ⟨areaIndex (2,3,5), false, (147123/200000)⟩, ⟨areaIndex (0,1,8), false, (46697/62500)⟩, ⟨areaIndex (0,1,6), false, (1080988853/3125000000)⟩, ⟨areaIndex (0,5,9), false, (16065390231/25000000000)⟩, ⟨areaIndex (0,5,8), false, (109197/125000)⟩, ⟨areaIndex (0,5,1), false, (20081624577/31250000000)⟩, ⟨areaIndex (0,4,8), false, (664643/1000000)⟩, ⟨areaIndex (0,3,7), false, (176036120541/250000000000)⟩, ⟨areaIndex (0,3,1), false, (20081624577/31250000000)⟩, ⟨areaIndex (0,3,5), false, (430041/500000)⟩, ⟨areaIndex (0,3,4), false, (74469747521/100000000000)⟩, ⟨areaIndex (0,2,7), false, (9657248951/20000000000)⟩, ⟨areaIndex (0,2,5), false, (167789285251/250000000000)⟩, ⟨areaIndex (0,2,4), false, (3144121841/5000000000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (7190985483/31250000000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (180141/250000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (212922239299/1000000000000)⟩, ⟨areaIndex (3,4,1), true, (256522369029/500000000000)⟩, ⟨areaIndex (3,4,5), true, (69959/500000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (347/500)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,1), true, (13103480709/25000000000)⟩, ⟨areaIndex (2,4,5), true, (106484875993/500000000000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (52531/250000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (16049659333/31250000000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (25530252479/100000000000)⟩, ⟨areaIndex (0,3,8), true, (435957361/3906250000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (180141/250000)⟩, ⟨areaIndex (0,3,4), true, (100452467521/250000000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (3,1,8) false (13468427871/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((13468427871/25000000000))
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
    cap_seed hs (2,7,9) true (243339/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((243339/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (53160510309/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((53160510309/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (147123/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((147123/200000))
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
    cap_seed hs (2,3,9) true (147123/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((147123/200000))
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
    cap_seed hs (0,1,8) false (46697/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((46697/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (1080988853/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((1080988853/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (16065390231/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((16065390231/25000000000))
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
    cap_seed hs (0,2,7) true (9657248951/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((9657248951/20000000000))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (7190985483/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-7190985483/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,5,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 0 4 2 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportQuad (2,5,9,1) [6, 7] true 2
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,2,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,5,1)
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def terms : SignedPoly := earSupportTerms (1,5,4,6,0) false (1485961/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨2,0,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,2,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,4,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,2,3,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,2,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    support_quad_clause p.domain hs (2,5,9,1) [6, 7] true 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.1
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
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
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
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
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 40, 25], ⟨areaIndex (2,5,7), false, (72723/200000)⟩⟩, ⟨.polynomial 1, [76, 62, 72, 70, 17], ⟨areaIndex (0,2,5), true, (74447/250000)⟩⟩, ⟨.polynomial 2, [76, 63, 73, 67, 23], ⟨areaIndex (0,4,7), true, (144789/1000000)⟩⟩, ⟨.polynomial 3, [72, 67, 70, 68, 22], ⟨areaIndex (0,5,6), true, (121869/1000000)⟩⟩, ⟨.polynomial 4, [2, 47, 77, 50, 11], ⟨areaIndex (0,2,9), true, (113051/1000000)⟩⟩, ⟨.polynomial 5, [53, 47, 52, 50, 10], ⟨areaIndex (2,5,6), true, (137679/1000000)⟩⟩, ⟨.polynomial 6, [54, 47, 0, 49, 12], ⟨areaIndex (2,1,6), true, (13143/125000)⟩⟩, ⟨.polynomial 7, [54, 48, 53, 49, 11], ⟨areaIndex (2,5,6), true, (37597/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,5,6), true, (37597/250000)⟩, ⟨areaIndex (2,1,6), true, (13143/125000)⟩, ⟨areaIndex (2,5,6), true, (137679/1000000)⟩, ⟨areaIndex (0,2,9), true, (113051/1000000)⟩, ⟨areaIndex (0,5,6), true, (121869/1000000)⟩, ⟨areaIndex (0,4,7), true, (144789/1000000)⟩, ⟨areaIndex (0,2,5), true, (74447/250000)⟩, ⟨areaIndex (2,5,7), false, (72723/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [77, 44, 74, 47, 27], ⟨areaIndex (3,5,8), true, (22191/200000)⟩⟩, ⟨.polynomial 9, [63, 45, 61, 47, 10], ⟨areaIndex (2,3,4), true, (136727/1000000)⟩⟩, ⟨.polynomial 10, [64, 1, 62, 45, 19], ⟨areaIndex (3,1,8), true, (133179/1000000)⟩⟩, ⟨.polynomial 11, [9, 39, 72, 59, 25], ⟨areaIndex (2,5,7), true, (143533/1000000)⟩⟩, ⟨.polynomial 12, [81, 44, 74, 51, 14], ⟨areaIndex (0,4,5), true, (279129/1000000)⟩⟩, ⟨.polynomial 13, [82, 41, 74, 48, 27], ⟨areaIndex (3,5,7), true, (104281/500000)⟩⟩, ⟨.polynomial 14, [2, 41, 60, 42, 21], ⟨areaIndex (5,7,9), true, (23867/250000)⟩⟩, ⟨.polynomial 15, [88, 42, 73, 63, 29], ⟨areaIndex (2,1,9), true, (14237/125000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,1,9), true, (14237/125000)⟩, ⟨areaIndex (5,7,9), true, (23867/250000)⟩, ⟨areaIndex (3,5,7), true, (104281/500000)⟩, ⟨areaIndex (0,4,5), true, (279129/1000000)⟩, ⟨areaIndex (2,5,7), true, (143533/1000000)⟩, ⟨areaIndex (3,1,8), true, (133179/1000000)⟩, ⟨areaIndex (2,3,4), true, (136727/1000000)⟩, ⟨areaIndex (3,5,8), true, (22191/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [84, 48, 78, 54, 18], ⟨areaIndex (0,4,1), true, (256929/1000000)⟩⟩, ⟨.polynomial 17, [85, 44, 75, 52, 31], ⟨areaIndex (3,1,9), true, (72329/500000)⟩⟩, ⟨.polynomial 18, [67, 41, 2, 47, 23], ⟨areaIndex (4,1,9), true, (111619/1000000)⟩⟩, ⟨.polynomial 19, [90, 47, 80, 63, 18], ⟨areaIndex (0,1,7), true, (35679/250000)⟩⟩, ⟨.polynomial 20, [15, 47, 78, 66, 32], ⟨areaIndex (2,1,9), true, (116797/1000000)⟩⟩, ⟨.polynomial 21, [48, 95, 0, 8, 67, 4, 28], ⟨areaIndex (0,4,9), true, (290309/1000000)⟩⟩, ⟨.polynomial 22, [64, 0, 62, 86, 63, 19, 44], ⟨areaIndex (6,7,9), true, (105611/1000000)⟩⟩, ⟨.polynomial 23, [16, 84, 65, 85, 67, 19, 44], ⟨areaIndex (1,6,7), true, (10389/100000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,6,7), true, (10389/100000)⟩, ⟨areaIndex (6,7,9), true, (105611/1000000)⟩, ⟨areaIndex (0,4,9), true, (290309/1000000)⟩, ⟨areaIndex (2,1,9), true, (116797/1000000)⟩, ⟨areaIndex (0,1,7), true, (35679/250000)⟩, ⟨areaIndex (4,1,9), true, (111619/1000000)⟩, ⟨areaIndex (3,1,9), true, (72329/500000)⟩, ⟨areaIndex (0,4,1), true, (256929/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [58, 84, 57, 86, 13, 20, 42], ⟨areaIndex (1,6,8), true, (26143/250000)⟩⟩, ⟨.polynomial 25, [64, 84, 57, 92, 60, 89, 28], ⟨areaIndex (0,5,6), true, (65083/500000)⟩⟩, ⟨.polynomial 26, [76, 6, 58, 97, 75, 87, 33], ⟨areaIndex (0,4,7), true, (96203/500000)⟩⟩, ⟨.polynomial 27, [61, 73, 51, 82, 9, 19, 34], ⟨areaIndex (3,6,9), true, (129723/1000000)⟩⟩, ⟨.polynomial 28, [67, 21, 60, 81, 66, 20, 30], ⟨areaIndex (2,4,6), true, (6849/50000)⟩⟩, ⟨.polynomial 29, [68, 8, 61, 80, 67, 75, 31], ⟨areaIndex (2,4,9), true, (13087/25000)⟩⟩, ⟨.polynomial 30, [94, 19, 86, 68, 93, 64, 47], ⟨areaIndex (4,6,8), true, (1339/10000)⟩⟩, ⟨.polynomial 31, [103, 95, 2], ⟨areaIndex (0,2,4), true, (16149/50000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,4), true, (16149/50000)⟩, ⟨areaIndex (4,6,8), true, (1339/10000)⟩, ⟨areaIndex (2,4,9), true, (13087/25000)⟩, ⟨areaIndex (2,4,6), true, (6849/50000)⟩, ⟨areaIndex (3,6,9), true, (129723/1000000)⟩, ⟨areaIndex (0,4,7), true, (96203/500000)⟩, ⟨areaIndex (0,5,6), true, (65083/500000)⟩, ⟨areaIndex (1,6,8), true, (26143/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [104, 6, 24], ⟨areaIndex (0,2,5), true, (186777/500000)⟩⟩, ⟨.polynomial 33, [97, 89, 2], ⟨areaIndex (0,4,8), true, (3199/10000)⟩⟩, ⟨.polynomial 34, [95, 14, 62], ⟨areaIndex (0,5,1), true, (82179/250000)⟩⟩, ⟨.polynomial 35, [88, 28, 69], ⟨areaIndex (2,3,1), true, (36393/125000)⟩⟩, ⟨.polynomial 36, [28, 42, 77], ⟨areaIndex (5,6,9), false, (492227/1000000)⟩⟩, ⟨.polynomial 37, [30, 79, 13], ⟨areaIndex (2,1,7), true, (151017/500000)⟩⟩, ⟨.polynomial 38, [80, 79, 15], ⟨areaIndex (2,7,9), true, (291611/1000000)⟩⟩, ⟨.polynomial 39, [87, 45], ⟨areaIndex (2,1,9), true, (124861/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,1,9), true, (124861/1000000)⟩, ⟨areaIndex (2,7,9), true, (291611/1000000)⟩, ⟨areaIndex (2,1,7), true, (151017/500000)⟩, ⟨areaIndex (5,6,9), false, (492227/1000000)⟩, ⟨areaIndex (2,3,1), true, (36393/125000)⟩, ⟨areaIndex (0,5,1), true, (82179/250000)⟩, ⟨areaIndex (0,4,8), true, (3199/10000)⟩, ⟨areaIndex (0,2,5), true, (186777/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [1, 60], ⟨areaIndex (0,7,9), true, (9623/62500)⟩⟩, ⟨.polynomial 41, [6], ⟨areaIndex (0,3,1), true, (82179/250000)⟩⟩, ⟨.polynomial 42, [74], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [65, 14, 107, 115, 8, 91, 75], ⟨areaIndex (5,1,6), true, (175603/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [66, 15, 108, 116, 24, 6, 73], ⟨areaIndex (1,6,7), true, (16843/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [65, 87, 102, 117, 115, 35, 82], ⟨areaIndex (3,4,6), true, (202457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [66, 88, 103, 118, 115, 101, 32], ⟨areaIndex (3,5,6), true, (12299/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 1, 111, 114, 108, 33, 78], ⟨areaIndex (5,6,7), true, (107431/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,6,7), true, (107431/1000000)⟩, ⟨areaIndex (3,5,6), true, (12299/40000)⟩, ⟨areaIndex (3,4,6), true, (202457/1000000)⟩, ⟨areaIndex (1,6,7), true, (16843/125000)⟩, ⟨areaIndex (5,1,6), true, (175603/500000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (0,3,1), true, (82179/250000)⟩, ⟨areaIndex (0,7,9), true, (9623/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [67, 2, 112, 115, 106, 30, 29], ⟨areaIndex (1,6,9), true, (6361/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 2, 23, 116, 15, 85, 79], ⟨areaIndex (4,6,8), true, (34823/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [65, 0, 106, 114, 68, 89, 41], ⟨areaIndex (3,5,6), false, (292143/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [65, 79, 31, 112, 121, 90, 89], ⟨areaIndex (3,4,7), true, (231819/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [66, 80, 32, 113, 118, 43, 41], ⟨areaIndex (3,7,8), true, (22853/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [66, 79, 109, 27, 122, 119], ⟨areaIndex (0,3,6), true, (4667/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [66, 39, 13, 115, 22, 104, 24], ⟨areaIndex (2,4,7), true, (1097/4000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,5, false⟩, [67, 40, 14, 116, 22, 101], ⟨areaIndex (2,5,7), true, (38983/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,5,7), true, (38983/250000)⟩, ⟨areaIndex (2,4,7), true, (1097/4000)⟩, ⟨areaIndex (0,3,6), true, (4667/50000)⟩, ⟨areaIndex (3,7,8), true, (22853/200000)⟩, ⟨areaIndex (3,4,7), true, (231819/1000000)⟩, ⟨areaIndex (3,5,6), false, (292143/500000)⟩, ⟨areaIndex (4,6,8), true, (34823/200000)⟩, ⟨areaIndex (1,6,9), true, (6361/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 31, 112, 115, 131, 20, 108], ⟨areaIndex (2,3,6), true, (117663/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [65, 29, 98, 0, 130, 15, 115], ⟨areaIndex (0,1,6), true, (307/2500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 5,9, false⟩, [65, 14, 51, 50, 104, 85], ⟨areaIndex (5,6,9), true, (315883/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [66, 87, 21, 3, 105, 86], ⟨areaIndex (5,7,9), true, (96881/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,5, true⟩, [66, 1, 101, 52, 66], ⟨areaIndex (2,5,6), false, (81683/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [67, 2, 102, 53, 109, 21], ⟨areaIndex (2,1,6), true, (22653/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [68, 3, 103, 54, 69, 89], ⟨areaIndex (5,1,6), false, (263461/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [69, 3, 24, 7, 136, 28, 121], ⟨areaIndex (0,1,7), true, (93221/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,1,7), true, (93221/500000)⟩, ⟨areaIndex (5,1,6), false, (263461/500000)⟩, ⟨areaIndex (2,1,6), true, (22653/200000)⟩, ⟨areaIndex (2,5,6), false, (81683/250000)⟩, ⟨areaIndex (5,7,9), true, (96881/1000000)⟩, ⟨areaIndex (5,6,9), true, (315883/1000000)⟩, ⟨areaIndex (0,1,6), true, (307/2500)⟩, ⟨areaIndex (2,3,6), true, (117663/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [70, 4, 25, 8, 70], ⟨areaIndex (2,7,9), false, (241401/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [70, 20, 107, 3, 55, 103, 13], ⟨areaIndex (3,4,6), true, (222821/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [71, 21, 108, 4, 118, 55, 13], ⟨areaIndex (3,6,8), true, (104559/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [2, 44, 108, 109, 12, 37], ⟨areaIndex (2,4,6), true, (153663/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [3, 45, 109, 110, 12, 114], ⟨areaIndex (2,5,6), true, (81859/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [69, 97, 98, 100, 133, 43, 11], ⟨areaIndex (0,6,7), true, (105789/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [7, 25, 22, 98, 72, 104], ⟨areaIndex (3,1,7), false, (51651/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [34, 48, 11, 23, 2, 117], ⟨areaIndex (2,5,7), true, (45923/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,5,7), true, (45923/250000)⟩, ⟨areaIndex (3,1,7), false, (51651/100000)⟩, ⟨areaIndex (0,6,7), true, (105789/1000000)⟩, ⟨areaIndex (2,5,6), true, (81859/500000)⟩, ⟨areaIndex (2,4,6), true, (153663/1000000)⟩, ⟨areaIndex (3,6,8), true, (104559/1000000)⟩, ⟨areaIndex (3,4,6), true, (222821/1000000)⟩, ⟨areaIndex (2,7,9), false, (241401/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [144, 136, 4], ⟨areaIndex (0,2,4), true, (339663/1000000)⟩⟩, ⟨.polynomial 44, [145, 3, 115], ⟨areaIndex (0,2,7), true, (291789/1000000)⟩⟩, ⟨.polynomial 45, [20, 138, 8], ⟨areaIndex (0,3,4), true, (409161/1000000)⟩⟩, ⟨.polynomial 46, [139, 131, 25], ⟨areaIndex (0,4,8), true, (72023/200000)⟩⟩, ⟨.polynomial 47, [137, 12, 104], ⟨areaIndex (0,5,1), true, (186221/500000)⟩⟩, ⟨.polynomial 48, [20, 15, 111], ⟨areaIndex (2,3,1), true, (40491/125000)⟩⟩, ⟨.polynomial 49, [84, 9, 119], ⟨areaIndex (5,6,9), false, (478897/1000000)⟩⟩, ⟨.polynomial 0, [85, 7, 19], ⟨areaIndex (2,7,9), false, (227521/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,7,9), false, (227521/500000)⟩, ⟨areaIndex (5,6,9), false, (478897/1000000)⟩, ⟨areaIndex (2,3,1), true, (40491/125000)⟩, ⟨areaIndex (0,5,1), true, (186221/500000)⟩, ⟨areaIndex (0,4,8), true, (72023/200000)⟩, ⟨areaIndex (0,3,4), true, (409161/1000000)⟩, ⟨areaIndex (0,2,7), true, (291789/1000000)⟩, ⟨areaIndex (0,2,4), true, (339663/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [128, 121, 11, 40, 86], ⟨areaIndex (2,1,6), true, (115527/1000000)⟩⟩, ⟨.polynomial 7, [9, 122, 127, 123, 1], ⟨areaIndex (2,5,6), true, (179379/1000000)⟩⟩, ⟨.polynomial 9, [4, 118, 134, 120, 83], ⟨areaIndex (2,3,4), true, (144483/1000000)⟩⟩, ⟨.polynomial 10, [5, 74, 135, 118, 92], ⟨areaIndex (3,1,8), true, (34989/250000)⟩⟩, ⟨.polynomial 50, [123, 0, 120, 119, 41], ⟨areaIndex (3,5,8), true, (120103/1000000)⟩⟩, ⟨.polynomial 51, [120, 18, 0, 119, 34], ⟨areaIndex (3,1,8), true, (74031/500000)⟩⟩, ⟨.polynomial 12, [155, 118, 9, 125, 88], ⟨areaIndex (0,4,5), true, (29433/100000)⟩⟩, ⟨.polynomial 14, [15, 114, 133, 115, 94], ⟨areaIndex (5,7,9), true, (20009/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (5,7,9), true, (20009/200000)⟩, ⟨areaIndex (0,4,5), true, (29433/100000)⟩, ⟨areaIndex (3,1,8), true, (74031/500000)⟩, ⟨areaIndex (3,5,8), true, (120103/1000000)⟩, ⟨areaIndex (3,1,8), true, (34989/250000)⟩, ⟨areaIndex (2,3,4), true, (144483/1000000)⟩, ⟨areaIndex (2,5,6), true, (179379/1000000)⟩, ⟨areaIndex (2,1,6), true, (115527/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [6, 0, 134, 40, 9], ⟨areaIndex (2,5,7), true, (96579/500000)⟩⟩, ⟨.polynomial 16, [47, 121, 12, 127, 91], ⟨areaIndex (0,4,1), true, (65759/200000)⟩⟩, ⟨.polynomial 17, [48, 117, 148, 125, 104], ⟨areaIndex (3,1,9), true, (151853/1000000)⟩⟩, ⟨.polynomial 53, [129, 114, 0, 120, 20], ⟨areaIndex (4,1,9), true, (119717/1000000)⟩⟩, ⟨.polynomial 54, [127, 43, 126, 119, 29], ⟨areaIndex (3,1,9), true, (19449/125000)⟩⟩, ⟨.polynomial 55, [12, 45, 135, 49, 32], ⟨areaIndex (1,6,7), true, (4311/31250)⟩⟩, ⟨.polynomial 21, [121, 21, 54, 7, 140, 4, 101], ⟨areaIndex (0,4,9), true, (363439/1000000)⟩⟩, ⟨.polynomial 22, [137, 0, 56, 159, 136, 68, 117], ⟨areaIndex (6,7,9), true, (62667/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (6,7,9), true, (62667/500000)⟩, ⟨areaIndex (0,4,9), true, (363439/1000000)⟩, ⟨areaIndex (1,6,7), true, (4311/31250)⟩, ⟨areaIndex (3,1,9), true, (19449/125000)⟩, ⟨areaIndex (4,1,9), true, (119717/1000000)⟩, ⟨areaIndex (3,1,9), true, (151853/1000000)⟩, ⟨areaIndex (0,4,1), true, (65759/200000)⟩, ⟨areaIndex (2,5,7), true, (96579/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 24, [130, 156, 29, 19, 10, 70, 114], ⟨areaIndex (1,6,8), true, (123219/1000000)⟩⟩, ⟨.polynomial 25, [136, 39, 129, 43, 132, 161, 54], ⟨areaIndex (0,5,6), true, (152893/1000000)⟩⟩, ⟨.polynomial 56, [136, 140, 127, 41, 46, 17, 27], ⟨areaIndex (2,4,6), true, (41353/250000)⟩⟩, ⟨.polynomial 57, [17, 6, 140, 134, 145, 133, 20], ⟨areaIndex (2,3,1), true, (166491/500000)⟩⟩, ⟨.polynomial 58, [127, 43, 60, 53, 146, 134, 107], ⟨areaIndex (3,6,9), true, (5583/40000)⟩⟩, ⟨.polynomial 59, [140, 4, 133, 34, 136, 51, 58], ⟨areaIndex (5,6,8), true, (119191/500000)⟩⟩, ⟨.polynomial 60, [2, 109, 137], ⟨areaIndex (2,3,5), true, (237667/1000000)⟩⟩, ⟨.polynomial 61, [110, 14, 131], ⟨areaIndex (2,1,7), false, (529721/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,1,7), false, (529721/1000000)⟩, ⟨areaIndex (2,3,5), true, (237667/1000000)⟩, ⟨areaIndex (5,6,8), true, (119191/500000)⟩, ⟨areaIndex (3,6,9), true, (5583/40000)⟩, ⟨areaIndex (2,3,1), true, (166491/500000)⟩, ⟨areaIndex (2,4,6), true, (41353/250000)⟩, ⟨areaIndex (0,5,6), true, (152893/1000000)⟩, ⟨areaIndex (1,6,8), true, (123219/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [22, 110, 145], ⟨areaIndex (5,6,9), false, (115809/250000)⟩⟩, ⟨.polynomial 62, [16, 111, 17], ⟨areaIndex (2,7,9), false, (110603/250000)⟩⟩, ⟨.polynomial 37, [25, 148, 12], ⟨areaIndex (2,1,7), true, (346479/1000000)⟩⟩, ⟨.polynomial 38, [149, 148, 11], ⟨areaIndex (2,7,9), true, (155667/500000)⟩⟩, ⟨.polynomial 63, [60, 20, 12], ⟨areaIndex (5,6,9), true, (33281/100000)⟩⟩, ⟨.polynomial 64, [35, 3], ⟨areaIndex (0,2,9), true, (207/1250)⟩⟩, ⟨.polynomial 41, [33], ⟨areaIndex (0,3,1), true, (186221/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [133, 12, 175, 183, 34, 159, 143], ⟨areaIndex (5,1,6), true, (91239/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (5,1,6), true, (91239/250000)⟩, ⟨areaIndex (0,3,1), true, (186221/500000)⟩, ⟨areaIndex (0,2,9), true, (207/1250)⟩, ⟨areaIndex (5,6,9), true, (33281/100000)⟩, ⟨areaIndex (2,7,9), true, (155667/500000)⟩, ⟨areaIndex (2,1,7), true, (346479/1000000)⟩, ⟨areaIndex (2,7,9), false, (110603/250000)⟩, ⟨areaIndex (5,6,9), false, (115809/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [134, 13, 176, 184, 173, 23, 143], ⟨areaIndex (5,6,7), true, (26953/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [135, 14, 177, 185, 49, 6, 142], ⟨areaIndex (1,6,7), true, (38767/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [134, 156, 44, 186, 183, 11, 100], ⟨areaIndex (3,5,6), true, (6271/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [134, 49, 179, 61, 173, 22, 23], ⟨areaIndex (1,6,9), true, (20833/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [134, 1, 18, 62, 40, 152, 146], ⟨areaIndex (4,6,8), true, (95189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [134, 151, 59, 63, 30, 156, 149], ⟨areaIndex (4,5,6), true, (91233/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [133, 1, 174, 182, 136, 157, 33], ⟨areaIndex (3,5,6), false, (291503/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [133, 147, 55, 180, 44, 158, 157], ⟨areaIndex (3,4,7), true, (116441/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,4,7), true, (116441/500000)⟩, ⟨areaIndex (3,5,6), false, (291503/500000)⟩, ⟨areaIndex (4,5,6), true, (91233/500000)⟩, ⟨areaIndex (4,6,8), true, (95189/500000)⟩, ⟨areaIndex (1,6,9), true, (20833/200000)⟩, ⟨areaIndex (3,5,6), true, (6271/20000)⟩, ⟨areaIndex (1,6,7), true, (38767/250000)⟩, ⟨areaIndex (5,6,7), true, (26953/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [133, 18, 176, 22, 189, 186], ⟨areaIndex (0,3,6), true, (96243/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [131, 24, 177, 63, 196, 21, 173], ⟨areaIndex (2,3,6), true, (122871/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [130, 21, 163, 0, 195, 11, 180], ⟨areaIndex (0,1,6), true, (16041/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [130, 11, 42, 41, 175, 38, 37], ⟨areaIndex (3,6,8), true, (108943/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [131, 152, 17, 35, 170, 151], ⟨areaIndex (5,7,9), true, (25281/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [131, 16, 166, 43, 173, 85], ⟨areaIndex (2,1,6), true, (59093/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [132, 17, 167, 44, 133, 153], ⟨areaIndex (5,1,6), false, (491103/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [133, 2, 19, 38, 200, 50, 185], ⟨areaIndex (0,1,7), true, (52817/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,1,7), true, (52817/250000)⟩, ⟨areaIndex (5,1,6), false, (491103/1000000)⟩, ⟨areaIndex (2,1,6), true, (59093/500000)⟩, ⟨areaIndex (5,7,9), true, (25281/250000)⟩, ⟨areaIndex (3,6,8), true, (108943/1000000)⟩, ⟨areaIndex (0,1,6), true, (16041/125000)⟩, ⟨areaIndex (2,3,6), true, (122871/1000000)⟩, ⟨areaIndex (0,3,6), true, (96243/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [134, 3, 20, 39, 134], ⟨areaIndex (2,7,9), false, (441333/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [25, 15, 171, 3, 46, 167, 9], ⟨areaIndex (3,4,6), true, (228911/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,2, false⟩, [1, 34, 171, 172, 56, 20], ⟨areaIndex (0,2,6), true, (96383/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [2, 35, 172, 173, 42, 177], ⟨areaIndex (2,5,6), true, (93473/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [132, 160, 161, 163, 196, 34, 9], ⟨areaIndex (0,6,7), true, (22237/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [6, 19, 20, 161, 172, 171, 3], ⟨areaIndex (3,4,7), true, (238683/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [7, 20, 21, 162, 169, 19], ⟨areaIndex (3,5,7), true, (108781/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [8, 21, 22, 163, 137, 169], ⟨areaIndex (3,1,7), false, (15337/31250)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,1,7), false, (15337/31250)⟩, ⟨areaIndex (3,5,7), true, (108781/500000)⟩, ⟨areaIndex (3,4,7), true, (238683/1000000)⟩, ⟨areaIndex (0,6,7), true, (22237/200000)⟩, ⟨areaIndex (2,5,6), true, (93473/500000)⟩, ⟨areaIndex (0,2,6), true, (96383/1000000)⟩, ⟨areaIndex (3,4,6), true, (228911/1000000)⟩, ⟨areaIndex (2,7,9), false, (441333/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [9, 22, 23, 164, 168, 18], ⟨areaIndex (4,5,7), true, (47901/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [32, 41, 12, 24, 5, 183], ⟨areaIndex (2,5,7), true, (202329/1000000)⟩⟩, ⟨.polynomial 65, [11, 149], ⟨areaIndex (0,5,1), false, (160029/250000)⟩⟩, ⟨.polynomial 66, [8, 41, 7], ⟨areaIndex (0,2,5), true, (218111/500000)⟩⟩, ⟨.polynomial 44, [9, 7, 182], ⟨areaIndex (0,2,7), true, (37571/125000)⟩⟩, ⟨.polynomial 46, [205, 197, 24], ⟨areaIndex (0,4,8), true, (188189/500000)⟩⟩, ⟨.polynomial 47, [203, 14, 170], ⟨areaIndex (0,5,1), true, (99317/250000)⟩⟩, ⟨.polynomial 48, [21, 17, 177], ⟨areaIndex (2,3,1), true, (334057/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,1), true, (334057/1000000)⟩, ⟨areaIndex (0,5,1), true, (99317/250000)⟩, ⟨areaIndex (0,4,8), true, (188189/500000)⟩, ⟨areaIndex (0,2,7), true, (37571/125000)⟩, ⟨areaIndex (0,2,5), true, (218111/500000)⟩, ⟨areaIndex (0,5,1), false, (160029/250000)⟩, ⟨areaIndex (2,5,7), true, (202329/1000000)⟩, ⟨areaIndex (4,5,7), true, (47901/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [150, 12, 185], ⟨areaIndex (5,6,9), false, (455669/1000000)⟩⟩, ⟨.polynomial 0, [151, 7, 20], ⟨areaIndex (2,7,9), false, (216081/500000)⟩⟩, ⟨.polynomial 67, [9, 175, 174], ⟨areaIndex (4,5,1), true, (140901/500000)⟩⟩, ⟨.polynomial 68, [6, 188, 37, 189, 1], ⟨areaIndex (0,2,6), true, (100317/1000000)⟩⟩, ⟨.polynomial 6, [196, 189, 16, 108, 154], ⟨areaIndex (2,1,6), true, (11947/100000)⟩⟩, ⟨.polynomial 7, [11, 190, 195, 191, 3], ⟨areaIndex (2,5,6), true, (192887/1000000)⟩⟩, ⟨.polynomial 9, [6, 186, 202, 188, 151], ⟨areaIndex (2,3,4), true, (146231/1000000)⟩⟩, ⟨.polynomial 50, [190, 65, 187, 186, 108], ⟨areaIndex (3,5,8), true, (30419/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,5,8), true, (30419/250000)⟩, ⟨areaIndex (2,3,4), true, (146231/1000000)⟩, ⟨areaIndex (2,5,6), true, (192887/1000000)⟩, ⟨areaIndex (2,1,6), true, (11947/100000)⟩, ⟨areaIndex (0,2,6), true, (100317/1000000)⟩, ⟨areaIndex (4,5,1), true, (140901/500000)⟩, ⟨areaIndex (2,7,9), false, (216081/500000)⟩, ⟨areaIndex (5,6,9), false, (455669/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [187, 28, 0, 186, 33], ⟨areaIndex (3,1,8), true, (154057/1000000)⟩⟩, ⟨.polynomial 69, [13, 180, 10, 199, 160], ⟨areaIndex (0,5,9), true, (193823/500000)⟩⟩, ⟨.polynomial 12, [223, 7, 11, 193, 156], ⟨areaIndex (0,4,5), true, (300717/1000000)⟩⟩, ⟨.polynomial 14, [17, 182, 201, 183, 162], ⟨areaIndex (5,7,9), true, (10217/100000)⟩⟩, ⟨.polynomial 52, [6, 0, 202, 43, 11], ⟨areaIndex (2,5,7), true, (4149/20000)⟩⟩, ⟨.polynomial 70, [10, 44, 39, 185, 30], ⟨areaIndex (4,5,7), true, (96417/1000000)⟩⟩, ⟨.polynomial 17, [47, 185, 216, 193, 19], ⟨areaIndex (3,1,9), true, (79399/500000)⟩⟩, ⟨.polynomial 53, [197, 182, 0, 188, 23], ⟨areaIndex (4,1,9), true, (127309/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,1,9), true, (127309/1000000)⟩, ⟨areaIndex (3,1,9), true, (79399/500000)⟩, ⟨areaIndex (4,5,7), true, (96417/1000000)⟩, ⟨areaIndex (2,5,7), true, (4149/20000)⟩, ⟨areaIndex (5,7,9), true, (10217/100000)⟩, ⟨areaIndex (0,4,5), true, (300717/1000000)⟩, ⟨areaIndex (0,5,9), true, (193823/500000)⟩, ⟨areaIndex (3,1,8), true, (154057/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [195, 44, 194, 187, 33], ⟨areaIndex (3,1,9), true, (85223/500000)⟩⟩, ⟨.polynomial 71, [11, 60, 202, 46, 16], ⟨areaIndex (2,3,6), true, (30769/250000)⟩⟩, ⟨.polynomial 72, [204, 8, 54, 64, 203, 223, 183], ⟨areaIndex (6,7,9), true, (34381/250000)⟩⟩, ⟨.polynomial 24, [197, 223, 39, 20, 10, 65, 181], ⟨areaIndex (1,6,8), true, (3331/25000)⟩⟩, ⟨.polynomial 25, [203, 41, 17, 43, 199, 228, 121], ⟨areaIndex (0,5,6), true, (155463/1000000)⟩⟩, ⟨.polynomial 27, [199, 211, 49, 62, 4, 15, 172], ⟨areaIndex (3,6,9), true, (74873/500000)⟩⟩, ⟨.polynomial 56, [204, 208, 195, 4, 32, 17, 30], ⟨areaIndex (2,4,6), true, (89321/500000)⟩⟩, ⟨.polynomial 57, [17, 6, 208, 202, 213, 201, 22], ⟨areaIndex (2,3,1), true, (45107/125000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,3,1), true, (45107/125000)⟩, ⟨areaIndex (2,4,6), true, (89321/500000)⟩, ⟨areaIndex (3,6,9), true, (74873/500000)⟩, ⟨areaIndex (0,5,6), true, (155463/1000000)⟩, ⟨areaIndex (1,6,8), true, (3331/25000)⟩, ⟨areaIndex (6,7,9), true, (34381/250000)⟩, ⟨areaIndex (2,3,6), true, (30769/250000)⟩, ⟨areaIndex (3,1,9), true, (85223/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [207, 4, 21, 44, 203, 51, 125], ⟨areaIndex (5,6,8), true, (258699/1000000)⟩⟩, ⟨.polynomial 73, [21, 36, 211], ⟨areaIndex (0,2,7), true, (152251/500000)⟩⟩, ⟨.polynomial 60, [2, 177, 205], ⟨areaIndex (2,3,5), true, (265541/1000000)⟩⟩, ⟨.polynomial 61, [178, 14, 199], ⟨areaIndex (2,1,7), false, (515429/1000000)⟩⟩, ⟨.polynomial 36, [22, 178, 213], ⟨areaIndex (5,6,9), false, (7027/15625)⟩⟩, ⟨.polynomial 62, [16, 179, 17], ⟨areaIndex (2,7,9), false, (85199/200000)⟩⟩, ⟨.polynomial 37, [25, 216, 60], ⟨areaIndex (2,1,7), true, (183769/500000)⟩⟩, ⟨.polynomial 38, [217, 216, 12], ⟨areaIndex (2,7,9), true, (80881/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,7,9), true, (80881/250000)⟩, ⟨areaIndex (2,1,7), true, (183769/500000)⟩, ⟨areaIndex (2,7,9), false, (85199/200000)⟩, ⟨areaIndex (5,6,9), false, (7027/15625)⟩, ⟨areaIndex (2,1,7), false, (515429/1000000)⟩, ⟨areaIndex (2,3,5), true, (265541/1000000)⟩, ⟨areaIndex (0,2,7), true, (152251/500000)⟩, ⟨areaIndex (5,6,8), true, (258699/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 74, [18, 205, 204], ⟨areaIndex (4,5,1), true, (282417/1000000)⟩⟩, ⟨.polynomial 63, [64, 21, 14], ⟨areaIndex (5,6,9), true, (173753/500000)⟩⟩, ⟨.polynomial 64, [8, 4], ⟨areaIndex (0,2,9), true, (88851/500000)⟩⟩, ⟨.polynomial 41, [36], ⟨areaIndex (0,3,1), true, (99317/250000)⟩⟩, ⟨.polynomial 42, [3], ⟨areaIndex (3,4,1), false, (717583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [203, 14, 245, 33, 38, 229, 4], ⟨areaIndex (5,1,6), true, (75183/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [204, 15, 246, 34, 243, 25, 24], ⟨areaIndex (5,6,7), true, (110471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [205, 16, 247, 35, 55, 8, 212], ⟨areaIndex (1,6,7), true, (167201/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,6,7), true, (167201/1000000)⟩, ⟨areaIndex (5,6,7), true, (110471/1000000)⟩, ⟨areaIndex (5,1,6), true, (75183/200000)⟩, ⟨areaIndex (3,4,1), false, (717583/1000000)⟩, ⟨areaIndex (0,3,1), true, (99317/250000)⟩, ⟨areaIndex (0,2,9), true, (88851/500000)⟩, ⟨areaIndex (5,6,9), true, (173753/500000)⟩, ⟨areaIndex (4,5,1), true, (282417/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,5, false⟩, [204, 226, 51, 36, 253, 13, 49], ⟨areaIndex (3,5,6), true, (20343/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [204, 55, 249, 64, 243, 24, 25], ⟨areaIndex (1,6,9), true, (21421/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [204, 1, 21, 65, 44, 222, 216], ⟨areaIndex (4,6,8), true, (200241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [204, 221, 64, 66, 32, 226, 10], ⟨areaIndex (4,5,6), true, (18453/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [203, 1, 244, 252, 206, 227, 36], ⟨areaIndex (3,5,6), false, (291393/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [202, 20, 245, 24, 258, 255], ⟨areaIndex (0,3,6), true, (96571/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [200, 26, 246, 67, 265, 22, 242], ⟨areaIndex (2,3,6), true, (6317/50000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [199, 25, 232, 0, 264, 11, 249], ⟨areaIndex (0,1,6), true, (131467/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,1,6), true, (131467/1000000)⟩, ⟨areaIndex (2,3,6), true, (6317/50000)⟩, ⟨areaIndex (0,3,6), true, (96571/1000000)⟩, ⟨areaIndex (3,5,6), false, (291393/500000)⟩, ⟨areaIndex (4,5,6), true, (18453/100000)⟩, ⟨areaIndex (4,6,8), true, (200241/1000000)⟩, ⟨areaIndex (1,6,9), true, (21421/200000)⟩, ⟨areaIndex (3,5,6), true, (20343/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [199, 10, 43, 42, 244, 40, 39], ⟨areaIndex (3,6,8), true, (111633/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [200, 221, 18, 36, 239, 220], ⟨areaIndex (5,7,9), true, (51377/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [200, 16, 235, 44, 242, 154], ⟨areaIndex (2,1,6), true, (60239/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [201, 17, 236, 45, 202, 222], ⟨areaIndex (5,1,6), false, (474413/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [202, 2, 20, 39, 269, 53, 254], ⟨areaIndex (0,1,7), true, (226817/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,5, true⟩, [203, 3, 21, 40, 203], ⟨areaIndex (2,5,7), false, (309337/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [204, 4, 22, 41, 204], ⟨areaIndex (2,7,9), false, (425411/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [27, 15, 241, 4, 48, 237, 65], ⟨areaIndex (3,4,6), true, (117013/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,4,6), true, (117013/500000)⟩, ⟨areaIndex (2,7,9), false, (425411/1000000)⟩, ⟨areaIndex (2,5,7), false, (309337/1000000)⟩, ⟨areaIndex (0,1,7), true, (226817/1000000)⟩, ⟨areaIndex (5,1,6), false, (474413/1000000)⟩, ⟨areaIndex (2,1,6), true, (60239/500000)⟩, ⟨areaIndex (5,7,9), true, (51377/500000)⟩, ⟨areaIndex (3,6,8), true, (111633/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,2, false⟩, [1, 37, 241, 242, 30, 21], ⟨areaIndex (0,2,6), true, (21083/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [2, 38, 242, 243, 44, 247], ⟨areaIndex (2,5,6), true, (197067/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [202, 230, 231, 44, 266, 37, 10], ⟨areaIndex (0,6,7), true, (22509/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [7, 19, 20, 231, 242, 241, 3], ⟨areaIndex (3,4,7), true, (245251/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [8, 20, 21, 232, 239, 19], ⟨areaIndex (3,5,7), true, (46319/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [9, 21, 22, 233, 207, 239], ⟨areaIndex (3,1,7), false, (472971/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [10, 22, 23, 234, 29, 18], ⟨areaIndex (4,5,7), true, (6371/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [34, 44, 13, 24, 5, 253], ⟨areaIndex (2,5,7), true, (215499/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,5,7), true, (215499/1000000)⟩, ⟨areaIndex (4,5,7), true, (6371/62500)⟩, ⟨areaIndex (3,1,7), false, (472971/1000000)⟩, ⟨areaIndex (3,5,7), true, (46319/200000)⟩, ⟨areaIndex (3,4,7), true, (245251/1000000)⟩, ⟨areaIndex (0,6,7), true, (22509/200000)⟩, ⟨areaIndex (2,5,6), true, (197067/1000000)⟩, ⟨areaIndex (0,2,6), true, (21083/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 44, [7, 5, 250], ⟨areaIndex (0,2,7), true, (3887/12500)⟩⟩, ⟨.polynomial 47, [270, 12, 237], ⟨areaIndex (0,5,1), true, (412817/1000000)⟩⟩, ⟨.polynomial 49, [216, 8, 251], ⟨areaIndex (5,6,9), false, (111387/250000)⟩⟩, ⟨.polynomial 0, [217, 3, 17], ⟨areaIndex (2,7,9), false, (208681/500000)⟩⟩, ⟨.polynomial 67, [5, 241, 240], ⟨areaIndex (4,5,1), true, (4499/15625)⟩⟩, ⟨.polynomial 68, [4, 254, 34, 255, 1], ⟨areaIndex (0,2,6), true, (108887/1000000)⟩⟩, ⟨.polynomial 7, [6, 255, 260, 256, 2], ⟨areaIndex (2,5,6), true, (202661/1000000)⟩⟩, ⟨.polynomial 9, [47, 251, 267, 253, 216], ⟨areaIndex (2,3,4), true, (150857/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,3,4), true, (150857/1000000)⟩, ⟨areaIndex (2,5,6), true, (202661/1000000)⟩, ⟨areaIndex (0,2,6), true, (108887/1000000)⟩, ⟨areaIndex (4,5,1), true, (4499/15625)⟩, ⟨areaIndex (2,7,9), false, (208681/500000)⟩, ⟨areaIndex (5,6,9), false, (111387/250000)⟩, ⟨areaIndex (0,5,1), true, (412817/1000000)⟩, ⟨areaIndex (0,2,7), true, (3887/12500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 50, [255, 63, 252, 251, 35], ⟨areaIndex (3,5,8), true, (4937/40000)⟩⟩, ⟨.polynomial 51, [252, 24, 0, 251, 28], ⟨areaIndex (3,1,8), true, (3943/25000)⟩⟩, ⟨.polynomial 12, [287, 5, 8, 257, 220], ⟨areaIndex (0,4,5), true, (61677/200000)⟩⟩, ⟨.polynomial 14, [11, 246, 265, 247, 226], ⟨areaIndex (5,7,9), true, (103671/1000000)⟩⟩, ⟨.polynomial 52, [5, 0, 266, 37, 9], ⟨areaIndex (2,5,7), true, (54807/250000)⟩⟩, ⟨.polynomial 70, [8, 38, 33, 249, 25], ⟨areaIndex (4,5,7), true, (51611/500000)⟩⟩, ⟨.polynomial 53, [260, 245, 61, 251, 16], ⟨areaIndex (4,1,9), true, (67197/500000)⟩⟩, ⟨.polynomial 54, [258, 37, 257, 250, 27], ⟨areaIndex (3,1,9), true, (180907/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,1,9), true, (180907/1000000)⟩, ⟨areaIndex (4,1,9), true, (67197/500000)⟩, ⟨areaIndex (4,5,7), true, (51611/500000)⟩, ⟨areaIndex (2,5,7), true, (54807/250000)⟩, ⟨areaIndex (5,7,9), true, (103671/1000000)⟩, ⟨areaIndex (0,4,5), true, (61677/200000)⟩, ⟨areaIndex (3,1,8), true, (3943/25000)⟩, ⟨areaIndex (3,5,8), true, (4937/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 71, [9, 58, 265, 39, 13], ⟨areaIndex (2,3,6), true, (34013/250000)⟩⟩, ⟨.polynomial 75, [10, 39, 266, 43, 14], ⟨areaIndex (2,1,6), true, (63591/500000)⟩⟩, ⟨.polynomial 76, [268, 6, 50, 43, 28], ⟨areaIndex (6,7,9), true, (29341/200000)⟩⟩, ⟨.polynomial 24, [261, 287, 34, 17, 9, 62, 245], ⟨areaIndex (1,6,8), true, (137623/1000000)⟩⟩, ⟨.polynomial 25, [267, 36, 15, 38, 263, 292, 47], ⟨areaIndex (0,5,6), true, (15777/100000)⟩⟩, ⟨.polynomial 27, [263, 275, 43, 58, 5, 14, 236], ⟨areaIndex (3,6,9), true, (79451/500000)⟩⟩, ⟨.polynomial 56, [268, 272, 259, 5, 26, 4, 24], ⟨areaIndex (2,4,6), true, (193579/1000000)⟩⟩, ⟨.polynomial 57, [16, 7, 272, 266, 277, 265, 20], ⟨areaIndex (2,3,1), true, (377551/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,3,1), true, (377551/1000000)⟩, ⟨areaIndex (2,4,6), true, (193579/1000000)⟩, ⟨areaIndex (3,6,9), true, (79451/500000)⟩, ⟨areaIndex (0,5,6), true, (15777/100000)⟩, ⟨areaIndex (1,6,8), true, (137623/1000000)⟩, ⟨areaIndex (6,7,9), true, (29341/200000)⟩, ⟨areaIndex (2,1,6), true, (63591/500000)⟩, ⟨areaIndex (2,3,6), true, (34013/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 59, [271, 4, 19, 39, 267, 45, 51], ⟨areaIndex (5,6,8), true, (2727/10000)⟩⟩, ⟨.polynomial 73, [19, 30, 275], ⟨areaIndex (0,2,7), true, (4913/15625)⟩⟩, ⟨.polynomial 60, [2, 241, 269], ⟨areaIndex (2,3,5), true, (70559/250000)⟩⟩, ⟨.polynomial 77, [20, 9, 53], ⟨areaIndex (2,5,1), true, (352879/500000)⟩⟩, ⟨.polynomial 61, [243, 15, 264], ⟨areaIndex (2,1,7), false, (503651/1000000)⟩⟩, ⟨.polynomial 36, [22, 243, 278], ⟨areaIndex (5,6,9), false, (219977/500000)⟩⟩, ⟨.polynomial 62, [17, 244, 18], ⟨areaIndex (2,7,9), false, (103179/250000)⟩⟩, ⟨.polynomial 37, [13, 281, 55], ⟨areaIndex (2,1,7), true, (387383/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,1,7), true, (387383/1000000)⟩, ⟨areaIndex (2,7,9), false, (103179/250000)⟩, ⟨areaIndex (5,6,9), false, (219977/500000)⟩, ⟨areaIndex (2,1,7), false, (503651/1000000)⟩, ⟨areaIndex (2,5,1), true, (352879/500000)⟩, ⟨areaIndex (2,3,5), true, (70559/250000)⟩, ⟨areaIndex (0,2,7), true, (4913/15625)⟩, ⟨areaIndex (5,6,8), true, (2727/10000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 38, [282, 281, 13], ⟨areaIndex (2,7,9), true, (66541/200000)⟩⟩, ⟨.polynomial 74, [19, 270, 269], ⟨areaIndex (4,5,1), true, (144611/500000)⟩⟩, ⟨.polynomial 63, [59, 22, 15], ⟨areaIndex (5,6,9), true, (360847/1000000)⟩⟩, ⟨.polynomial 64, [9, 4], ⟨areaIndex (0,2,9), true, (93789/500000)⟩⟩, ⟨.polynomial 41, [34], ⟨areaIndex (0,3,1), true, (412817/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [267, 14, 309, 31, 35, 9, 3], ⟨areaIndex (5,1,6), true, (388873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [268, 15, 310, 32, 307, 25, 24], ⟨areaIndex (5,6,7), true, (56719/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [269, 16, 311, 33, 50, 7, 276], ⟨areaIndex (1,6,7), true, (44433/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,6,7), true, (44433/250000)⟩, ⟨areaIndex (5,6,7), true, (56719/500000)⟩, ⟨areaIndex (5,1,6), true, (388873/1000000)⟩, ⟨areaIndex (0,3,1), true, (412817/1000000)⟩, ⟨areaIndex (0,2,9), true, (93789/500000)⟩, ⟨areaIndex (5,6,9), true, (360847/1000000)⟩, ⟨areaIndex (4,5,1), true, (144611/500000)⟩, ⟨areaIndex (2,7,9), true, (66541/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [267, 48, 312, 58, 306, 24, 25], ⟨areaIndex (1,6,9), true, (21869/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [266, 283, 57, 59, 30, 288, 7], ⟨areaIndex (4,5,6), true, (11671/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [263, 17, 306, 21, 319, 316], ⟨areaIndex (0,3,6), true, (48433/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [259, 21, 292, 26, 324, 6, 309], ⟨areaIndex (0,1,6), true, (16679/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [259, 280, 12, 31, 298, 279], ⟨areaIndex (5,7,9), true, (3253/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [259, 10, 294, 38, 260, 280], ⟨areaIndex (5,1,6), false, (462337/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [260, 1, 13, 33, 327, 44, 312], ⟨areaIndex (0,1,7), true, (237647/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,5, true⟩, [261, 2, 14, 34, 261], ⟨areaIndex (2,5,7), false, (149407/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,5,7), false, (149407/500000)⟩, ⟨areaIndex (0,1,7), true, (237647/1000000)⟩, ⟨areaIndex (5,1,6), false, (462337/1000000)⟩, ⟨areaIndex (5,7,9), true, (3253/31250)⟩, ⟨areaIndex (0,1,6), true, (16679/125000)⟩, ⟨areaIndex (0,3,6), true, (48433/500000)⟩, ⟨areaIndex (4,5,6), true, (11671/62500)⟩, ⟨areaIndex (1,6,9), true, (21869/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [262, 3, 15, 35, 262], ⟨areaIndex (2,7,9), false, (412291/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [20, 9, 299, 31, 41, 295, 53], ⟨areaIndex (3,4,6), true, (241571/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [21, 10, 300, 32, 23, 293, 53], ⟨areaIndex (3,5,6), true, (169877/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,2, false⟩, [2, 32, 300, 301, 25, 15], ⟨areaIndex (0,2,6), true, (113237/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [3, 33, 301, 302, 39, 306], ⟨areaIndex (2,5,6), true, (41199/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [261, 289, 290, 39, 325, 32, 9], ⟨areaIndex (0,6,7), true, (5697/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [8, 14, 15, 290, 301, 300, 4], ⟨areaIndex (3,4,7), true, (50383/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [9, 15, 16, 291, 265, 297], ⟨areaIndex (3,1,7), false, (22867/50000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,1,7), false, (22867/50000)⟩, ⟨areaIndex (3,4,7), true, (50383/200000)⟩, ⟨areaIndex (0,6,7), true, (5697/50000)⟩, ⟨areaIndex (2,5,6), true, (41199/200000)⟩, ⟨areaIndex (0,2,6), true, (113237/1000000)⟩, ⟨areaIndex (3,5,6), true, (169877/500000)⟩, ⟨areaIndex (3,4,6), true, (241571/1000000)⟩, ⟨areaIndex (2,7,9), false, (412291/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [10, 16, 17, 292, 22, 14], ⟨areaIndex (4,5,7), true, (4341/40000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [27, 38, 12, 18, 4, 311], ⟨areaIndex (2,5,7), true, (227681/1000000)⟩⟩, ⟨.polynomial 44, [6, 4, 308], ⟨areaIndex (0,2,7), true, (320177/1000000)⟩⟩, ⟨.polynomial 47, [328, 12, 295], ⟨areaIndex (0,5,1), true, (423647/1000000)⟩⟩, ⟨.polynomial 78, [275, 2, 296], ⟨areaIndex (2,1,7), false, (247599/500000)⟩⟩, ⟨.polynomial 49, [275, 8, 310], ⟨areaIndex (5,6,9), false, (21831/50000)⟩⟩, ⟨.polynomial 0, [276, 4, 17], ⟨areaIndex (2,7,9), false, (201919/500000)⟩⟩, ⟨.polynomial 79, [45, 313, 23], ⟨areaIndex (2,1,7), true, (198957/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,1,7), true, (198957/500000)⟩, ⟨areaIndex (2,7,9), false, (201919/500000)⟩, ⟨areaIndex (5,6,9), false, (21831/50000)⟩, ⟨areaIndex (2,1,7), false, (247599/500000)⟩, ⟨areaIndex (0,5,1), true, (423647/1000000)⟩, ⟨areaIndex (0,2,7), true, (320177/1000000)⟩, ⟨areaIndex (2,5,7), true, (227681/1000000)⟩, ⟨areaIndex (4,5,7), true, (4341/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 67, [7, 301, 300], ⟨areaIndex (4,5,1), true, (11781/40000)⟩⟩, ⟨.polynomial 68, [6, 314, 29, 315, 2], ⟨areaIndex (0,2,6), true, (116931/1000000)⟩⟩, ⟨.polynomial 7, [8, 315, 320, 316, 3], ⟨areaIndex (2,5,6), true, (106127/500000)⟩⟩, ⟨.polynomial 14, [9, 302, 321, 303, 282], ⟨areaIndex (5,7,9), true, (5253/50000)⟩⟩, ⟨.polynomial 52, [1, 0, 322, 29, 6], ⟨areaIndex (2,5,7), true, (11569/50000)⟩⟩, ⟨.polynomial 70, [4, 30, 27, 305, 23], ⟨areaIndex (4,5,7), true, (54913/500000)⟩⟩, ⟨.polynomial 53, [316, 301, 54, 307, 14], ⟨areaIndex (4,1,9), true, (70557/500000)⟩⟩, ⟨.polynomial 54, [314, 30, 313, 306, 25], ⟨areaIndex (3,1,9), true, (47281/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,1,9), true, (47281/250000)⟩, ⟨areaIndex (4,1,9), true, (70557/500000)⟩, ⟨areaIndex (4,5,7), true, (54913/500000)⟩, ⟨areaIndex (2,5,7), true, (11569/50000)⟩, ⟨areaIndex (5,7,9), true, (5253/50000)⟩, ⟨areaIndex (2,5,6), true, (106127/500000)⟩, ⟨areaIndex (0,2,6), true, (116931/1000000)⟩, ⟨areaIndex (4,5,1), true, (11781/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 71, [5, 50, 321, 21, 10], ⟨areaIndex (2,3,6), true, (74807/500000)⟩⟩, ⟨.polynomial 75, [6, 32, 322, 35, 11], ⟨areaIndex (2,1,6), true, (27197/200000)⟩⟩, ⟨.polynomial 80, [10, 35, 324, 310, 26], ⟨areaIndex (1,6,7), true, (180003/1000000)⟩⟩, ⟨.polynomial 81, [6, 306, 42, 311, 14], ⟨areaIndex (5,7,9), true, (105937/1000000)⟩⟩, ⟨.polynomial 76, [326, 0, 43, 37, 28], ⟨areaIndex (6,7,9), true, (79637/500000)⟩⟩, ⟨.polynomial 56, [323, 327, 314, 4, 22, 3, 21], ⟨areaIndex (2,4,6), true, (41931/200000)⟩⟩, ⟨.polynomial 77, [11, 4, 40], ⟨areaIndex (2,5,1), true, (92139/125000)⟩⟩, ⟨.polynomial 36, [12, 293, 328], ⟨areaIndex (5,6,9), false, (430361/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (5,6,9), false, (430361/1000000)⟩, ⟨areaIndex (2,5,1), true, (92139/125000)⟩, ⟨areaIndex (2,4,6), true, (41931/200000)⟩, ⟨areaIndex (6,7,9), true, (79637/500000)⟩, ⟨areaIndex (5,7,9), true, (105937/1000000)⟩, ⟨areaIndex (1,6,7), true, (180003/1000000)⟩, ⟨areaIndex (2,1,6), true, (27197/200000)⟩, ⟨areaIndex (2,3,6), true, (74807/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 62, [11, 294, 4], ⟨areaIndex (2,7,9), false, (199149/500000)⟩⟩, ⟨.polynomial 37, [7, 331, 6], ⟨areaIndex (2,1,7), true, (102247/250000)⟩⟩, ⟨.polynomial 38, [332, 331, 5], ⟨areaIndex (2,7,9), true, (172637/500000)⟩⟩, ⟨.polynomial 74, [13, 320, 319], ⟨areaIndex (4,5,1), true, (147913/500000)⟩⟩, ⟨.polynomial 63, [45, 4, 7], ⟨areaIndex (5,7,9), false, (157649/1000000)⟩⟩, ⟨.polynomial 63, [46, 9, 8], ⟨areaIndex (5,6,9), true, (378649/1000000)⟩⟩, ⟨.polynomial 39, [7, 300], ⟨areaIndex (2,1,9), true, (66309/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [317, 9, 359, 21, 27, 8, 3], ⟨areaIndex (5,1,6), true, (201853/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,1,6), true, (201853/500000)⟩, ⟨areaIndex (2,1,9), true, (66309/500000)⟩, ⟨areaIndex (5,6,9), true, (378649/1000000)⟩, ⟨areaIndex (5,7,9), false, (157649/1000000)⟩, ⟨areaIndex (4,5,1), true, (147913/500000)⟩, ⟨areaIndex (2,7,9), true, (172637/500000)⟩, ⟨areaIndex (2,1,7), true, (102247/250000)⟩, ⟨areaIndex (2,7,9), false, (199149/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [318, 10, 360, 22, 357, 19, 18], ⟨areaIndex (5,6,7), true, (58297/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [319, 11, 361, 23, 42, 7, 326], ⟨areaIndex (1,6,7), true, (187959/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [317, 40, 362, 47, 356, 18, 19], ⟨areaIndex (1,6,9), true, (55631/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [306, 3, 17, 24, 306], ⟨areaIndex (2,1,6), false, (199919/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,9, false⟩, [306, 6, 341, 25, 306], ⟨areaIndex (2,6,9), false, (18089/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,5, true⟩, [307, 17, 10, 24, 307], ⟨areaIndex (2,5,7), false, (71101/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 5,1, true⟩, [308, 18, 11, 25, 309, 329], ⟨areaIndex (5,1,7), false, (73527/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [14, 18, 344, 345, 26, 349], ⟨areaIndex (2,5,6), true, (21607/100000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,5,6), true, (21607/100000)⟩, ⟨areaIndex (5,1,7), false, (73527/500000)⟩, ⟨areaIndex (2,5,7), false, (71101/250000)⟩, ⟨areaIndex (2,6,9), false, (18089/125000)⟩, ⟨areaIndex (2,1,6), false, (199919/1000000)⟩, ⟨areaIndex (1,6,9), true, (55631/500000)⟩, ⟨areaIndex (1,6,7), true, (187959/1000000)⟩, ⟨areaIndex (5,6,7), true, (58297/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 5,1, true⟩, [15, 19, 345, 346, 311, 1, 331], ⟨areaIndex (5,1,6), false, (55937/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 5,9, true⟩, [16, 20, 346, 347, 311, 12], ⟨areaIndex (5,6,9), false, (428903/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, false⟩, [1, 8, 9, 334, 313, 6], ⟨areaIndex (2,1,7), false, (475293/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,9, false⟩, [2, 9, 10, 335, 313, 12, 6], ⟨areaIndex (2,7,9), false, (96649/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 6,9, false⟩, [3, 10, 11, 336, 2, 9], ⟨areaIndex (6,7,9), false, (199029/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [3, 24, 25, 12, 5, 355], ⟨areaIndex (2,5,7), true, (121013/500000)⟩⟩, ⟨.polynomial 82, [6, 28, 14], ⟨areaIndex (2,5,1), true, (755761/1000000)⟩⟩, ⟨.polynomial 49, [317, 7, 352], ⟨areaIndex (5,6,9), false, (85309/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (5,6,9), false, (85309/200000)⟩, ⟨areaIndex (2,5,1), true, (755761/1000000)⟩, ⟨areaIndex (2,5,7), true, (121013/500000)⟩, ⟨areaIndex (6,7,9), false, (199029/1000000)⟩, ⟨areaIndex (2,7,9), false, (96649/250000)⟩, ⟨areaIndex (2,1,7), false, (475293/1000000)⟩, ⟨areaIndex (5,6,9), false, (428903/1000000)⟩, ⟨areaIndex (5,1,6), false, (55937/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 7, [2, 353, 358, 354, 4], ⟨areaIndex (2,5,6), true, (225171/1000000)⟩⟩, ⟨.polynomial 83, [2, 16, 0, 341, 8], ⟨areaIndex (2,5,7), true, (243707/1000000)⟩⟩, ⟨.polynomial 14, [0, 341, 360, 342, 321], ⟨areaIndex (5,7,9), true, (53443/500000)⟩⟩, ⟨.polynomial 52, [2, 0, 361, 18, 3], ⟨areaIndex (2,5,7), true, (123063/500000)⟩⟩, ⟨.polynomial 81, [0, 339, 25, 344, 9], ⟨areaIndex (5,7,9), true, (57859/500000)⟩⟩, ⟨.polynomial 76, [359, 0, 26, 20, 8], ⟨areaIndex (2,5,7), true, (256337/1000000)⟩⟩, ⟨.polynomial 76, [360, 1, 27, 21, 16], ⟨areaIndex (6,7,9), true, (179387/1000000)⟩⟩, ⟨.polynomial 62, [1, 325, 2], ⟨areaIndex (2,7,9), false, (9089/25000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,7,9), false, (9089/25000)⟩, ⟨areaIndex (6,7,9), true, (179387/1000000)⟩, ⟨areaIndex (2,5,7), true, (256337/1000000)⟩, ⟨areaIndex (5,7,9), true, (57859/500000)⟩, ⟨areaIndex (2,5,7), true, (123063/500000)⟩, ⟨areaIndex (5,7,9), true, (53443/500000)⟩, ⟨areaIndex (2,5,7), true, (243707/1000000)⟩, ⟨areaIndex (2,5,6), true, (225171/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 38, [361, 0, 1], ⟨areaIndex (2,6,7), false, (91173/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,6,7), false, (91173/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS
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
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 363) (u := 0) (low := (93/1000)) (high := (91173/1000000))
    hstate40 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc hEHQ hACP hAEP hAPR hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmmmp
