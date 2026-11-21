module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSBoundsRmpmmm

/-! The scalar contradiction of the AB/FS route Rmpmmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmmmmpp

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

def facts : List SFact := [Bracket.fact (0,5,7) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (5,6,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf18 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,8,9) false
    exact h
  let tb19 := (Bracket.fact (7,8,9) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb20 := (Bracket.fact (7,8,1) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,5,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (50978891299/62500000000)⟩, ⟨areaIndex (4,5,9), false, (80271252339/200000000000)⟩, ⟨areaIndex (4,5,1), false, (243477630971/500000000000)⟩, ⟨areaIndex (3,1,8), false, (13468427871/25000000000)⟩, ⟨areaIndex (3,5,9), false, (147123/200000)⟩, ⟨areaIndex (3,5,1), false, (430041/500000)⟩, ⟨areaIndex (3,4,1), false, (203530746231/250000000000)⟩, ⟨areaIndex (3,4,5), false, (69859/250000)⟩, ⟨areaIndex (2,1,9), false, (31016112563/62500000000)⟩, ⟨areaIndex (2,1,7), false, (53160510309/100000000000)⟩, ⟨areaIndex (2,5,9), false, (147123/200000)⟩, ⟨areaIndex (2,5,1), false, (50992428737/62500000000)⟩, ⟨areaIndex (2,3,5), false, (147123/200000)⟩, ⟨areaIndex (0,1,8), false, (46697/62500)⟩, ⟨areaIndex (0,5,8), false, (109197/125000)⟩, ⟨areaIndex (0,5,1), false, (20081624577/31250000000)⟩, ⟨areaIndex (0,4,8), false, (664643/1000000)⟩, ⟨areaIndex (0,4,5), false, (149547532479/250000000000)⟩, ⟨areaIndex (0,3,7), false, (176036120541/250000000000)⟩, ⟨areaIndex (0,3,5), false, (430041/500000)⟩, ⟨areaIndex (0,3,4), false, (74469747521/100000000000)⟩, ⟨areaIndex (0,2,9), false, (63390218659/125000000000)⟩, ⟨areaIndex (0,2,5), false, (167789285251/250000000000)⟩, ⟨areaIndex (0,2,4), false, (3144121841/5000000000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (55805496197/125000000000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (279/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (16099/62500)⟩, ⟨areaIndex (3,5,1), true, (180141/250000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (212922239299/1000000000000)⟩, ⟨areaIndex (3,4,1), true, (256522369029/500000000000)⟩, ⟨areaIndex (3,4,5), true, (69959/500000)⟩, ⟨areaIndex (2,8,9), true, (8423082049/31250000000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,8), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,8), true, (57345070297/250000000000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,9), true, (341425594363/1000000000000)⟩, ⟨areaIndex (2,4,1), true, (13103480709/25000000000)⟩, ⟨areaIndex (2,4,5), true, (106484875993/500000000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (52531/250000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,8), true, (16049659333/31250000000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (25530252479/100000000000)⟩, ⟨areaIndex (0,3,8), true, (435957361/3906250000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (180141/250000)⟩, ⟨areaIndex (0,3,4), true, (100452467521/250000000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (50978891299/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((50978891299/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (80271252339/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((80271252339/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (243477630971/500000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,5) true (69859/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((69859/250000))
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
    cap_seed hs (0,4,5) true (149547532479/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((149547532479/250000000000))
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
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (55805496197/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-55805496197/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (16099/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-16099/62500))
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,4,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 2 6 4 5 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 3 1 4 5 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 4 7 2 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 4 9 0 5 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 4 9 5 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.six 7 9 3 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (9,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (1,3,4,7,9) true (2193361/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,4,1,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨1,2,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨1,2,5,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,2,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,3,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,3,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C114

namespace C115
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C116

namespace C117
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def rel : Relation := Relation.six 0 6 4 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C118

namespace C119
def rel : Relation := Relation.six 0 6 4 5 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C119

namespace C120
def rel : Relation := Relation.six 2 3 4 5 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C121

namespace C122
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C122

namespace C123
def rel : Relation := Relation.six 2 5 1 7 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C123

namespace C124
def rel : Relation := Relation.six 2 1 3 5 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C124

namespace C125
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C125

namespace C126
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C126

namespace C127
def rel : Relation := Relation.six 2 6 3 1 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C127

namespace C128
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C128

namespace C129
def rel : Relation := Relation.six 2 6 4 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C129

namespace C130
def rel : Relation := Relation.six 2 6 4 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C130

namespace C131
def rel : Relation := Relation.six 2 6 5 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C131

namespace C132
def rel : Relation := Relation.six 2 6 1 7 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C132

namespace C133
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C133

namespace C134
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C134

namespace C135
def rel : Relation := Relation.six 2 7 3 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C135

namespace C136
def rel : Relation := Relation.six 2 8 3 1 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C136

namespace C137
def rel : Relation := Relation.six 2 9 5 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C137

namespace C138
def rel : Relation := Relation.six 3 4 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C138

namespace C139
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C139

namespace C140
def rel : Relation := Relation.six 3 1 0 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C140

namespace C141
def rel : Relation := Relation.six 3 1 4 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C141

namespace C142
def rel : Relation := Relation.six 3 1 6 7 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C142

namespace C143
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C143

namespace C144
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C144

namespace C145
def rel : Relation := Relation.six 3 7 4 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C145

namespace C146
def rel : Relation := Relation.six 3 8 2 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C146

namespace C147
def rel : Relation := Relation.six 3 8 2 5 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C147

namespace C148
def rel : Relation := Relation.six 3 9 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C148

namespace C149
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C149

namespace C150
def rel : Relation := Relation.six 4 1 2 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C150

namespace C151
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C151

namespace C152
def rel : Relation := Relation.six 4 7 2 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C152

namespace C153
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C153

namespace C154
def rel : Relation := Relation.six 4 7 5 1 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C154

namespace C155
def rel : Relation := Relation.six 4 9 2 5 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C155

namespace C156
def rel : Relation := Relation.six 4 9 3 5 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C156

namespace C157
def rel : Relation := Relation.six 4 9 3 5 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C157

namespace C158
def rel : Relation := Relation.six 4 9 3 1 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C158

namespace C159
def rel : Relation := Relation.six 4 9 5 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C159

namespace C160
def rel : Relation := Relation.six 4 9 5 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C160

namespace C161
def rel : Relation := Relation.six 4 9 1 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C161

namespace C162
def rel : Relation := Relation.six 5 1 0 3 4 6
def clause : Clause := [(rel.index facts true).getD []]
end C162

namespace C163
def rel : Relation := Relation.six 5 1 2 4 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C163

namespace C164
def rel : Relation := Relation.six 5 1 4 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C164

namespace C165
def rel : Relation := Relation.six 5 1 4 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C165

namespace C166
def rel : Relation := Relation.six 5 6 0 3 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C166

namespace C167
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C167

namespace C168
def rel : Relation := Relation.six 5 7 0 3 4 6
def clause : Clause := [(rel.index facts true).getD []]
end C168

namespace C169
def rel : Relation := Relation.six 5 7 0 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C169

namespace C170
def rel : Relation := Relation.six 5 7 0 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C170

namespace C171
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C171

namespace C172
def rel : Relation := Relation.six 5 7 2 1 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C172

namespace C173
def rel : Relation := Relation.six 5 7 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C173

namespace C174
def rel : Relation := Relation.six 5 7 4 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C174

namespace C175
def rel : Relation := Relation.six 5 8 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C175

namespace C176
def rel : Relation := Relation.six 5 8 0 3 4 7
def clause : Clause := [(rel.index facts true).getD []]
end C176

namespace C177
def rel : Relation := Relation.six 5 8 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C177

namespace C178
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C178

namespace C179
def rel : Relation := Relation.six 5 8 2 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C179

namespace C180
def rel : Relation := Relation.six 5 8 3 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C180

namespace C181
def rel : Relation := Relation.six 5 8 4 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C181

namespace C182
def rel : Relation := Relation.six 5 8 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C182

namespace C183
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [(rel.index facts true).getD []]
end C183

namespace C184
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C184

namespace C185
def rel : Relation := Relation.six 1 6 2 3 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C185

namespace C186
def rel : Relation := Relation.six 1 6 4 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C186

namespace C187
def rel : Relation := Relation.six 1 7 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C187

namespace C188
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C188

namespace C189
def rel : Relation := Relation.six 1 7 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C189

namespace C190
def rel : Relation := Relation.six 1 7 2 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C190

namespace C191
def rel : Relation := Relation.six 1 7 2 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C191

namespace C192
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C192

namespace C193
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C193

namespace C194
def rel : Relation := Relation.six 1 7 3 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C194

namespace C195
def rel : Relation := Relation.six 1 8 3 4 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C195

namespace C196
def rel : Relation := Relation.six 1 8 3 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C196

namespace C197
def rel : Relation := Relation.six 1 9 3 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C197

namespace C198
def rel : Relation := Relation.six 6 7 0 2 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C198

namespace C199
def rel : Relation := Relation.six 6 7 2 3 4 9
def clause : Clause := [(rel.index facts false).getD []]
end C199

namespace C200
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C200

namespace C201
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C201

namespace C202
def rel : Relation := Relation.six 6 7 3 4 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C202

namespace C203
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C203

namespace C204
def rel : Relation := Relation.six 6 7 3 1 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C204

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (9,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 3 4 7 9 true (179/250) (461/1000) (38/125) (2193361/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,3,4) true (179/250) (256522369029/500000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,3,4) true (256522369029/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 1 3 4 false
              [(-1,[2, 3]), (1,[2, 5]), (-1,[5])] ((-256522369029/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,7) true (461/1000) (212922239299/1000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,7) true (212922239299/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-212922239299/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,7,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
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
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel false (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    equation_clause hs C105.rel false (by decide) (by decide +kernel),
    equation_clause hs C106.rel true (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel true (by decide) (by decide +kernel),
    equation_clause hs C109.rel true (by decide) (by decide +kernel),
    equation_clause hs C110.rel true (by decide) (by decide +kernel),
    equation_clause hs C111.rel true (by decide) (by decide +kernel),
    equation_clause hs C112.rel true (by decide) (by decide +kernel),
    equation_clause hs C113.rel true (by decide) (by decide +kernel),
    equation_clause hs C114.rel false (by decide) (by decide +kernel),
    equation_clause hs C115.rel true (by decide) (by decide +kernel),
    equation_clause hs C116.rel false (by decide) (by decide +kernel),
    equation_clause hs C117.rel true (by decide) (by decide +kernel),
    equation_clause hs C118.rel false (by decide) (by decide +kernel),
    equation_clause hs C119.rel false (by decide) (by decide +kernel),
    equation_clause hs C120.rel true (by decide) (by decide +kernel),
    equation_clause hs C121.rel false (by decide) (by decide +kernel),
    equation_clause hs C122.rel false (by decide) (by decide +kernel),
    equation_clause hs C123.rel false (by decide) (by decide +kernel),
    equation_clause hs C124.rel true (by decide) (by decide +kernel),
    equation_clause hs C125.rel true (by decide) (by decide +kernel),
    equation_clause hs C126.rel true (by decide) (by decide +kernel),
    equation_clause hs C127.rel true (by decide) (by decide +kernel),
    equation_clause hs C128.rel false (by decide) (by decide +kernel),
    equation_clause hs C129.rel false (by decide) (by decide +kernel),
    equation_clause hs C130.rel false (by decide) (by decide +kernel),
    equation_clause hs C131.rel true (by decide) (by decide +kernel),
    equation_clause hs C132.rel false (by decide) (by decide +kernel),
    equation_clause hs C133.rel false (by decide) (by decide +kernel),
    equation_clause hs C134.rel false (by decide) (by decide +kernel),
    equation_clause hs C135.rel false (by decide) (by decide +kernel),
    equation_clause hs C136.rel false (by decide) (by decide +kernel),
    equation_clause hs C137.rel true (by decide) (by decide +kernel),
    equation_clause hs C138.rel true (by decide) (by decide +kernel),
    equation_clause hs C139.rel false (by decide) (by decide +kernel),
    equation_clause hs C140.rel true (by decide) (by decide +kernel),
    equation_clause hs C141.rel false (by decide) (by decide +kernel),
    equation_clause hs C142.rel false (by decide) (by decide +kernel),
    equation_clause hs C143.rel false (by decide) (by decide +kernel),
    equation_clause hs C144.rel false (by decide) (by decide +kernel),
    equation_clause hs C145.rel false (by decide) (by decide +kernel),
    equation_clause hs C146.rel true (by decide) (by decide +kernel),
    equation_clause hs C147.rel true (by decide) (by decide +kernel),
    equation_clause hs C148.rel true (by decide) (by decide +kernel),
    equation_clause hs C149.rel true (by decide) (by decide +kernel),
    equation_clause hs C150.rel false (by decide) (by decide +kernel),
    equation_clause hs C151.rel false (by decide) (by decide +kernel),
    equation_clause hs C152.rel false (by decide) (by decide +kernel),
    equation_clause hs C153.rel true (by decide) (by decide +kernel),
    equation_clause hs C154.rel false (by decide) (by decide +kernel),
    equation_clause hs C155.rel true (by decide) (by decide +kernel),
    equation_clause hs C156.rel true (by decide) (by decide +kernel),
    equation_clause hs C157.rel false (by decide) (by decide +kernel),
    equation_clause hs C158.rel true (by decide) (by decide +kernel),
    equation_clause hs C159.rel false (by decide) (by decide +kernel),
    equation_clause hs C160.rel true (by decide) (by decide +kernel),
    equation_clause hs C161.rel false (by decide) (by decide +kernel),
    equation_clause hs C162.rel true (by decide) (by decide +kernel),
    equation_clause hs C163.rel true (by decide) (by decide +kernel),
    equation_clause hs C164.rel false (by decide) (by decide +kernel),
    equation_clause hs C165.rel true (by decide) (by decide +kernel),
    equation_clause hs C166.rel true (by decide) (by decide +kernel),
    equation_clause hs C167.rel true (by decide) (by decide +kernel),
    equation_clause hs C168.rel true (by decide) (by decide +kernel),
    equation_clause hs C169.rel true (by decide) (by decide +kernel),
    equation_clause hs C170.rel false (by decide) (by decide +kernel),
    equation_clause hs C171.rel true (by decide) (by decide +kernel),
    equation_clause hs C172.rel false (by decide) (by decide +kernel),
    equation_clause hs C173.rel false (by decide) (by decide +kernel),
    equation_clause hs C174.rel true (by decide) (by decide +kernel),
    equation_clause hs C175.rel true (by decide) (by decide +kernel),
    equation_clause hs C176.rel true (by decide) (by decide +kernel),
    equation_clause hs C177.rel true (by decide) (by decide +kernel),
    equation_clause hs C178.rel true (by decide) (by decide +kernel),
    equation_clause hs C179.rel false (by decide) (by decide +kernel),
    equation_clause hs C180.rel true (by decide) (by decide +kernel),
    equation_clause hs C181.rel true (by decide) (by decide +kernel),
    equation_clause hs C182.rel true (by decide) (by decide +kernel),
    equation_clause hs C183.rel true (by decide) (by decide +kernel),
    equation_clause hs C184.rel true (by decide) (by decide +kernel),
    equation_clause hs C185.rel false (by decide) (by decide +kernel),
    equation_clause hs C186.rel false (by decide) (by decide +kernel),
    equation_clause hs C187.rel false (by decide) (by decide +kernel),
    equation_clause hs C188.rel false (by decide) (by decide +kernel),
    equation_clause hs C189.rel true (by decide) (by decide +kernel),
    equation_clause hs C190.rel false (by decide) (by decide +kernel),
    equation_clause hs C191.rel false (by decide) (by decide +kernel),
    equation_clause hs C192.rel false (by decide) (by decide +kernel),
    equation_clause hs C193.rel false (by decide) (by decide +kernel),
    equation_clause hs C194.rel false (by decide) (by decide +kernel),
    equation_clause hs C195.rel false (by decide) (by decide +kernel),
    equation_clause hs C196.rel false (by decide) (by decide +kernel),
    equation_clause hs C197.rel false (by decide) (by decide +kernel),
    equation_clause hs C198.rel true (by decide) (by decide +kernel),
    equation_clause hs C199.rel false (by decide) (by decide +kernel),
    equation_clause hs C200.rel false (by decide) (by decide +kernel),
    equation_clause hs C201.rel false (by decide) (by decide +kernel),
    equation_clause hs C202.rel true (by decide) (by decide +kernel),
    equation_clause hs C203.rel false (by decide) (by decide +kernel),
    equation_clause hs C204.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [78, 65, 75, 73, 18], ⟨areaIndex (0,2,5), true, (74447/250000)⟩⟩, ⟨.polynomial 1, [74, 69, 72, 70, 21], ⟨areaIndex (0,5,6), true, (121869/1000000)⟩⟩, ⟨.polynomial 2, [56, 48, 55, 51, 10], ⟨areaIndex (2,4,6), true, (162209/1000000)⟩⟩, ⟨.polynomial 3, [55, 49, 53, 52, 11], ⟨areaIndex (2,5,6), true, (91171/500000)⟩⟩, ⟨.polynomial 4, [77, 45, 74, 48, 24], ⟨areaIndex (3,5,8), true, (22191/200000)⟩⟩, ⟨.polynomial 5, [62, 46, 61, 48, 8], ⟨areaIndex (2,3,4), true, (136727/1000000)⟩⟩, ⟨.polynomial 6, [63, 1, 62, 46, 18], ⟨areaIndex (3,1,8), true, (133179/1000000)⟩⟩, ⟨.polynomial 7, [50, 42, 48, 43, 14], ⟨areaIndex (4,1,8), true, (131801/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,1,8), true, (131801/500000)⟩, ⟨areaIndex (3,1,8), true, (133179/1000000)⟩, ⟨areaIndex (2,3,4), true, (136727/1000000)⟩, ⟨areaIndex (3,5,8), true, (22191/200000)⟩, ⟨areaIndex (2,5,6), true, (91171/500000)⟩, ⟨areaIndex (2,4,6), true, (162209/1000000)⟩, ⟨areaIndex (0,5,6), true, (121869/1000000)⟩, ⟨areaIndex (0,2,5), true, (74447/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [52, 41, 51, 42, 10], ⟨areaIndex (3,4,9), true, (320669/1000000)⟩⟩, ⟨.polynomial 9, [8, 39, 74, 61, 24], ⟨areaIndex (2,5,7), true, (143533/1000000)⟩⟩, ⟨.polynomial 10, [83, 44, 73, 54, 14], ⟨areaIndex (0,4,5), true, (163179/500000)⟩⟩, ⟨.polynomial 11, [84, 41, 76, 51, 26], ⟨areaIndex (3,5,7), true, (104281/500000)⟩⟩, ⟨.polynomial 12, [77, 41, 76, 42, 27], ⟨areaIndex (5,7,8), true, (138937/1000000)⟩⟩, ⟨.polynomial 13, [57, 41, 53, 47, 15], ⟨areaIndex (3,5,9), true, (439567/1000000)⟩⟩, ⟨.polynomial 13, [58, 42, 54, 48, 18], ⟨areaIndex (4,5,1), true, (14549/50000)⟩⟩, ⟨.polynomial 14, [59, 41, 54, 49, 19], ⟨areaIndex (4,5,6), true, (75381/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,5,6), true, (75381/500000)⟩, ⟨areaIndex (4,5,1), true, (14549/50000)⟩, ⟨areaIndex (3,5,9), true, (439567/1000000)⟩, ⟨areaIndex (5,7,8), true, (138937/1000000)⟩, ⟨areaIndex (3,5,7), true, (104281/500000)⟩, ⟨areaIndex (0,4,5), true, (163179/500000)⟩, ⟨areaIndex (2,5,7), true, (143533/1000000)⟩, ⟨areaIndex (3,4,9), true, (320669/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [60, 41, 4, 50, 20], ⟨areaIndex (4,5,7), true, (96791/1000000)⟩⟩, ⟨.polynomial 16, [74, 45, 64, 57, 28], ⟨areaIndex (3,1,9), true, (4347/15625)⟩⟩, ⟨.polynomial 17, [72, 46, 65, 3, 29], ⟨areaIndex (4,1,9), true, (159249/1000000)⟩⟩, ⟨.polynomial 18, [67, 47, 66, 48, 30], ⟨areaIndex (1,8,9), true, (184469/1000000)⟩⟩, ⟨.polynomial 19, [63, 51, 58, 5, 25], ⟨areaIndex (4,1,6), true, (3092/15625)⟩⟩, ⟨.polynomial 20, [70, 84, 67, 87, 68, 19, 43], ⟨areaIndex (1,6,9), true, (127981/1000000)⟩⟩, ⟨.polynomial 21, [60, 86, 59, 88, 15, 20, 41], ⟨areaIndex (1,6,8), true, (26143/250000)⟩⟩, ⟨.polynomial 22, [67, 85, 8, 94, 63, 91, 29], ⟨areaIndex (0,5,6), true, (26307/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,5,6), true, (26307/200000)⟩, ⟨areaIndex (1,6,8), true, (26143/250000)⟩, ⟨areaIndex (1,6,9), true, (127981/1000000)⟩, ⟨areaIndex (4,1,6), true, (3092/15625)⟩, ⟨areaIndex (1,8,9), true, (184469/1000000)⟩, ⟨areaIndex (4,1,9), true, (159249/1000000)⟩, ⟨areaIndex (3,1,9), true, (4347/15625)⟩, ⟨areaIndex (4,5,7), true, (96791/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [52, 18, 6, 79, 10, 78, 29], ⟨areaIndex (2,4,9), true, (351547/1000000)⟩⟩, ⟨.polynomial 24, [1, 72, 51, 102, 88, 74, 36], ⟨areaIndex (0,6,9), true, (21717/200000)⟩⟩, ⟨.polynomial 25, [9, 72, 51, 23, 58, 22, 27], ⟨areaIndex (2,6,7), true, (20453/200000)⟩⟩, ⟨.polynomial 26, [95, 72, 86, 2, 94, 73, 48], ⟨areaIndex (4,6,8), true, (20633/125000)⟩⟩, ⟨.polynomial 27, [52, 72, 60, 68, 9, 16, 32], ⟨areaIndex (4,1,7), true, (9621/62500)⟩⟩, ⟨.polynomial 28, [18, 11, 63, 101, 92, 72, 34], ⟨areaIndex (0,4,9), true, (72499/200000)⟩⟩, ⟨.polynomial 29, [14, 12, 56, 73, 64, 68, 35], ⟨areaIndex (4,6,9), true, (245359/1000000)⟩⟩, ⟨.polynomial 30, [14, 13, 56, 74, 63, 71, 32], ⟨areaIndex (3,1,7), true, (352937/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,1,7), true, (352937/1000000)⟩, ⟨areaIndex (4,6,9), true, (245359/1000000)⟩, ⟨areaIndex (0,4,9), true, (72499/200000)⟩, ⟨areaIndex (4,1,7), true, (9621/62500)⟩, ⟨areaIndex (4,6,8), true, (20633/125000)⟩, ⟨areaIndex (2,6,7), true, (20453/200000)⟩, ⟨areaIndex (0,6,9), true, (21717/200000)⟩, ⟨areaIndex (2,4,9), true, (351547/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [90, 3, 84, 74, 89, 15, 37], ⟨areaIndex (2,4,7), true, (60203/250000)⟩⟩, ⟨.polynomial 32, [85, 65, 61, 0, 80, 16, 43], ⟨areaIndex (4,1,7), true, (154893/1000000)⟩⟩, ⟨.polynomial 33, [100, 66, 64, 4, 99, 15, 35], ⟨areaIndex (0,1,7), true, (185543/1000000)⟩⟩, ⟨.polynomial 34, [66, 67, 62, 16, 65, 4, 36], ⟨areaIndex (1,6,7), true, (158401/1000000)⟩⟩, ⟨.polynomial 35, [78, 64, 68, 76, 27, 66, 38], ⟨areaIndex (3,7,9), true, (239521/1000000)⟩⟩, ⟨.polynomial 36, [95, 15, 77, 83, 94, 63, 48], ⟨areaIndex (3,6,9), true, (210503/1000000)⟩⟩, ⟨.polynomial 37, [111, 62, 104, 1, 110, 63, 43], ⟨areaIndex (0,7,9), true, (185779/1000000)⟩⟩, ⟨.polynomial 38, [94, 63, 91, 71, 93, 64, 41], ⟨areaIndex (2,7,9), true, (68329/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,7,9), true, (68329/250000)⟩, ⟨areaIndex (0,7,9), true, (185779/1000000)⟩, ⟨areaIndex (3,6,9), true, (210503/1000000)⟩, ⟨areaIndex (3,7,9), true, (239521/1000000)⟩, ⟨areaIndex (1,6,7), true, (158401/1000000)⟩, ⟨areaIndex (0,1,7), true, (185543/1000000)⟩, ⟨areaIndex (4,1,7), true, (154893/1000000)⟩, ⟨areaIndex (2,4,7), true, (60203/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [84, 64, 80, 72, 83, 65, 42], ⟨areaIndex (3,7,9), true, (262319/1000000)⟩⟩, ⟨.polynomial 40, [76, 0, 36, 73, 82, 66, 48], ⟨areaIndex (7,8,9), true, (77591/500000)⟩⟩, ⟨.polynomial 41, [118, 102, 15], ⟨areaIndex (0,2,7), true, (57653/200000)⟩⟩, ⟨.polynomial 42, [119, 17, 89], ⟨areaIndex (0,2,9), true, (58917/200000)⟩⟩, ⟨.polynomial 43, [112, 103, 16], ⟨areaIndex (0,4,8), true, (43883/125000)⟩⟩, ⟨.polynomial 44, [110, 10, 75], ⟨areaIndex (0,5,1), true, (371543/1000000)⟩⟩, ⟨.polynomial 45, [111, 7, 71], ⟨areaIndex (0,5,9), true, (371779/1000000)⟩⟩, ⟨.polynomial 46, [37, 7, 72], ⟨areaIndex (2,5,9), true, (509849/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,5,9), true, (509849/1000000)⟩, ⟨areaIndex (0,5,9), true, (371779/1000000)⟩, ⟨areaIndex (0,5,1), true, (371543/1000000)⟩, ⟨areaIndex (0,4,8), true, (43883/125000)⟩, ⟨areaIndex (0,2,9), true, (58917/200000)⟩, ⟨areaIndex (0,2,7), true, (57653/200000)⟩, ⟨areaIndex (7,8,9), true, (77591/500000)⟩, ⟨areaIndex (3,7,9), true, (262319/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [97, 21, 12], ⟨areaIndex (2,1,7), true, (176833/500000)⟩⟩, ⟨.polynomial 48, [98, 95, 27], ⟨areaIndex (2,1,9), true, (313981/1000000)⟩⟩, ⟨.polynomial 49, [38, 9, 75], ⟨areaIndex (3,5,9), true, (563881/1000000)⟩⟩, ⟨.polynomial 50, [34, 17, 81], ⟨areaIndex (4,5,1), true, (86171/250000)⟩⟩, ⟨.polynomial 51, [35, 84, 77], ⟨areaIndex (4,5,9), true, (282791/1000000)⟩⟩, ⟨.polynomial 52, [40, 78, 11], ⟨areaIndex (5,8,9), true, (387119/1000000)⟩⟩, ⟨.polynomial 53, [3, 55], ⟨areaIndex (3,4,9), true, (85663/250000)⟩⟩, ⟨.polynomial 54, [9], ⟨areaIndex (0,3,1), true, (371543/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,3,1), true, (371543/1000000)⟩, ⟨areaIndex (3,4,9), true, (85663/250000)⟩, ⟨areaIndex (5,8,9), true, (387119/1000000)⟩, ⟨areaIndex (4,5,9), true, (282791/1000000)⟩, ⟨areaIndex (4,5,1), true, (86171/250000)⟩, ⟨areaIndex (3,5,9), true, (563881/1000000)⟩, ⟨areaIndex (2,1,9), true, (313981/1000000)⟩, ⟨areaIndex (2,1,7), true, (176833/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [4], ⟨areaIndex (3,4,1), false, (163829/250000)⟩⟩, ⟨.polynomial 56, [], ⟨areaIndex (5,1,9), false, (249/1000)⟩⟩, ⟨.polynomial 57, [], ⟨areaIndex (0,1,9), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [82, 56, 127, 135, 13, 111, 7], ⟨areaIndex (5,1,6), true, (201637/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [83, 57, 128, 136, 25, 11, 26], ⟨areaIndex (1,6,7), true, (48049/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,9, true⟩, [83, 57, 37, 137, 17, 14], ⟨areaIndex (0,6,9), true, (109249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,7, false⟩, [83, 108, 0, 138, 19, 22], ⟨areaIndex (2,6,7), true, (102987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [84, 109, 1, 139, 137, 57, 8], ⟨areaIndex (3,4,6), true, (3486/15625)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,6), true, (3486/15625)⟩, ⟨areaIndex (2,6,7), true, (102987/1000000)⟩, ⟨areaIndex (0,6,9), true, (109249/1000000)⟩, ⟨areaIndex (1,6,7), true, (48049/250000)⟩, ⟨areaIndex (5,1,6), true, (201637/500000)⟩, ⟨areaIndex (0,1,9), false, (249/1000)⟩, ⟨areaIndex (5,1,9), false, (249/1000)⟩, ⟨areaIndex (3,4,1), false, (163829/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 110, 2, 140, 137, 122, 13], ⟨areaIndex (3,5,6), true, (368607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,8, true⟩, [86, 111, 3, 141, 129, 116, 11], ⟨areaIndex (5,6,8), true, (77607/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [86, 2, 134, 137, 131, 54, 49], ⟨areaIndex (5,6,7), true, (21581/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [87, 3, 135, 138, 20, 16, 14], ⟨areaIndex (5,6,9), true, (172277/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [87, 3, 44, 139, 12, 22], ⟨areaIndex (0,1,6), true, (19399/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [88, 4, 45, 140, 24, 110, 104], ⟨areaIndex (4,6,8), true, (101799/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [86, 0, 129, 138, 89, 114, 65], ⟨areaIndex (3,5,6), false, (292143/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [87, 1, 130, 139, 85, 106], ⟨areaIndex (5,6,8), false, (308047/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (5,6,8), false, (308047/500000)⟩, ⟨areaIndex (3,5,6), false, (292143/500000)⟩, ⟨areaIndex (4,6,8), true, (101799/500000)⟩, ⟨areaIndex (0,1,6), true, (19399/200000)⟩, ⟨areaIndex (5,6,9), true, (172277/500000)⟩, ⟨areaIndex (5,6,7), true, (21581/200000)⟩, ⟨areaIndex (5,6,8), true, (77607/250000)⟩, ⟨areaIndex (3,5,6), true, (368607/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [87, 102, 37, 137, 142, 67, 65], ⟨areaIndex (3,7,8), true, (22853/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [88, 103, 38, 138, 28, 108, 65], ⟨areaIndex (4,7,8), true, (155037/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 1,9, false⟩, [89, 104, 39, 139, 15, 16], ⟨areaIndex (1,7,9), false, (42593/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [89, 9, 134, 51, 148, 145], ⟨areaIndex (0,3,6), true, (46757/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [89, 53, 135, 7, 154, 133, 132], ⟨areaIndex (2,3,6), true, (116151/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [88, 17, 126, 73, 88], ⟨areaIndex (2,5,6), false, (63921/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [89, 18, 127, 74, 89], ⟨areaIndex (2,1,6), false, (230263/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, true⟩, [90, 19, 128, 75, 29, 107], ⟨areaIndex (1,6,9), true, (33159/200000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,6,9), true, (33159/200000)⟩, ⟨areaIndex (2,1,6), false, (230263/1000000)⟩, ⟨areaIndex (2,5,6), false, (63921/200000)⟩, ⟨areaIndex (2,3,6), true, (116151/1000000)⟩, ⟨areaIndex (0,3,6), true, (46757/500000)⟩, ⟨areaIndex (1,7,9), false, (42593/200000)⟩, ⟨areaIndex (4,7,8), true, (155037/1000000)⟩, ⟨areaIndex (3,7,8), true, (22853/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [89, 19, 17, 129, 136, 73, 7], ⟨areaIndex (3,6,8), true, (104503/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [89, 1, 127, 130, 133, 33], ⟨areaIndex (2,5,6), true, (56401/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [90, 2, 128, 131, 76, 125, 27], ⟨areaIndex (3,4,6), true, (3073/12500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [91, 3, 129, 132, 141, 123, 32], ⟨areaIndex (3,5,6), true, (93019/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,5, false⟩, [92, 4, 130, 133, 139, 32, 31], ⟨areaIndex (4,5,6), true, (125369/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [93, 5, 131, 134, 96, 113], ⟨areaIndex (5,1,6), false, (98531/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [91, 116, 54, 74, 130, 34], ⟨areaIndex (4,5,7), true, (98711/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [91, 112, 46, 75, 31, 41, 148], ⟨areaIndex (0,1,7), true, (113771/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,1,7), true, (113771/500000)⟩, ⟨areaIndex (4,5,7), true, (98711/1000000)⟩, ⟨areaIndex (5,1,6), false, (98531/200000)⟩, ⟨areaIndex (4,5,6), true, (125369/500000)⟩, ⟨areaIndex (3,5,6), true, (93019/250000)⟩, ⟨areaIndex (3,4,6), true, (3073/12500)⟩, ⟨areaIndex (2,5,6), true, (56401/250000)⟩, ⟨areaIndex (3,6,8), true, (104503/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [92, 113, 47, 76, 11, 6, 134], ⟨areaIndex (2,6,7), true, (143213/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 6,9, true⟩, [93, 114, 48, 77, 51, 21], ⟨areaIndex (6,7,9), true, (3737/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [92, 120, 56, 3, 164, 163, 34], ⟨areaIndex (0,3,7), true, (488341/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [93, 121, 57, 4, 159, 67, 22], ⟨areaIndex (0,6,7), true, (106067/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [93, 117, 124, 5, 146, 144, 42], ⟨areaIndex (2,1,7), true, (450733/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [94, 118, 125, 6, 136, 133, 75], ⟨areaIndex (3,1,7), true, (435123/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [95, 119, 126, 7, 11, 10, 56], ⟨areaIndex (3,6,7), true, (256129/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [96, 120, 127, 8, 74, 35, 15], ⟨areaIndex (1,6,7), true, (114129/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,6,7), true, (114129/500000)⟩, ⟨areaIndex (3,6,7), true, (256129/1000000)⟩, ⟨areaIndex (3,1,7), true, (435123/1000000)⟩, ⟨areaIndex (2,1,7), true, (450733/1000000)⟩, ⟨areaIndex (0,6,7), true, (106067/1000000)⟩, ⟨areaIndex (0,3,7), true, (488341/1000000)⟩, ⟨areaIndex (6,7,9), true, (3737/25000)⟩, ⟨areaIndex (2,6,7), true, (143213/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [97, 121, 128, 9, 88, 125, 76], ⟨areaIndex (1,7,8), true, (65877/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [11, 1, 30, 127, 149, 15], ⟨areaIndex (2,5,7), true, (194593/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, false⟩, [12, 2, 31, 128, 109, 19], ⟨areaIndex (2,1,7), false, (526631/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,6, false⟩, [13, 3, 32, 129, 21, 148], ⟨areaIndex (2,6,7), false, (168901/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,9, false⟩, [14, 4, 33, 130, 110, 50, 146], ⟨areaIndex (2,7,9), false, (69861/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [15, 5, 34, 131, 145, 144, 18], ⟨areaIndex (3,4,7), true, (120819/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [16, 6, 35, 132, 142, 18], ⟨areaIndex (3,5,7), true, (228061/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [17, 7, 36, 133, 108, 141], ⟨areaIndex (3,1,7), false, (98357/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,1,7), false, (98357/200000)⟩, ⟨areaIndex (3,5,7), true, (228061/1000000)⟩, ⟨areaIndex (3,4,7), true, (120819/500000)⟩, ⟨areaIndex (2,7,9), false, (69861/200000)⟩, ⟨areaIndex (2,6,7), false, (168901/1000000)⟩, ⟨areaIndex (2,1,7), false, (526631/1000000)⟩, ⟨areaIndex (2,5,7), true, (194593/1000000)⟩, ⟨areaIndex (1,7,8), true, (65877/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [18, 8, 37, 134, 52, 19], ⟨areaIndex (4,5,7), true, (122827/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,1, false⟩, [19, 9, 38, 135, 107, 84], ⟨areaIndex (4,1,7), false, (251019/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [20, 10, 39, 136, 135, 40], ⟨areaIndex (5,7,8), true, (156383/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,8, true⟩, [21, 11, 40, 137, 107, 84], ⟨areaIndex (1,7,8), false, (92659/200000)⟩⟩, ⟨.polynomial 58, [4, 33], ⟨areaIndex (3,1,9), false, (54467/100000)⟩⟩, ⟨.polynomial 59, [185, 17, 20], ⟨areaIndex (0,2,7), true, (8557/25000)⟩⟩, ⟨.polynomial 60, [34, 178, 27], ⟨areaIndex (0,3,4), true, (216177/500000)⟩⟩, ⟨.polynomial 61, [179, 170, 41], ⟨areaIndex (0,4,8), true, (194799/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,8), true, (194799/500000)⟩, ⟨areaIndex (0,3,4), true, (216177/500000)⟩, ⟨areaIndex (0,2,7), true, (8557/25000)⟩, ⟨areaIndex (3,1,9), false, (54467/100000)⟩, ⟨areaIndex (1,7,8), false, (92659/200000)⟩, ⟨areaIndex (5,7,8), true, (156383/1000000)⟩, ⟨areaIndex (4,1,7), false, (251019/1000000)⟩, ⟨areaIndex (4,5,7), true, (122827/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 62, [177, 24, 142], ⟨areaIndex (0,5,1), true, (206771/500000)⟩⟩, ⟨.polynomial 63, [36, 162, 151], ⟨areaIndex (2,3,1), true, (302151/1000000)⟩⟩, ⟨.polynomial 64, [16, 21, 144], ⟨areaIndex (2,5,1), true, (369163/500000)⟩⟩, ⟨.polynomial 64, [126, 22, 145], ⟨areaIndex (2,5,7), false, (136073/500000)⟩⟩, ⟨.polynomial 65, [18, 76, 141], ⟨areaIndex (2,5,9), true, (560909/1000000)⟩⟩, ⟨.polynomial 66, [166, 28, 21], ⟨areaIndex (2,1,7), true, (464471/1000000)⟩⟩, ⟨.polynomial 66, [19, 167, 29], ⟨areaIndex (1,6,7), false, (145209/500000)⟩⟩, ⟨.polynomial 67, [16, 25, 149], ⟨areaIndex (3,5,1), true, (94523/125000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,5,1), true, (94523/125000)⟩, ⟨areaIndex (1,6,7), false, (145209/500000)⟩, ⟨areaIndex (2,1,7), true, (464471/1000000)⟩, ⟨areaIndex (2,5,9), true, (560909/1000000)⟩, ⟨areaIndex (2,5,7), false, (136073/500000)⟩, ⟨areaIndex (2,5,1), true, (369163/500000)⟩, ⟨areaIndex (2,3,1), true, (302151/1000000)⟩, ⟨areaIndex (0,5,1), true, (206771/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 67, [125, 26, 150], ⟨areaIndex (3,5,7), false, (331959/1000000)⟩⟩, ⟨.polynomial 68, [18, 80, 146], ⟨areaIndex (3,5,9), true, (29169/50000)⟩⟩, ⟨.polynomial 69, [17, 88, 152], ⟨areaIndex (4,5,1), true, (2317/6250)⟩⟩, ⟨.polynomial 70, [18, 155, 148], ⟨areaIndex (4,5,9), true, (308827/1000000)⟩⟩, ⟨.polynomial 71, [154, 57, 28], ⟨areaIndex (5,1,6), true, (429163/1000000)⟩⟩, ⟨.polynomial 72, [155, 18, 28], ⟨areaIndex (5,1,8), true, (512891/1000000)⟩⟩, ⟨.polynomial 73, [59, 151, 36], ⟨areaIndex (5,6,9), true, (70077/200000)⟩⟩, ⟨.polynomial 74, [20, 152, 85], ⟨areaIndex (5,8,9), true, (80913/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,8,9), true, (80913/200000)⟩, ⟨areaIndex (5,6,9), true, (70077/200000)⟩, ⟨areaIndex (5,1,8), true, (512891/1000000)⟩, ⟨areaIndex (5,1,6), true, (429163/1000000)⟩, ⟨areaIndex (4,5,9), true, (308827/1000000)⟩, ⟨areaIndex (4,5,1), true, (2317/6250)⟩, ⟨areaIndex (3,5,9), true, (29169/50000)⟩, ⟨areaIndex (3,5,7), false, (331959/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 75, [17, 15, 72, 117, 147], ⟨areaIndex (0,4,1), true, (69773/200000)⟩⟩, ⟨.polynomial 76, [73, 105, 53, 16, 148], ⟨areaIndex (0,1,6), true, (12723/125000)⟩⟩, ⟨.polynomial 77, [179, 90, 12, 176, 30], ⟨areaIndex (2,1,9), true, (406239/1000000)⟩⟩, ⟨.polynomial 78, [150, 74, 75, 175, 11], ⟨areaIndex (0,3,4), false, (10572/15625)⟩⟩, ⟨.polynomial 4, [205, 173, 202, 176, 0], ⟨areaIndex (3,5,8), true, (3053/25000)⟩⟩, ⟨.polynomial 79, [77, 0, 203, 13, 152], ⟨areaIndex (3,1,8), true, (150877/1000000)⟩⟩, ⟨.polynomial 80, [128, 14, 20, 178, 77], ⟨areaIndex (2,3,5), true, (44457/200000)⟩⟩, ⟨.polynomial 81, [129, 41, 21, 33, 78], ⟨areaIndex (2,3,7), true, (101099/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,3,7), true, (101099/500000)⟩, ⟨areaIndex (2,3,5), true, (44457/200000)⟩, ⟨areaIndex (3,1,8), true, (150877/1000000)⟩, ⟨areaIndex (3,5,8), true, (3053/25000)⟩, ⟨areaIndex (0,3,4), false, (10572/15625)⟩, ⟨areaIndex (2,1,9), true, (406239/1000000)⟩, ⟨areaIndex (0,1,6), true, (12723/125000)⟩, ⟨areaIndex (0,4,1), true, (69773/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 5, [22, 177, 192, 179, 139], ⟨areaIndex (2,3,4), true, (140723/1000000)⟩⟩, ⟨.polynomial 82, [181, 3, 178, 17, 80], ⟨areaIndex (3,5,8), true, (17441/125000)⟩⟩, ⟨.polynomial 83, [36, 4, 179, 44, 81], ⟨areaIndex (3,7,8), true, (14673/125000)⟩⟩, ⟨.polynomial 84, [19, 58, 1, 177, 68], ⟨areaIndex (3,1,8), true, (9841/62500)⟩⟩, ⟨.polynomial 85, [2, 102, 18, 59, 69], ⟨areaIndex (3,8,9), true, (154609/1000000)⟩⟩, ⟨.polynomial 86, [12, 176, 29, 18, 158], ⟨areaIndex (4,1,8), true, (59137/200000)⟩⟩, ⟨.polynomial 87, [5, 0, 196, 183, 85], ⟨areaIndex (2,4,8), true, (137879/1000000)⟩⟩, ⟨.polynomial 88, [216, 20, 30, 187, 148], ⟨areaIndex (0,4,5), true, (188929/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,5), true, (188929/500000)⟩, ⟨areaIndex (2,4,8), true, (137879/1000000)⟩, ⟨areaIndex (4,1,8), true, (59137/200000)⟩, ⟨areaIndex (3,8,9), true, (154609/1000000)⟩, ⟨areaIndex (3,1,8), true, (9841/62500)⟩, ⟨areaIndex (3,7,8), true, (14673/125000)⟩, ⟨areaIndex (3,5,8), true, (17441/125000)⟩, ⟨areaIndex (2,3,4), true, (140723/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 11, [217, 174, 209, 24, 23], ⟨areaIndex (0,5,1), true, (206859/500000)⟩⟩, ⟨.polynomial 89, [10, 22, 30, 189, 150], ⟨areaIndex (2,4,5), true, (215921/1000000)⟩⟩, ⟨.polynomial 90, [26, 181, 8, 23, 146], ⟨areaIndex (3,4,5), true, (74817/500000)⟩⟩, ⟨.polynomial 91, [91, 24, 2, 190, 152], ⟨areaIndex (0,4,1), true, (406931/1000000)⟩⟩, ⟨.polynomial 92, [34, 114, 30, 191, 44], ⟨areaIndex (2,4,1), true, (115943/200000)⟩⟩, ⟨.polynomial 93, [35, 23, 34, 9, 154], ⟨areaIndex (2,1,8), true, (315347/1000000)⟩⟩, ⟨.polynomial 16, [36, 178, 19, 30, 161], ⟨areaIndex (3,1,9), true, (410957/1000000)⟩⟩, ⟨.polynomial 94, [33, 179, 20, 181, 162], ⟨areaIndex (1,7,9), true, (397/4000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,7,9), true, (397/4000)⟩, ⟨areaIndex (3,1,9), true, (410957/1000000)⟩, ⟨areaIndex (2,1,8), true, (315347/1000000)⟩, ⟨areaIndex (2,4,1), true, (115943/200000)⟩, ⟨areaIndex (0,4,1), true, (406931/1000000)⟩, ⟨areaIndex (3,4,5), true, (74817/500000)⟩, ⟨areaIndex (2,4,5), true, (215921/1000000)⟩, ⟨areaIndex (0,5,1), true, (206859/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 18, [2, 180, 21, 26, 163], ⟨areaIndex (1,8,9), true, (145661/500000)⟩⟩, ⟨.polynomial 19, [196, 28, 191, 30, 158], ⟨areaIndex (4,1,6), true, (74021/250000)⟩⟩, ⟨.polynomial 95, [203, 59, 65, 192, 35], ⟨areaIndex (2,3,6), true, (3197/25000)⟩⟩, ⟨.polynomial 96, [204, 28, 201, 30, 77], ⟨areaIndex (1,6,9), true, (56709/250000)⟩⟩, ⟨.polynomial 97, [46, 186, 221, 38, 40], ⟨areaIndex (0,1,7), true, (275689/1000000)⟩⟩, ⟨.polynomial 98, [66, 5, 0, 116, 53], ⟨areaIndex (0,7,9), true, (245607/1000000)⟩⟩, ⟨.polynomial 99, [22, 124, 40, 56, 54], ⟨areaIndex (2,4,7), true, (291901/1000000)⟩⟩, ⟨.polynomial 100, [23, 62, 41, 20, 55], ⟨areaIndex (2,7,8), true, (109603/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,7,8), true, (109603/500000)⟩, ⟨areaIndex (2,4,7), true, (291901/1000000)⟩, ⟨areaIndex (0,7,9), true, (245607/1000000)⟩, ⟨areaIndex (0,1,7), true, (275689/1000000)⟩, ⟨areaIndex (1,6,9), true, (56709/250000)⟩, ⟨areaIndex (2,3,6), true, (3197/25000)⟩, ⟨areaIndex (4,1,6), true, (74021/250000)⟩, ⟨areaIndex (1,8,9), true, (145661/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 101, [24, 8, 42, 119, 56], ⟨areaIndex (2,7,9), true, (72139/250000)⟩⟩, ⟨.polynomial 102, [2, 9, 43, 193, 60], ⟨areaIndex (4,1,7), true, (206601/1000000)⟩⟩, ⟨.polynomial 102, [61, 56, 44, 194, 10], ⟨areaIndex (2,4,7), false, (224113/500000)⟩⟩, ⟨.polynomial 102, [62, 57, 45, 195, 4], ⟨areaIndex (1,7,9), false, (152403/1000000)⟩⟩, ⟨.polynomial 103, [46, 97, 75, 194, 45], ⟨areaIndex (2,5,7), true, (43687/200000)⟩⟩, ⟨.polynomial 103, [47, 98, 76, 195, 49], ⟨areaIndex (1,6,7), true, (233101/1000000)⟩⟩, ⟨.polynomial 104, [48, 124, 6, 14, 65], ⟨areaIndex (1,7,8), true, (268629/1000000)⟩⟩, ⟨.polynomial 105, [65, 1, 72, 5, 63], ⟨areaIndex (4,6,7), true, (111067/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (4,6,7), true, (111067/500000)⟩, ⟨areaIndex (1,7,8), true, (268629/1000000)⟩, ⟨areaIndex (1,6,7), true, (233101/1000000)⟩, ⟨areaIndex (2,5,7), true, (43687/200000)⟩, ⟨areaIndex (1,7,9), false, (152403/1000000)⟩, ⟨areaIndex (2,4,7), false, (224113/500000)⟩, ⟨areaIndex (4,1,7), true, (206601/1000000)⟩, ⟨areaIndex (2,7,9), true, (72139/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 106, [74, 101, 73, 198, 49], ⟨areaIndex (3,5,7), true, (243689/1000000)⟩⟩, ⟨.polynomial 107, [0, 17, 128, 199, 65], ⟨areaIndex (5,7,9), true, (49393/500000)⟩⟩, ⟨.polynomial 108, [75, 18, 129, 4, 66], ⟨areaIndex (6,7,9), true, (176027/1000000)⟩⟩, ⟨.polynomial 109, [9, 104, 3, 201, 52], ⟨areaIndex (4,5,7), true, (18487/125000)⟩⟩, ⟨.polynomial 110, [98, 20, 204, 5, 66], ⟨areaIndex (7,8,9), true, (20103/125000)⟩⟩, ⟨.polynomial 111, [201, 251, 42, 246, 56, 117, 184], ⟨areaIndex (0,3,9), true, (624813/1000000)⟩⟩, ⟨.polynomial 112, [212, 62, 93, 26, 34, 242, 42], ⟨areaIndex (1,6,8), true, (138043/1000000)⟩⟩, ⟨.polynomial 113, [56, 197, 224, 240, 86, 30, 57], ⟨areaIndex (0,5,6), false, (273467/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,5,6), false, (273467/1000000)⟩, ⟨areaIndex (1,6,8), true, (138043/1000000)⟩, ⟨areaIndex (0,3,9), true, (624813/1000000)⟩, ⟨areaIndex (7,8,9), true, (20103/125000)⟩, ⟨areaIndex (4,5,7), true, (18487/125000)⟩, ⟨areaIndex (6,7,9), true, (176027/1000000)⟩, ⟨areaIndex (5,7,9), true, (49393/500000)⟩, ⟨areaIndex (3,5,7), true, (243689/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 114, [24, 249, 135, 31, 25, 241, 72], ⟨areaIndex (0,5,9), true, (221907/500000)⟩⟩, ⟨.polynomial 22, [30, 47, 54, 101, 57, 245, 120], ⟨areaIndex (0,5,6), true, (91729/500000)⟩⟩, ⟨.polynomial 115, [16, 102, 84, 246, 76, 48, 121], ⟨areaIndex (0,6,7), true, (32191/250000)⟩⟩, ⟨.polynomial 116, [27, 103, 138, 49, 28, 0, 75], ⟨areaIndex (0,6,9), true, (36153/200000)⟩⟩, ⟨.polynomial 117, [57, 239, 54, 248, 215, 50, 4], ⟨areaIndex (4,1,8), true, (33511/100000)⟩⟩, ⟨.polynomial 118, [9, 1, 11, 249, 213, 3, 182], ⟨areaIndex (0,6,7), true, (13201/100000)⟩⟩, ⟨.polynomial 119, [217, 2, 54, 250, 58, 241, 6], ⟨areaIndex (4,8,9), true, (152041/500000)⟩⟩, ⟨.polynomial 120, [213, 46, 21, 48, 11, 69, 185], ⟨areaIndex (2,3,7), true, (26619/125000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,3,7), true, (26619/125000)⟩, ⟨areaIndex (4,8,9), true, (152041/500000)⟩, ⟨areaIndex (0,6,7), true, (13201/100000)⟩, ⟨areaIndex (4,1,8), true, (33511/100000)⟩, ⟨areaIndex (0,6,9), true, (36153/200000)⟩, ⟨areaIndex (0,6,7), true, (32191/250000)⟩, ⟨areaIndex (0,5,6), true, (91729/500000)⟩, ⟨areaIndex (0,5,9), true, (221907/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 121, [32, 47, 143, 35, 33, 25, 80], ⟨areaIndex (2,4,9), true, (290773/500000)⟩⟩, ⟨.polynomial 122, [4, 50, 45, 39, 226, 70, 128], ⟨areaIndex (2,5,8), true, (270331/1000000)⟩⟩, ⟨.polynomial 123, [13, 71, 33, 21, 34, 0, 196], ⟨areaIndex (1,7,8), true, (56879/200000)⟩⟩, ⟨.polynomial 24, [9, 56, 60, 264, 10, 236, 198], ⟨areaIndex (0,6,9), true, (291/1600)⟩⟩, ⟨.polynomial 124, [19, 57, 18, 74, 147, 73, 89], ⟨areaIndex (3,5,9), true, (612423/1000000)⟩⟩, ⟨.polynomial 125, [232, 100, 27, 34, 87, 238, 85], ⟨areaIndex (2,4,6), true, (124411/500000)⟩⟩, ⟨.polynomial 126, [70, 236, 218, 35, 1, 239, 81], ⟨areaIndex (2,5,6), true, (127759/500000)⟩⟩, ⟨.polynomial 127, [4, 36, 52, 240, 51, 102, 87], ⟨areaIndex (2,6,8), true, (71001/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,6,8), true, (71001/500000)⟩, ⟨areaIndex (2,5,6), true, (127759/500000)⟩, ⟨areaIndex (2,4,6), true, (124411/500000)⟩, ⟨areaIndex (3,5,9), true, (612423/1000000)⟩, ⟨areaIndex (0,6,9), true, (291/1600)⟩, ⟨areaIndex (1,7,8), true, (56879/200000)⟩, ⟨areaIndex (2,5,8), true, (270331/1000000)⟩, ⟨areaIndex (2,4,9), true, (290773/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 128, [98, 238, 40, 37, 151, 241, 92], ⟨areaIndex (3,1,9), true, (459169/1000000)⟩⟩, ⟨.polynomial 25, [194, 93, 21, 239, 225, 2, 23], ⟨areaIndex (2,4,6), false, (7661/25000)⟩⟩, ⟨.polynomial 25, [195, 94, 22, 240, 24, 4, 226], ⟨areaIndex (2,5,6), false, (316721/1000000)⟩⟩, ⟨.polynomial 25, [23, 241, 25, 5, 227, 4, 196], ⟨areaIndex (2,6,7), true, (154719/1000000)⟩⟩, ⟨.polynomial 129, [34, 4, 122, 245, 15, 0, 2], ⟨areaIndex (1,7,8), true, (311983/1000000)⟩⟩, ⟨.polynomial 130, [35, 243, 45, 7, 229, 246, 97], ⟨areaIndex (4,1,9), true, (311179/1000000)⟩⟩, ⟨.polynomial 131, [228, 244, 28, 247, 226, 2, 3], ⟨areaIndex (1,7,9), true, (20349/200000)⟩⟩, ⟨.polynomial 132, [2, 245, 26, 248, 0, 7, 99], ⟨areaIndex (1,8,9), true, (345877/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,8,9), true, (345877/1000000)⟩, ⟨areaIndex (1,7,9), true, (20349/200000)⟩, ⟨areaIndex (4,1,9), true, (311179/1000000)⟩, ⟨areaIndex (1,7,8), true, (311983/1000000)⟩, ⟨areaIndex (2,6,7), true, (154719/1000000)⟩, ⟨areaIndex (2,5,6), false, (316721/1000000)⟩, ⟨areaIndex (2,4,6), false, (7661/25000)⟩, ⟨areaIndex (3,1,9), true, (459169/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 133, [53, 82, 77, 16, 243, 35, 205], ⟨areaIndex (2,4,7), true, (302893/1000000)⟩⟩, ⟨.polynomial 134, [20, 17, 61, 0, 242, 83, 144], ⟨areaIndex (2,7,8), true, (247591/1000000)⟩⟩, ⟨.polynomial 135, [240, 41, 46, 18, 9, 6, 103], ⟨areaIndex (3,6,9), true, (277581/1000000)⟩⟩, ⟨.polynomial 136, [4, 259, 162, 53, 10, 1, 99], ⟨areaIndex (2,8,9), true, (418617/1000000)⟩⟩, ⟨.polynomial 26, [272, 0, 263, 19, 92, 250, 225], ⟨areaIndex (4,6,8), true, (50973/200000)⟩⟩, ⟨.polynomial 137, [80, 44, 138, 74, 235, 251, 215], ⟨areaIndex (1,6,7), true, (239693/1000000)⟩⟩, ⟨.polynomial 138, [255, 104, 0, 69, 10, 249, 107], ⟨areaIndex (3,4,6), true, (32181/125000)⟩⟩, ⟨.polynomial 139, [59, 38, 45, 280, 50, 60, 212], ⟨areaIndex (0,4,7), true, (336347/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,7), true, (336347/1000000)⟩, ⟨areaIndex (3,4,6), true, (32181/125000)⟩, ⟨areaIndex (1,6,7), true, (239693/1000000)⟩, ⟨areaIndex (4,6,8), true, (50973/200000)⟩, ⟨areaIndex (2,8,9), true, (418617/1000000)⟩, ⟨areaIndex (3,6,9), true, (277581/1000000)⟩, ⟨areaIndex (2,7,8), true, (247591/1000000)⟩, ⟨areaIndex (2,4,7), true, (302893/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 27, [9, 61, 240, 88, 10, 39, 212], ⟨areaIndex (4,1,7), true, (219381/1000000)⟩⟩, ⟨.polynomial 27, [10, 62, 241, 89, 11, 40, 103], ⟨areaIndex (3,5,9), true, (642901/1000000)⟩⟩, ⟨.polynomial 140, [2, 17, 242, 154, 52, 253, 106], ⟨areaIndex (0,4,9), true, (25621/40000)⟩⟩, ⟨.polynomial 30, [212, 107, 39, 18, 243, 91, 41], ⟨areaIndex (3,4,1), false, (119747/200000)⟩⟩, ⟨.polynomial 30, [213, 108, 40, 19, 42, 255, 244], ⟨areaIndex (3,5,1), false, (423603/500000)⟩⟩, ⟨.polynomial 30, [41, 20, 43, 256, 245, 93, 109], ⟨areaIndex (4,5,9), true, (384143/1000000)⟩⟩, ⟨.polynomial 30, [42, 21, 44, 257, 246, 94, 215], ⟨areaIndex (3,1,7), true, (235347/500000)⟩⟩, ⟨.polynomial 141, [47, 75, 141, 253, 10, 0, 3], ⟨areaIndex (6,7,8), true, (14143/50000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (6,7,8), true, (14143/50000)⟩, ⟨areaIndex (3,1,7), true, (235347/500000)⟩, ⟨areaIndex (4,5,9), true, (384143/1000000)⟩, ⟨areaIndex (3,5,1), false, (423603/500000)⟩, ⟨areaIndex (3,4,1), false, (119747/200000)⟩, ⟨areaIndex (0,4,9), true, (25621/40000)⟩, ⟨areaIndex (3,5,9), true, (642901/1000000)⟩, ⟨areaIndex (4,1,7), true, (219381/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 142, [0, 23, 43, 254, 45, 76, 112], ⟨areaIndex (6,8,9), true, (43859/125000)⟩⟩, ⟨.polynomial 143, [68, 176, 19, 33, 86, 115, 113], ⟨areaIndex (2,4,9), true, (160893/250000)⟩⟩, ⟨.polynomial 144, [103, 177, 246, 34, 87, 49, 114], ⟨areaIndex (2,5,9), true, (317697/500000)⟩⟩, ⟨.polynomial 145, [65, 178, 63, 117, 21, 124, 115], ⟨areaIndex (4,6,9), true, (215727/500000)⟩⟩, ⟨.polynomial 146, [95, 276, 269, 82, 29, 80, 231], ⟨areaIndex (3,6,8), true, (22827/200000)⟩⟩, ⟨.polynomial 147, [251, 277, 103, 83, 56, 81, 232], ⟨areaIndex (3,7,8), true, (33047/250000)⟩⟩, ⟨.polynomial 148, [78, 81, 257, 48, 110, 12, 236], ⟨areaIndex (3,4,9), true, (420113/1000000)⟩⟩, ⟨.polynomial 149, [98, 182, 156, 30, 253, 20, 104], ⟨areaIndex (3,5,9), true, (647133/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,5,9), true, (647133/1000000)⟩, ⟨areaIndex (3,4,9), true, (420113/1000000)⟩, ⟨areaIndex (3,7,8), true, (33047/250000)⟩, ⟨areaIndex (3,6,8), true, (22827/200000)⟩, ⟨areaIndex (4,6,9), true, (215727/500000)⟩, ⟨areaIndex (2,5,9), true, (317697/500000)⟩, ⟨areaIndex (2,4,9), true, (160893/250000)⟩, ⟨areaIndex (6,8,9), true, (43859/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 150, [89, 43, 86, 75, 280, 101, 12], ⟨areaIndex (2,5,8), true, (31709/100000)⟩⟩, ⟨.polynomial 151, [298, 16, 80, 123, 169, 53, 12], ⟨areaIndex (0,4,7), true, (369447/1000000)⟩⟩, ⟨.polynomial 31, [91, 17, 111, 124, 112, 54, 13], ⟨areaIndex (2,4,7), true, (320889/1000000)⟩⟩, ⟨.polynomial 152, [112, 153, 77, 55, 2, 18, 64], ⟨areaIndex (5,1,8), true, (128657/250000)⟩⟩, ⟨.polynomial 153, [103, 126, 266, 56, 144, 19, 15], ⟨areaIndex (4,6,7), true, (234987/1000000)⟩⟩, ⟨.polynomial 154, [1, 261, 29, 57, 257, 155, 123], ⟨areaIndex (5,8,9), true, (28243/62500)⟩⟩, ⟨.polynomial 33, [85, 262, 260, 19, 295, 32, 231], ⟨areaIndex (0,1,7), true, (316387/1000000)⟩⟩, ⟨.polynomial 155, [116, 263, 261, 13, 66, 33, 232], ⟨areaIndex (2,1,7), true, (244781/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,1,7), true, (244781/500000)⟩, ⟨areaIndex (0,1,7), true, (316387/1000000)⟩, ⟨areaIndex (5,8,9), true, (28243/62500)⟩, ⟨areaIndex (4,6,7), true, (234987/1000000)⟩, ⟨areaIndex (5,1,8), true, (128657/250000)⟩, ⟨areaIndex (2,4,7), true, (320889/1000000)⟩, ⟨areaIndex (0,4,7), true, (369447/1000000)⟩, ⟨areaIndex (2,5,8), true, (31709/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 155, [133, 233, 117, 264, 262, 14, 34], ⟨areaIndex (2,5,7), false, (133123/500000)⟩⟩, ⟨.polynomial 156, [129, 234, 113, 265, 64, 35, 263], ⟨areaIndex (3,4,9), false, (550807/1000000)⟩⟩, ⟨.polynomial 156, [130, 235, 114, 266, 264, 11, 36], ⟨areaIndex (3,5,7), false, (282749/1000000)⟩⟩, ⟨.polynomial 157, [151, 52, 14, 21, 97, 15, 1], ⟨areaIndex (5,6,8), true, (6161/15625)⟩⟩, ⟨.polynomial 158, [21, 53, 14, 38, 96, 268, 128], ⟨areaIndex (3,4,9), true, (429331/1000000)⟩⟩, ⟨.polynomial 34, [118, 238, 170, 39, 267, 17, 269], ⟨areaIndex (5,1,6), false, (11521/25000)⟩⟩, ⟨.polynomial 34, [119, 239, 171, 40, 268, 18, 113], ⟨areaIndex (4,7,9), false, (19973/200000)⟩⟩, ⟨.polynomial 34, [114, 271, 172, 41, 269, 19, 240], ⟨areaIndex (1,6,7), true, (141539/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (1,6,7), true, (141539/500000)⟩, ⟨areaIndex (4,7,9), false, (19973/200000)⟩, ⟨areaIndex (5,1,6), false, (11521/25000)⟩, ⟨areaIndex (3,4,9), true, (429331/1000000)⟩, ⟨areaIndex (5,6,8), true, (6161/15625)⟩, ⟨areaIndex (3,5,7), false, (282749/1000000)⟩, ⟨areaIndex (3,4,9), false, (550807/1000000)⟩, ⟨areaIndex (2,5,7), false, (133123/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [115, 272, 173, 42, 270, 20, 121], ⟨areaIndex (4,5,9), true, (97803/250000)⟩⟩, ⟨.polynomial 34, [122, 242, 116, 273, 271, 21, 43], ⟨areaIndex (5,6,7), false, (117373/1000000)⟩⟩, ⟨.polynomial 34, [123, 243, 117, 274, 272, 22, 175], ⟨areaIndex (4,1,9), false, (338481/1000000)⟩⟩, ⟨.polynomial 34, [124, 244, 118, 275, 176, 45, 273], ⟨areaIndex (4,6,9), false, (463131/1000000)⟩⟩, ⟨.polynomial 159, [244, 0, 119, 61, 8, 46, 3], ⟨areaIndex (1,6,8), false, (39799/125000)⟩⟩, ⟨.polynomial 160, [178, 62, 29, 4, 173, 6, 1], ⟨areaIndex (5,7,8), true, (88467/500000)⟩⟩, ⟨.polynomial 161, [138, 2, 6, 63, 71, 278, 48], ⟨areaIndex (6,7,8), false, (371649/1000000)⟩⟩, ⟨.polynomial 162, [40, 102, 315, 127, 171, 124, 9], ⟨areaIndex (0,3,4), true, (57369/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,4), true, (57369/125000)⟩, ⟨areaIndex (6,7,8), false, (371649/1000000)⟩, ⟨areaIndex (5,7,8), true, (88467/500000)⟩, ⟨areaIndex (1,6,8), false, (39799/125000)⟩, ⟨areaIndex (4,6,9), false, (463131/1000000)⟩, ⟨areaIndex (4,1,9), false, (338481/1000000)⟩, ⟨areaIndex (5,6,7), false, (117373/1000000)⟩, ⟨areaIndex (4,5,9), true, (97803/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 163, [21, 276, 280, 133, 30, 278, 147], ⟨areaIndex (4,5,1), true, (90671/200000)⟩⟩, ⟨.polynomial 35, [147, 277, 281, 129, 12, 279, 251], ⟨areaIndex (3,7,9), true, (272561/1000000)⟩⟩, ⟨.polynomial 164, [21, 278, 282, 125, 30, 280, 252], ⟨areaIndex (6,7,9), true, (209241/1000000)⟩⟩, ⟨.polynomial 165, [46, 279, 34, 2, 68, 126, 7], ⟨areaIndex (5,1,8), true, (676423/1000000)⟩⟩, ⟨.polynomial 166, [196, 185, 37, 74, 21, 168, 14], ⟨areaIndex (0,3,7), true, (529823/1000000)⟩⟩, ⟨.polynomial 167, [5, 283, 296, 318, 197, 81, 18], ⟨areaIndex (0,4,1), true, (514043/1000000)⟩⟩, ⟨.polynomial 168, [47, 319, 322, 85, 178, 82, 12], ⟨areaIndex (0,3,4), true, (257453/500000)⟩⟩, ⟨.polynomial 169, [323, 9, 50, 320, 314, 83, 13], ⟨areaIndex (0,4,8), true, (229659/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,4,8), true, (229659/500000)⟩, ⟨areaIndex (0,3,4), true, (257453/500000)⟩, ⟨areaIndex (0,4,1), true, (514043/1000000)⟩, ⟨areaIndex (0,3,7), true, (529823/1000000)⟩, ⟨areaIndex (5,1,8), true, (676423/1000000)⟩, ⟨areaIndex (6,7,9), true, (209241/1000000)⟩, ⟨areaIndex (3,7,9), true, (272561/1000000)⟩, ⟨areaIndex (4,5,1), true, (90671/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 170, [324, 86, 36, 321, 68, 84, 14], ⟨areaIndex (0,4,9), true, (129861/200000)⟩⟩, ⟨.polynomial 171, [120, 287, 300, 92, 143, 85, 22], ⟨areaIndex (2,4,1), true, (600677/1000000)⟩⟩, ⟨.polynomial 172, [307, 88, 304, 288, 127, 191, 25], ⟨areaIndex (1,6,9), true, (14477/62500)⟩⟩, ⟨.polynomial 173, [302, 192, 297, 87, 52, 289, 24], ⟨areaIndex (4,1,6), true, (65823/200000)⟩⟩, ⟨.polynomial 174, [55, 90, 43, 88, 77, 193, 16], ⟨areaIndex (5,7,8), true, (118629/500000)⟩⟩, ⟨.polynomial 175, [6, 9, 7, 123, 205, 296, 275], ⟨areaIndex (3,4,1), true, (130089/250000)⟩⟩, ⟨.polynomial 175, [7, 10, 8, 124, 206, 297, 50], ⟨areaIndex (0,5,8), true, (759219/1000000)⟩⟩, ⟨.polynomial 175, [51, 277, 8, 11, 207, 298, 9], ⟨areaIndex (3,5,8), false, (136363/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,5,8), false, (136363/500000)⟩, ⟨areaIndex (0,5,8), true, (759219/1000000)⟩, ⟨areaIndex (3,4,1), true, (130089/250000)⟩, ⟨areaIndex (5,7,8), true, (118629/500000)⟩, ⟨areaIndex (4,1,6), true, (65823/200000)⟩, ⟨areaIndex (1,6,9), true, (14477/62500)⟩, ⟨areaIndex (2,4,1), true, (600677/1000000)⟩, ⟨areaIndex (0,4,9), true, (129861/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 176, [9, 3, 38, 126, 11, 299, 278], ⟨areaIndex (3,4,7), true, (127629/500000)⟩⟩, ⟨.polynomial 177, [31, 279, 8, 127, 91, 300, 10], ⟨areaIndex (5,8,9), false, (645687/1000000)⟩⟩, ⟨.polynomial 177, [11, 36, 9, 128, 92, 301, 280], ⟨areaIndex (3,4,9), true, (436577/1000000)⟩⟩, ⟨.polynomial 178, [130, 15, 9, 129, 153, 302, 55], ⟨areaIndex (2,5,8), true, (69179/200000)⟩⟩, ⟨.polynomial 179, [317, 7, 28, 0, 72, 16, 169], ⟨areaIndex (5,6,8), true, (53319/125000)⟩⟩, ⟨.polynomial 180, [19, 17, 76, 8, 105, 5, 165], ⟨areaIndex (5,8,9), true, (255949/500000)⟩⟩, ⟨.polynomial 181, [10, 0, 11, 305, 72, 1, 26], ⟨areaIndex (5,1,8), true, (139377/200000)⟩⟩, ⟨.polynomial 182, [72, 306, 303, 0, 73, 10, 5], ⟨areaIndex (4,1,7), true, (229371/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (4,1,7), true, (229371/1000000)⟩, ⟨areaIndex (5,1,8), true, (139377/200000)⟩, ⟨areaIndex (5,8,9), true, (255949/500000)⟩, ⟨areaIndex (5,6,8), true, (53319/125000)⟩, ⟨areaIndex (2,5,8), true, (69179/200000)⟩, ⟨areaIndex (3,4,9), true, (436577/1000000)⟩, ⟨areaIndex (5,8,9), false, (645687/1000000)⟩, ⟨areaIndex (3,4,7), true, (127629/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 183, [313, 321, 129, 310, 328, 12, 27], ⟨areaIndex (2,3,4), true, (16357/100000)⟩⟩, ⟨.polynomial 184, [135, 322, 5, 311, 329, 148, 28], ⟨areaIndex (2,3,5), true, (267143/1000000)⟩⟩, ⟨.polynomial 185, [0, 15, 50, 323, 55, 312, 36], ⟨areaIndex (2,3,9), true, (196547/500000)⟩⟩, ⟨.polynomial 186, [276, 156, 105, 15, 307, 150, 103], ⟨areaIndex (1,6,9), false, (298433/1000000)⟩⟩, ⟨.polynomial 187, [86, 45, 344, 44, 352, 4, 157], ⟨areaIndex (0,2,4), true, (250647/500000)⟩⟩, ⟨.polynomial 188, [312, 46, 14, 5, 21, 307, 169], ⟨areaIndex (0,4,5), true, (53159/100000)⟩⟩, ⟨.polynomial 188, [313, 47, 15, 6, 22, 308, 295], ⟨areaIndex (1,7,8), true, (205857/500000)⟩⟩, ⟨.polynomial 189, [5, 0, 141, 47, 335, 309, 175], ⟨areaIndex (2,5,8), true, (380131/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,5,8), true, (380131/1000000)⟩, ⟨areaIndex (1,7,8), true, (205857/500000)⟩, ⟨areaIndex (0,4,5), true, (53159/100000)⟩, ⟨areaIndex (0,2,4), true, (250647/500000)⟩, ⟨areaIndex (1,6,9), false, (298433/1000000)⟩, ⟨areaIndex (2,3,9), true, (196547/500000)⟩, ⟨areaIndex (2,3,5), true, (267143/1000000)⟩, ⟨areaIndex (2,3,4), true, (16357/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 190, [125, 81, 326, 65, 5, 40, 181], ⟨areaIndex (3,6,9), true, (159563/500000)⟩⟩, ⟨.polynomial 191, [316, 49, 1, 9, 138, 311, 173], ⟨areaIndex (2,4,5), true, (314147/1000000)⟩⟩, ⟨.polynomial 192, [38, 183, 92, 83, 328, 10, 42], ⟨areaIndex (2,4,9), false, (696809/1000000)⟩⟩, ⟨.polynomial 193, [318, 68, 145, 11, 324, 313, 175], ⟨areaIndex (3,4,5), true, (22779/125000)⟩⟩, ⟨.polynomial 194, [40, 180, 3, 12, 17, 44, 85], ⟨areaIndex (3,4,6), false, (304461/1000000)⟩⟩, ⟨.polynomial 194, [41, 181, 78, 86, 4, 13, 45], ⟨areaIndex (3,4,9), false, (18139/40000)⟩⟩, ⟨.polynomial 195, [2, 86, 45, 146, 62, 105, 0], ⟨areaIndex (5,1,8), true, (753049/1000000)⟩⟩, ⟨.polynomial 196, [1, 179, 319, 147, 37, 106, 22], ⟨areaIndex (1,8,9), false, (101967/250000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (1,8,9), false, (101967/250000)⟩, ⟨areaIndex (5,1,8), true, (753049/1000000)⟩, ⟨areaIndex (3,4,9), false, (18139/40000)⟩, ⟨areaIndex (3,4,6), false, (304461/1000000)⟩, ⟨areaIndex (3,4,5), true, (22779/125000)⟩, ⟨areaIndex (2,4,9), false, (696809/1000000)⟩, ⟨areaIndex (2,4,5), true, (314147/1000000)⟩, ⟨areaIndex (3,6,9), true, (159563/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 197, [83, 95, 67, 90, 3, 0, 12], ⟨areaIndex (3,4,8), true, (47519/500000)⟩⟩, ⟨.polynomial 198, [12, 222, 7, 107, 11, 93, 311], ⟨areaIndex (4,6,7), true, (26493/100000)⟩⟩, ⟨.polynomial 199, [17, 39, 23, 94, 15, 0, 7], ⟨areaIndex (3,6,7), true, (29551/100000)⟩⟩, ⟨.polynomial 200, [7, 51, 42, 0, 29, 224, 78], ⟨areaIndex (4,6,7), true, (285297/1000000)⟩⟩, ⟨.polynomial 201, [30, 41, 99, 0, 6, 173, 49], ⟨areaIndex (3,6,7), true, (31961/100000)⟩⟩, ⟨.polynomial 202, [7, 46, 4, 42, 110, 0, 1], ⟨areaIndex (3,8,9), false, (90187/500000)⟩⟩, ⟨.polynomial 202, [5, 43, 111, 1, 153, 2, 8], ⟨areaIndex (6,7,8), true, (355439/1000000)⟩⟩, ⟨.polynomial 203, [82, 48, 155, 228, 157, 55, 8], ⟨areaIndex (3,6,7), false, (343107/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,6,7), false, (343107/1000000)⟩, ⟨areaIndex (6,7,8), true, (355439/1000000)⟩, ⟨areaIndex (3,8,9), false, (90187/500000)⟩, ⟨areaIndex (3,6,7), true, (31961/100000)⟩, ⟨areaIndex (4,6,7), true, (285297/1000000)⟩, ⟨areaIndex (3,6,7), true, (29551/100000)⟩, ⟨areaIndex (4,6,7), true, (26493/100000)⟩, ⟨areaIndex (3,4,8), true, (47519/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 204, [8, 0, 2, 177, 103, 1, 45], ⟨areaIndex (3,1,8), false, (139169/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,1,8), false, (139169/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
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
  exact false_of_endpoints (index := areaIndex (3,1,8))
    (l := 157) (u := 0) (low := (9841/62500)) (high := (139169/1000000))
    hstate37 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc hEHQ hACP hAEP hAPR hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmmmmpp
