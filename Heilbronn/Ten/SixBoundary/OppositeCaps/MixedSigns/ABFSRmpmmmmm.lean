module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSBoundsRmpmmm

/-! The scalar contradiction of the AB/FS route Rmpmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmmmmm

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (4,7,9) false, Bracket.fact (3,6,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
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
  have hf17 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb19 := (Bracket.fact (5,6,0) false) :: tb18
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
  have hf21 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 6) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb22 := (Bracket.fact (2,9,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (1,8,9), false, (82509661627/125000000000)⟩, ⟨areaIndex (5,1,9), false, (4226696667/12500000000)⟩, ⟨areaIndex (4,1,9), false, (475027928083/1000000000000)⟩, ⟨areaIndex (4,5,8), false, (52553867969/250000000000)⟩, ⟨areaIndex (4,5,1), false, (243477630971/500000000000)⟩, ⟨areaIndex (3,1,9), false, (41060977581/62500000000)⟩, ⟨areaIndex (3,1,8), false, (13468427871/25000000000)⟩, ⟨areaIndex (3,5,1), false, (430041/500000)⟩, ⟨areaIndex (3,4,1), false, (203530746231/250000000000)⟩, ⟨areaIndex (3,4,5), false, (69859/250000)⟩, ⟨areaIndex (2,1,9), false, (31016112563/62500000000)⟩, ⟨areaIndex (2,5,9), false, (147123/200000)⟩, ⟨areaIndex (2,5,1), false, (50992428737/62500000000)⟩, ⟨areaIndex (2,4,1), false, (863306352297/1000000000000)⟩, ⟨areaIndex (2,3,9), false, (147123/200000)⟩, ⟨areaIndex (2,3,5), false, (147123/200000)⟩, ⟨areaIndex (0,8,9), false, (109197/125000)⟩, ⟨areaIndex (0,5,9), false, (16065390231/25000000000)⟩, ⟨areaIndex (0,5,8), false, (109197/125000)⟩, ⟨areaIndex (0,5,1), false, (20081624577/31250000000)⟩, ⟨areaIndex (0,4,9), false, (826007077473/1000000000000)⟩, ⟨areaIndex (0,4,8), false, (664643/1000000)⟩, ⟨areaIndex (0,4,5), false, (149547532479/250000000000)⟩, ⟨areaIndex (0,3,9), false, (101570076133/125000000000)⟩, ⟨areaIndex (0,3,5), false, (430041/500000)⟩, ⟨areaIndex (0,3,4), false, (74469747521/100000000000)⟩, ⟨areaIndex (0,2,9), false, (63390218659/125000000000)⟩, ⟨areaIndex (0,2,5), false, (167789285251/250000000000)⟩, ⟨areaIndex (0,2,4), false, (3144121841/5000000000)⟩, ⟨areaIndex (7,8,9), true, (93/1000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,8,9), true, (69861103647/500000000000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (236371/1000000)⟩, ⟨areaIndex (3,5,1), true, (180141/250000)⟩, ⟨areaIndex (3,4,9), true, (11648731843/40000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (212922239299/1000000000000)⟩, ⟨areaIndex (3,4,1), true, (256522369029/500000000000)⟩, ⟨areaIndex (3,4,5), true, (69959/500000)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,7,8), true, (94256047841/500000000000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,9), true, (341425594363/1000000000000)⟩, ⟨areaIndex (2,4,1), true, (13103480709/25000000000)⟩, ⟨areaIndex (2,4,5), true, (106484875993/500000000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (32404955563/250000000000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,8,9), true, (347/500)⟩, ⟨areaIndex (0,7,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (25530252479/100000000000)⟩, ⟨areaIndex (0,3,9), true, (347/500)⟩, ⟨areaIndex (0,3,8), true, (435957361/3906250000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (180141/250000)⟩, ⟨areaIndex (0,3,4), true, (100452467521/250000000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (82509661627/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((82509661627/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (4226696667/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((4226696667/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (475027928083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((475027928083/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (52553867969/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((52553867969/250000000000))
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
    cap_seed hs (2,4,1) true (863306352297/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((863306352297/1000000000000))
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
    cap_seed hs (0,8,9) true (109197/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((109197/125000))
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
    cap_seed hs (0,4,9) true (826007077473/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((826007077473/1000000000000))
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
    cap_seed hs (0,3,9) true (101570076133/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((101570076133/125000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,8,9) false (69861103647/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-69861103647/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (236371/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-236371/1000000))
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
    floor_seed hs (3,4,9) true (11648731843/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-11648731843/40000000000))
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,7,8) false (94256047841/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 7 8 true
              [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-94256047841/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,3,7) true (32404955563/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-32404955563/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (25530252479/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-25530252479/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.fan (3,1,9) 7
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
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,4,6)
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
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,7,9)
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
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (4,6,7,9)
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
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,0,2,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨9,0,2,3,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,3,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨9,3,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,5,9)
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C104

namespace C105
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C105

namespace C106
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C106

namespace C107
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [(rel.index facts false).getD []]
end C108

namespace C109
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C109

namespace C110
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,0,3,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C118

namespace C119
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C119

namespace C120
def rel : Relation := Relation.affine (0,5,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C121

namespace C122
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C122

namespace C123
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [(rel.index facts false).getD []]
end C123

namespace C124
def rel : Relation := Relation.six 3 6 0 5 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C124

namespace C125
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C125

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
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
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel true (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    equation_clause hs C101.rel false (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    equation_clause hs C105.rel false (by decide) (by decide +kernel),
    equation_clause hs C106.rel false (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel false (by decide) (by decide +kernel),
    equation_clause hs C109.rel false (by decide) (by decide +kernel),
    equation_clause hs C110.rel true (by decide) (by decide +kernel),
    equation_clause hs C111.rel true (by decide) (by decide +kernel),
    equation_clause hs C112.rel true (by decide) (by decide +kernel),
    equation_clause hs C113.rel true (by decide) (by decide +kernel),
    equation_clause hs C114.rel true (by decide) (by decide +kernel),
    equation_clause hs C115.rel true (by decide) (by decide +kernel),
    equation_clause hs C116.rel true (by decide) (by decide +kernel),
    equation_clause hs C117.rel false (by decide) (by decide +kernel),
    equation_clause hs C118.rel true (by decide) (by decide +kernel),
    equation_clause hs C119.rel true (by decide) (by decide +kernel),
    equation_clause hs C120.rel true (by decide) (by decide +kernel),
    equation_clause hs C121.rel true (by decide) (by decide +kernel),
    equation_clause hs C122.rel false (by decide) (by decide +kernel),
    equation_clause hs C123.rel false (by decide) (by decide +kernel),
    equation_clause hs C124.rel false (by decide) (by decide +kernel),
    equation_clause hs C125.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [26, 86, 55], ⟨areaIndex (0,6,9), false, (160561/500000)⟩⟩, ⟨.polynomial 1, [25, 82, 76], ⟨areaIndex (3,5,6), false, (337041/500000)⟩⟩, ⟨.polynomial 2, [25, 71, 44], ⟨areaIndex (0,3,7), false, (626561/1000000)⟩⟩, ⟨.polynomial 3, [69, 56, 45], ⟨areaIndex (2,3,9), true, (315619/1000000)⟩⟩, ⟨.polynomial 4, [16, 62, 40], ⟨areaIndex (2,5,7), false, (443879/1000000)⟩⟩, ⟨.polynomial 5, [15, 64, 60], ⟨areaIndex (1,6,9), false, (155129/500000)⟩⟩, ⟨.polynomial 6, [60, 59, 35], ⟨areaIndex (2,8,9), true, (23407/62500)⟩⟩, ⟨.polynomial 7, [12, 49, 38], ⟨areaIndex (3,1,7), false, (7359/15625)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,1,7), false, (7359/15625)⟩, ⟨areaIndex (2,8,9), true, (23407/62500)⟩, ⟨areaIndex (1,6,9), false, (155129/500000)⟩, ⟨areaIndex (2,5,7), false, (443879/1000000)⟩, ⟨areaIndex (2,3,9), true, (315619/1000000)⟩, ⟨areaIndex (0,3,7), false, (626561/1000000)⟩, ⟨areaIndex (3,5,6), false, (337041/500000)⟩, ⟨areaIndex (0,6,9), false, (160561/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [96, 82, 93, 91, 5], ⟨areaIndex (0,2,5), true, (167331/500000)⟩⟩, ⟨.polynomial 9, [92, 86, 90, 87, 34], ⟨areaIndex (0,5,6), true, (121869/1000000)⟩⟩, ⟨.polynomial 10, [94, 83, 89, 88, 34], ⟨areaIndex (0,4,9), true, (67269/200000)⟩⟩, ⟨.polynomial 11, [88, 79, 0, 81, 10], ⟨areaIndex (0,4,8), true, (298397/1000000)⟩⟩, ⟨.polynomial 11, [89, 80, 1, 82, 33], ⟨areaIndex (0,6,9), true, (14417/100000)⟩⟩, ⟨.polynomial 12, [74, 68, 73, 72, 23], ⟨areaIndex (2,5,6), true, (91171/500000)⟩⟩, ⟨.polynomial 13, [97, 63, 94, 66, 39], ⟨areaIndex (3,5,8), true, (22191/200000)⟩⟩, ⟨.polynomial 14, [95, 63, 94, 64, 40], ⟨areaIndex (3,8,9), true, (16289/125000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,8,9), true, (16289/125000)⟩, ⟨areaIndex (3,5,8), true, (22191/200000)⟩, ⟨areaIndex (2,5,6), true, (91171/500000)⟩, ⟨areaIndex (0,6,9), true, (14417/100000)⟩, ⟨areaIndex (0,4,8), true, (298397/1000000)⟩, ⟨areaIndex (0,4,9), true, (67269/200000)⟩, ⟨areaIndex (0,5,6), true, (121869/1000000)⟩, ⟨areaIndex (0,2,5), true, (167331/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [83, 65, 81, 67, 22], ⟨areaIndex (2,3,4), true, (136727/1000000)⟩⟩, ⟨.polynomial 16, [84, 2, 82, 64, 32], ⟨areaIndex (3,1,8), true, (133179/1000000)⟩⟩, ⟨.polynomial 17, [67, 57, 66, 58, 27], ⟨areaIndex (4,8,9), true, (1998/15625)⟩⟩, ⟨.polynomial 18, [102, 60, 95, 71, 26], ⟨areaIndex (0,4,5), true, (279129/1000000)⟩⟩, ⟨.polynomial 19, [103, 56, 94, 67, 39], ⟨areaIndex (3,5,7), true, (104281/500000)⟩⟩, ⟨.polynomial 20, [103, 62, 97, 72, 28], ⟨areaIndex (0,4,1), true, (256929/1000000)⟩⟩, ⟨.polynomial 21, [73, 59, 67, 63, 29], ⟨areaIndex (4,1,6), true, (196593/1000000)⟩⟩, ⟨.polynomial 22, [74, 59, 70, 61, 27], ⟨areaIndex (3,1,7), true, (235597/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,1,7), true, (235597/1000000)⟩, ⟨areaIndex (4,1,6), true, (196593/1000000)⟩, ⟨areaIndex (0,4,1), true, (256929/1000000)⟩, ⟨areaIndex (3,5,7), true, (104281/500000)⟩, ⟨areaIndex (0,4,5), true, (279129/1000000)⟩, ⟨areaIndex (4,8,9), true, (1998/15625)⟩, ⟨areaIndex (3,1,8), true, (133179/1000000)⟩, ⟨areaIndex (2,3,4), true, (136727/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [83, 67, 79, 69, 18], ⟨areaIndex (2,3,6), true, (111507/1000000)⟩⟩, ⟨.polynomial 24, [110, 61, 99, 83, 20], ⟨areaIndex (0,1,7), true, (11691/100000)⟩⟩, ⟨.polynomial 25, [85, 15, 81, 4, 83, 103, 54], ⟨areaIndex (1,6,9), true, (32251/250000)⟩⟩, ⟨.polynomial 26, [86, 101, 83, 103, 85, 17, 54], ⟨areaIndex (1,6,7), true, (102207/1000000)⟩⟩, ⟨.polynomial 27, [80, 100, 69, 109, 75, 105, 36], ⟨areaIndex (0,5,6), true, (65083/500000)⟩⟩, ⟨.polynomial 28, [74, 97, 73, 100, 11, 16, 52], ⟨areaIndex (1,6,8), true, (14213/125000)⟩⟩, ⟨.polynomial 29, [81, 86, 68, 5, 80, 89, 22], ⟨areaIndex (2,4,6), true, (165369/1000000)⟩⟩, ⟨.polynomial 30, [108, 24, 101, 93, 19, 86, 57], ⟨areaIndex (4,6,8), true, (5813/31250)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,6,8), true, (5813/31250)⟩, ⟨areaIndex (2,4,6), true, (165369/1000000)⟩, ⟨areaIndex (1,6,8), true, (14213/125000)⟩, ⟨areaIndex (0,5,6), true, (65083/500000)⟩, ⟨areaIndex (1,6,7), true, (102207/1000000)⟩, ⟨areaIndex (1,6,9), true, (32251/250000)⟩, ⟨areaIndex (0,1,7), true, (11691/100000)⟩, ⟨areaIndex (2,3,6), true, (111507/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [23, 74, 106, 28, 117, 78, 55], ⟨areaIndex (2,5,7), true, (77793/500000)⟩⟩, ⟨.polynomial 32, [11, 75, 71, 112, 7, 81, 38], ⟨areaIndex (0,4,7), true, (93217/500000)⟩⟩, ⟨.polynomial 33, [75, 76, 70, 82, 72, 80, 39], ⟨areaIndex (4,5,7), true, (57089/500000)⟩⟩, ⟨.polynomial 34, [77, 98, 88, 86, 31, 73, 37], ⟨areaIndex (2,3,7), true, (264849/1000000)⟩⟩, ⟨.polynomial 35, [66, 87, 78, 13, 79, 74, 38], ⟨areaIndex (3,6,7), true, (193553/1000000)⟩⟩, ⟨.polynomial 36, [89, 9, 78, 0, 88, 71, 44], ⟨areaIndex (4,6,7), true, (16861/125000)⟩⟩, ⟨.polynomial 37, [121, 68, 9, 80, 119, 71, 36], ⟨areaIndex (0,7,9), true, (65101/500000)⟩⟩, ⟨.polynomial 38, [91, 70, 80, 81, 90, 72, 46], ⟨areaIndex (4,7,9), true, (25193/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,7,9), true, (25193/250000)⟩, ⟨areaIndex (0,7,9), true, (65101/500000)⟩, ⟨areaIndex (4,6,7), true, (16861/125000)⟩, ⟨areaIndex (3,6,7), true, (193553/1000000)⟩, ⟨areaIndex (2,3,7), true, (264849/1000000)⟩, ⟨areaIndex (4,5,7), true, (57089/500000)⟩, ⟨areaIndex (0,4,7), true, (93217/500000)⟩, ⟨areaIndex (2,5,7), true, (77793/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [126, 117, 9], ⟨areaIndex (0,2,4), true, (351369/1000000)⟩⟩, ⟨.polynomial 40, [118, 111, 9], ⟨areaIndex (0,4,8), true, (23251/62500)⟩⟩, ⟨.polynomial 41, [8, 3, 2], ⟨areaIndex (0,4,9), true, (6522/15625)⟩⟩, ⟨.polynomial 42, [117, 17, 79], ⟨areaIndex (0,5,1), true, (30291/100000)⟩⟩, ⟨.polynomial 43, [116, 114, 14], ⟨areaIndex (0,1,8), true, (37463/125000)⟩⟩, ⟨.polynomial 44, [20, 104, 90], ⟨areaIndex (2,3,1), true, (297507/1000000)⟩⟩, ⟨.polynomial 45, [10, 99, 88], ⟨areaIndex (2,3,9), true, (450849/1000000)⟩⟩, ⟨.polynomial 46, [14, 100, 80], ⟨areaIndex (2,5,9), true, (170793/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,5,9), true, (170793/500000)⟩, ⟨areaIndex (2,3,9), true, (450849/1000000)⟩, ⟨areaIndex (2,3,1), true, (297507/1000000)⟩, ⟨areaIndex (0,1,8), true, (37463/125000)⟩, ⟨areaIndex (0,5,1), true, (30291/100000)⟩, ⟨areaIndex (0,4,9), true, (6522/15625)⟩, ⟨areaIndex (0,4,8), true, (23251/62500)⟩, ⟨areaIndex (0,2,4), true, (351369/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [107, 104, 20], ⟨areaIndex (2,1,7), true, (288207/1000000)⟩⟩, ⟨.polynomial 48, [108, 104, 22], ⟨areaIndex (2,1,9), true, (78751/250000)⟩⟩, ⟨.polynomial 49, [26, 92, 81], ⟨areaIndex (3,1,9), true, (421597/1000000)⟩⟩, ⟨.polynomial 50, [14, 93, 81], ⟨areaIndex (3,6,9), true, (379553/1000000)⟩⟩, ⟨.polynomial 51, [17, 90, 88], ⟨areaIndex (4,5,1), true, (150089/500000)⟩⟩, ⟨.polynomial 52, [91, 13, 84], ⟨areaIndex (4,1,9), true, (71693/250000)⟩⟩, ⟨.polynomial 53, [16, 14, 84], ⟨areaIndex (4,6,9), true, (16433/50000)⟩⟩, ⟨.polynomial 54, [11], ⟨areaIndex (0,3,1), true, (30291/100000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,3,1), true, (30291/100000)⟩, ⟨areaIndex (4,6,9), true, (16433/50000)⟩, ⟨areaIndex (4,1,9), true, (71693/250000)⟩, ⟨areaIndex (4,5,1), true, (150089/500000)⟩, ⟨areaIndex (3,6,9), true, (379553/1000000)⟩, ⟨areaIndex (3,1,9), true, (421597/1000000)⟩, ⟨areaIndex (2,1,9), true, (78751/250000)⟩, ⟨areaIndex (2,1,7), true, (288207/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [3], ⟨areaIndex (3,4,1), false, (349911/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [85, 26, 134, 143, 13, 118, 4], ⟨areaIndex (5,1,6), true, (17957/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [86, 27, 135, 144, 32, 9, 96], ⟨areaIndex (1,6,7), true, (64079/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [85, 114, 46, 145, 143, 42, 107], ⟨areaIndex (3,4,6), true, (213671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [85, 0, 137, 141, 134, 39, 25], ⟨areaIndex (5,6,7), true, (27519/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [86, 1, 138, 142, 132, 10, 7], ⟨areaIndex (1,6,9), true, (79117/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [85, 10, 49, 143, 42, 114, 101], ⟨areaIndex (4,5,6), true, (94133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [86, 11, 50, 144, 21, 112, 44], ⟨areaIndex (4,6,8), true, (227321/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,6,8), true, (227321/1000000)⟩, ⟨areaIndex (4,5,6), true, (94133/500000)⟩, ⟨areaIndex (1,6,9), true, (79117/500000)⟩, ⟨areaIndex (5,6,7), true, (27519/250000)⟩, ⟨areaIndex (3,4,6), true, (213671/1000000)⟩, ⟨areaIndex (1,6,7), true, (64079/500000)⟩, ⟨areaIndex (5,1,6), true, (17957/50000)⟩, ⟨areaIndex (3,4,1), false, (349911/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 8,9, false⟩, [87, 12, 51, 145, 132, 48], ⟨areaIndex (6,8,9), true, (347293/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [86, 1, 135, 142, 22, 133], ⟨areaIndex (0,6,9), true, (155513/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [87, 2, 136, 143, 90, 118, 51], ⟨areaIndex (3,5,6), false, (292143/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [88, 3, 137, 144, 90, 115, 51], ⟨areaIndex (3,6,9), false, (65773/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [87, 104, 42, 142, 27, 132, 131], ⟨areaIndex (2,4,7), true, (17377/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [86, 102, 30, 143, 146, 6, 14], ⟨areaIndex (4,6,7), true, (146407/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [86, 5, 4, 140, 150, 149], ⟨areaIndex (0,3,6), true, (3/32)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 1,9, true⟩, [85, 113, 124, 35, 21, 20], ⟨areaIndex (1,7,9), true, (23281/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,7,9), true, (23281/250000)⟩, ⟨areaIndex (0,3,6), true, (3/32)⟩, ⟨areaIndex (4,6,7), true, (146407/1000000)⟩, ⟨areaIndex (2,4,7), true, (17377/62500)⟩, ⟨areaIndex (3,6,9), false, (65773/125000)⟩, ⟨areaIndex (3,5,6), false, (292143/500000)⟩, ⟨areaIndex (0,6,9), true, (155513/1000000)⟩, ⟨areaIndex (6,8,9), true, (347293/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [84, 14, 131, 58, 84], ⟨areaIndex (2,5,6), false, (363739/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [83, 11, 128, 132, 27, 26], ⟨areaIndex (2,3,6), true, (140243/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [84, 12, 129, 133, 135, 26], ⟨areaIndex (2,5,6), true, (194071/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [85, 13, 130, 134, 58, 126, 123], ⟨areaIndex (3,4,6), true, (236201/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [86, 14, 131, 135, 141, 58, 60], ⟨areaIndex (3,6,8), true, (53761/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [87, 15, 132, 136, 89, 112], ⟨areaIndex (5,1,6), false, (98531/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,9, true⟩, [88, 16, 133, 137, 89, 79], ⟨areaIndex (5,6,9), false, (523271/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [84, 7, 121, 55, 131, 26, 118], ⟨areaIndex (4,5,7), true, (64489/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,5,7), true, (64489/500000)⟩, ⟨areaIndex (5,6,9), false, (523271/1000000)⟩, ⟨areaIndex (5,1,6), false, (98531/200000)⟩, ⟨areaIndex (3,6,8), true, (53761/500000)⟩, ⟨areaIndex (3,4,6), true, (236201/1000000)⟩, ⟨areaIndex (2,5,6), true, (194071/1000000)⟩, ⟨areaIndex (2,3,6), true, (140243/1000000)⟩, ⟨areaIndex (2,5,6), false, (363739/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 0,4, true⟩, [12, 110, 122, 43, 164, 157, 100], ⟨areaIndex (0,4,7), false, (446569/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [13, 111, 123, 44, 160, 15], ⟨areaIndex (0,7,9), true, (75073/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [14, 112, 124, 45, 127, 87], ⟨areaIndex (3,1,7), false, (204153/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [15, 113, 125, 46, 15], ⟨areaIndex (3,6,7), false, (42523/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [16, 114, 126, 47, 132, 29], ⟨areaIndex (4,7,9), true, (109559/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,9, true⟩, [17, 115, 127, 48, 34, 23], ⟨areaIndex (1,7,9), true, (102481/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [90, 122, 124, 6, 170, 169, 30], ⟨areaIndex (0,3,7), true, (200781/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [89, 1, 2, 125, 45, 42, 155], ⟨areaIndex (0,7,8), true, (196249/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,7,8), true, (196249/500000)⟩, ⟨areaIndex (0,3,7), true, (200781/500000)⟩, ⟨areaIndex (1,7,9), true, (102481/1000000)⟩, ⟨areaIndex (4,7,9), true, (109559/1000000)⟩, ⟨areaIndex (3,6,7), false, (42523/125000)⟩, ⟨areaIndex (3,1,7), false, (204153/500000)⟩, ⟨areaIndex (0,7,9), true, (75073/500000)⟩, ⟨areaIndex (0,4,7), false, (446569/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [10, 29, 27, 124, 149, 13], ⟨areaIndex (2,5,7), true, (95849/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [11, 30, 28, 125, 141, 140, 13], ⟨areaIndex (3,4,7), true, (120731/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [11, 120, 123, 29, 46, 162, 161], ⟨areaIndex (0,1,7), true, (65153/500000)⟩⟩, ⟨.polynomial 0, [177, 25, 146], ⟨areaIndex (0,2,9), true, (341513/1000000)⟩⟩, ⟨.polynomial 2, [115, 10, 134], ⟨areaIndex (0,3,7), false, (113883/200000)⟩⟩, ⟨.polynomial 56, [170, 163, 29], ⟨areaIndex (0,4,8), true, (413321/1000000)⟩⟩, ⟨.polynomial 57, [60, 12, 9], ⟨areaIndex (0,4,9), true, (446139/1000000)⟩⟩, ⟨.polynomial 58, [169, 4, 131], ⟨areaIndex (0,5,1), true, (158153/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,1), true, (158153/500000)⟩, ⟨areaIndex (0,4,9), true, (446139/1000000)⟩, ⟨areaIndex (0,4,8), true, (413321/1000000)⟩, ⟨areaIndex (0,3,7), false, (113883/200000)⟩, ⟨areaIndex (0,2,9), true, (341513/1000000)⟩, ⟨areaIndex (0,1,7), true, (65153/500000)⟩, ⟨areaIndex (3,4,7), true, (120731/500000)⟩, ⟨areaIndex (2,5,7), true, (95849/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [22, 155, 141], ⟨areaIndex (2,3,1), true, (326243/1000000)⟩⟩, ⟨.polynomial 60, [28, 150, 12], ⟨areaIndex (2,4,9), true, (480591/1000000)⟩⟩, ⟨.polynomial 61, [9, 151, 131], ⟨areaIndex (2,5,9), true, (188849/500000)⟩⟩, ⟨.polynomial 62, [158, 155, 40], ⟨areaIndex (2,1,7), true, (157079/500000)⟩⟩, ⟨.polynomial 7, [76, 142, 14], ⟨areaIndex (3,1,9), true, (215539/500000)⟩⟩, ⟨.polynomial 63, [21, 139, 137], ⟨areaIndex (4,5,1), true, (157489/500000)⟩⟩, ⟨.polynomial 64, [32, 17, 132], ⟨areaIndex (4,6,9), true, (174483/500000)⟩⟩, ⟨.polynomial 65, [42, 136, 133], ⟨areaIndex (5,6,9), true, (74019/250000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,6,9), true, (74019/250000)⟩, ⟨areaIndex (4,6,9), true, (174483/500000)⟩, ⟨areaIndex (4,5,1), true, (157489/500000)⟩, ⟨areaIndex (3,1,9), true, (215539/500000)⟩, ⟨areaIndex (2,1,7), true, (157079/500000)⟩, ⟨areaIndex (2,5,9), true, (188849/500000)⟩, ⟨areaIndex (2,4,9), true, (480591/1000000)⟩, ⟨areaIndex (2,3,1), true, (326243/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 11, [181, 172, 9, 174, 125], ⟨areaIndex (0,6,9), true, (159533/1000000)⟩⟩, ⟨.polynomial 66, [8, 160, 58, 164, 115], ⟨areaIndex (2,3,6), true, (145629/1000000)⟩⟩, ⟨.polynomial 12, [167, 161, 7, 165, 116], ⟨areaIndex (2,5,6), true, (100419/500000)⟩⟩, ⟨.polynomial 67, [190, 55, 36, 153, 130], ⟨areaIndex (3,5,6), true, (90963/250000)⟩⟩, ⟨.polynomial 16, [11, 93, 173, 155, 123], ⟨areaIndex (3,1,8), true, (28061/200000)⟩⟩, ⟨.polynomial 68, [161, 0, 158, 156, 52], ⟨areaIndex (3,5,8), true, (3869/31250)⟩⟩, ⟨.polynomial 69, [157, 33, 0, 155, 43], ⟨areaIndex (3,1,8), true, (76153/500000)⟩⟩, ⟨.polynomial 18, [194, 9, 15, 163, 118], ⟨areaIndex (0,4,5), true, (15767/50000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,5), true, (15767/50000)⟩, ⟨areaIndex (3,1,8), true, (76153/500000)⟩, ⟨areaIndex (3,5,8), true, (3869/31250)⟩, ⟨areaIndex (3,1,8), true, (28061/200000)⟩, ⟨areaIndex (3,5,6), true, (90963/250000)⟩, ⟨areaIndex (2,5,6), true, (100419/500000)⟩, ⟨areaIndex (2,3,6), true, (145629/1000000)⟩, ⟨areaIndex (0,6,9), true, (159533/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [173, 51, 5, 148, 34], ⟨areaIndex (2,5,7), true, (12061/62500)⟩⟩, ⟨.polynomial 71, [200, 149, 17, 13, 125], ⟨areaIndex (0,1,7), true, (26479/200000)⟩⟩, ⟨.polynomial 72, [17, 12, 175, 165, 121], ⟨areaIndex (2,4,1), true, (533451/1000000)⟩⟩, ⟨.polynomial 21, [166, 57, 160, 13, 122], ⟨areaIndex (4,1,6), true, (248287/1000000)⟩⟩, ⟨.polynomial 73, [175, 12, 171, 58, 43], ⟨areaIndex (1,6,9), true, (41881/250000)⟩⟩, ⟨.polynomial 74, [23, 149, 185, 157, 135], ⟨areaIndex (4,8,9), true, (13999/100000)⟩⟩, ⟨.polynomial 75, [26, 102, 186, 71, 141], ⟨areaIndex (2,8,9), true, (219917/500000)⟩⟩, ⟨.polynomial 76, [198, 149, 14, 161, 51], ⟨areaIndex (0,7,9), true, (150857/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,7,9), true, (150857/1000000)⟩, ⟨areaIndex (2,8,9), true, (219917/500000)⟩, ⟨areaIndex (4,8,9), true, (13999/100000)⟩, ⟨areaIndex (1,6,9), true, (41881/250000)⟩, ⟨areaIndex (4,1,6), true, (248287/1000000)⟩, ⟨areaIndex (2,4,1), true, (533451/1000000)⟩, ⟨areaIndex (0,1,7), true, (26479/200000)⟩, ⟨areaIndex (2,5,7), true, (12061/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [168, 150, 162, 17, 52], ⟨areaIndex (4,7,9), true, (28287/250000)⟩⟩, ⟨.polynomial 78, [167, 151, 163, 17, 53], ⟨areaIndex (5,7,9), true, (47053/500000)⟩⟩, ⟨.polynomial 79, [21, 152, 164, 5, 54], ⟨areaIndex (1,7,9), true, (105799/1000000)⟩⟩, ⟨.polynomial 80, [153, 206, 165, 94, 71, 197, 39], ⟨areaIndex (0,5,9), true, (21021/62500)⟩⟩, ⟨.polynomial 27, [176, 196, 22, 53, 171, 201, 67], ⟨areaIndex (0,5,6), true, (31309/200000)⟩⟩, ⟨.polynomial 81, [177, 11, 23, 38, 176, 199, 132], ⟨areaIndex (0,4,7), true, (28009/125000)⟩⟩, ⟨.polynomial 82, [166, 6, 8, 200, 165, 38, 45], ⟨areaIndex (5,8,9), true, (142309/1000000)⟩⟩, ⟨.polynomial 83, [24, 207, 75, 33, 175, 197, 143], ⟨areaIndex (3,4,6), true, (127583/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,4,6), true, (127583/500000)⟩, ⟨areaIndex (5,8,9), true, (142309/1000000)⟩, ⟨areaIndex (0,4,7), true, (28009/125000)⟩, ⟨areaIndex (0,5,6), true, (31309/200000)⟩, ⟨areaIndex (0,5,9), true, (21021/62500)⟩, ⟨areaIndex (1,7,9), true, (105799/1000000)⟩, ⟨areaIndex (5,7,9), true, (47053/500000)⟩, ⟨areaIndex (4,7,9), true, (28287/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [173, 196, 51, 199, 17, 23, 151], ⟨areaIndex (1,6,8), true, (121639/1000000)⟩⟩, ⟨.polynomial 29, [180, 185, 167, 23, 39, 188, 46], ⟨areaIndex (2,4,6), true, (6407/31250)⟩⟩, ⟨.polynomial 30, [207, 11, 200, 32, 36, 185, 156], ⟨areaIndex (4,6,8), true, (15287/62500)⟩⟩, ⟨.polynomial 34, [173, 16, 184, 182, 84, 169, 133], ⟨areaIndex (2,3,7), true, (293147/1000000)⟩⟩, ⟨.polynomial 35, [162, 183, 174, 16, 80, 170, 134], ⟨areaIndex (3,6,7), true, (698/3125)⟩⟩, ⟨.polynomial 36, [185, 74, 31, 0, 184, 72, 140], ⟨areaIndex (4,6,7), true, (42077/250000)⟩⟩, ⟨.polynomial 84, [186, 5, 32, 57, 181, 3, 77], ⟨areaIndex (5,6,8), true, (64911/200000)⟩⟩, ⟨.polynomial 37, [218, 165, 10, 177, 64, 13, 68], ⟨areaIndex (0,7,9), true, (154707/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,7,9), true, (154707/1000000)⟩, ⟨areaIndex (5,6,8), true, (64911/200000)⟩, ⟨areaIndex (4,6,7), true, (42077/250000)⟩, ⟨areaIndex (3,6,7), true, (698/3125)⟩, ⟨areaIndex (2,3,7), true, (293147/1000000)⟩, ⟨areaIndex (4,6,8), true, (15287/62500)⟩, ⟨areaIndex (2,4,6), true, (6407/31250)⟩, ⟨areaIndex (1,6,8), true, (121639/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [65, 213, 8], ⟨areaIndex (0,3,4), true, (110479/250000)⟩⟩, ⟨.polynomial 86, [220, 44, 211], ⟨areaIndex (3,5,7), true, (244149/1000000)⟩⟩, ⟨.polynomial 87, [221, 161, 14], ⟨areaIndex (3,5,9), true, (244339/1000000)⟩⟩, ⟨.polynomial 88, [162, 3, 181], ⟨areaIndex (0,3,7), false, (282427/500000)⟩⟩, ⟨.polynomial 40, [217, 210, 9], ⟨areaIndex (0,4,8), true, (6728/15625)⟩⟩, ⟨.polynomial 41, [15, 5, 20], ⟨areaIndex (0,4,9), true, (491927/1000000)⟩⟩, ⟨.polynomial 42, [216, 28, 178], ⟨areaIndex (0,5,1), true, (63679/200000)⟩⟩, ⟨.polynomial 89, [18, 213, 8], ⟨areaIndex (0,5,8), true, (5741/10000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,5,8), true, (5741/10000)⟩, ⟨areaIndex (0,5,1), true, (63679/200000)⟩, ⟨areaIndex (0,4,9), true, (491927/1000000)⟩, ⟨areaIndex (0,4,8), true, (6728/15625)⟩, ⟨areaIndex (0,3,7), false, (282427/500000)⟩, ⟨areaIndex (3,5,9), true, (244339/1000000)⟩, ⟨areaIndex (3,5,7), true, (244149/1000000)⟩, ⟨areaIndex (0,3,4), true, (110479/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 90, [218, 8, 22], ⟨areaIndex (0,5,9), true, (341813/1000000)⟩⟩, ⟨.polynomial 43, [217, 215, 16], ⟨areaIndex (0,1,8), true, (307639/1000000)⟩⟩, ⟨.polynomial 44, [40, 205, 191], ⟨areaIndex (2,3,1), true, (331629/1000000)⟩⟩, ⟨.polynomial 45, [15, 200, 189], ⟨areaIndex (2,3,9), true, (479147/1000000)⟩⟩, ⟨.polynomial 91, [18, 207, 32], ⟨areaIndex (2,4,1), true, (546311/1000000)⟩⟩, ⟨.polynomial 92, [161, 49, 185], ⟨areaIndex (2,5,7), false, (408721/1000000)⟩⟩, ⟨.polynomial 46, [37, 203, 28], ⟨areaIndex (2,5,9), true, (190041/500000)⟩⟩, ⟨.polynomial 48, [210, 206, 34], ⟨areaIndex (2,1,9), true, (88381/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,1,9), true, (88381/250000)⟩, ⟨areaIndex (2,5,9), true, (190041/500000)⟩, ⟨areaIndex (2,5,7), false, (408721/1000000)⟩, ⟨areaIndex (2,4,1), true, (546311/1000000)⟩, ⟨areaIndex (2,3,9), true, (479147/1000000)⟩, ⟨areaIndex (2,3,1), true, (331629/1000000)⟩, ⟨areaIndex (0,1,8), true, (307639/1000000)⟩, ⟨areaIndex (0,5,9), true, (341813/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 49, [128, 194, 29], ⟨areaIndex (3,1,9), true, (108599/250000)⟩⟩, ⟨.polynomial 50, [20, 195, 183], ⟨areaIndex (3,6,9), true, (5117/12500)⟩⟩, ⟨.polynomial 53, [20, 33, 184], ⟨areaIndex (4,6,9), true, (46807/125000)⟩⟩, ⟨.polynomial 93, [94, 33, 185], ⟨areaIndex (5,6,9), true, (148591/500000)⟩⟩, ⟨.polynomial 54, [13], ⟨areaIndex (0,3,1), true, (63679/200000)⟩⟩, ⟨.polynomial 55, [55], ⟨areaIndex (3,4,1), false, (342511/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [186, 28, 235, 244, 15, 219, 56], ⟨areaIndex (5,1,6), true, (372147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [187, 29, 236, 245, 45, 59, 197], ⟨areaIndex (1,6,7), true, (17319/125000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,6,7), true, (17319/125000)⟩, ⟨areaIndex (5,1,6), true, (372147/1000000)⟩, ⟨areaIndex (3,4,1), false, (342511/500000)⟩, ⟨areaIndex (0,3,1), true, (63679/200000)⟩, ⟨areaIndex (5,6,9), true, (148591/500000)⟩, ⟨areaIndex (4,6,9), true, (46807/125000)⟩, ⟨areaIndex (3,6,9), true, (5117/12500)⟩, ⟨areaIndex (3,1,9), true, (108599/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [185, 32, 237, 89, 234, 22, 80], ⟨areaIndex (5,6,7), true, (23281/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [185, 53, 36, 90, 240, 16], ⟨areaIndex (0,6,9), true, (81787/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,4, false⟩, [185, 8, 0, 91, 25, 210], ⟨areaIndex (3,4,6), true, (32029/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [186, 9, 1, 92, 51, 215, 202], ⟨areaIndex (4,5,6), true, (214457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [187, 10, 2, 93, 23, 213, 46], ⟨areaIndex (4,6,8), true, (268497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [188, 11, 3, 94, 21, 55, 38], ⟨areaIndex (5,6,8), true, (70559/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,9, true⟩, [187, 1, 236, 243, 24, 234], ⟨areaIndex (0,6,9), true, (8297/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [188, 2, 237, 244, 191, 219, 57], ⟨areaIndex (3,5,6), false, (582487/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,5,6), false, (582487/1000000)⟩, ⟨areaIndex (0,6,9), true, (8297/50000)⟩, ⟨areaIndex (5,6,8), true, (70559/200000)⟩, ⟨areaIndex (4,6,8), true, (268497/1000000)⟩, ⟨areaIndex (4,5,6), true, (214457/1000000)⟩, ⟨areaIndex (3,4,6), true, (32029/125000)⟩, ⟨areaIndex (0,6,9), true, (81787/500000)⟩, ⟨areaIndex (5,6,7), true, (23281/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [186, 2, 238, 43, 251, 248], ⟨areaIndex (0,3,6), true, (9671/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [181, 10, 228, 62, 181], ⟨areaIndex (2,5,6), false, (87683/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [182, 11, 229, 63, 235, 60, 59], ⟨areaIndex (3,6,8), true, (11111/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, true⟩, [183, 12, 230, 64, 19, 206], ⟨areaIndex (1,6,9), true, (171853/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, true⟩, [184, 208, 72, 59, 259, 29], ⟨areaIndex (0,1,7), true, (333/2500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [183, 1, 228, 232, 26, 25], ⟨areaIndex (2,3,6), true, (151941/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [184, 2, 229, 233, 235, 23], ⟨areaIndex (2,5,6), true, (40257/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [180, 52, 217, 151, 227, 73, 214], ⟨areaIndex (4,5,7), true, (65989/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,5,7), true, (65989/500000)⟩, ⟨areaIndex (2,5,6), true, (40257/200000)⟩, ⟨areaIndex (2,3,6), true, (151941/1000000)⟩, ⟨areaIndex (0,1,7), true, (333/2500)⟩, ⟨areaIndex (1,6,9), true, (171853/1000000)⟩, ⟨areaIndex (3,6,8), true, (11111/100000)⟩, ⟨areaIndex (2,5,6), false, (87683/250000)⟩, ⟨areaIndex (0,3,6), true, (9671/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 0,4, true⟩, [108, 206, 218, 43, 39, 253, 196], ⟨areaIndex (0,4,7), false, (10987/25000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [109, 207, 219, 44, 225, 22], ⟨areaIndex (4,7,9), true, (58827/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,9, false⟩, [110, 208, 220, 45, 39, 22], ⟨areaIndex (5,7,9), true, (9571/100000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,9, true⟩, [111, 209, 221, 46, 26, 7], ⟨areaIndex (1,7,9), true, (107151/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [182, 0, 2, 218, 257, 252, 13], ⟨areaIndex (0,6,7), true, (1341/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [183, 1, 3, 219, 40, 35, 249], ⟨areaIndex (0,7,8), true, (205507/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [104, 22, 21, 218, 243, 7], ⟨areaIndex (2,5,7), true, (25247/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [105, 23, 22, 219, 235, 234, 20], ⟨areaIndex (3,4,7), true, (250037/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,7), true, (250037/1000000)⟩, ⟨areaIndex (2,5,7), true, (25247/125000)⟩, ⟨areaIndex (0,7,8), true, (205507/500000)⟩, ⟨areaIndex (0,6,7), true, (1341/12500)⟩, ⟨areaIndex (1,7,9), true, (107151/1000000)⟩, ⟨areaIndex (5,7,9), true, (9571/100000)⟩, ⟨areaIndex (4,7,9), true, (58827/500000)⟩, ⟨areaIndex (0,4,7), false, (10987/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 94, [270, 3, 240], ⟨areaIndex (0,2,7), true, (1833/6250)⟩⟩, ⟨.polynomial 95, [16, 4, 52], ⟨areaIndex (0,3,7), true, (8547/20000)⟩⟩, ⟨.polynomial 56, [263, 256, 21], ⟨areaIndex (0,4,8), true, (454497/1000000)⟩⟩, ⟨.polynomial 57, [61, 51, 9], ⟨areaIndex (0,4,9), true, (496433/1000000)⟩⟩, ⟨.polynomial 58, [262, 15, 224], ⟨areaIndex (0,5,1), true, (399/1250)⟩⟩, ⟨.polynomial 96, [64, 259, 23], ⟨areaIndex (0,5,8), true, (30117/50000)⟩⟩, ⟨.polynomial 97, [264, 54, 11], ⟨areaIndex (0,5,9), true, (343417/1000000)⟩⟩, ⟨.polynomial 59, [17, 250, 236], ⟨areaIndex (2,3,1), true, (337941/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,3,1), true, (337941/1000000)⟩, ⟨areaIndex (0,5,9), true, (343417/1000000)⟩, ⟨areaIndex (0,5,8), true, (30117/50000)⟩, ⟨areaIndex (0,5,1), true, (399/1250)⟩, ⟨areaIndex (0,4,9), true, (496433/1000000)⟩, ⟨areaIndex (0,4,8), true, (454497/1000000)⟩, ⟨areaIndex (0,3,7), true, (8547/20000)⟩, ⟨areaIndex (0,2,7), true, (1833/6250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 61, [9, 245, 13], ⟨areaIndex (2,5,9), true, (195343/500000)⟩⟩, ⟨.polynomial 62, [252, 249, 33], ⟨areaIndex (2,1,7), true, (40569/125000)⟩⟩, ⟨.polynomial 7, [170, 236, 14], ⟨areaIndex (3,1,9), true, (108937/250000)⟩⟩, ⟨.polynomial 63, [19, 233, 231], ⟨areaIndex (4,5,1), true, (158989/500000)⟩⟩, ⟨.polynomial 64, [62, 18, 226], ⟨areaIndex (4,6,9), true, (189481/500000)⟩⟩, ⟨.polynomial 65, [36, 18, 227], ⟨areaIndex (5,6,9), true, (61023/200000)⟩⟩, ⟨.polynomial 98, [41, 73, 29, 9, 222], ⟨areaIndex (0,1,6), true, (93843/1000000)⟩⟩, ⟨.polynomial 66, [7, 254, 51, 258, 209], ⟨areaIndex (2,3,6), true, (38281/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,3,6), true, (38281/250000)⟩, ⟨areaIndex (0,1,6), true, (93843/1000000)⟩, ⟨areaIndex (5,6,9), true, (61023/200000)⟩, ⟨areaIndex (4,6,9), true, (189481/500000)⟩, ⟨areaIndex (4,5,1), true, (158989/500000)⟩, ⟨areaIndex (3,1,9), true, (108937/250000)⟩, ⟨areaIndex (2,1,7), true, (40569/125000)⟩, ⟨areaIndex (2,5,9), true, (195343/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 12, [261, 255, 7, 259, 210], ⟨areaIndex (2,5,6), true, (25409/125000)⟩⟩, ⟨.polynomial 67, [284, 47, 32, 62, 224], ⟨areaIndex (3,5,6), true, (392093/1000000)⟩⟩, ⟨.polynomial 68, [254, 91, 251, 249, 44], ⟨areaIndex (3,5,8), true, (64467/500000)⟩⟩, ⟨.polynomial 69, [250, 32, 0, 248, 35], ⟨areaIndex (3,1,8), true, (158033/1000000)⟩⟩, ⟨.polynomial 99, [1, 50, 65, 33, 36], ⟨areaIndex (3,8,9), true, (6861/50000)⟩⟩, ⟨.polynomial 18, [288, 9, 16, 257, 212], ⟨areaIndex (0,4,5), true, (79581/250000)⟩⟩, ⟨.polynomial 100, [16, 245, 15, 246, 228], ⟨areaIndex (5,8,9), true, (29407/200000)⟩⟩, ⟨.polynomial 101, [254, 46, 5, 243, 129], ⟨areaIndex (3,5,7), true, (15267/62500)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,5,7), true, (15267/62500)⟩, ⟨areaIndex (5,8,9), true, (29407/200000)⟩, ⟨areaIndex (0,4,5), true, (79581/250000)⟩, ⟨areaIndex (3,8,9), true, (6861/50000)⟩, ⟨areaIndex (3,1,8), true, (158033/1000000)⟩, ⟨areaIndex (3,5,8), true, (64467/500000)⟩, ⟨areaIndex (3,5,6), true, (392093/1000000)⟩, ⟨areaIndex (2,5,6), true, (25409/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [259, 49, 253, 12, 215], ⟨areaIndex (4,1,6), true, (25637/100000)⟩⟩, ⟨.polynomial 73, [268, 11, 264, 50, 39], ⟨areaIndex (1,6,9), true, (89791/500000)⟩⟩, ⟨.polynomial 24, [25, 246, 284, 16, 60], ⟨areaIndex (0,1,7), true, (7029/50000)⟩⟩, ⟨.polynomial 102, [3, 241, 253, 50, 127], ⟨areaIndex (5,7,9), true, (49301/500000)⟩⟩, ⟨.polynomial 74, [25, 5, 280, 252, 230], ⟨areaIndex (4,8,9), true, (7519/50000)⟩⟩, ⟨.polynomial 77, [261, 243, 255, 16, 145], ⟨areaIndex (4,7,9), true, (2369/20000)⟩⟩, ⟨.polynomial 79, [19, 244, 256, 4, 146], ⟨areaIndex (1,7,9), true, (27189/250000)⟩⟩, ⟨.polynomial 103, [260, 25, 44, 26, 11, 90, 239], ⟨areaIndex (1,6,8), true, (13513/100000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,6,8), true, (13513/100000)⟩, ⟨areaIndex (1,7,9), true, (27189/250000)⟩, ⟨areaIndex (4,7,9), true, (2369/20000)⟩, ⟨areaIndex (4,8,9), true, (7519/50000)⟩, ⟨areaIndex (5,7,9), true, (49301/500000)⟩, ⟨areaIndex (0,1,7), true, (7029/50000)⟩, ⟨areaIndex (1,6,9), true, (89791/500000)⟩, ⟨areaIndex (4,1,6), true, (25637/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [246, 299, 258, 91, 62, 290, 132], ⟨areaIndex (0,5,9), true, (21981/62500)⟩⟩, ⟨.polynomial 27, [269, 18, 21, 48, 264, 294, 59], ⟨areaIndex (0,5,6), true, (40471/250000)⟩⟩, ⟨.polynomial 81, [270, 7, 22, 32, 269, 292, 225], ⟨areaIndex (0,4,7), true, (118169/500000)⟩⟩, ⟨.polynomial 82, [259, 83, 6, 293, 258, 37, 42], ⟨areaIndex (5,8,9), true, (9471/62500)⟩⟩, ⟨.polynomial 29, [271, 276, 258, 20, 36, 279, 137], ⟨areaIndex (2,4,6), true, (52171/250000)⟩⟩, ⟨.polynomial 104, [34, 67, 8, 52, 33, 50, 237], ⟨areaIndex (3,4,6), true, (292767/1000000)⟩⟩, ⟨.polynomial 105, [299, 17, 292, 270, 35, 68, 245], ⟨areaIndex (4,6,8), true, (278007/1000000)⟩⟩, ⟨.polynomial 34, [265, 74, 276, 274, 75, 261, 225], ⟨areaIndex (2,3,7), true, (75301/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,7), true, (75301/250000)⟩, ⟨areaIndex (4,6,8), true, (278007/1000000)⟩, ⟨areaIndex (3,4,6), true, (292767/1000000)⟩, ⟨areaIndex (2,4,6), true, (52171/250000)⟩, ⟨areaIndex (5,8,9), true, (9471/62500)⟩, ⟨areaIndex (0,4,7), true, (118169/500000)⟩, ⟨areaIndex (0,5,6), true, (40471/250000)⟩, ⟨areaIndex (0,5,9), true, (21981/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 35, [254, 275, 266, 15, 70, 262, 226], ⟨areaIndex (3,6,7), true, (115389/500000)⟩⟩, ⟨.polynomial 106, [272, 302, 36, 3, 68, 61, 249], ⟨areaIndex (4,1,6), true, (132979/500000)⟩⟩, ⟨.polynomial 36, [278, 66, 30, 1, 277, 65, 233], ⟨areaIndex (4,6,7), true, (11081/62500)⟩⟩, ⟨.polynomial 84, [279, 11, 31, 56, 274, 4, 69], ⟨areaIndex (5,6,8), true, (371607/1000000)⟩⟩, ⟨.polynomial 37, [311, 258, 10, 270, 59, 16, 60], ⟨areaIndex (0,7,9), true, (78631/500000)⟩⟩, ⟨.polynomial 85, [60, 306, 7], ⟨areaIndex (0,3,4), true, (482477/1000000)⟩⟩, ⟨.polynomial 86, [313, 90, 304], ⟨areaIndex (3,5,7), true, (24871/100000)⟩⟩, ⟨.polynomial 87, [314, 254, 14], ⟨areaIndex (3,5,9), true, (259699/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,5,9), true, (259699/1000000)⟩, ⟨areaIndex (3,5,7), true, (24871/100000)⟩, ⟨areaIndex (0,3,4), true, (482477/1000000)⟩, ⟨areaIndex (0,7,9), true, (78631/500000)⟩, ⟨areaIndex (5,6,8), true, (371607/1000000)⟩, ⟨areaIndex (4,6,7), true, (11081/62500)⟩, ⟨areaIndex (4,1,6), true, (132979/500000)⟩, ⟨areaIndex (3,6,7), true, (115389/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 88, [255, 3, 274], ⟨areaIndex (0,3,7), false, (562299/1000000)⟩⟩, ⟨.polynomial 40, [310, 303, 10], ⟨areaIndex (0,4,8), true, (464007/1000000)⟩⟩, ⟨.polynomial 42, [308, 23, 270], ⟨areaIndex (0,5,1), true, (16329/50000)⟩⟩, ⟨.polynomial 89, [17, 305, 7], ⟨areaIndex (0,5,8), true, (626491/1000000)⟩⟩, ⟨.polynomial 43, [37, 306, 20], ⟨areaIndex (0,1,8), true, (321973/1000000)⟩⟩, ⟨.polynomial 44, [37, 296, 282], ⟨areaIndex (2,3,1), true, (84781/250000)⟩⟩, ⟨.polynomial 45, [14, 291, 280], ⟨areaIndex (2,3,9), true, (121801/250000)⟩⟩, ⟨.polynomial 91, [18, 298, 13], ⟨areaIndex (2,4,1), true, (283821/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,4,1), true, (283821/500000)⟩, ⟨areaIndex (2,3,9), true, (121801/250000)⟩, ⟨areaIndex (2,3,1), true, (84781/250000)⟩, ⟨areaIndex (0,1,8), true, (321973/1000000)⟩, ⟨areaIndex (0,5,8), true, (626491/1000000)⟩, ⟨areaIndex (0,5,1), true, (16329/50000)⟩, ⟨areaIndex (0,4,8), true, (464007/1000000)⟩, ⟨areaIndex (0,3,7), false, (562299/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 92, [252, 46, 276], ⟨areaIndex (2,5,7), false, (398327/1000000)⟩⟩, ⟨.polynomial 49, [217, 283, 26], ⟨areaIndex (3,1,9), true, (437353/1000000)⟩⟩, ⟨.polynomial 50, [17, 284, 272], ⟨areaIndex (3,6,9), true, (208389/500000)⟩⟩, ⟨.polynomial 53, [16, 29, 273], ⟨areaIndex (4,6,9), true, (194373/500000)⟩⟩, ⟨.polynomial 93, [83, 32, 274], ⟨areaIndex (5,6,9), true, (308007/1000000)⟩⟩, ⟨.polynomial 54, [10], ⟨areaIndex (0,3,1), true, (16329/50000)⟩⟩, ⟨.polynomial 55, [50], ⟨areaIndex (3,4,1), false, (341011/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [275, 26, 324, 333, 12, 308, 51], ⟨areaIndex (5,1,6), true, (94111/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,1,6), true, (94111/250000)⟩, ⟨areaIndex (3,4,1), false, (341011/500000)⟩, ⟨areaIndex (0,3,1), true, (16329/50000)⟩, ⟨areaIndex (5,6,9), true, (308007/1000000)⟩, ⟨areaIndex (4,6,9), true, (194373/500000)⟩, ⟨areaIndex (3,6,9), true, (208389/500000)⟩, ⟨areaIndex (3,1,9), true, (437353/1000000)⟩, ⟨areaIndex (2,5,7), false, (398327/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [276, 27, 325, 334, 37, 54, 286], ⟨areaIndex (1,6,7), true, (28607/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [274, 27, 326, 80, 323, 18, 73], ⟨areaIndex (5,6,7), true, (117507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [274, 48, 32, 81, 4, 15], ⟨areaIndex (0,1,6), true, (9819/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [275, 49, 33, 82, 330, 34], ⟨areaIndex (0,6,9), true, (170169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [275, 9, 0, 83, 46, 304, 291], ⟨areaIndex (4,5,6), true, (109199/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [276, 10, 1, 84, 19, 302, 40], ⟨areaIndex (4,6,8), true, (2321/8000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [277, 11, 2, 85, 18, 51, 34], ⟨areaIndex (5,6,8), true, (38683/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [276, 1, 325, 332, 279, 307, 52], ⟨areaIndex (3,5,6), false, (58177/100000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,5,6), false, (58177/100000)⟩, ⟨areaIndex (5,6,8), true, (38683/100000)⟩, ⟨areaIndex (4,6,8), true, (2321/8000)⟩, ⟨areaIndex (4,5,6), true, (109199/500000)⟩, ⟨areaIndex (0,6,9), true, (170169/1000000)⟩, ⟨areaIndex (0,1,6), true, (9819/100000)⟩, ⟨areaIndex (5,6,7), true, (117507/1000000)⟩, ⟨areaIndex (1,6,7), true, (28607/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [274, 1, 326, 38, 339, 336], ⟨areaIndex (0,3,6), true, (6087/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [275, 2, 327, 39, 280, 25, 52], ⟨areaIndex (3,6,9), false, (130601/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [270, 10, 317, 57, 270], ⟨areaIndex (2,5,6), false, (69287/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [269, 49, 314, 318, 21, 20], ⟨areaIndex (2,3,6), true, (19357/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [270, 50, 315, 319, 325, 56, 55], ⟨areaIndex (3,6,8), true, (56737/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [266, 46, 303, 237, 313, 65, 300], ⟨areaIndex (4,5,7), true, (66307/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,4, true⟩, [4, 292, 304, 37, 32, 339, 282], ⟨areaIndex (0,4,7), false, (429463/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [5, 293, 305, 38, 308, 268], ⟨areaIndex (3,1,7), false, (203253/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,1,7), false, (203253/500000)⟩, ⟨areaIndex (0,4,7), false, (429463/1000000)⟩, ⟨areaIndex (4,5,7), true, (66307/500000)⟩, ⟨areaIndex (3,6,8), true, (56737/500000)⟩, ⟨areaIndex (2,3,6), true, (19357/125000)⟩, ⟨areaIndex (2,5,6), false, (69287/200000)⟩, ⟨areaIndex (3,6,9), false, (130601/250000)⟩, ⟨areaIndex (0,3,6), true, (6087/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [6, 294, 306, 39, 6], ⟨areaIndex (3,6,7), false, (84101/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [7, 295, 307, 40, 313, 21], ⟨areaIndex (4,7,9), true, (121049/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,9, false⟩, [8, 296, 308, 41, 34, 21], ⟨areaIndex (5,7,9), true, (12633/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,9, true⟩, [9, 297, 309, 42, 25, 57], ⟨areaIndex (1,7,9), true, (27457/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [270, 0, 2, 306, 345, 17, 16], ⟨areaIndex (0,6,7), true, (10943/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [271, 1, 3, 307, 35, 32, 337], ⟨areaIndex (0,7,8), true, (213823/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [192, 21, 20, 306, 322, 321, 48], ⟨areaIndex (3,4,7), true, (257769/1000000)⟩⟩, ⟨.polynomial 94, [357, 2, 327], ⟨areaIndex (0,2,7), true, (29543/100000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,2,7), true, (29543/100000)⟩, ⟨areaIndex (3,4,7), true, (257769/1000000)⟩, ⟨areaIndex (0,7,8), true, (213823/500000)⟩, ⟨areaIndex (0,6,7), true, (10943/100000)⟩, ⟨areaIndex (1,7,9), true, (27457/250000)⟩, ⟨areaIndex (5,7,9), true, (12633/125000)⟩, ⟨areaIndex (4,7,9), true, (121049/1000000)⟩, ⟨areaIndex (3,6,7), false, (84101/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 107, [15, 349, 50], ⟨areaIndex (0,3,4), true, (483159/1000000)⟩⟩, ⟨.polynomial 95, [16, 4, 48], ⟨areaIndex (0,3,7), true, (547/1250)⟩⟩, ⟨.polynomial 56, [351, 344, 20], ⟨areaIndex (0,4,8), true, (3809/8000)⟩⟩, ⟨.polynomial 57, [56, 46, 9], ⟨areaIndex (0,4,9), true, (514649/1000000)⟩⟩, ⟨.polynomial 96, [58, 346, 21], ⟨areaIndex (0,5,8), true, (320857/500000)⟩⟩, ⟨.polynomial 59, [17, 336, 322], ⟨areaIndex (2,3,1), true, (42607/125000)⟩⟩, ⟨.polynomial 62, [337, 334, 29], ⟨areaIndex (2,1,7), true, (65807/200000)⟩⟩, ⟨.polynomial 7, [255, 321, 11], ⟨areaIndex (3,1,9), true, (17537/40000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,1,9), true, (17537/40000)⟩, ⟨areaIndex (2,1,7), true, (65807/200000)⟩, ⟨areaIndex (2,3,1), true, (42607/125000)⟩, ⟨areaIndex (0,5,8), true, (320857/500000)⟩, ⟨areaIndex (0,4,9), true, (514649/1000000)⟩, ⟨areaIndex (0,4,8), true, (3809/8000)⟩, ⟨areaIndex (0,3,7), true, (547/1250)⟩, ⟨areaIndex (0,3,4), true, (483159/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 63, [18, 318, 316], ⟨areaIndex (4,5,1), true, (159307/500000)⟩⟩, ⟨.polynomial 64, [54, 15, 311], ⟨areaIndex (4,6,9), true, (78269/200000)⟩⟩, ⟨.polynomial 65, [32, 15, 312], ⟨areaIndex (5,6,9), true, (311571/1000000)⟩⟩, ⟨.polynomial 98, [37, 65, 26, 48, 307], ⟨areaIndex (0,1,6), true, (98449/1000000)⟩⟩, ⟨.polynomial 66, [6, 339, 45, 343, 294], ⟨areaIndex (2,3,6), true, (7759/50000)⟩⟩, ⟨.polynomial 67, [368, 42, 28, 53, 308], ⟨areaIndex (3,5,6), true, (200359/500000)⟩⟩, ⟨.polynomial 68, [338, 82, 335, 333, 39], ⟨areaIndex (3,5,8), true, (32669/250000)⟩⟩, ⟨.polynomial 69, [334, 26, 0, 332, 31], ⟨areaIndex (3,1,8), true, (32287/200000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,1,8), true, (32287/200000)⟩, ⟨areaIndex (3,5,8), true, (32669/250000)⟩, ⟨areaIndex (3,5,6), true, (200359/500000)⟩, ⟨areaIndex (2,3,6), true, (7759/50000)⟩, ⟨areaIndex (0,1,6), true, (98449/1000000)⟩, ⟨areaIndex (5,6,9), true, (311571/1000000)⟩, ⟨areaIndex (4,6,9), true, (78269/200000)⟩, ⟨areaIndex (4,5,1), true, (159307/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 99, [1, 45, 56, 27, 32], ⟨areaIndex (3,8,9), true, (14427/100000)⟩⟩, ⟨.polynomial 100, [12, 328, 72, 329, 311], ⟨areaIndex (5,8,9), true, (38611/250000)⟩⟩, ⟨.polynomial 73, [349, 7, 345, 42, 284], ⟨areaIndex (2,5,6), true, (25779/125000)⟩⟩, ⟨.polynomial 73, [350, 8, 346, 43, 32], ⟨areaIndex (1,6,9), true, (23087/125000)⟩⟩, ⟨.polynomial 24, [20, 328, 366, 13, 51], ⟨areaIndex (0,1,7), true, (145797/1000000)⟩⟩, ⟨.polynomial 74, [18, 3, 361, 333, 311], ⟨areaIndex (4,8,9), true, (158059/1000000)⟩⟩, ⟨.polynomial 77, [342, 324, 336, 12, 36], ⟨areaIndex (4,7,9), true, (15189/125000)⟩⟩, ⟨.polynomial 78, [63, 325, 337, 12, 37], ⟨areaIndex (5,7,9), true, (101699/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,7,9), true, (101699/1000000)⟩, ⟨areaIndex (4,7,9), true, (15189/125000)⟩, ⟨areaIndex (4,8,9), true, (158059/1000000)⟩, ⟨areaIndex (0,1,7), true, (145797/1000000)⟩, ⟨areaIndex (1,6,9), true, (23087/125000)⟩, ⟨areaIndex (2,5,6), true, (25779/125000)⟩, ⟨areaIndex (5,8,9), true, (38611/250000)⟩, ⟨areaIndex (3,8,9), true, (14427/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 79, [16, 326, 338, 4, 38], ⟨areaIndex (1,7,9), true, (110929/1000000)⟩⟩, ⟨.polynomial 103, [342, 20, 36, 62, 9, 79, 321], ⟨areaIndex (1,6,8), true, (7143/50000)⟩⟩, ⟨.polynomial 80, [328, 381, 340, 80, 55, 372, 33], ⟨areaIndex (0,5,9), true, (14367/40000)⟩⟩, ⟨.polynomial 27, [351, 15, 18, 42, 346, 376, 52], ⟨areaIndex (0,5,6), true, (3279/20000)⟩⟩, ⟨.polynomial 81, [352, 7, 19, 26, 351, 374, 307], ⟨areaIndex (0,4,7), true, (2413/10000)⟩⟩, ⟨.polynomial 82, [341, 72, 7, 375, 340, 31, 38], ⟨areaIndex (5,8,9), true, (160889/1000000)⟩⟩, ⟨.polynomial 29, [353, 358, 340, 17, 31, 361, 38], ⟨areaIndex (2,4,6), true, (211847/1000000)⟩⟩, ⟨.polynomial 104, [28, 60, 9, 46, 27, 42, 319], ⟨areaIndex (3,4,6), true, (77907/250000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,4,6), true, (77907/250000)⟩, ⟨areaIndex (2,4,6), true, (211847/1000000)⟩, ⟨areaIndex (5,8,9), true, (160889/1000000)⟩, ⟨areaIndex (0,4,7), true, (2413/10000)⟩, ⟨areaIndex (0,5,6), true, (3279/20000)⟩, ⟨areaIndex (0,5,9), true, (14367/40000)⟩, ⟨areaIndex (1,6,8), true, (7143/50000)⟩, ⟨areaIndex (1,7,9), true, (110929/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 105, [381, 15, 374, 352, 29, 61, 327], ⟨areaIndex (4,6,8), true, (36757/125000)⟩⟩, ⟨.polynomial 34, [347, 65, 358, 356, 66, 343, 307], ⟨areaIndex (2,3,7), true, (153479/500000)⟩⟩, ⟨.polynomial 35, [336, 357, 348, 80, 63, 344, 308], ⟨areaIndex (3,6,7), true, (234107/1000000)⟩⟩, ⟨.polynomial 106, [354, 384, 72, 3, 61, 54, 331], ⟨areaIndex (4,1,6), true, (279169/1000000)⟩⟩, ⟨.polynomial 108, [35, 344, 360, 15, 391, 346, 44], ⟨areaIndex (0,4,5), true, (325569/1000000)⟩⟩, ⟨.polynomial 36, [361, 60, 28, 2, 360, 59, 316], ⟨areaIndex (4,6,7), true, (90043/500000)⟩⟩, ⟨.polynomial 84, [362, 12, 29, 49, 357, 5, 63], ⟨areaIndex (5,6,8), true, (12281/31250)⟩⟩, ⟨.polynomial 37, [394, 341, 11, 353, 54, 15, 55], ⟨areaIndex (0,7,9), true, (7921/50000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,7,9), true, (7921/50000)⟩, ⟨areaIndex (5,6,8), true, (12281/31250)⟩, ⟨areaIndex (4,6,7), true, (90043/500000)⟩, ⟨areaIndex (0,4,5), true, (325569/1000000)⟩, ⟨areaIndex (4,1,6), true, (279169/1000000)⟩, ⟨areaIndex (3,6,7), true, (234107/1000000)⟩, ⟨areaIndex (2,3,7), true, (153479/500000)⟩, ⟨areaIndex (4,6,8), true, (36757/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 85, [55, 389, 8], ⟨areaIndex (0,3,4), true, (25101/50000)⟩⟩, ⟨.polynomial 86, [396, 80, 387], ⟨areaIndex (3,5,7), true, (50253/200000)⟩⟩, ⟨.polynomial 87, [397, 337, 15], ⟨areaIndex (3,5,9), true, (133589/500000)⟩⟩, ⟨.polynomial 109, [58, 46, 8], ⟨areaIndex (0,3,7), true, (440929/1000000)⟩⟩, ⟨.polynomial 88, [339, 4, 358], ⟨areaIndex (0,3,7), false, (561141/1000000)⟩⟩, ⟨.polynomial 40, [394, 387, 12], ⟨areaIndex (0,4,8), true, (60007/125000)⟩⟩, ⟨.polynomial 42, [392, 25, 354], ⟨areaIndex (0,5,1), true, (331797/1000000)⟩⟩, ⟨.polynomial 89, [19, 389, 8], ⟨areaIndex (0,5,8), true, (324971/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,5,8), true, (324971/500000)⟩, ⟨areaIndex (0,5,1), true, (331797/1000000)⟩, ⟨areaIndex (0,4,8), true, (60007/125000)⟩, ⟨areaIndex (0,3,7), false, (561141/1000000)⟩, ⟨areaIndex (0,3,7), true, (440929/1000000)⟩, ⟨areaIndex (3,5,9), true, (133589/500000)⟩, ⟨areaIndex (3,5,7), true, (50253/200000)⟩, ⟨areaIndex (0,3,4), true, (25101/50000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 43, [36, 390, 22], ⟨areaIndex (0,1,8), true, (334309/1000000)⟩⟩, ⟨.polynomial 44, [36, 380, 366], ⟨areaIndex (2,3,1), true, (17059/50000)⟩⟩, ⟨.polynomial 45, [16, 375, 364], ⟨areaIndex (2,3,9), true, (246479/500000)⟩⟩, ⟨.polynomial 91, [20, 382, 15], ⟨areaIndex (2,4,1), true, (36501/62500)⟩⟩, ⟨.polynomial 92, [336, 45, 360], ⟨areaIndex (2,5,7), false, (98461/250000)⟩⟩, ⟨.polynomial 49, [301, 367, 28], ⟨areaIndex (3,1,9), true, (219763/500000)⟩⟩, ⟨.polynomial 50, [19, 368, 356], ⟨areaIndex (3,6,9), true, (420107/1000000)⟩⟩, ⟨.polynomial 53, [17, 32, 357], ⟨areaIndex (4,6,9), true, (197299/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,6,9), true, (197299/500000)⟩, ⟨areaIndex (3,6,9), true, (420107/1000000)⟩, ⟨areaIndex (3,1,9), true, (219763/500000)⟩, ⟨areaIndex (2,5,7), false, (98461/250000)⟩, ⟨areaIndex (2,4,1), true, (36501/62500)⟩, ⟨areaIndex (2,3,9), true, (246479/500000)⟩, ⟨areaIndex (2,3,1), true, (17059/50000)⟩, ⟨areaIndex (0,1,8), true, (334309/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 93, [78, 32, 358], ⟨areaIndex (5,6,9), true, (156103/500000)⟩⟩, ⟨.polynomial 54, [10], ⟨areaIndex (0,3,1), true, (331797/1000000)⟩⟩, ⟨.polynomial 55, [49], ⟨areaIndex (3,4,1), false, (340693/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [359, 28, 408, 417, 12, 392, 50], ⟨areaIndex (5,1,6), true, (94643/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [360, 29, 409, 418, 39, 53, 370], ⟨areaIndex (1,6,7), true, (29139/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [358, 29, 410, 76, 407, 19, 71], ⟨areaIndex (5,6,7), true, (23589/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [358, 48, 34, 77, 4, 15], ⟨areaIndex (0,1,6), true, (50409/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [359, 49, 35, 78, 414, 36], ⟨areaIndex (0,6,9), true, (86481/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,6,9), true, (86481/500000)⟩, ⟨areaIndex (0,1,6), true, (50409/500000)⟩, ⟨areaIndex (5,6,7), true, (23589/200000)⟩, ⟨areaIndex (1,6,7), true, (29139/200000)⟩, ⟨areaIndex (5,1,6), true, (94643/250000)⟩, ⟨areaIndex (3,4,1), false, (340693/500000)⟩, ⟨areaIndex (0,3,1), true, (331797/1000000)⟩, ⟨areaIndex (5,6,9), true, (156103/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,3, true⟩, [19, 29, 67, 79, 19], ⟨areaIndex (0,3,6), false, (54401/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [360, 10, 1, 80, 28, 389, 376], ⟨areaIndex (4,5,6), true, (55807/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [361, 11, 2, 81, 20, 387, 44], ⟨areaIndex (4,6,8), true, (18807/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [362, 12, 3, 82, 19, 52, 37], ⟨areaIndex (5,6,8), true, (201383/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [363, 382, 28, 24, 408, 51], ⟨areaIndex (7,8,9), true, (107557/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [362, 2, 411, 418, 365, 393, 54], ⟨areaIndex (3,5,6), false, (290763/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [360, 2, 412, 42, 425, 422], ⟨areaIndex (0,3,6), true, (12207/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [361, 3, 413, 43, 366, 28, 54], ⟨areaIndex (3,6,9), false, (259019/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,6,9), false, (259019/500000)⟩, ⟨areaIndex (0,3,6), true, (12207/125000)⟩, ⟨areaIndex (3,5,6), false, (290763/500000)⟩, ⟨areaIndex (7,8,9), true, (107557/1000000)⟩, ⟨areaIndex (5,6,8), true, (201383/500000)⟩, ⟨areaIndex (4,6,8), true, (18807/62500)⟩, ⟨areaIndex (4,5,6), true, (55807/250000)⟩, ⟨areaIndex (0,3,6), false, (54401/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [362, 4, 414, 44, 360, 42], ⟨areaIndex (6,8,9), false, (299749/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [357, 13, 404, 54, 357], ⟨areaIndex (2,5,6), false, (344307/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [356, 54, 401, 405, 24, 23], ⟨areaIndex (2,3,6), true, (156319/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [357, 55, 402, 406, 412, 59, 58], ⟨areaIndex (3,6,8), true, (115433/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [353, 51, 390, 324, 400, 67, 387], ⟨areaIndex (4,5,7), true, (132859/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [5, 379, 391, 42, 12, 372], ⟨areaIndex (0,3,7), false, (559879/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,4, true⟩, [6, 380, 392, 43, 37, 427, 370], ⟨areaIndex (0,4,7), false, (105653/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [7, 381, 393, 44, 396, 356], ⟨areaIndex (3,1,7), false, (80879/200000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,1,7), false, (80879/200000)⟩, ⟨areaIndex (0,4,7), false, (105653/250000)⟩, ⟨areaIndex (0,3,7), false, (559879/1000000)⟩, ⟨areaIndex (4,5,7), true, (132859/1000000)⟩, ⟨areaIndex (3,6,8), true, (115433/1000000)⟩, ⟨areaIndex (2,3,6), true, (156319/1000000)⟩, ⟨areaIndex (2,5,6), false, (344307/1000000)⟩, ⟨areaIndex (6,8,9), false, (299749/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [8, 382, 394, 45, 8], ⟨areaIndex (3,6,7), false, (166019/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [9, 383, 395, 46, 401, 25], ⟨areaIndex (4,7,9), true, (1539/12500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,9, false⟩, [10, 384, 396, 47, 39, 25], ⟨areaIndex (5,7,9), true, (104013/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,9, true⟩, [11, 385, 397, 48, 29, 63], ⟨areaIndex (1,7,9), true, (56031/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [358, 0, 2, 394, 43, 26, 435], ⟨areaIndex (0,3,7), true, (88573/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [359, 1, 3, 395, 434, 22, 21], ⟨areaIndex (0,6,7), true, (110681/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [360, 2, 4, 396, 40, 37, 426], ⟨areaIndex (0,7,8), true, (439111/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [281, 26, 25, 395, 411, 410, 55], ⟨areaIndex (3,4,7), true, (261661/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,4,7), true, (261661/1000000)⟩, ⟨areaIndex (0,7,8), true, (439111/1000000)⟩, ⟨areaIndex (0,6,7), true, (110681/1000000)⟩, ⟨areaIndex (0,3,7), true, (88573/200000)⟩, ⟨areaIndex (1,7,9), true, (56031/500000)⟩, ⟨areaIndex (5,7,9), true, (104013/1000000)⟩, ⟨areaIndex (4,7,9), true, (1539/12500)⟩, ⟨areaIndex (3,6,7), false, (166019/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [282, 27, 26, 396, 73, 72, 12], ⟨areaIndex (3,7,8), true, (65477/500000)⟩⟩, ⟨.polynomial 94, [447, 3, 417], ⟨areaIndex (0,2,7), true, (296681/1000000)⟩⟩, ⟨.polynomial 107, [19, 439, 58], ⟨areaIndex (0,3,4), true, (125571/250000)⟩⟩, ⟨.polynomial 2, [6, 51, 405], ⟨areaIndex (0,3,9), true, (138857/200000)⟩⟩, ⟨.polynomial 56, [441, 434, 25], ⟨areaIndex (0,4,8), true, (7608/15625)⟩⟩, ⟨.polynomial 57, [64, 53, 11], ⟨areaIndex (0,4,9), true, (13071/25000)⟩⟩, ⟨.polynomial 96, [66, 436, 26], ⟨areaIndex (0,5,8), true, (164929/250000)⟩⟩, ⟨.polynomial 110, [8, 55, 26], ⟨areaIndex (0,8,9), true, (11017/15625)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,8,9), true, (11017/15625)⟩, ⟨areaIndex (0,5,8), true, (164929/250000)⟩, ⟨areaIndex (0,4,9), true, (13071/25000)⟩, ⟨areaIndex (0,4,8), true, (7608/15625)⟩, ⟨areaIndex (0,3,9), true, (138857/200000)⟩, ⟨areaIndex (0,3,4), true, (125571/250000)⟩, ⟨areaIndex (0,2,7), true, (296681/1000000)⟩, ⟨areaIndex (3,7,8), true, (65477/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 59, [21, 427, 413], ⟨areaIndex (2,3,1), true, (342319/1000000)⟩⟩, ⟨.polynomial 62, [428, 425, 36], ⟨areaIndex (2,1,7), true, (66339/200000)⟩⟩, ⟨.polynomial 7, [346, 412, 14], ⟨areaIndex (3,1,9), true, (440659/1000000)⟩⟩, ⟨.polynomial 63, [22, 409, 407], ⟨areaIndex (4,5,1), true, (318859/1000000)⟩⟩, ⟨.polynomial 65, [38, 17, 402], ⟨areaIndex (5,6,9), true, (157479/500000)⟩⟩, ⟨.polynomial 98, [43, 73, 30, 54, 397], ⟨areaIndex (0,1,6), true, (2523/25000)⟩⟩, ⟨.polynomial 111, [31, 75, 10, 74, 398], ⟨areaIndex (0,6,9), true, (173127/1000000)⟩⟩, ⟨.polynomial 66, [6, 430, 52, 434, 385], ⟨areaIndex (2,3,6), true, (156533/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,3,6), true, (156533/1000000)⟩, ⟨areaIndex (0,6,9), true, (173127/1000000)⟩, ⟨areaIndex (0,1,6), true, (2523/25000)⟩, ⟨areaIndex (5,6,9), true, (157479/500000)⟩, ⟨areaIndex (4,5,1), true, (318859/1000000)⟩, ⟨areaIndex (3,1,9), true, (440659/1000000)⟩, ⟨areaIndex (2,1,7), true, (66339/200000)⟩, ⟨areaIndex (2,3,1), true, (342319/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 67, [459, 49, 33, 61, 399], ⟨areaIndex (3,5,6), true, (404653/1000000)⟩⟩, ⟨.polynomial 68, [429, 89, 426, 424, 46], ⟨areaIndex (3,5,8), true, (16437/125000)⟩⟩, ⟨.polynomial 69, [425, 30, 0, 423, 36], ⟨areaIndex (3,1,8), true, (164061/1000000)⟩⟩, ⟨.polynomial 99, [1, 52, 64, 31, 37], ⟨areaIndex (3,8,9), true, (14803/100000)⟩⟩, ⟨.polynomial 112, [450, 53, 5, 32, 35], ⟨areaIndex (0,3,6), true, (49253/500000)⟩⟩, ⟨.polynomial 73, [440, 8, 436, 49, 375], ⟨areaIndex (2,5,6), true, (41577/200000)⟩⟩, ⟨.polynomial 73, [441, 9, 437, 50, 36], ⟨areaIndex (1,6,9), true, (187327/1000000)⟩⟩, ⟨.polynomial 24, [21, 419, 457, 13, 58], ⟨areaIndex (0,1,7), true, (148381/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,1,7), true, (148381/1000000)⟩, ⟨areaIndex (1,6,9), true, (187327/1000000)⟩, ⟨areaIndex (2,5,6), true, (41577/200000)⟩, ⟨areaIndex (0,3,6), true, (49253/500000)⟩, ⟨areaIndex (3,8,9), true, (14803/100000)⟩, ⟨areaIndex (3,1,8), true, (164061/1000000)⟩, ⟨areaIndex (3,5,8), true, (16437/125000)⟩, ⟨areaIndex (3,5,6), true, (404653/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 113, [25, 426, 72, 23, 34], ⟨areaIndex (7,8,9), true, (109993/1000000)⟩⟩, ⟨.polynomial 114, [25, 415, 427, 75, 32], ⟨areaIndex (4,7,9), true, (7733/62500)⟩⟩, ⟨.polynomial 74, [21, 84, 18, 426, 404], ⟨areaIndex (4,8,9), true, (82369/500000)⟩⟩, ⟨.polynomial 78, [72, 417, 429, 14, 43], ⟨areaIndex (5,7,9), true, (104507/1000000)⟩⟩, ⟨.polynomial 79, [17, 418, 430, 5, 44], ⟨areaIndex (1,7,9), true, (56369/500000)⟩⟩, ⟨.polynomial 103, [434, 22, 41, 70, 10, 89, 413], ⟨areaIndex (1,6,8), true, (147139/1000000)⟩⟩, ⟨.polynomial 80, [420, 473, 432, 90, 63, 464, 37], ⟨areaIndex (0,5,9), true, (365409/1000000)⟩⟩, ⟨.polynomial 27, [443, 17, 19, 10, 438, 468, 60], ⟨areaIndex (0,5,6), true, (165167/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,5,6), true, (165167/1000000)⟩, ⟨areaIndex (0,5,9), true, (365409/1000000)⟩, ⟨areaIndex (1,6,8), true, (147139/1000000)⟩, ⟨areaIndex (1,7,9), true, (56369/500000)⟩, ⟨areaIndex (5,7,9), true, (104507/1000000)⟩, ⟨areaIndex (4,8,9), true, (82369/500000)⟩, ⟨areaIndex (4,7,9), true, (7733/62500)⟩, ⟨areaIndex (7,8,9), true, (109993/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 81, [444, 8, 20, 35, 443, 466, 399], ⟨areaIndex (0,4,7), true, (243797/1000000)⟩⟩, ⟨.polynomial 82, [433, 81, 6, 467, 432, 34, 42], ⟨areaIndex (5,8,9), true, (2621/15625)⟩⟩, ⟨.polynomial 29, [445, 450, 432, 18, 34, 453, 42], ⟨areaIndex (2,4,6), true, (214159/1000000)⟩⟩, ⟨.polynomial 104, [30, 68, 8, 14, 29, 47, 411], ⟨areaIndex (3,4,6), true, (321821/1000000)⟩⟩, ⟨.polynomial 105, [473, 16, 466, 444, 31, 69, 419], ⟨areaIndex (4,6,8), true, (151007/500000)⟩⟩, ⟨.polynomial 34, [439, 73, 450, 448, 74, 435, 399], ⟨areaIndex (2,3,7), true, (31129/100000)⟩⟩, ⟨.polynomial 35, [428, 449, 440, 90, 71, 436, 400], ⟨areaIndex (3,6,7), true, (47469/200000)⟩⟩, ⟨.polynomial 106, [446, 476, 80, 3, 69, 61, 423], ⟨areaIndex (4,1,6), true, (288179/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (4,1,6), true, (288179/1000000)⟩, ⟨areaIndex (3,6,7), true, (47469/200000)⟩, ⟨areaIndex (2,3,7), true, (31129/100000)⟩, ⟨areaIndex (4,6,8), true, (151007/500000)⟩, ⟨areaIndex (3,4,6), true, (321821/1000000)⟩, ⟨areaIndex (2,4,6), true, (214159/1000000)⟩, ⟨areaIndex (5,8,9), true, (2621/15625)⟩, ⟨areaIndex (0,4,7), true, (243797/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 108, [37, 436, 452, 16, 483, 438, 48], ⟨areaIndex (0,4,5), true, (332561/1000000)⟩⟩, ⟨.polynomial 36, [453, 68, 29, 2, 452, 67, 408], ⟨areaIndex (4,6,7), true, (182047/1000000)⟩⟩, ⟨.polynomial 84, [454, 12, 30, 54, 449, 5, 71], ⟨areaIndex (5,6,8), true, (40361/100000)⟩⟩, ⟨.polynomial 37, [486, 433, 11, 445, 22, 15, 61], ⟨areaIndex (0,7,9), true, (19919/125000)⟩⟩, ⟨.polynomial 85, [23, 481, 8], ⟨areaIndex (0,3,4), true, (513327/1000000)⟩⟩, ⟨.polynomial 86, [488, 55, 479], ⟨areaIndex (3,5,7), true, (50737/200000)⟩⟩, ⟨.polynomial 87, [489, 429, 15], ⟨areaIndex (3,5,9), true, (68353/250000)⟩⟩, ⟨.polynomial 109, [57, 49, 8], ⟨areaIndex (0,3,6), false, (211853/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,3,6), false, (211853/1000000)⟩, ⟨areaIndex (3,5,9), true, (68353/250000)⟩, ⟨areaIndex (3,5,7), true, (50737/200000)⟩, ⟨areaIndex (0,3,4), true, (513327/1000000)⟩, ⟨areaIndex (0,7,9), true, (19919/125000)⟩, ⟨areaIndex (5,6,8), true, (40361/100000)⟩, ⟨areaIndex (4,6,7), true, (182047/1000000)⟩, ⟨areaIndex (0,4,5), true, (332561/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 109, [27, 50, 9], ⟨areaIndex (0,3,7), true, (111633/250000)⟩⟩, ⟨.polynomial 88, [0, 5, 451], ⟨areaIndex (0,3,9), true, (174721/250000)⟩⟩, ⟨.polynomial 40, [487, 480, 13], ⟨areaIndex (0,4,8), true, (244007/500000)⟩⟩, ⟨.polynomial 42, [485, 27, 447], ⟨areaIndex (0,5,1), true, (334381/1000000)⟩⟩, ⟨.polynomial 89, [20, 482, 9], ⟨areaIndex (0,5,8), true, (661777/1000000)⟩⟩, ⟨.polynomial 43, [39, 483, 23], ⟨areaIndex (0,1,8), true, (341059/1000000)⟩⟩, ⟨.polynomial 115, [55, 10, 29], ⟨areaIndex (0,8,9), true, (88557/125000)⟩⟩, ⟨.polynomial 44, [39, 474, 460], ⟨areaIndex (2,3,1), true, (342533/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,3,1), true, (342533/1000000)⟩, ⟨areaIndex (0,8,9), true, (88557/125000)⟩, ⟨areaIndex (0,1,8), true, (341059/1000000)⟩, ⟨areaIndex (0,5,8), true, (661777/1000000)⟩, ⟨areaIndex (0,5,1), true, (334381/1000000)⟩, ⟨areaIndex (0,4,8), true, (244007/500000)⟩, ⟨areaIndex (0,3,9), true, (174721/250000)⟩, ⟨areaIndex (0,3,7), true, (111633/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 45, [18, 469, 458], ⟨areaIndex (2,3,9), true, (49729/100000)⟩⟩, ⟨.polynomial 91, [22, 476, 17], ⟨areaIndex (2,4,1), true, (297669/500000)⟩⟩, ⟨.polynomial 92, [430, 48, 454], ⟨areaIndex (2,5,7), false, (24449/62500)⟩⟩, ⟨.polynomial 49, [395, 461, 30], ⟨areaIndex (3,1,9), true, (88267/200000)⟩⟩, ⟨.polynomial 50, [21, 462, 450], ⟨areaIndex (3,6,9), true, (84669/200000)⟩⟩, ⟨.polynomial 53, [19, 35, 451], ⟨areaIndex (4,6,9), true, (15951/40000)⟩⟩, ⟨.polynomial 93, [88, 34, 452], ⟨areaIndex (5,6,9), true, (78863/250000)⟩⟩, ⟨.polynomial 54, [11], ⟨areaIndex (0,3,1), true, (334381/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,3,1), true, (334381/1000000)⟩, ⟨areaIndex (5,6,9), true, (78863/250000)⟩, ⟨areaIndex (4,6,9), true, (15951/40000)⟩, ⟨areaIndex (3,6,9), true, (84669/200000)⟩, ⟨areaIndex (3,1,9), true, (88267/200000)⟩, ⟨areaIndex (2,5,7), false, (24449/62500)⟩, ⟨areaIndex (2,4,1), true, (297669/500000)⟩, ⟨areaIndex (2,3,9), true, (49729/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 55, [52], ⟨areaIndex (3,4,1), false, (681141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [453, 30, 502, 511, 13, 486, 53], ⟨areaIndex (5,1,6), true, (189813/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [454, 31, 503, 512, 42, 56, 464], ⟨areaIndex (1,6,7), true, (73581/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [452, 31, 504, 46, 501, 21, 78], ⟨areaIndex (5,6,7), true, (118339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [452, 51, 36, 47, 4, 16], ⟨areaIndex (0,1,6), true, (10251/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [453, 52, 37, 48, 19, 38], ⟨areaIndex (0,6,9), true, (176061/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [453, 9, 0, 49, 513, 23], ⟨areaIndex (3,5,6), true, (5107/12500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [454, 10, 1, 50, 30, 483, 470], ⟨areaIndex (4,5,6), true, (227977/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,5,6), true, (227977/1000000)⟩, ⟨areaIndex (3,5,6), true, (5107/12500)⟩, ⟨areaIndex (0,6,9), true, (176061/1000000)⟩, ⟨areaIndex (0,1,6), true, (10251/100000)⟩, ⟨areaIndex (5,6,7), true, (118339/1000000)⟩, ⟨areaIndex (1,6,7), true, (73581/500000)⟩, ⟨areaIndex (5,1,6), true, (189813/500000)⟩, ⟨areaIndex (3,4,1), false, (681141/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [455, 11, 2, 51, 21, 481, 45], ⟨areaIndex (4,6,8), true, (307499/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [456, 12, 3, 52, 20, 55, 39], ⟨areaIndex (5,6,8), true, (412167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [457, 476, 30, 25, 19, 54], ⟨areaIndex (7,8,9), true, (22023/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [453, 1, 505, 43, 459, 57], ⟨areaIndex (3,5,6), false, (581041/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [454, 2, 506, 44, 459, 29, 56], ⟨areaIndex (3,6,9), false, (515331/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [455, 3, 507, 45, 453, 43], ⟨areaIndex (6,8,9), false, (37347/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [450, 12, 497, 56, 450], ⟨areaIndex (2,5,6), false, (343253/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [449, 56, 494, 498, 23, 22], ⟨areaIndex (2,3,6), true, (31477/200000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,3,6), true, (31477/200000)⟩, ⟨areaIndex (2,5,6), false, (343253/1000000)⟩, ⟨areaIndex (6,8,9), false, (37347/62500)⟩, ⟨areaIndex (3,6,9), false, (515331/1000000)⟩, ⟨areaIndex (3,5,6), false, (581041/1000000)⟩, ⟨areaIndex (7,8,9), true, (22023/200000)⟩, ⟨areaIndex (5,6,8), true, (412167/1000000)⟩, ⟨areaIndex (4,6,8), true, (307499/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [450, 57, 495, 499, 505, 61, 60], ⟨areaIndex (3,6,8), true, (116629/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [446, 52, 483, 417, 493, 69, 480], ⟨areaIndex (4,5,7), true, (133023/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [5, 472, 484, 43, 34, 465], ⟨areaIndex (0,3,7), false, (557513/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,4, true⟩, [6, 473, 485, 44, 38, 520, 463], ⟨areaIndex (0,4,7), false, (418453/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [7, 474, 486, 45, 489, 449], ⟨areaIndex (3,1,7), false, (403069/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [8, 475, 487, 46, 8], ⟨areaIndex (3,6,7), false, (329331/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [9, 476, 488, 47, 494, 24], ⟨areaIndex (4,7,9), true, (3113/25000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,9, false⟩, [10, 477, 489, 48, 40, 24], ⟨areaIndex (5,7,9), true, (10627/100000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (5,7,9), true, (10627/100000)⟩, ⟨areaIndex (4,7,9), true, (3113/25000)⟩, ⟨areaIndex (3,6,7), false, (329331/1000000)⟩, ⟨areaIndex (3,1,7), false, (403069/1000000)⟩, ⟨areaIndex (0,4,7), false, (418453/1000000)⟩, ⟨areaIndex (0,3,7), false, (557513/1000000)⟩, ⟨areaIndex (4,5,7), true, (133023/1000000)⟩, ⟨areaIndex (3,6,8), true, (116629/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 1,9, true⟩, [11, 478, 490, 49, 28, 65], ⟨areaIndex (1,7,9), true, (28363/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [451, 0, 2, 487, 44, 25, 39], ⟨areaIndex (0,3,7), true, (2803/6250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [452, 1, 3, 488, 527, 21, 20], ⟨areaIndex (0,6,7), true, (55877/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [453, 2, 4, 489, 40, 37, 36], ⟨areaIndex (0,7,8), true, (112021/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [374, 25, 24, 488, 504, 503, 56], ⟨areaIndex (3,4,7), true, (263883/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [375, 26, 25, 489, 75, 74, 12], ⟨areaIndex (3,7,8), true, (132463/1000000)⟩⟩, ⟨.polynomial 94, [540, 3, 510], ⟨areaIndex (0,2,7), true, (148877/500000)⟩⟩, ⟨.polynomial 2, [5, 51, 497], ⟨areaIndex (0,3,9), true, (21901/31250)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,3,9), true, (21901/31250)⟩, ⟨areaIndex (0,2,7), true, (148877/500000)⟩, ⟨areaIndex (3,7,8), true, (132463/1000000)⟩, ⟨areaIndex (3,4,7), true, (263883/1000000)⟩, ⟨areaIndex (0,7,8), true, (112021/250000)⟩, ⟨areaIndex (0,6,7), true, (55877/500000)⟩, ⟨areaIndex (0,3,7), true, (2803/6250)⟩, ⟨areaIndex (1,7,9), true, (28363/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 56, [533, 526, 23], ⟨areaIndex (0,4,8), true, (493499/1000000)⟩⟩, ⟨.polynomial 57, [64, 53, 10], ⟨areaIndex (0,4,9), true, (527669/1000000)⟩⟩, ⟨.polynomial 96, [66, 528, 24], ⟨areaIndex (0,5,8), true, (335167/500000)⟩⟩, ⟨.polynomial 110, [7, 55, 24], ⟨areaIndex (0,8,9), true, (717551/1000000)⟩⟩, ⟨.polynomial 59, [20, 519, 505], ⟨areaIndex (2,3,1), true, (68677/200000)⟩⟩, ⟨.polynomial 62, [520, 517, 34], ⟨areaIndex (2,1,7), true, (166581/500000)⟩⟩, ⟨.polynomial 7, [438, 504, 13], ⟨areaIndex (3,1,9), true, (442049/1000000)⟩⟩, ⟨.polynomial 63, [21, 501, 499], ⟨areaIndex (4,5,1), true, (319023/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (4,5,1), true, (319023/1000000)⟩, ⟨areaIndex (3,1,9), true, (442049/1000000)⟩, ⟨areaIndex (2,1,7), true, (166581/500000)⟩, ⟨areaIndex (2,3,1), true, (68677/200000)⟩, ⟨areaIndex (0,8,9), true, (717551/1000000)⟩, ⟨areaIndex (0,5,8), true, (335167/500000)⟩, ⟨areaIndex (0,4,9), true, (527669/1000000)⟩, ⟨areaIndex (0,4,8), true, (493499/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 65, [36, 16, 494], ⟨areaIndex (5,6,9), true, (317609/1000000)⟩⟩, ⟨.polynomial 111, [84, 74, 9, 73, 489], ⟨areaIndex (0,6,9), true, (35287/200000)⟩⟩, ⟨.polynomial 66, [5, 521, 49, 525, 476], ⟨areaIndex (2,3,6), true, (19693/125000)⟩⟩, ⟨.polynomial 68, [519, 88, 516, 514, 42], ⟨areaIndex (3,5,8), true, (132083/1000000)⟩⟩, ⟨.polynomial 69, [515, 27, 0, 513, 32], ⟨areaIndex (3,1,8), true, (6631/40000)⟩⟩, ⟨.polynomial 99, [1, 48, 62, 28, 33], ⟨areaIndex (3,8,9), true, (30223/200000)⟩⟩, ⟨.polynomial 112, [540, 49, 4, 29, 32], ⟨areaIndex (0,3,6), true, (100323/1000000)⟩⟩, ⟨.polynomial 73, [530, 6, 526, 45, 465], ⟨areaIndex (2,5,6), true, (52249/250000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,5,6), true, (52249/250000)⟩, ⟨areaIndex (0,3,6), true, (100323/1000000)⟩, ⟨areaIndex (3,8,9), true, (30223/200000)⟩, ⟨areaIndex (3,1,8), true, (6631/40000)⟩, ⟨areaIndex (3,5,8), true, (132083/1000000)⟩, ⟨areaIndex (2,3,6), true, (19693/125000)⟩, ⟨areaIndex (0,6,9), true, (35287/200000)⟩, ⟨areaIndex (5,6,9), true, (317609/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 73, [531, 7, 527, 46, 33], ⟨areaIndex (1,6,9), true, (94453/500000)⟩⟩, ⟨.polynomial 24, [18, 509, 547, 11, 54], ⟨areaIndex (0,1,7), true, (149993/1000000)⟩⟩, ⟨.polynomial 113, [22, 516, 70, 20, 31], ⟨areaIndex (7,8,9), true, (112607/1000000)⟩⟩, ⟨.polynomial 74, [18, 81, 15, 515, 493], ⟨areaIndex (4,8,9), true, (171151/1000000)⟩⟩, ⟨.polynomial 78, [69, 506, 518, 11, 39], ⟨areaIndex (5,7,9), true, (106659/1000000)⟩⟩, ⟨.polynomial 79, [14, 507, 519, 4, 40], ⟨areaIndex (1,7,9), true, (56933/500000)⟩⟩, ⟨.polynomial 103, [523, 19, 37, 66, 9, 86, 502], ⟨areaIndex (1,6,8), true, (7483/50000)⟩⟩, ⟨.polynomial 80, [509, 562, 521, 87, 58, 553, 33], ⟨areaIndex (0,5,9), true, (36967/100000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,5,9), true, (36967/100000)⟩, ⟨areaIndex (1,6,8), true, (7483/50000)⟩, ⟨areaIndex (1,7,9), true, (56933/500000)⟩, ⟨areaIndex (5,7,9), true, (106659/1000000)⟩, ⟨areaIndex (4,8,9), true, (171151/1000000)⟩, ⟨areaIndex (7,8,9), true, (112607/1000000)⟩, ⟨areaIndex (0,1,7), true, (149993/1000000)⟩, ⟨areaIndex (1,6,9), true, (94453/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 27, [532, 51, 16, 9, 527, 557, 55], ⟨areaIndex (0,5,6), true, (166427/1000000)⟩⟩, ⟨.polynomial 81, [533, 7, 17, 31, 532, 555, 488], ⟨areaIndex (0,4,7), true, (123113/500000)⟩⟩, ⟨.polynomial 82, [522, 78, 6, 556, 521, 30, 38], ⟨areaIndex (5,8,9), true, (86519/500000)⟩⟩, ⟨.polynomial 29, [534, 539, 521, 16, 30, 542, 38], ⟨areaIndex (2,4,6), true, (21561/100000)⟩⟩, ⟨.polynomial 104, [27, 63, 8, 13, 26, 43, 500], ⟨areaIndex (3,4,6), true, (164629/500000)⟩⟩, ⟨.polynomial 105, [562, 15, 555, 533, 28, 64, 508], ⟨areaIndex (4,6,8), true, (307739/1000000)⟩⟩, ⟨.polynomial 34, [528, 68, 539, 537, 69, 524, 488], ⟨areaIndex (2,3,7), true, (62871/200000)⟩⟩, ⟨.polynomial 35, [517, 538, 529, 87, 66, 525, 489], ⟨areaIndex (3,6,7), true, (239743/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,6,7), true, (239743/1000000)⟩, ⟨areaIndex (2,3,7), true, (62871/200000)⟩, ⟨areaIndex (4,6,8), true, (307739/1000000)⟩, ⟨areaIndex (3,4,6), true, (164629/500000)⟩, ⟨areaIndex (2,4,6), true, (21561/100000)⟩, ⟨areaIndex (5,8,9), true, (86519/500000)⟩, ⟨areaIndex (0,4,7), true, (123113/500000)⟩, ⟨areaIndex (0,5,6), true, (166427/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 106, [535, 565, 76, 3, 64, 56, 512], ⟨areaIndex (4,1,6), true, (147277/500000)⟩⟩, ⟨.polynomial 108, [84, 525, 541, 15, 572, 527, 44], ⟨areaIndex (0,4,5), true, (168381/500000)⟩⟩, ⟨.polynomial 116, [85, 13, 542, 86, 0, 532, 514], ⟨areaIndex (4,7,9), true, (62997/500000)⟩⟩, ⟨.polynomial 37, [574, 521, 10, 533, 20, 14, 55], ⟨areaIndex (0,7,9), true, (32077/200000)⟩⟩, ⟨.polynomial 85, [21, 569, 7], ⟨areaIndex (0,3,4), true, (522581/1000000)⟩⟩, ⟨.polynomial 86, [576, 50, 567], ⟨areaIndex (3,5,7), true, (256051/1000000)⟩⟩, ⟨.polynomial 87, [577, 517, 14], ⟨areaIndex (3,5,9), true, (277673/1000000)⟩⟩, ⟨.polynomial 109, [52, 44, 7], ⟨areaIndex (0,3,6), false, (3219/15625)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,3,6), false, (3219/15625)⟩, ⟨areaIndex (3,5,9), true, (277673/1000000)⟩, ⟨areaIndex (3,5,7), true, (256051/1000000)⟩, ⟨areaIndex (0,3,4), true, (522581/1000000)⟩, ⟨areaIndex (0,7,9), true, (32077/200000)⟩, ⟨areaIndex (4,7,9), true, (62997/500000)⟩, ⟨areaIndex (0,4,5), true, (168381/500000)⟩, ⟨areaIndex (4,1,6), true, (147277/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 109, [25, 45, 8], ⟨areaIndex (0,3,7), true, (22591/50000)⟩⟩, ⟨.polynomial 88, [0, 5, 539], ⟨areaIndex (0,3,9), true, (141041/200000)⟩⟩, ⟨.polynomial 40, [575, 568, 12], ⟨areaIndex (0,4,8), true, (493739/1000000)⟩⟩, ⟨.polynomial 42, [573, 25, 535], ⟨areaIndex (0,5,1), true, (335993/1000000)⟩⟩, ⟨.polynomial 89, [19, 570, 66], ⟨areaIndex (0,5,8), true, (335797/500000)⟩⟩, ⟨.polynomial 43, [72, 571, 22], ⟨areaIndex (0,1,8), true, (34517/100000)⟩⟩, ⟨.polynomial 115, [50, 10, 27], ⟨areaIndex (0,8,9), true, (180269/250000)⟩⟩, ⟨.polynomial 44, [36, 562, 548], ⟨areaIndex (2,3,1), true, (42943/125000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (2,3,1), true, (42943/125000)⟩, ⟨areaIndex (0,8,9), true, (180269/250000)⟩, ⟨areaIndex (0,1,8), true, (34517/100000)⟩, ⟨areaIndex (0,5,8), true, (335797/500000)⟩, ⟨areaIndex (0,5,1), true, (335993/1000000)⟩, ⟨areaIndex (0,4,8), true, (493739/1000000)⟩, ⟨areaIndex (0,3,9), true, (141041/200000)⟩, ⟨areaIndex (0,3,7), true, (22591/50000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 45, [17, 557, 546], ⟨areaIndex (2,3,9), true, (100071/200000)⟩⟩, ⟨.polynomial 91, [21, 564, 16], ⟨areaIndex (2,4,1), true, (150791/250000)⟩⟩, ⟨.polynomial 92, [518, 44, 542], ⟨areaIndex (2,5,7), false, (389717/1000000)⟩⟩, ⟨.polynomial 48, [566, 562, 34], ⟨areaIndex (2,1,9), true, (187453/500000)⟩⟩, ⟨.polynomial 49, [484, 550, 30], ⟨areaIndex (3,1,9), true, (442463/1000000)⟩⟩, ⟨.polynomial 50, [21, 551, 539], ⟨areaIndex (3,6,9), true, (425743/1000000)⟩⟩, ⟨.polynomial 93, [82, 33, 540], ⟨areaIndex (5,6,9), true, (158999/500000)⟩⟩, ⟨.polynomial 54, [11], ⟨areaIndex (0,3,1), true, (335993/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,3,1), true, (335993/1000000)⟩, ⟨areaIndex (5,6,9), true, (158999/500000)⟩, ⟨areaIndex (3,6,9), true, (425743/1000000)⟩, ⟨areaIndex (3,1,9), true, (442463/1000000)⟩, ⟨areaIndex (2,1,9), true, (187453/500000)⟩, ⟨areaIndex (2,5,7), false, (389717/1000000)⟩, ⟨areaIndex (2,4,1), true, (150791/250000)⟩, ⟨areaIndex (2,3,9), true, (100071/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 55, [48], ⟨areaIndex (3,4,1), false, (680977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [541, 29, 590, 599, 13, 574, 49], ⟨areaIndex (5,1,6), true, (190149/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [542, 30, 591, 600, 40, 52, 552], ⟨areaIndex (1,6,7), true, (7403/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [540, 30, 592, 44, 589, 21, 73], ⟨areaIndex (5,6,7), true, (59377/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [540, 85, 35, 45, 4, 16], ⟨areaIndex (0,1,6), true, (52103/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [541, 86, 36, 46, 19, 37], ⟨areaIndex (0,6,9), true, (179577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [541, 8, 0, 47, 601, 23], ⟨areaIndex (3,5,6), true, (25739/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [542, 9, 1, 48, 29, 571, 558], ⟨areaIndex (4,5,6), true, (14443/62500)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (4,5,6), true, (14443/62500)⟩, ⟨areaIndex (3,5,6), true, (25739/62500)⟩, ⟨areaIndex (0,6,9), true, (179577/1000000)⟩, ⟨areaIndex (0,1,6), true, (52103/500000)⟩, ⟨areaIndex (5,6,7), true, (59377/500000)⟩, ⟨areaIndex (1,6,7), true, (7403/50000)⟩, ⟨areaIndex (5,1,6), true, (190149/500000)⟩, ⟨areaIndex (3,4,1), false, (680977/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [543, 10, 2, 49, 21, 569, 44], ⟨areaIndex (4,6,8), true, (312617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [544, 11, 3, 50, 20, 53, 38], ⟨areaIndex (5,6,8), true, (419817/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [540, 0, 592, 41, 546, 54], ⟨areaIndex (3,5,6), false, (579499/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [541, 1, 593, 42, 546, 28, 53], ⟨areaIndex (3,6,9), false, (64113/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [542, 2, 594, 43, 540, 41], ⟨areaIndex (6,8,9), false, (37233/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [537, 11, 584, 53, 537], ⟨areaIndex (2,5,6), false, (342581/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [536, 53, 581, 585, 22, 21], ⟨areaIndex (2,3,6), true, (39537/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [537, 54, 582, 586, 592, 58, 57], ⟨areaIndex (3,6,8), true, (117529/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,6,8), true, (117529/1000000)⟩, ⟨areaIndex (2,3,6), true, (39537/250000)⟩, ⟨areaIndex (2,5,6), false, (342581/1000000)⟩, ⟨areaIndex (6,8,9), false, (37233/62500)⟩, ⟨areaIndex (3,6,9), false, (64113/125000)⟩, ⟨areaIndex (3,5,6), false, (579499/1000000)⟩, ⟨areaIndex (5,6,8), true, (419817/1000000)⟩, ⟨areaIndex (4,6,8), true, (312617/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [533, 50, 570, 504, 580, 64, 567], ⟨areaIndex (4,5,7), true, (133127/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [5, 559, 571, 41, 33, 552], ⟨areaIndex (0,3,7), false, (34703/62500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [6, 560, 572, 42, 32, 12], ⟨areaIndex (0,7,9), true, (160429/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [7, 561, 573, 43, 576, 536], ⟨areaIndex (3,1,7), false, (401867/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [8, 562, 574, 44, 8], ⟨areaIndex (3,6,7), false, (40863/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,9, false⟩, [9, 563, 575, 45, 38, 22], ⟨areaIndex (5,7,9), true, (108007/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,9, true⟩, [10, 564, 576, 46, 25, 61], ⟨areaIndex (1,7,9), true, (1431/12500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [537, 0, 44, 573, 42, 23, 37], ⟨areaIndex (0,3,7), true, (453243/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,3,7), true, (453243/1000000)⟩, ⟨areaIndex (1,7,9), true, (1431/12500)⟩, ⟨areaIndex (5,7,9), true, (108007/1000000)⟩, ⟨areaIndex (3,6,7), false, (40863/125000)⟩, ⟨areaIndex (3,1,7), false, (401867/1000000)⟩, ⟨areaIndex (0,7,9), true, (160429/1000000)⟩, ⟨areaIndex (0,3,7), false, (34703/62500)⟩, ⟨areaIndex (4,5,7), true, (133127/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [538, 1, 45, 574, 613, 19, 18], ⟨areaIndex (0,6,7), true, (56461/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [539, 2, 46, 575, 38, 35, 34], ⟨areaIndex (0,7,8), true, (56821/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [460, 23, 22, 574, 590, 589, 53], ⟨areaIndex (3,4,7), true, (132801/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [461, 24, 23, 575, 71, 70, 11], ⟨areaIndex (3,7,8), true, (33383/250000)⟩⟩, ⟨.polynomial 94, [626, 3, 596], ⟨areaIndex (0,2,7), true, (149461/500000)⟩⟩, ⟨.polynomial 2, [5, 10, 583], ⟨areaIndex (0,3,9), true, (44167/62500)⟩⟩, ⟨.polynomial 56, [619, 612, 21], ⟨areaIndex (0,4,8), true, (498617/1000000)⟩⟩, ⟨.polynomial 57, [61, 12, 52], ⟨areaIndex (0,4,9), true, (532649/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,4,9), true, (532649/1000000)⟩, ⟨areaIndex (0,4,8), true, (498617/1000000)⟩, ⟨areaIndex (0,3,9), true, (44167/62500)⟩, ⟨areaIndex (0,2,7), true, (149461/500000)⟩, ⟨areaIndex (3,7,8), true, (33383/250000)⟩, ⟨areaIndex (3,4,7), true, (132801/500000)⟩, ⟨areaIndex (0,7,8), true, (56821/125000)⟩, ⟨areaIndex (0,6,7), true, (56461/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 96, [63, 614, 22], ⟨areaIndex (0,5,8), true, (169811/250000)⟩⟩, ⟨.polynomial 110, [7, 14, 70], ⟨areaIndex (0,8,9), true, (181901/250000)⟩⟩, ⟨.polynomial 59, [19, 605, 591], ⟨areaIndex (2,3,1), true, (86037/250000)⟩⟩, ⟨.polynomial 62, [606, 603, 32], ⟨areaIndex (2,1,7), true, (16703/50000)⟩⟩, ⟨.polynomial 7, [524, 590, 13], ⟨areaIndex (3,1,9), true, (443077/1000000)⟩⟩, ⟨.polynomial 63, [20, 587, 585], ⟨areaIndex (4,5,1), true, (319127/1000000)⟩⟩, ⟨.polynomial 65, [34, 16, 580], ⟨areaIndex (5,6,9), true, (319761/1000000)⟩⟩, ⟨.polynomial 111, [80, 71, 9, 70, 575], ⟨areaIndex (0,6,9), true, (179861/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,6,9), true, (179861/1000000)⟩, ⟨areaIndex (5,6,9), true, (319761/1000000)⟩, ⟨areaIndex (4,5,1), true, (319127/1000000)⟩, ⟨areaIndex (3,1,9), true, (443077/1000000)⟩, ⟨areaIndex (2,1,7), true, (16703/50000)⟩, ⟨areaIndex (2,3,1), true, (86037/250000)⟩, ⟨areaIndex (0,8,9), true, (181901/250000)⟩, ⟨areaIndex (0,5,8), true, (169811/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 66, [5, 607, 47, 611, 562], ⟨areaIndex (2,3,6), true, (79131/500000)⟩⟩, ⟨.polynomial 68, [605, 84, 602, 600, 40], ⟨areaIndex (3,5,8), true, (132467/1000000)⟩⟩, ⟨.polynomial 69, [601, 26, 0, 599, 31], ⟨areaIndex (3,1,8), true, (167397/1000000)⟩⟩, ⟨.polynomial 99, [1, 45, 60, 27, 32], ⟨areaIndex (3,8,9), true, (30727/200000)⟩⟩, ⟨.polynomial 117, [9, 594, 8, 607, 569], ⟨areaIndex (3,1,7), true, (117799/500000)⟩⟩, ⟨.polynomial 112, [627, 47, 5, 29, 32], ⟨areaIndex (0,3,6), true, (101947/1000000)⟩⟩, ⟨.polynomial 73, [617, 7, 613, 44, 552], ⟨areaIndex (2,5,6), true, (209843/1000000)⟩⟩, ⟨.polynomial 73, [618, 8, 614, 45, 33], ⟨areaIndex (1,6,9), true, (47511/250000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (1,6,9), true, (47511/250000)⟩, ⟨areaIndex (2,5,6), true, (209843/1000000)⟩, ⟨areaIndex (0,3,6), true, (101947/1000000)⟩, ⟨areaIndex (3,1,7), true, (117799/500000)⟩, ⟨areaIndex (3,8,9), true, (30727/200000)⟩, ⟨areaIndex (3,1,8), true, (167397/1000000)⟩, ⟨areaIndex (3,5,8), true, (132467/1000000)⟩, ⟨areaIndex (2,3,6), true, (79131/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 24, [19, 596, 634, 12, 53], ⟨areaIndex (0,1,7), true, (151051/1000000)⟩⟩, ⟨.polynomial 118, [25, 591, 24, 603, 28], ⟨areaIndex (0,7,9), true, (80533/500000)⟩⟩, ⟨.polynomial 113, [24, 604, 0, 22, 32], ⟨areaIndex (7,8,9), true, (114871/1000000)⟩⟩, ⟨.polynomial 74, [20, 80, 17, 603, 581], ⟨areaIndex (4,8,9), true, (88113/500000)⟩⟩, ⟨.polynomial 78, [69, 594, 606, 13, 40], ⟨areaIndex (5,7,9), true, (108327/1000000)⟩⟩, ⟨.polynomial 79, [16, 595, 607, 5, 41], ⟨areaIndex (1,7,9), true, (114797/1000000)⟩⟩, ⟨.polynomial 119, [625, 86, 621, 66, 58, 85, 593], ⟨areaIndex (1,6,9), true, (95373/500000)⟩⟩, ⟨.polynomial 103, [612, 22, 39, 67, 12, 86, 591], ⟨areaIndex (1,6,8), true, (607/4000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (1,6,8), true, (607/4000)⟩, ⟨areaIndex (1,6,9), true, (95373/500000)⟩, ⟨areaIndex (1,7,9), true, (114797/1000000)⟩, ⟨areaIndex (5,7,9), true, (108327/1000000)⟩, ⟨areaIndex (4,8,9), true, (88113/500000)⟩, ⟨areaIndex (7,8,9), true, (114871/1000000)⟩, ⟨areaIndex (0,7,9), true, (80533/500000)⟩, ⟨areaIndex (0,1,7), true, (151051/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 80, [598, 651, 610, 87, 58, 642, 35], ⟨areaIndex (0,5,9), true, (23341/62500)⟩⟩, ⟨.polynomial 27, [621, 52, 19, 11, 616, 646, 56], ⟨areaIndex (0,5,6), true, (20949/125000)⟩⟩, ⟨.polynomial 81, [622, 9, 20, 34, 621, 644, 577], ⟨areaIndex (0,4,7), true, (12411/50000)⟩⟩, ⟨.polynomial 29, [622, 627, 609, 18, 32, 630, 39], ⟨areaIndex (2,4,6), true, (216819/1000000)⟩⟩, ⟨.polynomial 104, [29, 62, 8, 14, 28, 44, 588], ⟨areaIndex (3,4,6), true, (335231/1000000)⟩⟩, ⟨.polynomial 34, [615, 67, 626, 624, 68, 611, 575], ⟨areaIndex (2,3,7), true, (316487/1000000)⟩⟩, ⟨.polynomial 35, [604, 625, 616, 85, 64, 612, 576], ⟨areaIndex (3,6,7), true, (241461/1000000)⟩⟩, ⟨.polynomial 106, [622, 652, 75, 2, 63, 55, 599], ⟨areaIndex (4,1,6), true, (299147/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (4,1,6), true, (299147/1000000)⟩, ⟨areaIndex (3,6,7), true, (241461/1000000)⟩, ⟨areaIndex (2,3,7), true, (316487/1000000)⟩, ⟨areaIndex (3,4,6), true, (335231/1000000)⟩, ⟨areaIndex (2,4,6), true, (216819/1000000)⟩, ⟨areaIndex (0,4,7), true, (12411/50000)⟩, ⟨areaIndex (0,5,6), true, (20949/125000)⟩, ⟨areaIndex (0,5,9), true, (23341/62500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 108, [83, 612, 628, 15, 659, 614, 44], ⟨areaIndex (0,4,5), true, (340279/1000000)⟩⟩, ⟨.polynomial 116, [84, 12, 629, 15, 0, 619, 601], ⟨areaIndex (4,7,9), true, (25763/200000)⟩⟩, ⟨.polynomial 37, [661, 608, 8, 620, 20, 13, 55], ⟨areaIndex (0,7,9), true, (161591/1000000)⟩⟩, ⟨.polynomial 85, [21, 656, 6], ⟨areaIndex (0,3,4), true, (265089/500000)⟩⟩, ⟨.polynomial 86, [663, 50, 654], ⟨areaIndex (3,5,7), true, (64579/250000)⟩⟩, ⟨.polynomial 87, [664, 604, 12], ⟨areaIndex (3,5,9), true, (281459/1000000)⟩⟩, ⟨.polynomial 109, [52, 45, 7], ⟨areaIndex (0,3,6), false, (40173/200000)⟩⟩, ⟨.polynomial 109, [25, 46, 8], ⟨areaIndex (0,3,7), true, (45633/100000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,3,7), true, (45633/100000)⟩, ⟨areaIndex (0,3,6), false, (40173/200000)⟩, ⟨areaIndex (3,5,9), true, (281459/1000000)⟩, ⟨areaIndex (3,5,7), true, (64579/250000)⟩, ⟨areaIndex (0,3,4), true, (265089/500000)⟩, ⟨areaIndex (0,7,9), true, (161591/1000000)⟩, ⟨areaIndex (4,7,9), true, (25763/200000)⟩, ⟨areaIndex (0,4,5), true, (340279/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 88, [0, 5, 626], ⟨areaIndex (0,3,9), true, (710921/1000000)⟩⟩, ⟨.polynomial 42, [659, 24, 621], ⟨areaIndex (0,5,1), true, (337051/1000000)⟩⟩, ⟨.polynomial 89, [16, 656, 64], ⟨areaIndex (0,5,8), true, (680409/1000000)⟩⟩, ⟨.polynomial 120, [0, 18, 603], ⟨areaIndex (5,8,9), true, (180289/1000000)⟩⟩, ⟨.polynomial 43, [71, 658, 20], ⟨areaIndex (0,1,8), true, (87239/250000)⟩⟩, ⟨.polynomial 115, [51, 10, 26], ⟨areaIndex (0,8,9), true, (73103/100000)⟩⟩, ⟨.polynomial 44, [37, 649, 635], ⟨areaIndex (2,3,1), true, (172131/500000)⟩⟩, ⟨.polynomial 45, [17, 644, 633], ⟨areaIndex (2,3,9), true, (502487/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,3,9), true, (502487/1000000)⟩, ⟨areaIndex (2,3,1), true, (172131/500000)⟩, ⟨areaIndex (0,8,9), true, (73103/100000)⟩, ⟨areaIndex (0,1,8), true, (87239/250000)⟩, ⟨areaIndex (5,8,9), true, (180289/1000000)⟩, ⟨areaIndex (0,5,8), true, (680409/1000000)⟩, ⟨areaIndex (0,5,1), true, (337051/1000000)⟩, ⟨areaIndex (0,3,9), true, (710921/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 91, [20, 651, 16], ⟨areaIndex (2,4,1), true, (304483/500000)⟩⟩, ⟨.polynomial 92, [605, 45, 629], ⟨areaIndex (2,5,7), false, (388819/1000000)⟩⟩, ⟨.polynomial 48, [653, 649, 27], ⟨areaIndex (2,1,9), true, (188373/500000)⟩⟩, ⟨.polynomial 49, [38, 637, 29], ⟨areaIndex (3,1,9), true, (88679/200000)⟩⟩, ⟨.polynomial 50, [21, 638, 626], ⟨areaIndex (3,6,9), true, (427461/1000000)⟩⟩, ⟨.polynomial 93, [81, 32, 627], ⟨areaIndex (5,6,9), true, (320081/1000000)⟩⟩, ⟨.polynomial 54, [12], ⟨areaIndex (0,3,1), true, (337051/1000000)⟩⟩, ⟨.polynomial 55, [49], ⟨areaIndex (3,4,1), false, (680873/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (3,4,1), false, (680873/1000000)⟩, ⟨areaIndex (0,3,1), true, (337051/1000000)⟩, ⟨areaIndex (5,6,9), true, (320081/1000000)⟩, ⟨areaIndex (3,6,9), true, (427461/1000000)⟩, ⟨areaIndex (3,1,9), true, (88679/200000)⟩, ⟨areaIndex (2,1,9), true, (188373/500000)⟩, ⟨areaIndex (2,5,7), false, (388819/1000000)⟩, ⟨areaIndex (2,4,1), true, (304483/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [628, 28, 677, 686, 14, 661, 50], ⟨areaIndex (5,1,6), true, (380749/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [629, 29, 678, 687, 40, 53, 639], ⟨areaIndex (1,6,7), true, (148667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [627, 29, 679, 44, 676, 21, 73], ⟨areaIndex (5,6,7), true, (59569/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [627, 84, 33, 45, 4, 17], ⟨areaIndex (0,1,6), true, (105627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [628, 85, 34, 46, 19, 35], ⟨areaIndex (0,6,9), true, (182793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [628, 8, 0, 47, 688, 23], ⟨areaIndex (3,5,6), true, (414377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [629, 9, 1, 48, 29, 658, 645], ⟨areaIndex (4,5,6), true, (233639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [630, 10, 2, 49, 64, 656, 43], ⟨areaIndex (4,6,8), true, (316823/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (4,6,8), true, (316823/1000000)⟩, ⟨areaIndex (4,5,6), true, (233639/1000000)⟩, ⟨areaIndex (3,5,6), true, (414377/1000000)⟩, ⟨areaIndex (0,6,9), true, (182793/1000000)⟩, ⟨areaIndex (0,1,6), true, (105627/1000000)⟩, ⟨areaIndex (5,6,7), true, (59569/500000)⟩, ⟨areaIndex (1,6,7), true, (148667/1000000)⟩, ⟨areaIndex (5,1,6), true, (380749/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [631, 11, 3, 50, 21, 54, 20], ⟨areaIndex (5,6,8), true, (2667/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [627, 0, 679, 39, 633, 55], ⟨areaIndex (3,5,6), false, (578103/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [628, 1, 680, 40, 633, 28, 54], ⟨areaIndex (3,6,9), false, (127683/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [629, 2, 681, 41, 627, 23], ⟨areaIndex (6,8,9), false, (593791/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,5, true⟩, [624, 11, 671, 53, 624], ⟨areaIndex (2,5,6), false, (34213/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [623, 46, 668, 672, 22, 21], ⟨areaIndex (2,3,6), true, (79341/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [624, 47, 669, 673, 679, 59, 58], ⟨areaIndex (3,6,8), true, (23661/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [620, 49, 657, 58, 667, 65, 654], ⟨areaIndex (4,5,7), true, (16651/125000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (4,5,7), true, (16651/125000)⟩, ⟨areaIndex (3,6,8), true, (23661/200000)⟩, ⟨areaIndex (2,3,6), true, (79341/500000)⟩, ⟨areaIndex (2,5,6), false, (34213/100000)⟩, ⟨areaIndex (6,8,9), false, (593791/1000000)⟩, ⟨areaIndex (3,6,9), false, (127683/250000)⟩, ⟨areaIndex (3,5,6), false, (578103/1000000)⟩, ⟨areaIndex (5,6,8), true, (2667/6250)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [5, 646, 658, 41, 33, 639], ⟨areaIndex (0,3,7), false, (8644/15625)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [6, 647, 659, 42, 32, 12], ⟨areaIndex (0,7,9), true, (162737/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [7, 648, 660, 43, 663, 623], ⟨areaIndex (3,1,7), false, (200391/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [8, 649, 661, 44, 8], ⟨areaIndex (3,6,7), false, (81183/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,9, false⟩, [9, 650, 662, 45, 38, 22], ⟨areaIndex (5,7,9), true, (21907/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,8, true⟩, [10, 651, 663, 46, 66, 53, 621], ⟨areaIndex (1,7,8), false, (14463/40000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,9, true⟩, [11, 652, 664, 47, 26, 55], ⟨areaIndex (1,7,9), true, (115471/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [625, 0, 45, 661, 700, 19, 18], ⟨areaIndex (0,6,7), true, (114003/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (0,6,7), true, (114003/1000000)⟩, ⟨areaIndex (1,7,9), true, (115471/1000000)⟩, ⟨areaIndex (1,7,8), false, (14463/40000)⟩, ⟨areaIndex (5,7,9), true, (21907/200000)⟩, ⟨areaIndex (3,6,7), false, (81183/250000)⟩, ⟨areaIndex (3,1,7), false, (200391/500000)⟩, ⟨areaIndex (0,7,9), true, (162737/1000000)⟩, ⟨areaIndex (0,3,7), false, (8644/15625)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [626, 1, 46, 662, 81, 35, 34], ⟨areaIndex (0,7,8), true, (460137/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [547, 23, 22, 661, 677, 676, 52], ⟨areaIndex (3,4,7), true, (13351/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [548, 24, 23, 662, 72, 71, 11], ⟨areaIndex (3,7,8), true, (2689/20000)⟩⟩, ⟨.polynomial 94, [713, 3, 683], ⟨areaIndex (0,2,7), true, (300003/1000000)⟩⟩, ⟨.polynomial 95, [70, 4, 53], ⟨areaIndex (0,3,7), true, (457411/1000000)⟩⟩, ⟨.polynomial 2, [0, 11, 671], ⟨areaIndex (0,3,9), true, (178287/250000)⟩⟩, ⟨.polynomial 56, [707, 700, 22], ⟨areaIndex (0,4,8), true, (502823/1000000)⟩⟩, ⟨.polynomial 57, [60, 13, 53], ⟨areaIndex (0,4,9), true, (134943/250000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (0,4,9), true, (134943/250000)⟩, ⟨areaIndex (0,4,8), true, (502823/1000000)⟩, ⟨areaIndex (0,3,9), true, (178287/250000)⟩, ⟨areaIndex (0,3,7), true, (457411/1000000)⟩, ⟨areaIndex (0,2,7), true, (300003/1000000)⟩, ⟨areaIndex (3,7,8), true, (2689/20000)⟩, ⟨areaIndex (3,4,7), true, (13351/50000)⟩, ⟨areaIndex (0,7,8), true, (460137/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 96, [62, 702, 23], ⟨areaIndex (0,5,8), true, (42957/62500)⟩⟩, ⟨.polynomial 110, [8, 15, 70], ⟨areaIndex (0,8,9), true, (147549/200000)⟩⟩, ⟨.polynomial 59, [20, 693, 679], ⟨areaIndex (2,3,1), true, (172341/500000)⟩⟩, ⟨.polynomial 62, [694, 691, 33], ⟨areaIndex (2,1,7), true, (334667/1000000)⟩⟩, ⟨.polynomial 7, [79, 678, 13], ⟨areaIndex (3,1,9), true, (444069/1000000)⟩⟩, ⟨.polynomial 63, [21, 675, 673], ⟨areaIndex (4,5,1), true, (39901/125000)⟩⟩, ⟨.polynomial 65, [35, 17, 668], ⟨areaIndex (5,6,9), true, (321673/1000000)⟩⟩, ⟨.polynomial 111, [81, 70, 9, 69, 663], ⟨areaIndex (0,6,9), true, (183227/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,6,9), true, (183227/1000000)⟩, ⟨areaIndex (5,6,9), true, (321673/1000000)⟩, ⟨areaIndex (4,5,1), true, (39901/125000)⟩, ⟨areaIndex (3,1,9), true, (444069/1000000)⟩, ⟨areaIndex (2,1,7), true, (334667/1000000)⟩, ⟨areaIndex (2,3,1), true, (172341/500000)⟩, ⟨areaIndex (0,8,9), true, (147549/200000)⟩, ⟨areaIndex (0,5,8), true, (42957/62500)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 66, [5, 695, 48, 699, 650], ⟨areaIndex (2,3,6), true, (158761/1000000)⟩⟩, ⟨.polynomial 68, [693, 86, 690, 688, 41], ⟨areaIndex (3,5,8), true, (132821/1000000)⟩⟩, ⟨.polynomial 69, [689, 27, 0, 687, 32], ⟨areaIndex (3,1,8), true, (6753/40000)⟩⟩, ⟨.polynomial 99, [1, 46, 61, 28, 33], ⟨areaIndex (3,8,9), true, (155809/1000000)⟩⟩, ⟨.polynomial 117, [9, 682, 8, 695, 657], ⟨areaIndex (3,1,7), true, (14751/62500)⟩⟩, ⟨.polynomial 112, [715, 48, 5, 30, 33], ⟨areaIndex (0,3,6), true, (51727/500000)⟩⟩, ⟨.polynomial 73, [705, 7, 701, 45, 33], ⟨areaIndex (1,6,9), true, (23867/125000)⟩⟩, ⟨.polynomial 24, [19, 683, 721, 11, 53], ⟨areaIndex (0,1,7), true, (37951/250000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,1,7), true, (37951/250000)⟩, ⟨areaIndex (1,6,9), true, (23867/125000)⟩, ⟨areaIndex (0,3,6), true, (51727/500000)⟩, ⟨areaIndex (3,1,7), true, (14751/62500)⟩, ⟨areaIndex (3,8,9), true, (155809/1000000)⟩, ⟨areaIndex (3,1,8), true, (6753/40000)⟩, ⟨areaIndex (3,5,8), true, (132821/1000000)⟩, ⟨areaIndex (2,3,6), true, (158761/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 118, [19, 678, 24, 690, 28], ⟨areaIndex (0,7,9), true, (163647/1000000)⟩⟩, ⟨.polynomial 113, [24, 691, 0, 22, 32], ⟨areaIndex (7,8,9), true, (29281/250000)⟩⟩, ⟨.polynomial 74, [19, 62, 16, 690, 668], ⟨areaIndex (4,8,9), true, (22789/125000)⟩⟩, ⟨.polynomial 78, [69, 681, 693, 12, 40], ⟨areaIndex (5,7,9), true, (4393/40000)⟩⟩, ⟨.polynomial 79, [15, 682, 694, 5, 41], ⟨areaIndex (1,7,9), true, (115629/1000000)⟩⟩, ⟨.polynomial 119, [712, 84, 708, 67, 58, 83, 680], ⟨areaIndex (1,6,9), true, (12033/62500)⟩⟩, ⟨.polynomial 103, [699, 21, 39, 68, 11, 84, 678], ⟨areaIndex (1,6,8), true, (19197/125000)⟩⟩, ⟨.polynomial 80, [685, 738, 697, 85, 58, 729, 35], ⟨areaIndex (0,5,9), true, (376779/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,5,9), true, (376779/1000000)⟩, ⟨areaIndex (1,6,8), true, (19197/125000)⟩, ⟨areaIndex (1,6,9), true, (12033/62500)⟩, ⟨areaIndex (1,7,9), true, (115629/1000000)⟩, ⟨areaIndex (5,7,9), true, (4393/40000)⟩, ⟨areaIndex (4,8,9), true, (22789/125000)⟩, ⟨areaIndex (7,8,9), true, (29281/250000)⟩, ⟨areaIndex (0,7,9), true, (163647/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 27, [708, 52, 18, 10, 703, 733, 56], ⟨areaIndex (0,5,6), true, (42157/250000)⟩⟩, ⟨.polynomial 81, [709, 9, 19, 28, 708, 731, 664], ⟨areaIndex (0,4,7), true, (62483/250000)⟩⟩, ⟨.polynomial 29, [709, 714, 696, 17, 32, 717, 39], ⟨areaIndex (2,4,6), true, (217851/1000000)⟩⟩, ⟨.polynomial 121, [82, 16, 699, 60, 28, 706, 677], ⟨areaIndex (3,4,1), true, (258197/500000)⟩⟩, ⟨.polynomial 104, [29, 63, 9, 14, 28, 45, 676], ⟨areaIndex (3,4,6), true, (85183/250000)⟩⟩, ⟨.polynomial 34, [703, 68, 714, 1, 69, 699, 663], ⟨areaIndex (2,3,7), true, (39837/125000)⟩⟩, ⟨.polynomial 35, [692, 2, 704, 86, 65, 700, 664], ⟨areaIndex (3,6,7), true, (30419/125000)⟩⟩, ⟨.polynomial 106, [710, 740, 77, 2, 64, 56, 687], ⟨areaIndex (4,1,6), true, (302999/1000000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (4,1,6), true, (302999/1000000)⟩, ⟨areaIndex (3,6,7), true, (30419/125000)⟩, ⟨areaIndex (2,3,7), true, (39837/125000)⟩, ⟨areaIndex (3,4,6), true, (85183/250000)⟩, ⟨areaIndex (3,4,1), true, (258197/500000)⟩, ⟨areaIndex (2,4,6), true, (217851/1000000)⟩, ⟨areaIndex (0,4,7), true, (62483/250000)⟩, ⟨areaIndex (0,5,6), true, (42157/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 122, [704, 16, 31, 702, 33, 700, 42], ⟨areaIndex (0,4,5), true, (345157/1000000)⟩⟩, ⟨.polynomial 116, [85, 13, 717, 16, 0, 707, 689], ⟨areaIndex (4,7,9), true, (65821/500000)⟩⟩, ⟨.polynomial 85, [20, 743, 5], ⟨areaIndex (0,3,4), true, (268593/500000)⟩⟩, ⟨.polynomial 86, [750, 50, 741], ⟨areaIndex (3,5,7), true, (65087/250000)⟩⟩, ⟨.polynomial 87, [751, 691, 12], ⟨areaIndex (3,5,9), true, (142391/500000)⟩⟩, ⟨.polynomial 109, [52, 45, 6], ⟨areaIndex (0,3,6), false, (195861/1000000)⟩⟩, ⟨.polynomial 109, [24, 46, 7], ⟨areaIndex (0,3,7), true, (460809/1000000)⟩⟩, ⟨.polynomial 88, [0, 22, 713], ⟨areaIndex (0,3,9), true, (44841/62500)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (0,3,9), true, (44841/62500)⟩, ⟨areaIndex (0,3,7), true, (460809/1000000)⟩, ⟨areaIndex (0,3,6), false, (195861/1000000)⟩, ⟨areaIndex (3,5,9), true, (142391/500000)⟩, ⟨areaIndex (3,5,7), true, (65087/250000)⟩, ⟨areaIndex (0,3,4), true, (268593/500000)⟩, ⟨areaIndex (4,7,9), true, (65821/500000)⟩, ⟨areaIndex (0,4,5), true, (345157/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 123, [41, 690, 675], ⟨areaIndex (0,4,5), false, (580969/1000000)⟩⟩, ⟨.polynomial 42, [747, 25, 709], ⟨areaIndex (0,5,1), true, (84451/250000)⟩⟩, ⟨.polynomial 89, [17, 744, 65], ⟨areaIndex (0,5,8), true, (172087/250000)⟩⟩, ⟨.polynomial 120, [0, 19, 691], ⟨areaIndex (5,8,9), true, (191551/1000000)⟩⟩, ⟨.polynomial 43, [72, 746, 21], ⟨areaIndex (0,1,8), true, (352203/1000000)⟩⟩, ⟨.polynomial 115, [52, 28, 27], ⟨areaIndex (0,8,9), true, (185227/250000)⟩⟩, ⟨.polynomial 44, [37, 737, 723], ⟨areaIndex (2,3,1), true, (344761/1000000)⟩⟩, ⟨.polynomial 45, [17, 732, 721], ⟨areaIndex (2,3,9), true, (63087/125000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (2,3,9), true, (63087/125000)⟩, ⟨areaIndex (2,3,1), true, (344761/1000000)⟩, ⟨areaIndex (0,8,9), true, (185227/250000)⟩, ⟨areaIndex (0,1,8), true, (352203/1000000)⟩, ⟨areaIndex (5,8,9), true, (191551/1000000)⟩, ⟨areaIndex (0,5,8), true, (172087/250000)⟩, ⟨areaIndex (0,5,1), true, (84451/250000)⟩, ⟨areaIndex (0,4,5), false, (580969/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 92, [692, 44, 716], ⟨areaIndex (2,5,7), false, (97053/250000)⟩⟩, ⟨.polynomial 48, [740, 736, 27], ⟨areaIndex (2,1,9), true, (11829/31250)⟩⟩, ⟨.polynomial 49, [37, 724, 29], ⟨areaIndex (3,1,9), true, (88929/200000)⟩⟩, ⟨.polynomial 50, [20, 725, 713], ⟨areaIndex (3,6,9), true, (53669/125000)⟩⟩, ⟨.polynomial 93, [81, 32, 714], ⟨areaIndex (5,6,9), true, (321963/1000000)⟩⟩, ⟨.polynomial 54, [11], ⟨areaIndex (0,3,1), true, (84451/250000)⟩⟩, ⟨.polynomial 55, [48], ⟨areaIndex (3,4,1), false, (85099/125000)⟩⟩, ⟨.polynomial 55, [27], ⟨areaIndex (4,5,1), false, (241803/500000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (4,5,1), false, (241803/500000)⟩, ⟨areaIndex (3,4,1), false, (85099/125000)⟩, ⟨areaIndex (0,3,1), true, (84451/250000)⟩, ⟨areaIndex (5,6,9), true, (321963/1000000)⟩, ⟨areaIndex (3,6,9), true, (53669/125000)⟩, ⟨areaIndex (3,1,9), true, (88929/200000)⟩, ⟨areaIndex (2,1,9), true, (11829/31250)⟩, ⟨areaIndex (2,5,7), false, (97053/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [716, 29, 765, 774, 40, 52, 726], ⟨areaIndex (1,6,7), true, (149113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [714, 28, 766, 43, 763, 21, 73], ⟨areaIndex (5,6,7), true, (29871/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [714, 84, 33, 44, 4, 16], ⟨areaIndex (0,1,6), true, (53431/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [715, 85, 34, 45, 19, 35], ⟨areaIndex (0,6,9), true, (37197/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [715, 8, 0, 46, 775, 23], ⟨areaIndex (3,5,6), true, (416999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [716, 9, 1, 47, 28, 745, 732], ⟨areaIndex (4,5,6), true, (236977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [717, 10, 2, 48, 63, 743, 43], ⟨areaIndex (4,6,8), true, (320919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [718, 11, 3, 49, 20, 53, 19], ⟨areaIndex (5,6,8), true, (86767/200000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (5,6,8), true, (86767/200000)⟩, ⟨areaIndex (4,6,8), true, (320919/1000000)⟩, ⟨areaIndex (4,5,6), true, (236977/1000000)⟩, ⟨areaIndex (3,5,6), true, (416999/1000000)⟩, ⟨areaIndex (0,6,9), true, (37197/200000)⟩, ⟨areaIndex (0,1,6), true, (53431/500000)⟩, ⟨areaIndex (5,6,7), true, (29871/250000)⟩, ⟨areaIndex (1,6,7), true, (149113/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [714, 0, 766, 39, 720, 54], ⟨areaIndex (3,5,6), false, (576857/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [715, 1, 767, 40, 720, 28, 53], ⟨areaIndex (3,6,9), false, (508813/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [716, 2, 768, 41, 714, 22], ⟨areaIndex (6,8,9), false, (147889/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [709, 45, 754, 758, 20, 19], ⟨areaIndex (2,3,6), true, (15919/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [710, 46, 755, 759, 765, 57, 56], ⟨areaIndex (3,6,8), true, (5949/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [706, 48, 743, 56, 753, 63, 740], ⟨areaIndex (4,5,7), true, (133279/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [4, 732, 744, 39, 32, 725], ⟨areaIndex (0,3,7), false, (551323/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [5, 733, 745, 40, 31, 11], ⟨areaIndex (0,7,9), true, (165129/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (0,7,9), true, (165129/1000000)⟩, ⟨areaIndex (0,3,7), false, (551323/1000000)⟩, ⟨areaIndex (4,5,7), true, (133279/1000000)⟩, ⟨areaIndex (3,6,8), true, (5949/50000)⟩, ⟨areaIndex (2,3,6), true, (15919/100000)⟩, ⟨areaIndex (6,8,9), false, (147889/250000)⟩, ⟨areaIndex (3,6,9), false, (508813/1000000)⟩, ⟨areaIndex (3,5,6), false, (576857/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 3,1, false⟩, [6, 734, 746, 41, 749, 709], ⟨areaIndex (3,1,7), false, (49977/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [7, 735, 747, 42, 7], ⟨areaIndex (3,6,7), false, (322813/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,9, false⟩, [8, 736, 748, 43, 37, 21], ⟨areaIndex (5,7,9), true, (110899/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,8, true⟩, [9, 737, 749, 44, 64, 52, 707], ⟨areaIndex (1,7,8), false, (179927/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,9, true⟩, [10, 738, 750, 45, 25, 54], ⟨areaIndex (1,7,9), true, (116461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [21, 745, 747, 7, 49, 756], ⟨areaIndex (3,1,7), true, (237873/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [712, 1, 44, 748, 787, 19, 18], ⟨areaIndex (0,6,7), true, (23009/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [713, 2, 45, 749, 80, 34, 33], ⟨areaIndex (0,7,8), true, (465229/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (0,7,8), true, (465229/1000000)⟩, ⟨areaIndex (0,6,7), true, (23009/200000)⟩, ⟨areaIndex (3,1,7), true, (237873/1000000)⟩, ⟨areaIndex (1,7,9), true, (116461/1000000)⟩, ⟨areaIndex (1,7,8), false, (179927/500000)⟩, ⟨areaIndex (5,7,9), true, (110899/1000000)⟩, ⟨areaIndex (3,6,7), false, (322813/1000000)⟩, ⟨areaIndex (3,1,7), false, (49977/125000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [634, 23, 22, 748, 764, 52, 51], ⟨areaIndex (3,4,7), true, (269133/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [635, 24, 23, 749, 71, 70, 12], ⟨areaIndex (3,7,8), true, (67629/500000)⟩⟩, ⟨.polynomial 94, [800, 3, 770], ⟨areaIndex (0,2,7), true, (60209/200000)⟩⟩, ⟨.polynomial 95, [69, 4, 52], ⟨areaIndex (0,3,7), true, (461851/1000000)⟩⟩, ⟨.polynomial 2, [0, 12, 758], ⟨areaIndex (0,3,9), true, (35999/50000)⟩⟩, ⟨.polynomial 56, [794, 787, 22], ⟨areaIndex (0,4,8), true, (506919/1000000)⟩⟩, ⟨.polynomial 57, [60, 14, 52], ⟨areaIndex (0,4,9), true, (546703/1000000)⟩⟩, ⟨.polynomial 96, [62, 789, 23], ⟨areaIndex (0,5,8), true, (695463/1000000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (0,5,8), true, (695463/1000000)⟩, ⟨areaIndex (0,4,9), true, (546703/1000000)⟩, ⟨areaIndex (0,4,8), true, (506919/1000000)⟩, ⟨areaIndex (0,3,9), true, (35999/50000)⟩, ⟨areaIndex (0,3,7), true, (461851/1000000)⟩, ⟨areaIndex (0,2,7), true, (60209/200000)⟩, ⟨areaIndex (3,7,8), true, (67629/500000)⟩, ⟨areaIndex (3,4,7), true, (269133/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 110, [8, 16, 70], ⟨areaIndex (0,8,9), true, (373741/500000)⟩⟩, ⟨.polynomial 59, [21, 780, 766], ⟨areaIndex (2,3,1), true, (34519/100000)⟩⟩, ⟨.polynomial 62, [781, 778, 33], ⟨areaIndex (2,1,7), true, (335113/1000000)⟩⟩, ⟨.polynomial 7, [13, 765, 14], ⟨areaIndex (3,1,9), true, (223667/500000)⟩⟩, ⟨.polynomial 63, [22, 762, 760], ⟨areaIndex (4,5,1), true, (319279/1000000)⟩⟩, ⟨.polynomial 65, [35, 18, 755], ⟨areaIndex (5,6,9), true, (323383/1000000)⟩⟩, ⟨.polynomial 111, [80, 70, 9, 69, 750], ⟨areaIndex (0,6,9), true, (186479/1000000)⟩⟩, ⟨.polynomial 66, [5, 782, 47, 786, 737], ⟨areaIndex (2,3,6), true, (15927/100000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (2,3,6), true, (15927/100000)⟩, ⟨areaIndex (0,6,9), true, (186479/1000000)⟩, ⟨areaIndex (5,6,9), true, (323383/1000000)⟩, ⟨areaIndex (4,5,1), true, (319279/1000000)⟩, ⟨areaIndex (3,1,9), true, (223667/500000)⟩, ⟨areaIndex (2,1,7), true, (335113/1000000)⟩, ⟨areaIndex (2,3,1), true, (34519/100000)⟩, ⟨areaIndex (0,8,9), true, (373741/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 68, [780, 85, 777, 775, 41], ⟨areaIndex (3,5,8), true, (13313/100000)⟩⟩, ⟨.polynomial 69, [776, 28, 0, 774, 32], ⟨areaIndex (3,1,8), true, (170083/1000000)⟩⟩, ⟨.polynomial 99, [1, 46, 61, 29, 33], ⟨areaIndex (3,8,9), true, (6313/40000)⟩⟩, ⟨.polynomial 112, [801, 47, 4, 30, 32], ⟨areaIndex (0,3,6), true, (52503/500000)⟩⟩, ⟨.polynomial 24, [17, 768, 806, 9, 51], ⟨areaIndex (0,1,7), true, (152397/1000000)⟩⟩, ⟨.polynomial 118, [17, 763, 22, 775, 27], ⟨areaIndex (0,7,9), true, (166199/1000000)⟩⟩, ⟨.polynomial 113, [22, 776, 0, 20, 31], ⟨areaIndex (7,8,9), true, (119251/1000000)⟩⟩, ⟨.polynomial 74, [17, 59, 14, 775, 753], ⟨areaIndex (4,8,9), true, (190729/1000000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (4,8,9), true, (190729/1000000)⟩, ⟨areaIndex (7,8,9), true, (119251/1000000)⟩, ⟨areaIndex (0,7,9), true, (166199/1000000)⟩, ⟨areaIndex (0,1,7), true, (152397/1000000)⟩, ⟨areaIndex (0,3,6), true, (52503/500000)⟩, ⟨areaIndex (3,8,9), true, (6313/40000)⟩, ⟨areaIndex (3,1,8), true, (170083/1000000)⟩, ⟨areaIndex (3,5,8), true, (13313/100000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 78, [67, 766, 778, 10, 38], ⟨areaIndex (5,7,9), true, (111159/1000000)⟩⟩, ⟨.polynomial 79, [13, 767, 779, 83, 39], ⟨areaIndex (1,7,9), true, (14619/125000)⟩⟩, ⟨.polynomial 119, [797, 82, 793, 64, 56, 81, 765], ⟨areaIndex (1,6,9), true, (97061/500000)⟩⟩, ⟨.polynomial 103, [784, 19, 38, 65, 9, 82, 763], ⟨areaIndex (1,6,8), true, (38819/250000)⟩⟩, ⟨.polynomial 80, [770, 823, 782, 83, 56, 814, 34], ⟨areaIndex (0,5,9), true, (189931/500000)⟩⟩, ⟨.polynomial 27, [793, 50, 16, 9, 788, 818, 54], ⟨areaIndex (0,5,6), true, (169641/1000000)⟩⟩, ⟨.polynomial 29, [82, 798, 780, 14, 29, 801, 37], ⟨areaIndex (2,4,6), true, (109883/500000)⟩⟩, ⟨.polynomial 121, [78, 13, 783, 57, 25, 790, 761], ⟨areaIndex (3,4,1), true, (130323/250000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (3,4,1), true, (130323/250000)⟩, ⟨areaIndex (2,4,6), true, (109883/500000)⟩, ⟨areaIndex (0,5,6), true, (169641/1000000)⟩, ⟨areaIndex (0,5,9), true, (189931/500000)⟩, ⟨areaIndex (1,6,8), true, (38819/250000)⟩, ⟨areaIndex (1,6,9), true, (97061/500000)⟩, ⟨areaIndex (1,7,9), true, (14619/125000)⟩, ⟨areaIndex (5,7,9), true, (111159/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 104, [26, 60, 8, 12, 25, 43, 760], ⟨areaIndex (3,4,6), true, (34653/100000)⟩⟩, ⟨.polynomial 35, [775, 1, 787, 81, 61, 783, 747], ⟨areaIndex (3,6,7), true, (49087/200000)⟩⟩, ⟨.polynomial 106, [793, 823, 72, 1, 60, 52, 770], ⟨areaIndex (4,1,6), true, (307091/1000000)⟩⟩, ⟨.polynomial 108, [80, 783, 799, 14, 830, 785, 74], ⟨areaIndex (3,1,7), true, (238039/1000000)⟩⟩, ⟨.polynomial 122, [788, 15, 28, 786, 30, 784, 40], ⟨areaIndex (0,4,5), true, (175063/500000)⟩⟩, ⟨.polynomial 122, [789, 16, 29, 787, 31, 785, 76], ⟨areaIndex (1,7,8), true, (216869/1000000)⟩⟩, ⟨.polynomial 116, [83, 13, 802, 16, 1, 792, 774], ⟨areaIndex (4,7,9), true, (134323/1000000)⟩⟩, ⟨.polynomial 86, [834, 48, 825], ⟨areaIndex (3,5,7), true, (262241/1000000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (3,5,7), true, (262241/1000000)⟩, ⟨areaIndex (4,7,9), true, (134323/1000000)⟩, ⟨areaIndex (1,7,8), true, (216869/1000000)⟩, ⟨areaIndex (0,4,5), true, (175063/500000)⟩, ⟨areaIndex (3,1,7), true, (238039/1000000)⟩, ⟨areaIndex (4,1,6), true, (307091/1000000)⟩, ⟨areaIndex (3,6,7), true, (49087/200000)⟩, ⟨areaIndex (3,4,6), true, (34653/100000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 87, [835, 775, 11], ⟨areaIndex (3,5,9), true, (57573/200000)⟩⟩, ⟨.polynomial 109, [21, 42, 7], ⟨areaIndex (0,3,7), true, (232743/500000)⟩⟩, ⟨.polynomial 88, [0, 20, 796], ⟨areaIndex (0,3,9), true, (144937/200000)⟩⟩, ⟨.polynomial 42, [829, 22, 791], ⟨areaIndex (0,5,1), true, (338397/1000000)⟩⟩, ⟨.polynomial 89, [14, 826, 60], ⟨areaIndex (0,5,8), true, (174119/250000)⟩⟩, ⟨.polynomial 120, [0, 16, 773], ⟨areaIndex (5,8,9), true, (101381/500000)⟩⟩, ⟨.polynomial 43, [67, 828, 18], ⟨areaIndex (0,1,8), true, (177569/500000)⟩⟩, ⟨.polynomial 115, [47, 25, 24], ⟨areaIndex (0,8,9), true, (750679/1000000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (0,8,9), true, (750679/1000000)⟩, ⟨areaIndex (0,1,8), true, (177569/500000)⟩, ⟨areaIndex (5,8,9), true, (101381/500000)⟩, ⟨areaIndex (0,5,8), true, (174119/250000)⟩, ⟨areaIndex (0,5,1), true, (338397/1000000)⟩, ⟨areaIndex (0,3,9), true, (144937/200000)⟩, ⟨areaIndex (0,3,7), true, (232743/500000)⟩, ⟨areaIndex (3,5,9), true, (57573/200000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 49, [12, 802, 22], ⟨areaIndex (3,1,9), true, (447991/1000000)⟩⟩, ⟨.polynomial 50, [15, 803, 791], ⟨areaIndex (3,6,9), true, (86287/200000)⟩⟩, ⟨.polynomial 93, [72, 25, 792], ⟨areaIndex (5,6,9), true, (323643/1000000)⟩⟩, ⟨.polynomial 54, [7], ⟨areaIndex (0,3,1), true, (338397/1000000)⟩⟩, ⟨.polynomial 55, [39], ⟨areaIndex (3,4,1), false, (680721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [793, 22, 842, 851, 9, 826, 40], ⟨areaIndex (5,1,6), true, (381379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [791, 21, 843, 34, 840, 14, 64], ⟨areaIndex (5,6,7), true, (59907/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [791, 74, 25, 35, 3, 11], ⟨areaIndex (0,1,6), true, (108059/1000000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (0,1,6), true, (108059/1000000)⟩, ⟨areaIndex (5,6,7), true, (59907/500000)⟩, ⟨areaIndex (5,1,6), true, (381379/1000000)⟩, ⟨areaIndex (3,4,1), false, (680721/1000000)⟩, ⟨areaIndex (0,3,1), true, (338397/1000000)⟩, ⟨areaIndex (5,6,9), true, (323643/1000000)⟩, ⟨areaIndex (3,6,9), true, (86287/200000)⟩, ⟨areaIndex (3,1,9), true, (447991/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [792, 75, 26, 36, 13, 27], ⟨areaIndex (0,6,9), true, (2958/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [792, 7, 0, 37, 51, 818, 33], ⟨areaIndex (4,6,8), true, (162701/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [793, 8, 1, 38, 13, 41, 12], ⟨areaIndex (5,6,8), true, (441241/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [789, 0, 841, 29, 795, 42], ⟨areaIndex (3,5,6), false, (287823/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [790, 1, 842, 30, 795, 19, 41], ⟨areaIndex (3,6,9), false, (50697/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [791, 2, 843, 31, 789, 15], ⟨areaIndex (6,8,9), false, (11787/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [784, 35, 829, 833, 839, 44, 43], ⟨areaIndex (3,6,8), true, (119593/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [2, 805, 817, 29, 20, 6], ⟨areaIndex (0,7,9), true, (83833/500000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (0,7,9), true, (83833/500000)⟩, ⟨areaIndex (3,6,8), true, (119593/1000000)⟩, ⟨areaIndex (6,8,9), false, (11787/20000)⟩, ⟨areaIndex (3,6,9), false, (50697/100000)⟩, ⟨areaIndex (3,5,6), false, (287823/500000)⟩, ⟨areaIndex (5,6,8), true, (441241/1000000)⟩, ⟨areaIndex (4,6,8), true, (162701/500000)⟩, ⟨areaIndex (0,6,9), true, (2958/15625)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [3, 806, 818, 30, 3], ⟨areaIndex (3,6,7), false, (32097/100000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,9, false⟩, [4, 807, 819, 31, 24, 14], ⟨areaIndex (5,7,9), true, (7011/62500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,9, true⟩, [5, 808, 820, 32, 17, 39], ⟨areaIndex (1,7,9), true, (117791/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [781, 0, 28, 817, 856, 11, 10], ⟨areaIndex (0,6,7), true, (116113/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [782, 1, 29, 818, 62, 21, 20], ⟨areaIndex (0,7,8), true, (117553/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [781, 46, 2, 31, 56, 821, 820], ⟨areaIndex (4,5,7), true, (3347/25000)⟩⟩, ⟨.polynomial 95, [50, 2, 36], ⟨areaIndex (0,3,7), true, (233277/500000)⟩⟩, ⟨.polynomial 2, [0, 7, 825], ⟨areaIndex (0,3,9), true, (36361/50000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (0,3,9), true, (36361/50000)⟩, ⟨areaIndex (0,3,7), true, (233277/500000)⟩, ⟨areaIndex (4,5,7), true, (3347/25000)⟩, ⟨areaIndex (0,7,8), true, (117553/250000)⟩, ⟨areaIndex (0,6,7), true, (116113/1000000)⟩, ⟨areaIndex (1,7,9), true, (117791/1000000)⟩, ⟨areaIndex (5,7,9), true, (7011/62500)⟩, ⟨areaIndex (3,6,7), false, (32097/100000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 56, [861, 854, 14], ⟨areaIndex (0,4,8), true, (255701/500000)⟩⟩, ⟨.polynomial 96, [43, 855, 14], ⟨areaIndex (0,5,8), true, (351941/500000)⟩⟩, ⟨.polynomial 110, [5, 10, 51], ⟨areaIndex (0,8,9), true, (757129/1000000)⟩⟩, ⟨.polynomial 63, [5, 825, 823], ⟨areaIndex (4,5,1), true, (7997/25000)⟩⟩, ⟨.polynomial 65, [21, 10, 818], ⟨areaIndex (5,6,9), true, (32499/100000)⟩⟩, ⟨.polynomial 111, [57, 48, 5, 47, 813], ⟨areaIndex (0,6,9), true, (47453/250000)⟩⟩, ⟨.polynomial 68, [842, 60, 839, 837, 25], ⟨areaIndex (3,5,8), true, (66701/500000)⟩⟩, ⟨.polynomial 69, [838, 16, 0, 836, 19], ⟨areaIndex (3,1,8), true, (42813/250000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (3,1,8), true, (42813/250000)⟩, ⟨areaIndex (3,5,8), true, (66701/500000)⟩, ⟨areaIndex (0,6,9), true, (47453/250000)⟩, ⟨areaIndex (5,6,9), true, (32499/100000)⟩, ⟨areaIndex (4,5,1), true, (7997/25000)⟩, ⟨areaIndex (0,8,9), true, (757129/1000000)⟩, ⟨areaIndex (0,5,8), true, (351941/500000)⟩, ⟨areaIndex (0,4,8), true, (255701/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 99, [1, 30, 39, 17, 20], ⟨areaIndex (3,8,9), true, (159787/1000000)⟩⟩, ⟨.polynomial 112, [863, 31, 3, 18, 19], ⟨areaIndex (0,3,6), true, (53299/500000)⟩⟩, ⟨.polynomial 73, [853, 5, 849, 28, 788], ⟨areaIndex (2,5,6), true, (105867/500000)⟩⟩, ⟨.polynomial 118, [12, 825, 15, 837, 18], ⟨areaIndex (0,7,9), true, (6753/40000)⟩⟩, ⟨.polynomial 74, [11, 38, 9, 836, 814], ⟨areaIndex (4,8,9), true, (99651/500000)⟩⟩, ⟨.polynomial 80, [827, 880, 839, 55, 35, 871, 20], ⟨areaIndex (0,5,9), true, (19147/50000)⟩⟩, ⟨.polynomial 27, [850, 30, 10, 4, 845, 875, 33], ⟨areaIndex (0,5,6), true, (85373/500000)⟩⟩, ⟨.polynomial 121, [50, 7, 839, 35, 14, 846, 817], ⟨areaIndex (3,4,1), true, (526489/1000000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (3,4,1), true, (526489/1000000)⟩, ⟨areaIndex (0,5,6), true, (85373/500000)⟩, ⟨areaIndex (0,5,9), true, (19147/50000)⟩, ⟨areaIndex (4,8,9), true, (99651/500000)⟩, ⟨areaIndex (0,7,9), true, (6753/40000)⟩, ⟨areaIndex (2,5,6), true, (105867/500000)⟩, ⟨areaIndex (0,3,6), true, (53299/500000)⟩, ⟨areaIndex (3,8,9), true, (159787/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 124, [14, 38, 42, 6, 2, 25, 816], ⟨areaIndex (3,5,6), true, (212397/500000)⟩⟩, ⟨.polynomial 35, [831, 1, 843, 54, 39, 839, 803], ⟨areaIndex (3,6,7), true, (123831/500000)⟩⟩, ⟨.polynomial 125, [888, 3, 7], ⟨areaIndex (0,2,5), true, (11887/25000)⟩⟩, ⟨.polynomial 87, [886, 826, 5], ⟨areaIndex (3,5,9), true, (290943/1000000)⟩⟩, ⟨.polynomial 109, [10, 24, 2], ⟨areaIndex (0,3,7), true, (470373/1000000)⟩⟩, ⟨.polynomial 88, [0, 9, 847], ⟨areaIndex (0,3,9), true, (366099/500000)⟩⟩, ⟨.polynomial 89, [7, 876, 35], ⟨areaIndex (0,5,8), true, (704987/1000000)⟩⟩, ⟨.polynomial 120, [0, 9, 823], ⟨areaIndex (5,8,9), true, (214351/1000000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (5,8,9), true, (214351/1000000)⟩, ⟨areaIndex (0,5,8), true, (704987/1000000)⟩, ⟨areaIndex (0,3,9), true, (366099/500000)⟩, ⟨areaIndex (0,3,7), true, (470373/1000000)⟩, ⟨areaIndex (3,5,9), true, (290943/1000000)⟩, ⟨areaIndex (0,2,5), true, (11887/25000)⟩, ⟨areaIndex (3,6,7), true, (123831/500000)⟩, ⟨areaIndex (3,5,6), true, (212397/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 50, [6, 850, 838], ⟨areaIndex (3,6,9), true, (216831/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [833, 8, 10, 15, 3, 11], ⟨areaIndex (0,6,9), true, (192819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [833, 1, 0, 16, 25, 859, 13], ⟨areaIndex (4,6,8), true, (66049/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [834, 2, 1, 17, 4, 20, 3], ⟨areaIndex (5,6,8), true, (17963/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [830, 0, 882, 13, 835, 8, 19], ⟨areaIndex (3,6,9), false, (63129/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [0, 843, 855, 11, 7, 3], ⟨areaIndex (0,7,9), true, (85169/500000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (0,7,9), true, (85169/500000)⟩, ⟨areaIndex (3,6,9), false, (63129/125000)⟩, ⟨areaIndex (5,6,8), true, (17963/40000)⟩, ⟨areaIndex (4,6,8), true, (66049/200000)⟩, ⟨areaIndex (0,6,9), true, (192819/1000000)⟩, ⟨areaIndex (3,6,9), true, (216831/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]),(-1,[3])]
def factor1 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-11887/25000),[])]
def factor2 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-19147/50000),[])]
def factor4 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-85169/500000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-66049/200000),[])]
def factor15 : Polynomial := [(1,[0]), ((-15803/125000),[])]
def factor16 : Polynomial := [(1,[1]), ((-124467/1000000),[])]
def factor17 : Polynomial := [(-1,[0]), ((229831/500000),[])]
def factor18 : Polynomial := [(-1,[4]), ((430041/500000),[])]
def factor19 : Polynomial := [(-1,[1]), ((12761/25000),[])]
def factor20 : Polynomial := [(1,[9]), ((-616873/1000000),[])]
def factor21 : Polynomial := [(1,[11]), ((-15803/125000),[])]
def factor22 : Polynomial := [(-1,[10]), (1,[])]
def factor23 : Polynomial := [(-1,[13]), (1,[])]
def factor24 : Polynomial := [(-1,[12]), ((484193/1000000),[])]
def factor25 : Polynomial := [(-1,[2]), ((430041/500000),[])]
def factor26 : Polynomial := [(-1,[3]), ((791067/1000000),[])]
def factor27 : Polynomial := [(-1,[9]), ((427643/500000),[])]
def factor28 : Polynomial := [(1,[2]), ((-180141/250000),[])]
def factor29 : Polynomial := [(1,[3]), ((-101721/200000),[])]
def factor30 : Polynomial := [(1,[8]), ((-327437/1000000),[])]
def factor31 : Polynomial := [(1,[5]), ((-33771/62500),[])]
def factor32 : Polynomial := [(1,[4]), ((-180141/250000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32], [(29,[15, 16]), (28,[17, 18]), (46,[19, 20]), (64,[16, 21]), (41,[17, 22]), (46,[19, 23]), (57,[15, 24]), (33,[25, 26]), (95,[25, 27]), (96,[25, 21]), (95,[28, 23]), (7,[26, 18]), (100,[29, 30]), (81,[29, 22]), (100,[18, 31]), (46,[18, 27]), (7,[18, 21]), (3,[32, 23]), (5,[30, 23]), (5,[27, 24]), (14,[0]), (29,[1]), (54,[2]), (3,[3]), (54,[4]), (64,[5]), (46,[6]), (33,[7]), (95,[8]), (7,[9]), (100,[10]), (100,[11]), (41,[12]), (41,[13]), (41,[14])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors BoundsRmpmmm.Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state101, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := BoundsRmpmmm.Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨areaIndex (0,2,5), true, (11887/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((11887/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (19147/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((19147/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,9), true, (85169/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((85169/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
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
  · have he := hb (⟨areaIndex (2,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨areaIndex (3,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (66049/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((66049/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (15803/125000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (124467/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (229831/500000) := by
      norm_num [Box.upper,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (430041/500000) := by
      norm_num [Box.upper,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (12761/25000) := by
      norm_num [Box.upper,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (616873/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (15803/125000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (484193/1000000) := by
      norm_num [Box.upper,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (430041/500000) := by
      norm_num [Box.upper,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (791067/1000000) := by
      norm_num [Box.upper,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (427643/500000) := by
      norm_num [Box.upper,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (180141/250000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (101721/200000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (327437/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (33771/62500) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (180141/250000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,BoundsRmpmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : BoundsRmpmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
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
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  exact weighted_false p hbox hs hstate101


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmpmmm.bounds_hold p hc hEHQ hACP hAEP hAPR hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmmmmm
