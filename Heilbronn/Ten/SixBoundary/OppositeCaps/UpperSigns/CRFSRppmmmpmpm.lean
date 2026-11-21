module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRppmmmpmp

/-! The scalar contradiction of the CR/FS route Rppmmmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rppmmmpmpm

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

open UpperSigns.CR_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (1,7,8) false, Bracket.fact (5,2,7) false, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRppmmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((5880973483541/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-8525704872861/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-51975900239/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-5290380123/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-6150835829/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-71951627/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-88274579007/2761000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1200900116833/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((21040938059/550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1527969775931/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((218606264021/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-15309/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-18000454959/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2098704770349/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb15 := (Bracket.fact (2,6,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb16 := (Bracket.fact (8,9,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (8,9,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((142785194616421/251000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb19 := (Bracket.fact (1,7,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨158, false, (51358157237/63001000000)⟩, ⟨489, false, (42707941541/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨146, false, (33131449/50200000)⟩, ⟨459, false, (39561461/125500000)⟩, ⟨457, false, (291679017763/1000000000000)⟩, ⟨456, false, (70974103599/200000000000)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨379, false, (18576125238591/50200000000000)⟩, ⟨378, false, (419259902207/1000000000000)⟩, ⟨139, false, (31180678753887/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨347, false, (7201909379/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨278, false, (8324126363/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (27899808958639/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (51358157237/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨37, false, (8205839601/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (674517223093617/2761000000000000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨38, true, (6111278913224597/63001000000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨29, true, (23730531/251000000)⟩, ⟨28, true, (26506209/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (51358157237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51358157237/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (42707941541/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((42707941541/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (39561461/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((39561461/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (291679017763/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((291679017763/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (70974103599/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((70974103599/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (37119792582883/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((37119792582883/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (18576125238591/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((18576125238591/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (419259902207/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((419259902207/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (31180678753887/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((31180678753887/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (37474021832883/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((37474021832883/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (380177/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((380177/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51358157237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51358157237/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (7201909379/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((7201909379/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (380177/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((380177/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (8324126363/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((8324126363/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (27899808958639/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((27899808958639/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (51358157237/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51358157237/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (142785194616421/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((142785194616421/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (463308243703/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((463308243703/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (8205839601/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8205839601/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (619823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-619823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (674517223093617/2761000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-674517223093617/2761000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (26887709272497/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-26887709272497/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (6111278913224597/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-6111278913224597/63001000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (619823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-619823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (23730531/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-23730531/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (26506209/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-26506209/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [[(-1,[347, 679]), (-1,[367, 479]), (1,[379, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (-1,[378, 179]), (1,[379, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,2,3,1,7⟩
def clause : Clause := [[(-1,[238, 178]), (-1,[128, 378]), (1,[278, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (1,[379, 489]), (-1,[389, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 5 3 6 7 8
def clause : Clause := [[(-1,[367, 58]), (-1,[678, 35]), (1,[378, 56]), (-1,[368, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 4 3 6 7 9
def clause : Clause := [[(-1,[367, 249]), (-1,[679, 234]), (-1,[379, 246]), (1,[369, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 1 3 4 6 9
def clause : Clause := [[(-1,[346, 129]), (-1,[469, 123]), (-1,[369, 124]), (1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 7 2 4 6 9
def clause : Clause := [[(-1,[246, 379]), (-1,[469, 237]), (1,[269, 347]), (-1,[249, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 2 3 4 9
def clause : Clause := [[(-1,[234, 679]), (1,[349, 267]), (-1,[249, 367]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(1,[345]), (1,[359]), (-1,[349]), (-1,[459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(-1,[234, 469]), (-1,[246, 349]), (1,[249, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (1,[67, 378]), (-1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(-1,[347, 678]), (-1,[367, 478]), (1,[378, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (-1,[389, 246]), (1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (-1,[378, 579]), (1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 7 0 2 3 8
def clause : Clause := [[(-1,[23, 678]), (-1,[238, 67]), (1,[38, 267]), (-1,[28, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 9 2 3 5 7
def clause : Clause := [[(-1,[235, 479]), (1,[357, 249]), (-1,[257, 349]), (-1,[237, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 9 3 4 1 7
def clause : Clause := [[(-1,[134, 679]), (-1,[147, 369]), (1,[137, 469]), (-1,[347, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(-1,[15]), (1,[17]), (-1,[57]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by simpa [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [88, 76, 87, 80, 23], ⟨37, true, (20759/100000)⟩⟩, ⟨.polynomial 1, [93, 74, 92, 76, 34], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [94, 72, 91, 77, 35], ⟨239, true, (53141/500000)⟩⟩, ⟨.polynomial 3, [95, 59, 91, 77, 31], ⟨235, true, (28617/200000)⟩⟩, ⟨.polynomial 4, [96, 56, 3, 78, 32], ⟨237, true, (97673/1000000)⟩⟩, ⟨.polynomial 5, [79, 63, 2, 64, 12], ⟨234, true, (25163/200000)⟩⟩, ⟨.polynomial 6, [68, 60, 67, 61, 22], ⟨136, true, (32013/250000)⟩⟩, ⟨.polynomial 7, [1, 55, 79, 69, 29], ⟨346, true, (22737/200000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (22737/200000)⟩, ⟨136, true, (32013/250000)⟩, ⟨234, true, (25163/200000)⟩, ⟨237, true, (97673/1000000)⟩, ⟨235, true, (28617/200000)⟩, ⟨239, true, (53141/500000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (20759/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 54, 78, 55, 30], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [97, 77, 89, 5, 41], ⟨357, true, (51413/500000)⟩⟩, ⟨.polynomial 10, [90, 77, 89, 78, 42], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 11, [93, 51, 90, 54, 11], ⟨59, true, (55501/500000)⟩⟩, ⟨.polynomial 12, [103, 74, 97, 10, 34], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 13, [104, 59, 91, 86, 39], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 14, [1, 57, 92, 71, 24], ⟨15, true, (68053/500000)⟩⟩, ⟨.polynomial 15, [77, 54, 8, 62, 18], ⟨137, true, (28959/250000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (28959/250000)⟩, ⟨15, true, (68053/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨13, true, (107401/1000000)⟩, ⟨59, true, (55501/500000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (51413/500000)⟩, ⟨479, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [100, 85, 97, 88, 22], ⟨26, true, (97489/1000000)⟩⟩, ⟨.polynomial 17, [100, 85, 97, 88, 22], ⟨27, true, (118609/1000000)⟩⟩, ⟨.polynomial 18, [78, 54, 72, 9, 26], ⟨467, true, (19213/200000)⟩⟩, ⟨.polynomial 19, [79, 53, 71, 10, 27], ⟨478, true, (147957/1000000)⟩⟩, ⟨.polynomial 20, [4, 54, 72, 58, 28], ⟨178, true, (99231/1000000)⟩⟩, ⟨.polynomial 21, [95, 0, 87, 73, 40], ⟨138, true, (58571/500000)⟩⟩, ⟨.polynomial 22, [108, 68, 100, 80, 47], ⟨139, true, (20723/200000)⟩⟩, ⟨.polynomial 23, [81, 66, 0, 72, 35], ⟨149, true, (98511/1000000)⟩⟩]
def state2 : List Endpoint := [⟨149, true, (98511/1000000)⟩, ⟨139, true, (20723/200000)⟩, ⟨138, true, (58571/500000)⟩, ⟨178, true, (99231/1000000)⟩, ⟨478, true, (147957/1000000)⟩, ⟨467, true, (19213/200000)⟩, ⟨27, true, (118609/1000000)⟩, ⟨26, true, (97489/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [82, 58, 75, 15, 25], ⟨379, true, (137699/1000000)⟩⟩, ⟨.polynomial 25, [2, 59, 76, 63, 33], ⟨189, true, (96159/1000000)⟩⟩, ⟨.polynomial 26, [5, 114, 78, 11, 4, 106, 49], ⟨137, true, (62963/500000)⟩⟩, ⟨.polynomial 27, [81, 106, 64, 115, 80, 107, 36], ⟨56, true, (15603/50000)⟩⟩, ⟨.polynomial 28, [67, 22, 82, 101, 1, 100, 49], ⟨136, true, (31651/200000)⟩⟩, ⟨.polynomial 29, [83, 99, 65, 23, 4, 101, 50], ⟨369, true, (6409/40000)⟩⟩, ⟨.polynomial 30, [22, 16, 75, 28, 0, 103, 45], ⟨126, true, (93131/500000)⟩⟩, ⟨.polynomial 31, [103, 6, 76, 26, 101, 85, 47], ⟨269, true, (91501/500000)⟩⟩]
def state3 : List Endpoint := [⟨269, true, (91501/500000)⟩, ⟨126, true, (93131/500000)⟩, ⟨369, true, (6409/40000)⟩, ⟨136, true, (31651/200000)⟩, ⟨56, true, (15603/50000)⟩, ⟨137, true, (62963/500000)⟩, ⟨189, true, (96159/1000000)⟩, ⟨379, true, (137699/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨269, true, (91501/500000)⟩, ⟨126, true, (93131/500000)⟩, ⟨369, true, (6409/40000)⟩, ⟨136, true, (31651/200000)⟩, ⟨56, true, (15603/50000)⟩, ⟨189, true, (96159/1000000)⟩, ⟨149, true, (98511/1000000)⟩, ⟨139, true, (20723/200000)⟩, ⟨478, true, (147957/1000000)⟩, ⟨467, true, (19213/200000)⟩, ⟨27, true, (118609/1000000)⟩, ⟨26, true, (97489/1000000)⟩, ⟨15, true, (68053/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨59, true, (55501/500000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (51413/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨346, true, (22737/200000)⟩, ⟨234, true, (25163/200000)⟩, ⟨235, true, (28617/200000)⟩, ⟨239, true, (53141/500000)⟩, ⟨37, true, (20759/100000)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨489, false, (42707941541/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (39561461/125500000)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨379, false, (18576125238591/50200000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (27899808958639/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨37, false, (8205839601/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨28, true, (26506209/251000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 8, 9, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 26, 28, 29, 31, 32, 33, 34, 36, 39, 40, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 73, 74, 75, 76, 79, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 106, 109, 110, 111, 112, 115, 116, 117, 118, 120, 122, 123, 124] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [69, 6, 48, 76, 68, 56, 25], ⟨279, true, (156673/1000000)⟩⟩, ⟨.polynomial 33, [61, 7, 49, 68, 60, 57, 26], ⟨379, true, (156673/1000000)⟩⟩, ⟨.polynomial 34, [88, 52, 16, 64, 87, 55, 32], ⟨67, true, (116723/1000000)⟩⟩, ⟨.polynomial 35, [22, 53, 76, 65, 24, 12, 36], ⟨267, true, (106051/1000000)⟩⟩, ⟨.polynomial 36, [71, 54, 10, 66, 11, 13, 37], ⟨167, true, (51311/500000)⟩⟩, ⟨.polynomial 37, [91, 56, 21, 83, 86, 66, 49], ⟨568, true, (116477/1000000)⟩⟩, ⟨.polynomial 38, [73, 54, 12, 66, 13, 14, 39], ⟨178, true, (65847/500000)⟩⟩, ⟨.polynomial 39, [83, 55, 63, 75, 81, 12, 31], ⟨127, true, (173061/1000000)⟩⟩]
def state4 : List Endpoint := [⟨127, true, (173061/1000000)⟩, ⟨178, true, (65847/500000)⟩, ⟨568, true, (116477/1000000)⟩, ⟨167, true, (51311/500000)⟩, ⟨267, true, (106051/1000000)⟩, ⟨67, true, (116723/1000000)⟩, ⟨379, true, (156673/1000000)⟩, ⟨279, true, (156673/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [75, 56, 64, 67, 74, 13, 32], ⟨137, true, (173061/1000000)⟩⟩, ⟨.polynomial 41, [27, 57, 71, 64, 75, 58, 36], ⟨467, true, (52799/500000)⟩⟩, ⟨.polynomial 42, [21, 93, 85], ⟨24, true, (283489/1000000)⟩⟩, ⟨.polynomial 43, [92, 50, 26], ⟨78, false, (10193/15625)⟩⟩, ⟨.polynomial 44, [9, 90, 63], ⟨78, true, (302723/1000000)⟩⟩, ⟨.polynomial 45, [88, 9, 3], ⟨247, true, (304649/1000000)⟩⟩, ⟨.polynomial 46, [86, 84, 8], ⟨258, true, (302477/1000000)⟩⟩, ⟨.polynomial 47, [11, 85, 66], ⟨278, true, (292051/1000000)⟩⟩]
def state5 : List Endpoint := [⟨278, true, (292051/1000000)⟩, ⟨258, true, (302477/1000000)⟩, ⟨247, true, (304649/1000000)⟩, ⟨78, true, (302723/1000000)⟩, ⟨78, false, (10193/15625)⟩, ⟨24, true, (283489/1000000)⟩, ⟨467, true, (52799/500000)⟩, ⟨137, true, (173061/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [51, 80, 73], ⟨359, true, (406823/1000000)⟩⟩, ⟨.polynomial 49, [35, 79, 7], ⟨347, true, (312283/1000000)⟩⟩, ⟨.polynomial 50, [51, 16, 35], ⟨347, false, (138821/250000)⟩⟩, ⟨.polynomial 51, [49, 17, 71], ⟨357, false, (125829/250000)⟩⟩, ⟨.polynomial 52, [76, 10, 15], ⟨146, true, (15061/50000)⟩⟩, ⟨.polynomial 53, [11, 38, 71], ⟨469, true, (301837/1000000)⟩⟩, ⟨.polynomial 54, [82, 10], ⟨38, true, (20217/200000)⟩⟩, ⟨.polynomial 55, [83, 3], ⟨358, true, (35433/250000)⟩⟩]
def state6 : List Endpoint := [⟨358, true, (35433/250000)⟩, ⟨38, true, (20217/200000)⟩, ⟨469, true, (301837/1000000)⟩, ⟨146, true, (15061/50000)⟩, ⟨357, false, (125829/250000)⟩, ⟨347, false, (138821/250000)⟩, ⟨347, true, (312283/1000000)⟩, ⟨359, true, (406823/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [43], ⟨123, true, (25163/200000)⟩⟩, ⟨.polynomial 57, [37], ⟨13, true, (68053/500000)⟩⟩, ⟨.polynomial 58, [93], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [74, 98, 108, 37, 116, 72], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [75, 99, 109, 38, 115, 67], ⟨78, false, (625989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [76, 100, 110, 39, 109, 14], ⟨578, true, (134307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 46, 111, 52, 109, 37, 84], ⟨179, true, (47063/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 25, 109, 35, 120, 51, 108], ⟨236, true, (49157/500000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (49157/500000)⟩, ⟨179, true, (47063/500000)⟩, ⟨578, true, (134307/1000000)⟩, ⟨78, false, (625989/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (68053/500000)⟩, ⟨123, true, (25163/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [71, 2, 19, 113, 118, 9], ⟨37, true, (224799/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [72, 3, 20, 114, 122, 53, 110], ⟨237, true, (55149/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [73, 4, 21, 115, 77, 65], ⟨378, false, (192719/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [73, 14, 36, 110, 71, 48], ⟨269, false, (471961/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [74, 92, 28, 22, 11, 70], ⟨137, false, (58187/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [75, 93, 29, 23, 110, 43], ⟨479, true, (26969/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [75, 28, 34, 113, 115, 103, 98], ⟨368, true, (31031/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [75, 17, 39, 114, 58, 103], ⟨346, true, (116963/1000000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (116963/1000000)⟩, ⟨368, true, (31031/250000)⟩, ⟨479, true, (26969/250000)⟩, ⟨137, false, (58187/125000)⟩, ⟨269, false, (471961/1000000)⟩, ⟨378, false, (192719/500000)⟩, ⟨237, true, (55149/500000)⟩, ⟨37, true, (224799/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨346, true, (116963/1000000)⟩, ⟨368, true, (31031/250000)⟩, ⟨479, true, (26969/250000)⟩, ⟨137, false, (58187/125000)⟩, ⟨269, false, (471961/1000000)⟩, ⟨378, false, (192719/500000)⟩, ⟨237, true, (55149/500000)⟩, ⟨37, true, (224799/1000000)⟩, ⟨236, true, (49157/500000)⟩, ⟨179, true, (47063/500000)⟩, ⟨78, false, (625989/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (68053/500000)⟩, ⟨123, true, (25163/200000)⟩, ⟨358, true, (35433/250000)⟩, ⟨38, true, (20217/200000)⟩, ⟨469, true, (301837/1000000)⟩, ⟨347, false, (138821/250000)⟩, ⟨347, true, (312283/1000000)⟩, ⟨359, true, (406823/1000000)⟩, ⟨278, true, (292051/1000000)⟩, ⟨247, true, (304649/1000000)⟩, ⟨78, true, (302723/1000000)⟩, ⟨24, true, (283489/1000000)⟩, ⟨467, true, (52799/500000)⟩, ⟨137, true, (173061/1000000)⟩, ⟨127, true, (173061/1000000)⟩, ⟨178, true, (65847/500000)⟩, ⟨167, true, (51311/500000)⟩, ⟨267, true, (106051/1000000)⟩, ⟨379, true, (156673/1000000)⟩, ⟨279, true, (156673/1000000)⟩, ⟨369, true, (6409/40000)⟩, ⟨136, true, (31651/200000)⟩, ⟨149, true, (98511/1000000)⟩, ⟨139, true, (20723/200000)⟩, ⟨478, true, (147957/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨239, true, (53141/500000)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (39561461/125500000)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨379, false, (18576125238591/50200000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (27899808958639/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 27, 29, 30, 31, 32, 33, 35, 36, 38, 39, 42, 43, 46, 47, 48, 53, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 102, 103, 104, 105, 107, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 2, 32, 22, 93, 90, 85], ⟨17, true, (126247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [51, 70, 27, 20, 95, 25, 94], ⟨27, true, (130611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [52, 71, 28, 21, 53, 14], ⟨457, false, (69671/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [53, 72, 29, 22, 77, 38], ⟨479, true, (54367/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 73, 30, 23, 24, 74, 72], ⟨579, true, (63149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [23, 30, 77, 5, 99, 29, 3], ⟨26, true, (5313/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [24, 31, 78, 6, 19, 96, 5], ⟨16, true, (30741/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [25, 32, 79, 7, 21, 89, 34], ⟨126, true, (230927/1000000)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (230927/1000000)⟩, ⟨16, true, (30741/200000)⟩, ⟨26, true, (5313/40000)⟩, ⟨579, true, (63149/500000)⟩, ⟨479, true, (54367/500000)⟩, ⟨457, false, (69671/250000)⟩, ⟨27, true, (130611/1000000)⟩, ⟨17, true, (126247/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [26, 33, 80, 8, 47, 88, 40], ⟨269, true, (6729/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [27, 34, 81, 9, 60, 6], ⟨456, false, (295127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [59, 27, 43, 10, 60, 45], ⟨146, false, (564329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [60, 28, 44, 11, 60], ⟨469, false, (67251/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [17, 78, 13, 84, 104, 99, 98], ⟨56, true, (2921/8000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [18, 79, 14, 85, 20, 36], ⟨67, true, (63641/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [19, 80, 15, 86, 33, 51], ⟨467, true, (13881/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [4, 44, 0, 84, 27, 5], ⟨457, false, (248563/1000000)⟩⟩]
def state10 : List Endpoint := [⟨457, false, (248563/1000000)⟩, ⟨467, true, (13881/125000)⟩, ⟨67, true, (63641/500000)⟩, ⟨56, true, (2921/8000)⟩, ⟨469, false, (67251/125000)⟩, ⟨146, false, (564329/1000000)⟩, ⟨456, false, (295127/1000000)⟩, ⟨269, true, (6729/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 81, 12, 1, 106, 9, 101], ⟨17, true, (6871/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 82, 13, 2, 99, 9, 55], ⟨127, true, (227389/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 83, 14, 3, 94, 52, 54], ⟨137, true, (216711/1000000)⟩⟩, ⟨.polynomial 59, [13, 108, 100], ⟨24, true, (12753/40000)⟩⟩, ⟨.polynomial 60, [108, 3, 89], ⟨14, true, (16171/50000)⟩⟩, ⟨.polynomial 61, [7, 105, 87], ⟨78, true, (156641/500000)⟩⟩, ⟨.polynomial 62, [76, 103, 14], ⟨146, false, (69071/125000)⟩⟩, ⟨.polynomial 63, [104, 53, 8], ⟨247, true, (310099/1000000)⟩⟩]
def state11 : List Endpoint := [⟨247, true, (310099/1000000)⟩, ⟨146, false, (69071/125000)⟩, ⟨78, true, (156641/500000)⟩, ⟨14, true, (16171/50000)⟩, ⟨24, true, (12753/40000)⟩, ⟨137, true, (216711/1000000)⟩, ⟨127, true, (227389/1000000)⟩, ⟨17, true, (6871/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [101, 15, 88], ⟨289, true, (25083/62500)⟩⟩, ⟨.polynomial 65, [25, 97, 10], ⟨347, true, (321011/1000000)⟩⟩, ⟨.polynomial 66, [98, 27, 92], ⟨378, true, (77531/250000)⟩⟩, ⟨.polynomial 67, [28, 60, 91], ⟨389, true, (377349/1000000)⟩⟩, ⟨.polynomial 68, [13, 24, 93], ⟨469, true, (156391/500000)⟩⟩, ⟨.polynomial 69, [66, 25, 92], ⟨489, true, (349691/1000000)⟩⟩, ⟨.polynomial 70, [97, 25, 95], ⟨569, true, (156149/500000)⟩⟩, ⟨.polynomial 0, [123, 9, 47, 118, 86], ⟨37, true, (116133/500000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (116133/500000)⟩, ⟨569, true, (156149/500000)⟩, ⟨489, true, (349691/1000000)⟩, ⟨469, true, (156391/500000)⟩, ⟨389, true, (377349/1000000)⟩, ⟨378, true, (77531/250000)⟩, ⟨347, true, (321011/1000000)⟩, ⟨289, true, (25083/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨37, true, (116133/500000)⟩, ⟨569, true, (156149/500000)⟩, ⟨489, true, (349691/1000000)⟩, ⟨469, true, (156391/500000)⟩, ⟨389, true, (377349/1000000)⟩, ⟨378, true, (77531/250000)⟩, ⟨347, true, (321011/1000000)⟩, ⟨289, true, (25083/62500)⟩, ⟨247, true, (310099/1000000)⟩, ⟨146, false, (69071/125000)⟩, ⟨78, true, (156641/500000)⟩, ⟨14, true, (16171/50000)⟩, ⟨24, true, (12753/40000)⟩, ⟨137, true, (216711/1000000)⟩, ⟨127, true, (227389/1000000)⟩, ⟨457, false, (248563/1000000)⟩, ⟨56, true, (2921/8000)⟩, ⟨456, false, (295127/1000000)⟩, ⟨269, true, (6729/31250)⟩, ⟨126, true, (230927/1000000)⟩, ⟨579, true, (63149/500000)⟩, ⟨368, true, (31031/250000)⟩, ⟨137, false, (58187/125000)⟩, ⟨269, false, (471961/1000000)⟩, ⟨378, false, (192719/500000)⟩, ⟨237, true, (55149/500000)⟩, ⟨236, true, (49157/500000)⟩, ⟨179, true, (47063/500000)⟩, ⟨78, false, (625989/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (68053/500000)⟩, ⟨358, true, (35433/250000)⟩, ⟨278, true, (292051/1000000)⟩, ⟨178, true, (65847/500000)⟩, ⟨167, true, (51311/500000)⟩, ⟨379, true, (156673/1000000)⟩, ⟨149, true, (98511/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (39561461/125500000)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨379, false, (18576125238591/50200000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (27899808958639/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 22, 23, 24, 27, 33, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 47, 53, 60, 61, 63, 67, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [12, 38, 90, 78, 53], ⟨29, true, (108993/1000000)⟩⟩, ⟨.polynomial 3, [92, 33, 90, 82, 59], ⟨235, true, (152867/1000000)⟩⟩, ⟨.polynomial 72, [93, 6, 90, 83, 60], ⟨239, true, (19/160)⟩⟩, ⟨.polynomial 5, [84, 76, 0, 77, 45], ⟨234, true, (5111/40000)⟩⟩, ⟨.polynomial 73, [0, 7, 83, 77, 55], ⟨346, true, (119233/1000000)⟩⟩, ⟨.polynomial 74, [11, 42, 78, 73, 54], ⟨479, true, (21943/200000)⟩⟩, ⟨.polynomial 13, [96, 43, 89, 86, 62], ⟨129, true, (97881/1000000)⟩⟩, ⟨.polynomial 14, [38, 74, 90, 79, 62], ⟨139, true, (53259/500000)⟩⟩]
def state13 : List Endpoint := [⟨139, true, (53259/500000)⟩, ⟨129, true, (97881/1000000)⟩, ⟨479, true, (21943/200000)⟩, ⟨346, true, (119233/1000000)⟩, ⟨234, true, (5111/40000)⟩, ⟨239, true, (19/160)⟩, ⟨235, true, (152867/1000000)⟩, ⟨29, true, (108993/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [95, 85, 24, 87, 25], ⟨26, true, (144363/1000000)⟩⟩, ⟨.polynomial 75, [88, 10, 86, 12, 32], ⟨456, true, (30793/250000)⟩⟩, ⟨.polynomial 17, [96, 86, 95, 18, 25], ⟨27, true, (150819/1000000)⟩⟩, ⟨.polynomial 76, [11, 76, 21, 82, 35], ⟨67, true, (131631/1000000)⟩⟩, ⟨.polynomial 77, [18, 46, 17, 80, 34], ⟨478, true, (19097/125000)⟩⟩, ⟨.polynomial 78, [19, 78, 84, 0, 37], ⟨467, true, (114317/1000000)⟩⟩, ⟨.polynomial 19, [20, 76, 19, 8, 57], ⟨478, true, (86313/500000)⟩⟩, ⟨.polynomial 23, [88, 82, 7, 84, 60], ⟨149, true, (9887/100000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (9887/100000)⟩, ⟨478, true, (86313/500000)⟩, ⟨467, true, (114317/1000000)⟩, ⟨478, true, (19097/125000)⟩, ⟨67, true, (131631/1000000)⟩, ⟨27, true, (150819/1000000)⟩, ⟨456, true, (30793/250000)⟩, ⟨26, true, (144363/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 25, [8, 78, 20, 43, 59], ⟨189, true, (61377/500000)⟩⟩, ⟨.polynomial 28, [52, 13, 88, 97, 30, 96, 69], ⟨136, true, (87993/500000)⟩⟩, ⟨.polynomial 29, [89, 96, 82, 14, 54, 97, 70], ⟨369, true, (10233/62500)⟩⟩, ⟨.polynomial 79, [93, 37, 21, 45, 23, 98, 67], ⟨268, true, (109787/1000000)⟩⟩, ⟨.polynomial 80, [18, 88, 96, 95, 45, 90, 73], ⟨357, true, (52699/500000)⟩⟩, ⟨.polynomial 32, [54, 5, 83, 101, 28, 89, 61], ⟨279, true, (173629/1000000)⟩⟩, ⟨.polynomial 33, [27, 6, 84, 97, 26, 90, 62], ⟨379, true, (2163/12500)⟩⟩, ⟨.polynomial 35, [19, 87, 101, 94, 20, 9, 71], ⟨267, true, (110403/1000000)⟩⟩]
def state15 : List Endpoint := [⟨267, true, (110403/1000000)⟩, ⟨379, true, (2163/12500)⟩, ⟨279, true, (173629/1000000)⟩, ⟨357, true, (52699/500000)⟩, ⟨268, true, (109787/1000000)⟩, ⟨369, true, (10233/62500)⟩, ⟨136, true, (87993/500000)⟩, ⟨189, true, (61377/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [99, 88, 8, 95, 16, 10, 72], ⟨167, true, (10539/100000)⟩⟩, ⟨.polynomial 37, [114, 90, 4, 107, 110, 46, 54], ⟨568, true, (125841/1000000)⟩⟩, ⟨.polynomial 41, [21, 88, 97, 28, 32, 89, 68], ⟨467, true, (31047/250000)⟩⟩, ⟨.polynomial 42, [18, 114, 106], ⟨24, true, (330363/1000000)⟩⟩, ⟨.polynomial 81, [17, 113, 104], ⟨25, true, (336819/1000000)⟩⟩, ⟨.polynomial 44, [17, 111, 94], ⟨78, true, (317631/1000000)⟩⟩, ⟨.polynomial 82, [109, 107, 20], ⟨245, true, (77293/250000)⟩⟩, ⟨.polynomial 45, [110, 7, 4], ⟨247, true, (327591/1000000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (327591/1000000)⟩, ⟨245, true, (77293/250000)⟩, ⟨78, true, (317631/1000000)⟩, ⟨25, true, (336819/1000000)⟩, ⟨24, true, (330363/1000000)⟩, ⟨467, true, (31047/250000)⟩, ⟨568, true, (125841/1000000)⟩, ⟨167, true, (10539/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [109, 12, 6], ⟨258, true, (82157/250000)⟩⟩, ⟨.polynomial 49, [28, 104, 6], ⟨347, true, (336421/1000000)⟩⟩, ⟨.polynomial 50, [82, 11, 28], ⟨347, false, (532441/1000000)⟩⟩, ⟨.polynomial 51, [80, 12, 55], ⟨357, false, (453651/1000000)⟩⟩, ⟨.polynomial 52, [104, 9, 11], ⟨146, true, (161289/500000)⟩⟩, ⟨.polynomial 53, [10, 31, 101], ⟨469, true, (326903/1000000)⟩⟩, ⟨.polynomial 54, [43, 66], ⟨38, true, (60177/500000)⟩⟩, ⟨.polynomial 83, [50, 96], ⟨15, true, (71787/500000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (71787/500000)⟩, ⟨38, true, (60177/500000)⟩, ⟨469, true, (326903/1000000)⟩, ⟨146, true, (161289/500000)⟩, ⟨357, false, (453651/1000000)⟩, ⟨347, false, (532441/1000000)⟩, ⟨347, true, (336421/1000000)⟩, ⟨258, true, (82157/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨15, true, (71787/500000)⟩, ⟨38, true, (60177/500000)⟩, ⟨469, true, (326903/1000000)⟩, ⟨146, true, (161289/500000)⟩, ⟨357, false, (453651/1000000)⟩, ⟨347, false, (532441/1000000)⟩, ⟨347, true, (336421/1000000)⟩, ⟨258, true, (82157/250000)⟩, ⟨247, true, (327591/1000000)⟩, ⟨245, true, (77293/250000)⟩, ⟨78, true, (317631/1000000)⟩, ⟨25, true, (336819/1000000)⟩, ⟨24, true, (330363/1000000)⟩, ⟨467, true, (31047/250000)⟩, ⟨568, true, (125841/1000000)⟩, ⟨167, true, (10539/100000)⟩, ⟨267, true, (110403/1000000)⟩, ⟨379, true, (2163/12500)⟩, ⟨279, true, (173629/1000000)⟩, ⟨357, true, (52699/500000)⟩, ⟨369, true, (10233/62500)⟩, ⟨136, true, (87993/500000)⟩, ⟨189, true, (61377/500000)⟩, ⟨149, true, (9887/100000)⟩, ⟨478, true, (86313/500000)⟩, ⟨27, true, (150819/1000000)⟩, ⟨139, true, (53259/500000)⟩, ⟨129, true, (97881/1000000)⟩, ⟨234, true, (5111/40000)⟩, ⟨239, true, (19/160)⟩, ⟨235, true, (152867/1000000)⟩, ⟨29, true, (108993/1000000)⟩, ⟨569, true, (156149/500000)⟩, ⟨378, true, (77531/250000)⟩, ⟨146, false, (69071/125000)⟩, ⟨14, true, (16171/50000)⟩, ⟨137, true, (216711/1000000)⟩, ⟨127, true, (227389/1000000)⟩, ⟨457, false, (248563/1000000)⟩, ⟨56, true, (2921/8000)⟩, ⟨269, true, (6729/31250)⟩, ⟨126, true, (230927/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (39561461/125500000)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (27899808958639/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 29, 32, 33, 36, 37, 38, 39, 41, 45, 49, 51, 53, 54, 55, 56, 58, 59, 69, 70, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [33, 4], ⟨358, true, (172599/1000000)⟩⟩, ⟨.polynomial 56, [29], ⟨123, true, (5111/40000)⟩⟩, ⟨.polynomial 57, [2], ⟨13, true, (71787/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [68, 83, 92, 28, 91, 10], ⟨578, true, (17229/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [62, 18, 90, 43, 99, 34, 89], ⟨236, true, (12419/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [63, 1, 15, 94, 98, 6], ⟨37, true, (118693/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [64, 2, 16, 95, 101, 36, 91], ⟨237, true, (22939/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [65, 3, 17, 96, 70, 6], ⟨357, false, (8951/20000)⟩⟩]
def state18 : List Endpoint := [⟨357, false, (8951/20000)⟩, ⟨237, true, (22939/200000)⟩, ⟨37, true, (118693/500000)⟩, ⟨236, true, (12419/125000)⟩, ⟨578, true, (17229/125000)⟩, ⟨13, true, (71787/500000)⟩, ⟨123, true, (5111/40000)⟩, ⟨358, true, (172599/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [66, 4, 18, 97, 70, 58], ⟨378, false, (48003/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [67, 5, 19, 98, 96, 80, 31], ⟨179, true, (96157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [67, 13, 51, 93, 65, 37], ⟨269, false, (450531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [68, 14, 52, 94, 20, 85], ⟨456, true, (126889/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [69, 84, 49, 20, 94, 35], ⟨479, true, (110589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [69, 26, 29, 96, 98, 91, 46], ⟨368, true, (32333/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [69, 16, 54, 97, 42, 91], ⟨346, true, (30323/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [70, 2, 33, 23, 109, 50, 102], ⟨17, true, (27729/200000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (27729/200000)⟩, ⟨346, true, (30323/250000)⟩, ⟨368, true, (32333/250000)⟩, ⟨479, true, (110589/1000000)⟩, ⟨456, true, (126889/1000000)⟩, ⟨269, false, (450531/1000000)⟩, ⟨179, true, (96157/1000000)⟩, ⟨378, false, (48003/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [69, 88, 52, 22, 111, 28, 110], ⟨27, true, (151687/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [70, 89, 53, 23, 94, 40], ⟨479, true, (22317/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [23, 31, 93, 3, 113, 30, 1], ⟨26, true, (36957/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [24, 32, 94, 4, 16, 54, 3], ⟨16, true, (43017/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [25, 33, 95, 5, 18, 104, 57], ⟨126, true, (31171/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [26, 34, 96, 6, 50, 103, 39], ⟨269, true, (14483/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [27, 35, 97, 7, 76, 60], ⟨456, false, (283791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [75, 25, 43, 8, 75], ⟨469, false, (8284/15625)⟩⟩]
def state20 : List Endpoint := [⟨469, false, (8284/15625)⟩, ⟨456, false, (283791/1000000)⟩, ⟨269, true, (14483/62500)⟩, ⟨126, true, (31171/125000)⟩, ⟨16, true, (43017/250000)⟩, ⟨26, true, (36957/250000)⟩, ⟨479, true, (22317/200000)⟩, ⟨27, true, (151687/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [76, 26, 44, 9, 73, 70], ⟨569, false, (553031/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [77, 7, 42, 31, 20, 108, 14], ⟨267, false, (259889/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [17, 95, 12, 101, 119, 115, 114], ⟨56, true, (366127/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [18, 96, 13, 102, 21, 37], ⟨67, true, (134409/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [62, 43, 41, 100, 71, 5], ⟨457, false, (2439/10000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [63, 44, 42, 101, 102, 100, 61], ⟨579, true, (32477/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [6, 98, 12, 43, 65, 10, 117], ⟨17, true, (7503/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [7, 99, 13, 44, 115, 10, 58], ⟨127, true, (234331/1000000)⟩⟩]
def state21 : List Endpoint := [⟨127, true, (234331/1000000)⟩, ⟨17, true, (7503/50000)⟩, ⟨579, true, (32477/250000)⟩, ⟨457, false, (2439/10000)⟩, ⟨67, true, (134409/1000000)⟩, ⟨56, true, (366127/1000000)⟩, ⟨267, false, (259889/1000000)⟩, ⟨569, false, (553031/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨127, true, (234331/1000000)⟩, ⟨17, true, (7503/50000)⟩, ⟨579, true, (32477/250000)⟩, ⟨457, false, (2439/10000)⟩, ⟨67, true, (134409/1000000)⟩, ⟨56, true, (366127/1000000)⟩, ⟨267, false, (259889/1000000)⟩, ⟨569, false, (553031/1000000)⟩, ⟨469, false, (8284/15625)⟩, ⟨456, false, (283791/1000000)⟩, ⟨269, true, (14483/62500)⟩, ⟨126, true, (31171/125000)⟩, ⟨26, true, (36957/250000)⟩, ⟨479, true, (22317/200000)⟩, ⟨346, true, (30323/250000)⟩, ⟨368, true, (32333/250000)⟩, ⟨456, true, (126889/1000000)⟩, ⟨269, false, (450531/1000000)⟩, ⟨179, true, (96157/1000000)⟩, ⟨378, false, (48003/125000)⟩, ⟨357, false, (8951/20000)⟩, ⟨237, true, (22939/200000)⟩, ⟨13, true, (71787/500000)⟩, ⟨358, true, (172599/1000000)⟩, ⟨38, true, (60177/500000)⟩, ⟨247, true, (327591/1000000)⟩, ⟨25, true, (336819/1000000)⟩, ⟨467, true, (31047/250000)⟩, ⟨167, true, (10539/100000)⟩, ⟨379, true, (2163/12500)⟩, ⟨357, true, (52699/500000)⟩, ⟨369, true, (10233/62500)⟩, ⟨136, true, (87993/500000)⟩, ⟨149, true, (9887/100000)⟩, ⟨478, true, (86313/500000)⟩, ⟨139, true, (53259/500000)⟩, ⟨129, true, (97881/1000000)⟩, ⟨29, true, (108993/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (39561461/125500000)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 20, 21, 22, 23, 24, 25, 29, 31, 33, 40, 43, 45, 47, 49, 51, 52, 53, 55, 56, 58, 59, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [8, 62, 13, 27, 73, 32, 35], ⟨137, true, (224191/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [8, 63, 3, 65, 27, 13, 38], ⟨27, true, (156427/1000000)⟩⟩, ⟨.polynomial 59, [14, 87, 79], ⟨24, true, (83457/250000)⟩⟩, ⟨.polynomial 84, [1, 86, 77], ⟨25, true, (342427/1000000)⟩⟩, ⟨.polynomial 60, [88, 5, 70], ⟨14, true, (16803/50000)⟩⟩, ⟨.polynomial 61, [9, 85, 68], ⟨78, true, (320409/1000000)⟩⟩, ⟨.polynomial 85, [83, 81, 22], ⟨245, true, (312889/1000000)⟩⟩, ⟨.polynomial 62, [59, 84, 18], ⟨146, false, (534127/1000000)⟩⟩]
def state22 : List Endpoint := [⟨146, false, (534127/1000000)⟩, ⟨245, true, (312889/1000000)⟩, ⟨78, true, (320409/1000000)⟩, ⟨14, true, (16803/50000)⟩, ⟨25, true, (342427/1000000)⟩, ⟨24, true, (83457/250000)⟩, ⟨27, true, (156427/1000000)⟩, ⟨137, true, (224191/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 86, [60, 8, 74], ⟨247, false, (137291/250000)⟩⟩, ⟨.polynomial 65, [23, 78, 36], ⟨347, true, (4231/12500)⟩⟩, ⟨.polynomial 87, [58, 0, 23], ⟨379, false, (365131/1000000)⟩⟩, ⟨.polynomial 66, [80, 26, 74], ⟨378, true, (78833/250000)⟩⟩, ⟨.polynomial 67, [27, 43, 73], ⟨389, true, (19303/50000)⟩⟩, ⟨.polynomial 68, [40, 26, 75], ⟨469, true, (328773/1000000)⟩⟩, ⟨.polynomial 69, [48, 27, 74], ⟨489, true, (377211/1000000)⟩⟩, ⟨.polynomial 70, [79, 17, 77], ⟨569, true, (78977/250000)⟩⟩]
def state23 : List Endpoint := [⟨569, true, (78977/250000)⟩, ⟨489, true, (377211/1000000)⟩, ⟨469, true, (328773/1000000)⟩, ⟨389, true, (19303/50000)⟩, ⟨378, true, (78833/250000)⟩, ⟨379, false, (365131/1000000)⟩, ⟨347, true, (4231/12500)⟩, ⟨247, false, (137291/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 88, [105, 98, 12, 40, 74], ⟨28, true, (7541/62500)⟩⟩, ⟨.polynomial 0, [104, 11, 41, 100, 70], ⟨37, true, (239351/1000000)⟩⟩, ⟨.polynomial 71, [15, 54, 106, 94, 70], ⟨29, true, (27729/250000)⟩⟩, ⟨.polynomial 3, [108, 42, 106, 98, 76], ⟨235, true, (159063/1000000)⟩⟩, ⟨.polynomial 72, [109, 7, 106, 99, 77], ⟨239, true, (120499/1000000)⟩⟩, ⟨.polynomial 5, [100, 92, 0, 93, 64], ⟨234, true, (2561/20000)⟩⟩, ⟨.polynomial 73, [0, 8, 99, 93, 73], ⟨346, true, (30417/250000)⟩⟩, ⟨.polynomial 74, [13, 56, 94, 89, 72], ⟨479, true, (111817/1000000)⟩⟩]
def state24 : List Endpoint := [⟨479, true, (111817/1000000)⟩, ⟨346, true, (30417/250000)⟩, ⟨234, true, (2561/20000)⟩, ⟨239, true, (120499/1000000)⟩, ⟨235, true, (159063/1000000)⟩, ⟨29, true, (27729/250000)⟩, ⟨37, true, (239351/1000000)⟩, ⟨28, true, (7541/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 13, [112, 57, 105, 102, 79], ⟨129, true, (3917/40000)⟩⟩, ⟨.polynomial 14, [47, 90, 106, 95, 79], ⟨139, true, (107571/1000000)⟩⟩, ⟨.polynomial 16, [111, 101, 31, 103, 35], ⟨26, true, (75229/500000)⟩⟩, ⟨.polynomial 75, [104, 11, 102, 13, 44], ⟨456, true, (133077/1000000)⟩⟩, ⟨.polynomial 17, [112, 102, 111, 53, 31], ⟨27, true, (40093/250000)⟩⟩, ⟨.polynomial 76, [11, 92, 23, 98, 48], ⟨67, true, (67779/500000)⟩⟩, ⟨.polynomial 19, [20, 90, 18, 6, 19], ⟨478, true, (91389/500000)⟩⟩, ⟨.polynomial 89, [61, 91, 19, 33, 20], ⟨578, true, (27807/200000)⟩⟩]
def state25 : List Endpoint := [⟨578, true, (27807/200000)⟩, ⟨478, true, (91389/500000)⟩, ⟨67, true, (67779/500000)⟩, ⟨27, true, (40093/250000)⟩, ⟨456, true, (133077/1000000)⟩, ⟨26, true, (75229/500000)⟩, ⟨139, true, (107571/1000000)⟩, ⟨129, true, (3917/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [103, 97, 6, 99, 77], ⟨149, true, (99/1000)⟩⟩, ⟨.polynomial 25, [7, 93, 20, 51, 22], ⟨189, true, (129067/1000000)⟩⟩, ⟨.polynomial 28, [62, 12, 103, 112, 33, 111, 25], ⟨136, true, (45017/250000)⟩⟩, ⟨.polynomial 29, [104, 111, 97, 13, 64, 112, 26], ⟨369, true, (42129/250000)⟩⟩, ⟨.polynomial 80, [16, 102, 110, 109, 57, 104, 88], ⟨357, true, (4267/40000)⟩⟩, ⟨.polynomial 33, [25, 4, 97, 110, 24, 103, 78], ⟨379, true, (87427/500000)⟩⟩, ⟨.polynomial 90, [127, 101, 117, 8, 21, 107, 44], ⟨38, true, (31241/250000)⟩⟩, ⟨.polynomial 35, [17, 101, 115, 108, 18, 66, 87], ⟨267, true, (56069/500000)⟩⟩]
def state26 : List Endpoint := [⟨267, true, (56069/500000)⟩, ⟨38, true, (31241/250000)⟩, ⟨379, true, (87427/500000)⟩, ⟨357, true, (4267/40000)⟩, ⟨369, true, (42129/250000)⟩, ⟨136, true, (45017/250000)⟩, ⟨189, true, (129067/1000000)⟩, ⟨149, true, (99/1000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨267, true, (56069/500000)⟩, ⟨38, true, (31241/250000)⟩, ⟨379, true, (87427/500000)⟩, ⟨357, true, (4267/40000)⟩, ⟨369, true, (42129/250000)⟩, ⟨136, true, (45017/250000)⟩, ⟨189, true, (129067/1000000)⟩, ⟨149, true, (99/1000)⟩, ⟨578, true, (27807/200000)⟩, ⟨478, true, (91389/500000)⟩, ⟨67, true, (67779/500000)⟩, ⟨27, true, (40093/250000)⟩, ⟨456, true, (133077/1000000)⟩, ⟨26, true, (75229/500000)⟩, ⟨139, true, (107571/1000000)⟩, ⟨129, true, (3917/40000)⟩, ⟨479, true, (111817/1000000)⟩, ⟨346, true, (30417/250000)⟩, ⟨234, true, (2561/20000)⟩, ⟨239, true, (120499/1000000)⟩, ⟨235, true, (159063/1000000)⟩, ⟨29, true, (27729/250000)⟩, ⟨569, true, (78977/250000)⟩, ⟨489, true, (377211/1000000)⟩, ⟨378, true, (78833/250000)⟩, ⟨347, true, (4231/12500)⟩, ⟨247, false, (137291/250000)⟩, ⟨146, false, (534127/1000000)⟩, ⟨245, true, (312889/1000000)⟩, ⟨14, true, (16803/50000)⟩, ⟨137, true, (224191/1000000)⟩, ⟨127, true, (234331/1000000)⟩, ⟨17, true, (7503/50000)⟩, ⟨579, true, (32477/250000)⟩, ⟨457, false, (2439/10000)⟩, ⟨456, false, (283791/1000000)⟩, ⟨269, true, (14483/62500)⟩, ⟨126, true, (31171/125000)⟩, ⟨357, false, (8951/20000)⟩, ⟨467, true, (31047/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (39561461/125500000)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 28, 30, 31, 32, 33, 35, 39, 40, 41, 42, 43, 49, 50, 51, 60, 67, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [75, 64, 7, 71, 14, 39, 50], ⟨167, true, (21371/200000)⟩⟩, ⟨.polynomial 91, [29, 65, 78, 17, 80, 34, 36], ⟨279, true, (727/4000)⟩⟩, ⟨.polynomial 41, [19, 64, 73, 25, 27, 65, 47], ⟨467, true, (32911/250000)⟩⟩, ⟨.polynomial 42, [16, 90, 82], ⟨24, true, (168229/500000)⟩⟩, ⟨.polynomial 81, [15, 89, 80], ⟨25, true, (86593/250000)⟩⟩, ⟨.polynomial 44, [15, 87, 70], ⟨78, true, (160779/500000)⟩⟩, ⟨.polynomial 82, [85, 83, 18], ⟨245, true, (319077/1000000)⟩⟩, ⟨.polynomial 45, [86, 7, 4], ⟨247, true, (168391/500000)⟩⟩]
def state27 : List Endpoint := [⟨247, true, (168391/500000)⟩, ⟨245, true, (319077/1000000)⟩, ⟨78, true, (160779/500000)⟩, ⟨25, true, (86593/250000)⟩, ⟨24, true, (168229/500000)⟩, ⟨467, true, (32911/250000)⟩, ⟨279, true, (727/4000)⟩, ⟨167, true, (21371/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [25, 79, 5], ⟨347, true, (43289/125000)⟩⟩, ⟨.polynomial 50, [59, 11, 25], ⟨347, false, (21141/40000)⟩⟩, ⟨.polynomial 52, [78, 7, 9], ⟨146, true, (331499/1000000)⟩⟩, ⟨.polynomial 53, [8, 27, 75], ⟨469, true, (336461/1000000)⟩⟩, ⟨.polynomial 83, [41, 70], ⟨15, true, (29837/200000)⟩⟩, ⟨.polynomial 55, [37, 51], ⟨358, true, (88689/500000)⟩⟩, ⟨.polynomial 56, [32], ⟨123, true, (2561/20000)⟩⟩, ⟨.polynomial 57, [2], ⟨13, true, (29837/200000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (29837/200000)⟩, ⟨123, true, (2561/20000)⟩, ⟨358, true, (88689/500000)⟩, ⟨15, true, (29837/200000)⟩, ⟨469, true, (336461/1000000)⟩, ⟨146, true, (331499/1000000)⟩, ⟨347, false, (21141/40000)⟩, ⟨347, true, (43289/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [71, 24, 10, 101, 105, 17], ⟨37, true, (60163/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [72, 25, 11, 102, 108, 37, 98], ⟨237, true, (29309/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [73, 26, 12, 103, 78, 4], ⟨357, false, (110779/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [74, 27, 13, 104, 78, 67], ⟨378, false, (383651/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 28, 14, 105, 103, 87, 26], ⟨179, true, (48413/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [75, 10, 58, 100, 74, 36], ⟨269, false, (88321/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [76, 11, 59, 101, 15, 92], ⟨456, true, (66891/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [77, 91, 54, 15, 8, 74], ⟨137, false, (216563/500000)⟩⟩]
def state29 : List Endpoint := [⟨137, false, (216563/500000)⟩, ⟨456, true, (66891/500000)⟩, ⟨269, false, (88321/200000)⟩, ⟨179, true, (48413/500000)⟩, ⟨378, false, (383651/1000000)⟩, ⟨357, false, (110779/250000)⟩, ⟨237, true, (29309/250000)⟩, ⟨37, true, (60163/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [50, 21, 24, 103, 105, 98, 48], ⟨368, true, (130651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [78, 13, 61, 104, 43, 98], ⟨346, true, (122791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [77, 94, 56, 17, 44, 80], ⟨247, false, (545717/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [78, 95, 57, 18, 100, 34], ⟨479, true, (7047/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [18, 25, 99, 2, 119, 24, 39], ⟨26, true, (151491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [19, 26, 100, 3, 13, 58, 61], ⟨16, true, (182271/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [20, 27, 101, 4, 15, 110, 61], ⟨126, true, (252327/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [21, 28, 102, 5, 50, 109, 29], ⟨269, true, (235643/1000000)⟩⟩]
def state30 : List Endpoint := [⟨269, true, (235643/1000000)⟩, ⟨126, true, (252327/1000000)⟩, ⟨16, true, (182271/1000000)⟩, ⟨26, true, (151491/1000000)⟩, ⟨479, true, (7047/62500)⟩, ⟨247, false, (545717/1000000)⟩, ⟨346, true, (122791/1000000)⟩, ⟨368, true, (130651/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨269, true, (235643/1000000)⟩, ⟨126, true, (252327/1000000)⟩, ⟨16, true, (182271/1000000)⟩, ⟨26, true, (151491/1000000)⟩, ⟨479, true, (7047/62500)⟩, ⟨247, false, (545717/1000000)⟩, ⟨346, true, (122791/1000000)⟩, ⟨368, true, (130651/1000000)⟩, ⟨137, false, (216563/500000)⟩, ⟨456, true, (66891/500000)⟩, ⟨269, false, (88321/200000)⟩, ⟨179, true, (48413/500000)⟩, ⟨378, false, (383651/1000000)⟩, ⟨357, false, (110779/250000)⟩, ⟨237, true, (29309/250000)⟩, ⟨37, true, (60163/250000)⟩, ⟨13, true, (29837/200000)⟩, ⟨358, true, (88689/500000)⟩, ⟨469, true, (336461/1000000)⟩, ⟨347, false, (21141/40000)⟩, ⟨247, true, (168391/500000)⟩, ⟨78, true, (160779/500000)⟩, ⟨25, true, (86593/250000)⟩, ⟨467, true, (32911/250000)⟩, ⟨167, true, (21371/200000)⟩, ⟨38, true, (31241/250000)⟩, ⟨379, true, (87427/500000)⟩, ⟨357, true, (4267/40000)⟩, ⟨369, true, (42129/250000)⟩, ⟨136, true, (45017/250000)⟩, ⟨149, true, (99/1000)⟩, ⟨478, true, (91389/500000)⟩, ⟨139, true, (107571/1000000)⟩, ⟨129, true, (3917/40000)⟩, ⟨29, true, (27729/250000)⟩, ⟨569, true, (78977/250000)⟩, ⟨146, false, (534127/1000000)⟩, ⟨14, true, (16803/50000)⟩, ⟨457, false, (2439/10000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (39561461/125500000)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 27, 29, 31, 33, 34, 35, 36, 37, 39, 41, 46, 47, 53, 54, 59, 61, 66, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [19, 23, 70, 6, 51, 38], ⟨456, false, (14081/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [50, 19, 29, 7, 50], ⟨469, false, (523889/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [51, 20, 30, 8, 48, 45], ⟨569, false, (21963/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [15, 67, 10, 73, 91, 87, 86], ⟨56, true, (366393/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [16, 68, 11, 74, 19, 25], ⟨67, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [41, 29, 28, 72, 45, 4], ⟨457, false, (240539/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [42, 30, 29, 73, 74, 72, 41], ⟨579, true, (131811/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 70, 11, 30, 44, 9, 89], ⟨17, true, (971/6250)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (971/6250)⟩, ⟨579, true, (131811/1000000)⟩, ⟨457, false, (240539/1000000)⟩, ⟨67, true, (34071/250000)⟩, ⟨56, true, (366393/1000000)⟩, ⟨569, false, (21963/40000)⟩, ⟨469, false, (523889/1000000)⟩, ⟨456, false, (14081/50000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 71, 12, 31, 87, 9, 41], ⟨127, true, (236969/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,6, true⟩, [7, 72, 13, 32, 87, 19], ⟨267, false, (12583/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [8, 73, 14, 33, 84, 39, 42], ⟨137, true, (9091/40000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [8, 74, 4, 76, 33, 14, 45], ⟨27, true, (20067/125000)⟩⟩, ⟨.polynomial 84, [0, 96, 87], ⟨25, true, (43317/125000)⟩⟩, ⟨.polynomial 60, [98, 5, 80], ⟨14, true, (4267/12500)⟩⟩, ⟨.polynomial 61, [9, 95, 78], ⟨78, true, (80571/250000)⟩⟩, ⟨.polynomial 85, [93, 91, 24], ⟨245, true, (159891/500000)⟩⟩]
def state32 : List Endpoint := [⟨245, true, (159891/500000)⟩, ⟨78, true, (80571/250000)⟩, ⟨14, true, (4267/12500)⟩, ⟨25, true, (43317/125000)⟩, ⟨27, true, (20067/125000)⟩, ⟨137, true, (9091/40000)⟩, ⟨267, false, (12583/50000)⟩, ⟨127, true, (236969/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 62, [69, 94, 17], ⟨146, false, (16599/31250)⟩⟩, ⟨.polynomial 65, [23, 87, 40], ⟨347, true, (69487/200000)⟩⟩, ⟨.polynomial 87, [67, 0, 22], ⟨379, false, (355009/1000000)⟩⟩, ⟨.polynomial 66, [89, 26, 83], ⟨378, true, (316651/1000000)⟩⟩, ⟨.polynomial 67, [27, 48, 82], ⟨389, true, (392167/1000000)⟩⟩, ⟨.polynomial 68, [44, 25, 84], ⟨469, true, (84349/250000)⟩⟩, ⟨.polynomial 69, [53, 26, 83], ⟨489, true, (38853/100000)⟩⟩, ⟨.polynomial 70, [88, 16, 86], ⟨569, true, (317811/1000000)⟩⟩]
def state33 : List Endpoint := [⟨569, true, (317811/1000000)⟩, ⟨489, true, (38853/100000)⟩, ⟨469, true, (84349/250000)⟩, ⟨389, true, (392167/1000000)⟩, ⟨378, true, (316651/1000000)⟩, ⟨379, false, (355009/1000000)⟩, ⟨347, true, (69487/200000)⟩, ⟨146, false, (16599/31250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 88, [114, 107, 11, 49, 83], ⟨28, true, (123043/1000000)⟩⟩, ⟨.polynomial 0, [113, 10, 50, 109, 79], ⟨37, true, (120583/500000)⟩⟩, ⟨.polynomial 3, [116, 43, 114, 106, 84], ⟨235, true, (80011/500000)⟩⟩, ⟨.polynomial 72, [117, 6, 114, 107, 85], ⟨239, true, (4869/40000)⟩⟩, ⟨.polynomial 5, [108, 100, 0, 101, 72], ⟨234, true, (128243/1000000)⟩⟩, ⟨.polynomial 73, [0, 7, 107, 101, 81], ⟨346, true, (61501/500000)⟩⟩, ⟨.polynomial 13, [119, 60, 112, 109, 86], ⟨129, true, (97941/1000000)⟩⟩, ⟨.polynomial 14, [47, 97, 113, 102, 86], ⟨139, true, (108361/1000000)⟩⟩]
def state34 : List Endpoint := [⟨139, true, (108361/1000000)⟩, ⟨129, true, (97941/1000000)⟩, ⟨346, true, (61501/500000)⟩, ⟨234, true, (128243/1000000)⟩, ⟨239, true, (4869/40000)⟩, ⟨235, true, (80011/500000)⟩, ⟨37, true, (120583/500000)⟩, ⟨28, true, (123043/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 75, [110, 8, 108, 10, 42], ⟨456, true, (137983/1000000)⟩⟩, ⟨.polynomial 17, [118, 108, 117, 53, 27], ⟨27, true, (166167/1000000)⟩⟩, ⟨.polynomial 76, [8, 98, 19, 104, 46], ⟨67, true, (17073/125000)⟩⟩, ⟨.polynomial 92, [17, 46, 61, 102, 43], ⟨479, true, (115213/1000000)⟩⟩, ⟨.polynomial 19, [18, 97, 16, 0, 17], ⟨478, true, (9689/50000)⟩⟩, ⟨.polynomial 89, [64, 98, 17, 30, 18], ⟨578, true, (72757/500000)⟩⟩, ⟨.polynomial 23, [110, 104, 6, 106, 84], ⟨149, true, (99097/1000000)⟩⟩, ⟨.polynomial 25, [7, 100, 18, 50, 20], ⟨189, true, (135347/1000000)⟩⟩]
def state35 : List Endpoint := [⟨189, true, (135347/1000000)⟩, ⟨149, true, (99097/1000000)⟩, ⟨578, true, (72757/500000)⟩, ⟨478, true, (9689/50000)⟩, ⟨479, true, (115213/1000000)⟩, ⟨67, true, (17073/125000)⟩, ⟨27, true, (166167/1000000)⟩, ⟨456, true, (137983/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨189, true, (135347/1000000)⟩, ⟨149, true, (99097/1000000)⟩, ⟨578, true, (72757/500000)⟩, ⟨478, true, (9689/50000)⟩, ⟨479, true, (115213/1000000)⟩, ⟨67, true, (17073/125000)⟩, ⟨27, true, (166167/1000000)⟩, ⟨456, true, (137983/1000000)⟩, ⟨139, true, (108361/1000000)⟩, ⟨129, true, (97941/1000000)⟩, ⟨346, true, (61501/500000)⟩, ⟨234, true, (128243/1000000)⟩, ⟨239, true, (4869/40000)⟩, ⟨235, true, (80011/500000)⟩, ⟨28, true, (123043/1000000)⟩, ⟨569, true, (317811/1000000)⟩, ⟨489, true, (38853/100000)⟩, ⟨389, true, (392167/1000000)⟩, ⟨378, true, (316651/1000000)⟩, ⟨347, true, (69487/200000)⟩, ⟨146, false, (16599/31250)⟩, ⟨245, true, (159891/500000)⟩, ⟨14, true, (4267/12500)⟩, ⟨137, true, (9091/40000)⟩, ⟨267, false, (12583/50000)⟩, ⟨127, true, (236969/1000000)⟩, ⟨17, true, (971/6250)⟩, ⟨579, true, (131811/1000000)⟩, ⟨457, false, (240539/1000000)⟩, ⟨56, true, (366393/1000000)⟩, ⟨456, false, (14081/50000)⟩, ⟨269, true, (235643/1000000)⟩, ⟨126, true, (252327/1000000)⟩, ⟨247, false, (545717/1000000)⟩, ⟨368, true, (130651/1000000)⟩, ⟨357, false, (110779/250000)⟩, ⟨237, true, (29309/250000)⟩, ⟨467, true, (32911/250000)⟩, ⟨167, true, (21371/200000)⟩, ⟨379, true, (87427/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 24, 26, 29, 30, 31, 32, 33, 34, 36, 39, 40, 41, 45, 47, 53, 54, 63, 64, 66, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 28, [38, 11, 70, 79, 23, 78, 33], ⟨136, true, (5691/31250)⟩⟩, ⟨.polynomial 29, [71, 78, 64, 12, 40, 79, 34], ⟨369, true, (169923/1000000)⟩⟩, ⟨.polynomial 80, [15, 69, 77, 76, 38, 71, 55], ⟨357, true, (21427/200000)⟩⟩, ⟨.polynomial 33, [21, 4, 64, 77, 20, 70, 46], ⟨379, true, (175823/1000000)⟩⟩, ⟨.polynomial 90, [94, 68, 84, 9, 18, 74, 28], ⟨38, true, (130311/1000000)⟩⟩, ⟨.polynomial 35, [16, 68, 82, 75, 17, 42, 54], ⟨267, true, (113461/1000000)⟩⟩, ⟨.polynomial 36, [80, 69, 7, 76, 14, 43, 55], ⟨167, true, (107977/1000000)⟩⟩, ⟨.polynomial 37, [95, 71, 4, 88, 91, 41, 47], ⟨568, true, (25413/200000)⟩⟩]
def state36 : List Endpoint := [⟨568, true, (25413/200000)⟩, ⟨167, true, (107977/1000000)⟩, ⟨267, true, (113461/1000000)⟩, ⟨38, true, (130311/1000000)⟩, ⟨379, true, (175823/1000000)⟩, ⟨357, true, (21427/200000)⟩, ⟨369, true, (169923/1000000)⟩, ⟨136, true, (5691/31250)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 91, [29, 71, 84, 12, 86, 35, 38], ⟨279, true, (187177/1000000)⟩⟩, ⟨.polynomial 41, [19, 70, 79, 25, 28, 71, 53], ⟨467, true, (135041/1000000)⟩⟩, ⟨.polynomial 81, [16, 94, 85], ⟨25, true, (352167/1000000)⟩⟩, ⟨.polynomial 44, [16, 92, 75], ⟨78, true, (40323/125000)⟩⟩, ⟨.polynomial 82, [90, 88, 19], ⟨245, true, (323983/1000000)⟩⟩, ⟨.polynomial 45, [91, 7, 3], ⟨247, true, (170751/500000)⟩⟩, ⟨.polynomial 49, [24, 84, 4], ⟨347, true, (351043/1000000)⟩⟩, ⟨.polynomial 50, [64, 11, 19], ⟨347, false, (1638/3125)⟩⟩]
def state37 : List Endpoint := [⟨347, false, (1638/3125)⟩, ⟨347, true, (351043/1000000)⟩, ⟨247, true, (170751/500000)⟩, ⟨245, true, (323983/1000000)⟩, ⟨78, true, (40323/125000)⟩, ⟨25, true, (352167/1000000)⟩, ⟨467, true, (135041/1000000)⟩, ⟨279, true, (187177/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 52, [83, 6, 9], ⟨146, true, (168009/500000)⟩⟩, ⟨.polynomial 53, [7, 21, 80], ⟨469, true, (171627/500000)⟩⟩, ⟨.polynomial 93, [21, 22, 79], ⟨489, true, (401993/1000000)⟩⟩, ⟨.polynomial 83, [41, 76], ⟨15, true, (75769/500000)⟩⟩, ⟨.polynomial 55, [38, 55], ⟨358, true, (44873/250000)⟩⟩, ⟨.polynomial 56, [32], ⟨123, true, (128243/1000000)⟩⟩, ⟨.polynomial 57, [2], ⟨13, true, (75769/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [77, 15, 104, 52, 105, 89, 23], ⟨169, true, (110701/1000000)⟩⟩]
def state38 : List Endpoint := [⟨169, true, (110701/1000000)⟩, ⟨13, true, (75769/500000)⟩, ⟨123, true, (128243/1000000)⟩, ⟨358, true, (44873/250000)⟩, ⟨15, true, (75769/500000)⟩, ⟨489, true, (401993/1000000)⟩, ⟨469, true, (171627/500000)⟩, ⟨146, true, (168009/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [78, 26, 12, 108, 112, 19], ⟨37, true, (48389/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [79, 27, 13, 109, 115, 38, 105], ⟨237, true, (58833/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [80, 28, 14, 110, 85, 5], ⟨357, false, (220933/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [81, 29, 15, 111, 85, 74], ⟨378, false, (191777/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [82, 30, 16, 112, 110, 94, 28], ⟨179, true, (97493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [82, 12, 61, 107, 81, 38], ⟨269, false, (87417/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [83, 97, 55, 16, 8, 80], ⟨137, false, (85677/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [64, 21, 25, 109, 111, 104, 49], ⟨368, true, (65557/500000)⟩⟩]
def state39 : List Endpoint := [⟨368, true, (65557/500000)⟩, ⟨137, false, (85677/200000)⟩, ⟨269, false, (87417/200000)⟩, ⟨179, true, (97493/1000000)⟩, ⟨378, false, (191777/500000)⟩, ⟨357, false, (220933/500000)⟩, ⟨237, true, (58833/500000)⟩, ⟨37, true, (48389/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨368, true, (65557/500000)⟩, ⟨137, false, (85677/200000)⟩, ⟨269, false, (87417/200000)⟩, ⟨179, true, (97493/1000000)⟩, ⟨378, false, (191777/500000)⟩, ⟨357, false, (220933/500000)⟩, ⟨237, true, (58833/500000)⟩, ⟨37, true, (48389/200000)⟩, ⟨169, true, (110701/1000000)⟩, ⟨13, true, (75769/500000)⟩, ⟨123, true, (128243/1000000)⟩, ⟨358, true, (44873/250000)⟩, ⟨489, true, (401993/1000000)⟩, ⟨469, true, (171627/500000)⟩, ⟨347, false, (1638/3125)⟩, ⟨347, true, (351043/1000000)⟩, ⟨247, true, (170751/500000)⟩, ⟨245, true, (323983/1000000)⟩, ⟨78, true, (40323/125000)⟩, ⟨25, true, (352167/1000000)⟩, ⟨467, true, (135041/1000000)⟩, ⟨279, true, (187177/1000000)⟩, ⟨167, true, (107977/1000000)⟩, ⟨38, true, (130311/1000000)⟩, ⟨379, true, (175823/1000000)⟩, ⟨357, true, (21427/200000)⟩, ⟨369, true, (169923/1000000)⟩, ⟨136, true, (5691/31250)⟩, ⟨149, true, (99097/1000000)⟩, ⟨479, true, (115213/1000000)⟩, ⟨139, true, (108361/1000000)⟩, ⟨234, true, (128243/1000000)⟩, ⟨239, true, (4869/40000)⟩, ⟨569, true, (317811/1000000)⟩, ⟨146, false, (16599/31250)⟩, ⟨14, true, (4267/12500)⟩, ⟨137, true, (9091/40000)⟩, ⟨127, true, (236969/1000000)⟩, ⟨17, true, (971/6250)⟩, ⟨457, false, (240539/1000000)⟩, ⟨269, true, (235643/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 33, 36, 40, 43, 44, 47, 52, 54, 55, 57, 58, 60, 63, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [53, 13, 40, 78, 31, 72], ⟨346, true, (123859/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [52, 69, 37, 16, 32, 55], ⟨247, false, (135653/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [16, 22, 72, 1, 11, 37, 40], ⟨16, true, (4653/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [17, 23, 73, 2, 13, 82, 40], ⟨126, true, (50863/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [18, 24, 74, 3, 36, 81, 25], ⟨269, true, (29841/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [19, 25, 75, 4, 57, 44], ⟨456, false, (279727/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [56, 19, 32, 5, 56], ⟨469, false, (260707/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [11, 72, 7, 77, 95, 91, 90], ⟨56, true, (183231/500000)⟩⟩]
def state40 : List Endpoint := [⟨56, true, (183231/500000)⟩, ⟨469, false, (260707/500000)⟩, ⟨456, false, (279727/1000000)⟩, ⟨269, true, (29841/125000)⟩, ⟨126, true, (50863/200000)⟩, ⟨16, true, (4653/25000)⟩, ⟨247, false, (135653/250000)⟩, ⟨346, true, (123859/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [12, 73, 8, 78, 15, 26], ⟨67, true, (1711/12500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [43, 31, 29, 77, 51, 3], ⟨457, false, (59799/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [44, 32, 30, 78, 79, 77, 43], ⟨579, true, (132361/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 75, 40, 31, 46, 8, 93], ⟨17, true, (157873/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,6, true⟩, [5, 76, 41, 32, 90, 14], ⟨267, false, (245959/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 77, 42, 33, 87, 40, 43], ⟨137, true, (28639/125000)⟩⟩, ⟨.polynomial 60, [99, 2, 82], ⟨14, true, (343873/1000000)⟩⟩, ⟨.polynomial 61, [6, 96, 80], ⟨78, true, (1009/3125)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (1009/3125)⟩, ⟨14, true, (343873/1000000)⟩, ⟨137, true, (28639/125000)⟩, ⟨267, false, (245959/1000000)⟩, ⟨17, true, (157873/1000000)⟩, ⟨579, true, (132361/1000000)⟩, ⟨457, false, (59799/250000)⟩, ⟨67, true, (1711/12500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 62, [70, 94, 12], ⟨146, false, (26459/50000)⟩⟩, ⟨.polynomial 65, [16, 87, 37], ⟨347, true, (3519/10000)⟩⟩, ⟨.polynomial 87, [68, 0, 47], ⟨379, false, (348083/1000000)⟩⟩, ⟨.polynomial 66, [89, 19, 84], ⟨378, true, (158557/500000)⟩⟩, ⟨.polynomial 67, [20, 46, 83], ⟨389, true, (394037/1000000)⟩⟩, ⟨.polynomial 70, [87, 10, 85], ⟨569, true, (318361/1000000)⟩⟩, ⟨.polynomial 88, [112, 105, 41, 45, 82], ⟨28, true, (62997/500000)⟩⟩, ⟨.polynomial 0, [111, 7, 46, 107, 78], ⟨37, true, (121077/500000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (121077/500000)⟩, ⟨28, true, (62997/500000)⟩, ⟨569, true, (318361/1000000)⟩, ⟨389, true, (394037/1000000)⟩, ⟨378, true, (158557/500000)⟩, ⟨379, false, (348083/1000000)⟩, ⟨347, true, (3519/10000)⟩, ⟨146, false, (26459/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 3, [114, 35, 112, 104, 83], ⟨235, true, (80223/500000)⟩⟩, ⟨.polynomial 72, [115, 4, 112, 105, 84], ⟨239, true, (1221/10000)⟩⟩, ⟨.polynomial 5, [106, 98, 0, 99, 71], ⟨234, true, (64151/500000)⟩⟩, ⟨.polynomial 73, [0, 40, 105, 99, 80], ⟨346, true, (61941/500000)⟩⟩, ⟨.polynomial 13, [117, 56, 110, 107, 85], ⟨129, true, (97953/1000000)⟩⟩, ⟨.polynomial 14, [38, 96, 111, 100, 85], ⟨139, true, (108693/1000000)⟩⟩, ⟨.polynomial 75, [108, 8, 106, 43, 32], ⟨456, true, (140773/1000000)⟩⟩, ⟨.polynomial 17, [116, 106, 115, 47, 21], ⟨27, true, (33787/200000)⟩⟩]
def state43 : List Endpoint := [⟨27, true, (33787/200000)⟩, ⟨456, true, (140773/1000000)⟩, ⟨139, true, (108693/1000000)⟩, ⟨129, true, (97953/1000000)⟩, ⟨346, true, (61941/500000)⟩, ⟨234, true, (64151/500000)⟩, ⟨239, true, (1221/10000)⟩, ⟨235, true, (80223/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 76, [8, 97, 16, 102, 36], ⟨67, true, (137003/1000000)⟩⟩, ⟨.polynomial 92, [15, 36, 57, 101, 34], ⟨479, true, (7391/62500)⟩⟩, ⟨.polynomial 19, [16, 96, 14, 0, 15], ⟨478, true, (100877/500000)⟩⟩, ⟨.polynomial 89, [60, 97, 15, 24, 16], ⟨578, true, (18651/125000)⟩⟩, ⟨.polynomial 23, [108, 103, 6, 105, 83], ⟨149, true, (49569/500000)⟩⟩, ⟨.polynomial 25, [7, 99, 16, 40, 18], ⟨189, true, (34851/250000)⟩⟩, ⟨.polynomial 29, [108, 115, 102, 11, 62, 116, 36], ⟨369, true, (171071/1000000)⟩⟩, ⟨.polynomial 33, [19, 2, 101, 113, 18, 107, 83], ⟨379, true, (44033/250000)⟩⟩]
def state44 : List Endpoint := [⟨379, true, (44033/250000)⟩, ⟨369, true, (171071/1000000)⟩, ⟨189, true, (34851/250000)⟩, ⟨149, true, (49569/500000)⟩, ⟨578, true, (18651/125000)⟩, ⟨478, true, (100877/500000)⟩, ⟨479, true, (7391/62500)⟩, ⟨67, true, (137003/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨379, true, (44033/250000)⟩, ⟨369, true, (171071/1000000)⟩, ⟨189, true, (34851/250000)⟩, ⟨149, true, (49569/500000)⟩, ⟨578, true, (18651/125000)⟩, ⟨478, true, (100877/500000)⟩, ⟨479, true, (7391/62500)⟩, ⟨67, true, (137003/1000000)⟩, ⟨27, true, (33787/200000)⟩, ⟨456, true, (140773/1000000)⟩, ⟨139, true, (108693/1000000)⟩, ⟨129, true, (97953/1000000)⟩, ⟨346, true, (61941/500000)⟩, ⟨234, true, (64151/500000)⟩, ⟨239, true, (1221/10000)⟩, ⟨235, true, (80223/500000)⟩, ⟨28, true, (62997/500000)⟩, ⟨569, true, (318361/1000000)⟩, ⟨378, true, (158557/500000)⟩, ⟨347, true, (3519/10000)⟩, ⟨146, false, (26459/50000)⟩, ⟨14, true, (343873/1000000)⟩, ⟨137, true, (28639/125000)⟩, ⟨267, false, (245959/1000000)⟩, ⟨17, true, (157873/1000000)⟩, ⟨579, true, (132361/1000000)⟩, ⟨457, false, (59799/250000)⟩, ⟨56, true, (183231/500000)⟩, ⟨469, false, (260707/500000)⟩, ⟨456, false, (279727/1000000)⟩, ⟨269, true, (29841/125000)⟩, ⟨126, true, (50863/200000)⟩, ⟨247, false, (135653/250000)⟩, ⟨368, true, (65557/500000)⟩, ⟨357, false, (220933/500000)⟩, ⟨237, true, (58833/500000)⟩, ⟨169, true, (110701/1000000)⟩, ⟨489, true, (401993/1000000)⟩, ⟨247, true, (170751/500000)⟩, ⟨245, true, (323983/1000000)⟩, ⟨467, true, (135041/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 38, 40, 45, 46, 48, 52, 56, 57, 60, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 94, [15, 6, 75, 72, 35, 69, 53], ⟨357, true, (13471/125000)⟩⟩, ⟨.polynomial 90, [91, 66, 81, 8, 17, 71, 24], ⟨38, true, (67303/500000)⟩⟩, ⟨.polynomial 35, [15, 66, 79, 72, 16, 42, 52], ⟨267, true, (114037/1000000)⟩⟩, ⟨.polynomial 36, [77, 67, 6, 73, 13, 43, 53], ⟨167, true, (108489/1000000)⟩⟩, ⟨.polynomial 37, [92, 69, 3, 85, 88, 37, 45], ⟨568, true, (31807/250000)⟩⟩, ⟨.polynomial 95, [84, 69, 73, 35, 43, 41, 33], ⟨127, true, (119433/500000)⟩⟩, ⟨.polynomial 91, [45, 70, 82, 12, 84, 31, 35], ⟨279, true, (38207/200000)⟩⟩, ⟨.polynomial 41, [19, 69, 77, 44, 26, 70, 52], ⟨467, true, (68999/500000)⟩⟩]
def state45 : List Endpoint := [⟨467, true, (68999/500000)⟩, ⟨279, true, (38207/200000)⟩, ⟨127, true, (119433/500000)⟩, ⟨568, true, (31807/250000)⟩, ⟨167, true, (108489/1000000)⟩, ⟨267, true, (114037/1000000)⟩, ⟨38, true, (67303/500000)⟩, ⟨357, true, (13471/125000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 81, [16, 92, 83], ⟨25, true, (70987/200000)⟩⟩, ⟨.polynomial 44, [16, 90, 74], ⟨78, true, (323003/1000000)⟩⟩, ⟨.polynomial 82, [88, 86, 19], ⟨245, true, (326773/1000000)⟩⟩, ⟨.polynomial 45, [89, 8, 3], ⟨247, true, (69007/200000)⟩⟩, ⟨.polynomial 49, [24, 82, 4], ⟨347, true, (1109/3125)⟩⟩, ⟨.polynomial 50, [63, 13, 19], ⟨347, false, (65101/125000)⟩⟩, ⟨.polynomial 52, [82, 6, 10], ⟨146, true, (339487/1000000)⟩⟩, ⟨.polynomial 53, [7, 21, 79], ⟨469, true, (174627/500000)⟩⟩]
def state46 : List Endpoint := [⟨469, true, (174627/500000)⟩, ⟨146, true, (339487/1000000)⟩, ⟨347, false, (65101/125000)⟩, ⟨347, true, (1109/3125)⟩, ⟨247, true, (69007/200000)⟩, ⟨245, true, (326773/1000000)⟩, ⟨78, true, (323003/1000000)⟩, ⟨25, true, (70987/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 93, [21, 22, 78], ⟨489, true, (41301/100000)⟩⟩, ⟨.polynomial 83, [38, 75], ⟨15, true, (152653/1000000)⟩⟩, ⟨.polynomial 55, [36, 52], ⟨358, true, (90071/500000)⟩⟩, ⟨.polynomial 56, [32], ⟨123, true, (64151/500000)⟩⟩, ⟨.polynomial 57, [2], ⟨13, true, (152653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [76, 16, 102, 48, 103, 88, 23], ⟨169, true, (112401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [77, 26, 12, 106, 110, 20], ⟨37, true, (242697/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [78, 27, 13, 107, 113, 38, 103], ⟨237, true, (23571/200000)⟩⟩]
def state47 : List Endpoint := [⟨237, true, (23571/200000)⟩, ⟨37, true, (242697/1000000)⟩, ⟨169, true, (112401/1000000)⟩, ⟨13, true, (152653/1000000)⟩, ⟨123, true, (64151/500000)⟩, ⟨358, true, (90071/500000)⟩, ⟨15, true, (152653/1000000)⟩, ⟨489, true, (41301/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [79, 28, 14, 108, 84, 5], ⟨357, false, (220689/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [80, 29, 15, 109, 84, 73], ⟨378, false, (191757/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [81, 30, 16, 110, 108, 93, 28], ⟨179, true, (97923/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [81, 12, 58, 105, 80, 38], ⟨269, false, (216807/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [82, 96, 22, 16, 8, 79], ⟨137, false, (212423/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [61, 21, 26, 107, 109, 102, 47], ⟨368, true, (131411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [83, 14, 60, 108, 43, 102], ⟨346, true, (3119/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [82, 99, 53, 18, 44, 85], ⟨247, false, (540769/1000000)⟩⟩]
def state48 : List Endpoint := [⟨247, false, (540769/1000000)⟩, ⟨346, true, (3119/25000)⟩, ⟨368, true, (131411/1000000)⟩, ⟨137, false, (212423/500000)⟩, ⟨269, false, (216807/500000)⟩, ⟨179, true, (97923/1000000)⟩, ⟨378, false, (191757/500000)⟩, ⟨357, false, (220689/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨247, false, (540769/1000000)⟩, ⟨346, true, (3119/25000)⟩, ⟨368, true, (131411/1000000)⟩, ⟨137, false, (212423/500000)⟩, ⟨269, false, (216807/500000)⟩, ⟨179, true, (97923/1000000)⟩, ⟨378, false, (191757/500000)⟩, ⟨357, false, (220689/500000)⟩, ⟨237, true, (23571/200000)⟩, ⟨37, true, (242697/1000000)⟩, ⟨169, true, (112401/1000000)⟩, ⟨13, true, (152653/1000000)⟩, ⟨123, true, (64151/500000)⟩, ⟨358, true, (90071/500000)⟩, ⟨489, true, (41301/100000)⟩, ⟨469, true, (174627/500000)⟩, ⟨347, false, (65101/125000)⟩, ⟨247, true, (69007/200000)⟩, ⟨245, true, (326773/1000000)⟩, ⟨78, true, (323003/1000000)⟩, ⟨25, true, (70987/200000)⟩, ⟨467, true, (68999/500000)⟩, ⟨279, true, (38207/200000)⟩, ⟨127, true, (119433/500000)⟩, ⟨167, true, (108489/1000000)⟩, ⟨38, true, (67303/500000)⟩, ⟨357, true, (13471/125000)⟩, ⟨379, true, (44033/250000)⟩, ⟨369, true, (171071/1000000)⟩, ⟨479, true, (7391/62500)⟩, ⟨239, true, (1221/10000)⟩, ⟨569, true, (318361/1000000)⟩, ⟨146, false, (26459/50000)⟩, ⟨14, true, (343873/1000000)⟩, ⟨17, true, (157873/1000000)⟩, ⟨457, false, (59799/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 38, 46, 49, 52, 53, 56, 58, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [16, 21, 65, 1, 11, 33, 34], ⟨16, true, (188049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [17, 22, 66, 2, 13, 75, 24], ⟨126, true, (255803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [18, 23, 67, 3, 32, 74, 24], ⟨269, true, (7523/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [19, 24, 68, 4, 50, 38], ⟨456, false, (139259/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [49, 19, 32, 5, 49], ⟨469, false, (103873/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [11, 65, 7, 70, 88, 84, 83], ⟨56, true, (36649/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [12, 66, 8, 71, 15, 25], ⟨67, true, (137179/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [39, 31, 28, 70, 44, 3], ⟨457, false, (238437/1000000)⟩⟩]
def state49 : List Endpoint := [⟨457, false, (238437/1000000)⟩, ⟨67, true, (137179/1000000)⟩, ⟨56, true, (36649/100000)⟩, ⟨469, false, (103873/200000)⟩, ⟨456, false, (139259/500000)⟩, ⟨269, true, (7523/31250)⟩, ⟨126, true, (255803/1000000)⟩, ⟨16, true, (188049/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 32, 29, 71, 72, 70, 39], ⟨579, true, (26521/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 68, 38, 30, 42, 8, 86], ⟨17, true, (39891/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,6, true⟩, [5, 69, 39, 31, 83, 14], ⟨267, false, (48117/200000)⟩⟩, ⟨.polynomial 60, [91, 1, 74], ⟨14, true, (86391/250000)⟩⟩, ⟨.polynomial 61, [5, 88, 72], ⟨78, true, (323179/1000000)⟩⟩, ⟨.polynomial 62, [62, 86, 11], ⟨146, false, (131923/250000)⟩⟩, ⟨.polynomial 65, [15, 79, 35], ⟨347, true, (177879/500000)⟩⟩, ⟨.polynomial 87, [60, 0, 44], ⟨379, false, (170591/500000)⟩⟩]
def state50 : List Endpoint := [⟨379, false, (170591/500000)⟩, ⟨347, true, (177879/500000)⟩, ⟨146, false, (131923/250000)⟩, ⟨78, true, (323179/1000000)⟩, ⟨14, true, (86391/250000)⟩, ⟨267, false, (48117/200000)⟩, ⟨17, true, (39891/250000)⟩, ⟨579, true, (26521/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 66, [81, 18, 76], ⟨378, true, (317411/1000000)⟩⟩, ⟨.polynomial 67, [19, 45, 75], ⟨389, true, (197741/500000)⟩⟩, ⟨.polynomial 70, [79, 9, 77], ⟨569, true, (63721/200000)⟩⟩, ⟨.polynomial 88, [104, 97, 39, 44, 74], ⟨28, true, (25629/200000)⟩⟩, ⟨.polynomial 0, [103, 7, 45, 99, 70], ⟨37, true, (121411/500000)⟩⟩, ⟨.polynomial 3, [106, 34, 104, 96, 75], ⟨235, true, (160577/1000000)⟩⟩, ⟨.polynomial 72, [107, 4, 104, 97, 76], ⟨239, true, (12239/100000)⟩⟩, ⟨.polynomial 5, [98, 90, 0, 91, 63], ⟨234, true, (128347/1000000)⟩⟩]
def state51 : List Endpoint := [⟨234, true, (128347/1000000)⟩, ⟨239, true, (12239/100000)⟩, ⟨235, true, (160577/1000000)⟩, ⟨37, true, (121411/500000)⟩, ⟨28, true, (25629/200000)⟩, ⟨569, true, (63721/200000)⟩, ⟨389, true, (197741/500000)⟩, ⟨378, true, (317411/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 73, [0, 39, 97, 91, 72], ⟨346, true, (62389/500000)⟩⟩, ⟨.polynomial 14, [36, 87, 102, 91, 76], ⟨139, true, (2177/20000)⟩⟩, ⟨.polynomial 75, [99, 7, 97, 41, 30], ⟨456, true, (3581/25000)⟩⟩, ⟨.polynomial 17, [107, 97, 106, 44, 19], ⟨27, true, (170851/1000000)⟩⟩, ⟨.polynomial 76, [7, 88, 15, 93, 34], ⟨67, true, (34313/250000)⟩⟩, ⟨.polynomial 92, [14, 34, 56, 92, 32], ⟨479, true, (60277/500000)⟩⟩, ⟨.polynomial 19, [15, 87, 13, 0, 14], ⟨478, true, (209127/1000000)⟩⟩, ⟨.polynomial 89, [57, 88, 14, 22, 15], ⟨578, true, (152741/1000000)⟩⟩]
def state52 : List Endpoint := [⟨578, true, (152741/1000000)⟩, ⟨478, true, (209127/1000000)⟩, ⟨479, true, (60277/500000)⟩, ⟨67, true, (34313/250000)⟩, ⟨27, true, (170851/1000000)⟩, ⟨456, true, (3581/25000)⟩, ⟨139, true, (2177/20000)⟩, ⟨346, true, (62389/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 23, [99, 94, 6, 96, 74], ⟨149, true, (49579/500000)⟩⟩, ⟨.polynomial 25, [7, 90, 15, 38, 17], ⟨189, true, (71589/500000)⟩⟩, ⟨.polynomial 29, [99, 106, 93, 10, 61, 107, 34], ⟨369, true, (34343/200000)⟩⟩, ⟨.polynomial 33, [18, 2, 92, 104, 17, 98, 74], ⟨379, true, (88179/500000)⟩⟩, ⟨.polynomial 94, [14, 6, 106, 103, 44, 100, 84], ⟨357, true, (108227/1000000)⟩⟩, ⟨.polynomial 90, [122, 97, 112, 8, 17, 102, 26], ⟨38, true, (138541/1000000)⟩⟩, ⟨.polynomial 35, [14, 97, 110, 103, 15, 59, 83], ⟨267, true, (57267/500000)⟩⟩, ⟨.polynomial 36, [108, 98, 6, 104, 13, 60, 84], ⟨167, true, (6807/62500)⟩⟩]
def state53 : List Endpoint := [⟨167, true, (6807/62500)⟩, ⟨267, true, (57267/500000)⟩, ⟨38, true, (138541/1000000)⟩, ⟨357, true, (108227/1000000)⟩, ⟨379, true, (88179/500000)⟩, ⟨369, true, (34343/200000)⟩, ⟨189, true, (71589/500000)⟩, ⟨149, true, (49579/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨167, true, (6807/62500)⟩, ⟨267, true, (57267/500000)⟩, ⟨38, true, (138541/1000000)⟩, ⟨357, true, (108227/1000000)⟩, ⟨379, true, (88179/500000)⟩, ⟨369, true, (34343/200000)⟩, ⟨189, true, (71589/500000)⟩, ⟨578, true, (152741/1000000)⟩, ⟨478, true, (209127/1000000)⟩, ⟨479, true, (60277/500000)⟩, ⟨67, true, (34313/250000)⟩, ⟨27, true, (170851/1000000)⟩, ⟨456, true, (3581/25000)⟩, ⟨346, true, (62389/500000)⟩, ⟨234, true, (128347/1000000)⟩, ⟨239, true, (12239/100000)⟩, ⟨235, true, (160577/1000000)⟩, ⟨569, true, (63721/200000)⟩, ⟨378, true, (317411/1000000)⟩, ⟨347, true, (177879/500000)⟩, ⟨146, false, (131923/250000)⟩, ⟨14, true, (86391/250000)⟩, ⟨17, true, (39891/250000)⟩, ⟨579, true, (26521/200000)⟩, ⟨457, false, (238437/1000000)⟩, ⟨56, true, (36649/100000)⟩, ⟨469, false, (103873/200000)⟩, ⟨456, false, (139259/500000)⟩, ⟨269, true, (7523/31250)⟩, ⟨247, false, (540769/1000000)⟩, ⟨368, true, (131411/1000000)⟩, ⟨357, false, (220689/500000)⟩, ⟨169, true, (112401/1000000)⟩, ⟨489, true, (41301/100000)⟩, ⟨247, true, (69007/200000)⟩, ⟨245, true, (326773/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 23, 25, 26, 28, 30, 31, 32, 34, 35, 36, 37, 40, 42, 47, 50, 54, 57, 58, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 37, [83, 60, 3, 76, 79, 30, 36], ⟨568, true, (6367/50000)⟩⟩, ⟨.polynomial 95, [75, 60, 64, 29, 35, 33, 27], ⟨127, true, (4841/20000)⟩⟩, ⟨.polynomial 96, [71, 61, 65, 7, 21, 34, 28], ⟨137, true, (58003/250000)⟩⟩, ⟨.polynomial 91, [38, 62, 74, 12, 76, 26, 30], ⟨279, true, (38729/200000)⟩⟩, ⟨.polynomial 41, [17, 61, 69, 37, 23, 62, 44], ⟨467, true, (140477/1000000)⟩⟩, ⟨.polynomial 81, [16, 84, 75], ⟨25, true, (356851/1000000)⟩⟩, ⟨.polynomial 44, [16, 82, 66], ⟨78, true, (80813/250000)⟩⟩, ⟨.polynomial 82, [80, 78, 19], ⟨245, true, (8231/25000)⟩⟩]
def state54 : List Endpoint := [⟨245, true, (8231/25000)⟩, ⟨78, true, (80813/250000)⟩, ⟨25, true, (356851/1000000)⟩, ⟨467, true, (140477/1000000)⟩, ⟨279, true, (38729/200000)⟩, ⟨137, true, (58003/250000)⟩, ⟨127, true, (4841/20000)⟩, ⟨568, true, (6367/50000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 45, [81, 9, 3], ⟨247, true, (348011/1000000)⟩⟩, ⟨.polynomial 49, [22, 74, 4], ⟨347, true, (71651/200000)⟩⟩, ⟨.polynomial 50, [55, 14, 19], ⟨347, false, (129571/250000)⟩⟩, ⟨.polynomial 53, [6, 20, 70], ⟨469, true, (354031/1000000)⟩⟩, ⟨.polynomial 93, [20, 21, 69], ⟨489, true, (422681/1000000)⟩⟩, ⟨.polynomial 83, [34, 66], ⟨15, true, (38351/250000)⟩⟩, ⟨.polynomial 55, [32, 45], ⟨358, true, (90231/500000)⟩⟩, ⟨.polynomial 56, [29], ⟨123, true, (128347/1000000)⟩⟩]
def state55 : List Endpoint := [⟨123, true, (128347/1000000)⟩, ⟨358, true, (90231/500000)⟩, ⟨15, true, (38351/250000)⟩, ⟨489, true, (422681/1000000)⟩, ⟨469, true, (354031/1000000)⟩, ⟨347, false, (129571/250000)⟩, ⟨347, true, (71651/200000)⟩, ⟨247, true, (348011/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 57, [2], ⟨13, true, (38351/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [67, 16, 93, 42, 94, 79, 23], ⟨169, true, (113981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [68, 25, 11, 97, 101, 20], ⟨37, true, (243291/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [69, 26, 12, 98, 104, 35, 94], ⟨237, true, (58961/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [70, 27, 13, 99, 75, 5], ⟨357, false, (88219/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [71, 28, 14, 100, 75, 64], ⟨378, false, (383491/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [72, 29, 15, 101, 99, 84, 28], ⟨179, true, (24581/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [72, 86, 21, 14, 79, 75], ⟨17, false, (210053/500000)⟩⟩]
def state56 : List Endpoint := [⟨17, false, (210053/500000)⟩, ⟨179, true, (24581/250000)⟩, ⟨378, false, (383491/1000000)⟩, ⟨357, false, (88219/200000)⟩, ⟨237, true, (58961/500000)⟩, ⟨37, true, (243291/1000000)⟩, ⟨169, true, (113981/1000000)⟩, ⟨13, true, (38351/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [73, 87, 22, 15, 8, 70], ⟨137, false, (84373/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [54, 20, 26, 98, 100, 93, 43], ⟨368, true, (131593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [74, 14, 54, 99, 74], ⟨269, false, (53683/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [75, 15, 55, 100, 41, 94], ⟨346, true, (62739/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [74, 91, 25, 18, 42, 77], ⟨247, false, (67233/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [18, 24, 94, 1, 12, 50, 51], ⟨16, true, (2959/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [19, 25, 95, 2, 14, 104, 28], ⟨126, true, (128687/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [20, 26, 96, 3, 46, 103, 27], ⟨269, true, (242209/1000000)⟩⟩]
def state57 : List Endpoint := [⟨269, true, (242209/1000000)⟩, ⟨126, true, (128687/500000)⟩, ⟨16, true, (2959/15625)⟩, ⟨247, false, (67233/125000)⟩, ⟨346, true, (62739/500000)⟩, ⟨269, false, (53683/125000)⟩, ⟨368, true, (131593/1000000)⟩, ⟨137, false, (84373/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨269, true, (242209/1000000)⟩, ⟨126, true, (128687/500000)⟩, ⟨16, true, (2959/15625)⟩, ⟨247, false, (67233/125000)⟩, ⟨346, true, (62739/500000)⟩, ⟨269, false, (53683/125000)⟩, ⟨368, true, (131593/1000000)⟩, ⟨137, false, (84373/200000)⟩, ⟨17, false, (210053/500000)⟩, ⟨179, true, (24581/250000)⟩, ⟨378, false, (383491/1000000)⟩, ⟨357, false, (88219/200000)⟩, ⟨237, true, (58961/500000)⟩, ⟨37, true, (243291/1000000)⟩, ⟨169, true, (113981/1000000)⟩, ⟨13, true, (38351/250000)⟩, ⟨358, true, (90231/500000)⟩, ⟨489, true, (422681/1000000)⟩, ⟨469, true, (354031/1000000)⟩, ⟨347, false, (129571/250000)⟩, ⟨347, true, (71651/200000)⟩, ⟨247, true, (348011/1000000)⟩, ⟨245, true, (8231/25000)⟩, ⟨78, true, (80813/250000)⟩, ⟨25, true, (356851/1000000)⟩, ⟨467, true, (140477/1000000)⟩, ⟨167, true, (6807/62500)⟩, ⟨38, true, (138541/1000000)⟩, ⟨357, true, (108227/1000000)⟩, ⟨379, true, (88179/500000)⟩, ⟨369, true, (34343/200000)⟩, ⟨578, true, (152741/1000000)⟩, ⟨479, true, (60277/500000)⟩, ⟨569, true, (63721/200000)⟩, ⟨146, false, (131923/250000)⟩, ⟨14, true, (86391/250000)⟩, ⟨457, false, (238437/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 34, 35, 36, 37, 39, 41, 49, 52, 53, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [19, 25, 65, 4, 47, 36], ⟨456, false, (69411/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [46, 19, 31, 5, 46], ⟨469, false, (518003/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 5,1, true⟩, [47, 34, 31, 22, 46, 39, 64], ⟨157, false, (32701/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [13, 63, 9, 68, 86, 82, 81], ⟨56, true, (366507/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [14, 64, 10, 69, 17, 27], ⟨67, true, (137391/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [39, 31, 30, 68, 42, 4], ⟨457, false, (237847/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 32, 31, 69, 70, 68, 39], ⟨579, true, (3319/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 66, 39, 32, 42, 9, 84], ⟨17, true, (160773/1000000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (160773/1000000)⟩, ⟨579, true, (3319/25000)⟩, ⟨457, false, (237847/1000000)⟩, ⟨67, true, (137391/1000000)⟩, ⟨56, true, (366507/1000000)⟩, ⟨157, false, (32701/100000)⟩, ⟨469, false, (518003/1000000)⟩, ⟨456, false, (69411/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,6, true⟩, [6, 67, 40, 33, 81, 13], ⟨267, false, (47143/200000)⟩⟩, ⟨.polynomial 60, [89, 1, 72], ⟨14, true, (346773/1000000)⟩⟩, ⟨.polynomial 61, [5, 86, 70], ⟨78, true, (323391/1000000)⟩⟩, ⟨.polynomial 62, [60, 84, 12], ⟨146, false, (526121/1000000)⟩⟩, ⟨.polynomial 65, [16, 77, 37], ⟨347, true, (71791/200000)⟩⟩, ⟨.polynomial 87, [58, 0, 45], ⟨379, false, (335687/1000000)⟩⟩, ⟨.polynomial 66, [79, 20, 74], ⟨378, true, (317593/1000000)⟩⟩, ⟨.polynomial 67, [21, 45, 73], ⟨389, true, (99077/250000)⟩⟩]
def state59 : List Endpoint := [⟨389, true, (99077/250000)⟩, ⟨378, true, (317593/1000000)⟩, ⟨379, false, (335687/1000000)⟩, ⟨347, true, (71791/200000)⟩, ⟨146, false, (526121/1000000)⟩, ⟨78, true, (323391/1000000)⟩, ⟨14, true, (346773/1000000)⟩, ⟨267, false, (47143/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 70, [77, 9, 75], ⟨569, true, (7969/25000)⟩⟩, ⟨.polynomial 97, [48, 10, 74], ⟨589, true, (378501/1000000)⟩⟩, ⟨.polynomial 88, [103, 96, 42, 45, 73], ⟨28, true, (130041/1000000)⟩⟩, ⟨.polynomial 0, [102, 8, 46, 98, 69], ⟨37, true, (243389/1000000)⟩⟩, ⟨.polynomial 3, [105, 36, 103, 95, 74], ⟨235, true, (160641/1000000)⟩⟩, ⟨.polynomial 72, [106, 5, 103, 96, 75], ⟨239, true, (30639/250000)⟩⟩, ⟨.polynomial 5, [97, 89, 0, 90, 62], ⟨234, true, (64187/500000)⟩⟩, ⟨.polynomial 73, [0, 41, 96, 90, 71], ⟨346, true, (125489/1000000)⟩⟩]
def state60 : List Endpoint := [⟨346, true, (125489/1000000)⟩, ⟨234, true, (64187/500000)⟩, ⟨239, true, (30639/250000)⟩, ⟨235, true, (160641/1000000)⟩, ⟨37, true, (243389/1000000)⟩, ⟨28, true, (130041/1000000)⟩, ⟨589, true, (378501/1000000)⟩, ⟨569, true, (7969/25000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 98, [1, 41, 96, 92, 69], ⟨248, true, (29147/200000)⟩⟩, ⟨.polynomial 14, [40, 87, 102, 91, 76], ⟨139, true, (27239/250000)⟩⟩, ⟨.polynomial 75, [99, 9, 97, 44, 31], ⟨456, true, (36423/250000)⟩⟩, ⟨.polynomial 76, [7, 87, 16, 92, 37], ⟨67, true, (137449/1000000)⟩⟩, ⟨.polynomial 92, [15, 37, 57, 91, 35], ⟨479, true, (122539/1000000)⟩⟩, ⟨.polynomial 19, [16, 86, 14, 0, 15], ⟨478, true, (10769/50000)⟩⟩, ⟨.polynomial 89, [58, 87, 15, 23, 16], ⟨578, true, (155587/1000000)⟩⟩, ⟨.polynomial 23, [98, 93, 5, 95, 73], ⟨149, true, (99171/1000000)⟩⟩]
def state61 : List Endpoint := [⟨149, true, (99171/1000000)⟩, ⟨578, true, (155587/1000000)⟩, ⟨478, true, (10769/50000)⟩, ⟨479, true, (122539/1000000)⟩, ⟨67, true, (137449/1000000)⟩, ⟨456, true, (36423/250000)⟩, ⟨139, true, (27239/250000)⟩, ⟨248, true, (29147/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 25, [6, 89, 16, 41, 18], ⟨189, true, (29253/200000)⟩⟩, ⟨.polynomial 29, [98, 105, 92, 10, 62, 106, 36], ⟨369, true, (86343/500000)⟩⟩, ⟨.polynomial 99, [92, 56, 16, 107, 17, 9, 82], ⟨568, true, (64047/500000)⟩⟩, ⟨.polynomial 33, [20, 3, 92, 104, 19, 98, 74], ⟨379, true, (176489/1000000)⟩⟩, ⟨.polynomial 94, [15, 7, 106, 103, 48, 100, 84], ⟨357, true, (108607/1000000)⟩⟩, ⟨.polynomial 90, [122, 97, 112, 9, 18, 102, 28], ⟨38, true, (142229/1000000)⟩⟩, ⟨.polynomial 35, [15, 97, 110, 103, 16, 63, 83], ⟨267, true, (57469/500000)⟩⟩, ⟨.polynomial 36, [108, 98, 7, 104, 13, 64, 84], ⟨167, true, (54631/500000)⟩⟩]
def state62 : List Endpoint := [⟨167, true, (54631/500000)⟩, ⟨267, true, (57469/500000)⟩, ⟨38, true, (142229/1000000)⟩, ⟨357, true, (108607/1000000)⟩, ⟨379, true, (176489/1000000)⟩, ⟨568, true, (64047/500000)⟩, ⟨369, true, (86343/500000)⟩, ⟨189, true, (29253/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨167, true, (54631/500000)⟩, ⟨267, true, (57469/500000)⟩, ⟨38, true, (142229/1000000)⟩, ⟨357, true, (108607/1000000)⟩, ⟨379, true, (176489/1000000)⟩, ⟨568, true, (64047/500000)⟩, ⟨369, true, (86343/500000)⟩, ⟨189, true, (29253/200000)⟩, ⟨578, true, (155587/1000000)⟩, ⟨478, true, (10769/50000)⟩, ⟨479, true, (122539/1000000)⟩, ⟨67, true, (137449/1000000)⟩, ⟨456, true, (36423/250000)⟩, ⟨346, true, (125489/1000000)⟩, ⟨234, true, (64187/500000)⟩, ⟨239, true, (30639/250000)⟩, ⟨235, true, (160641/1000000)⟩, ⟨569, true, (7969/25000)⟩, ⟨378, true, (317593/1000000)⟩, ⟨347, true, (71791/200000)⟩, ⟨146, false, (526121/1000000)⟩, ⟨14, true, (346773/1000000)⟩, ⟨17, true, (160773/1000000)⟩, ⟨579, true, (3319/25000)⟩, ⟨457, false, (237847/1000000)⟩, ⟨56, true, (366507/1000000)⟩, ⟨157, false, (32701/100000)⟩, ⟨469, false, (518003/1000000)⟩, ⟨456, false, (69411/250000)⟩, ⟨269, true, (242209/1000000)⟩, ⟨247, false, (67233/125000)⟩, ⟨17, false, (210053/500000)⟩, ⟨357, false, (88219/200000)⟩, ⟨169, true, (113981/1000000)⟩, ⟨489, true, (422681/1000000)⟩, ⟨247, true, (348011/1000000)⟩, ⟨245, true, (8231/25000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 23, 25, 27, 28, 30, 32, 33, 34, 36, 37, 38, 39, 40, 43, 48, 51, 54, 57, 61, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 95, [73, 58, 62, 29, 35, 33, 27], ⟨127, true, (122329/500000)⟩⟩, ⟨.polynomial 96, [69, 59, 63, 7, 20, 34, 28], ⟨137, true, (46917/200000)⟩⟩, ⟨.polynomial 91, [38, 60, 72, 12, 74, 25, 30], ⟨279, true, (195797/1000000)⟩⟩, ⟨.polynomial 41, [16, 59, 67, 37, 22, 60, 43], ⟨467, true, (35653/250000)⟩⟩, ⟨.polynomial 100, [82, 35, 30], ⟨15, false, (163529/250000)⟩⟩, ⟨.polynomial 44, [16, 80, 64], ⟨78, true, (323449/1000000)⟩⟩, ⟨.polynomial 82, [78, 76, 18], ⟨245, true, (82923/250000)⟩⟩, ⟨.polynomial 45, [79, 8, 3], ⟨247, true, (7011/20000)⟩⟩]
def state63 : List Endpoint := [⟨247, true, (7011/20000)⟩, ⟨245, true, (82923/250000)⟩, ⟨78, true, (323449/1000000)⟩, ⟨15, false, (163529/250000)⟩, ⟨467, true, (35653/250000)⟩, ⟨279, true, (195797/1000000)⟩, ⟨137, true, (46917/200000)⟩, ⟨127, true, (122329/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 49, [21, 72, 4], ⟨347, true, (361101/1000000)⟩⟩, ⟨.polynomial 50, [54, 13, 19], ⟨347, false, (64521/125000)⟩⟩, ⟨.polynomial 52, [72, 6, 10], ⟨146, true, (172437/500000)⟩⟩, ⟨.polynomial 53, [7, 21, 69], ⟨469, true, (358151/1000000)⟩⟩, ⟨.polynomial 93, [21, 22, 68], ⟨489, true, (430919/1000000)⟩⟩, ⟨.polynomial 83, [34, 65], ⟨15, true, (153941/1000000)⟩⟩, ⟨.polynomial 55, [32, 46], ⟨358, true, (180653/1000000)⟩⟩, ⟨.polynomial 56, [29], ⟨123, true, (64187/500000)⟩⟩]
def state64 : List Endpoint := [⟨123, true, (64187/500000)⟩, ⟨358, true, (180653/1000000)⟩, ⟨15, true, (153941/1000000)⟩, ⟨489, true, (430919/1000000)⟩, ⟨469, true, (358151/1000000)⟩, ⟨146, true, (172437/500000)⟩, ⟨347, false, (64521/125000)⟩, ⟨347, true, (361101/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 57, [2], ⟨13, true, (153941/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [67, 22, 92, 42, 93, 78, 24], ⟨169, true, (14409/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [68, 26, 12, 96, 100, 20], ⟨37, true, (243821/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [69, 27, 13, 97, 103, 35, 93], ⟨237, true, (117961/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [70, 28, 14, 98, 74, 5], ⟨357, false, (440877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [71, 29, 15, 99, 74, 64], ⟨378, false, (23967/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [72, 30, 16, 100, 98, 83, 29], ⟨179, true, (98651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [72, 85, 22, 15, 78, 74], ⟨17, false, (16717/40000)⟩⟩]
def state65 : List Endpoint := [⟨17, false, (16717/40000)⟩, ⟨179, true, (98651/1000000)⟩, ⟨378, false, (23967/62500)⟩, ⟨357, false, (440877/1000000)⟩, ⟨237, true, (117961/1000000)⟩, ⟨37, true, (243821/1000000)⟩, ⟨169, true, (14409/125000)⟩, ⟨13, true, (153941/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [73, 86, 23, 16, 8, 70], ⟨137, false, (419323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [55, 21, 26, 97, 99, 92, 43], ⟨368, true, (131833/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [74, 14, 55, 98, 74], ⟨269, false, (6646/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [75, 15, 56, 99, 41, 93], ⟨346, true, (31523/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [74, 90, 26, 19, 42, 77], ⟨247, false, (66911/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [19, 25, 93, 1, 12, 50, 51], ⟨16, true, (190353/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [20, 26, 94, 2, 14, 103, 29], ⟨126, true, (258691/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [21, 27, 95, 3, 46, 102, 28], ⟨269, true, (121703/500000)⟩⟩]
def state66 : List Endpoint := [⟨269, true, (121703/500000)⟩, ⟨126, true, (258691/1000000)⟩, ⟨16, true, (190353/1000000)⟩, ⟨247, false, (66911/125000)⟩, ⟨346, true, (31523/250000)⟩, ⟨269, false, (6646/15625)⟩, ⟨368, true, (131833/1000000)⟩, ⟨137, false, (419323/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨269, true, (121703/500000)⟩, ⟨126, true, (258691/1000000)⟩, ⟨16, true, (190353/1000000)⟩, ⟨247, false, (66911/125000)⟩, ⟨346, true, (31523/250000)⟩, ⟨269, false, (6646/15625)⟩, ⟨368, true, (131833/1000000)⟩, ⟨137, false, (419323/1000000)⟩, ⟨17, false, (16717/40000)⟩, ⟨179, true, (98651/1000000)⟩, ⟨378, false, (23967/62500)⟩, ⟨357, false, (440877/1000000)⟩, ⟨237, true, (117961/1000000)⟩, ⟨37, true, (243821/1000000)⟩, ⟨169, true, (14409/125000)⟩, ⟨13, true, (153941/1000000)⟩, ⟨358, true, (180653/1000000)⟩, ⟨489, true, (430919/1000000)⟩, ⟨469, true, (358151/1000000)⟩, ⟨146, true, (172437/500000)⟩, ⟨347, false, (64521/125000)⟩, ⟨347, true, (361101/1000000)⟩, ⟨247, true, (7011/20000)⟩, ⟨245, true, (82923/250000)⟩, ⟨78, true, (323449/1000000)⟩, ⟨15, false, (163529/250000)⟩, ⟨467, true, (35653/250000)⟩, ⟨167, true, (54631/500000)⟩, ⟨38, true, (142229/1000000)⟩, ⟨357, true, (108607/1000000)⟩, ⟨379, true, (176489/1000000)⟩, ⟨369, true, (86343/500000)⟩, ⟨578, true, (155587/1000000)⟩, ⟨479, true, (122539/1000000)⟩, ⟨569, true, (7969/25000)⟩, ⟨146, false, (526121/1000000)⟩, ⟨14, true, (346773/1000000)⟩, ⟨457, false, (237847/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 34, 35, 36, 38, 40, 42, 49, 52, 53, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [20, 26, 64, 4, 48, 37], ⟨456, false, (27691/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [47, 19, 32, 5, 47], ⟨469, false, (258209/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 5,1, true⟩, [48, 35, 32, 23, 47, 40, 63], ⟨157, false, (161767/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [13, 62, 9, 67, 83, 79, 78], ⟨56, true, (9163/25000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [14, 63, 10, 68, 17, 28], ⟨67, true, (68787/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,4, true⟩, [15, 64, 11, 69, 25, 72], ⟨346, false, (243251/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,8, true⟩, [47, 63, 37, 12, 73, 23], ⟨468, true, (22131/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [42, 34, 33, 69, 45, 6], ⟨457, false, (23731/100000)⟩⟩]
def state67 : List Endpoint := [⟨457, false, (23731/100000)⟩, ⟨468, true, (22131/200000)⟩, ⟨346, false, (243251/1000000)⟩, ⟨67, true, (68787/500000)⟩, ⟨56, true, (9163/25000)⟩, ⟨157, false, (161767/500000)⟩, ⟨469, false, (258209/500000)⟩, ⟨456, false, (27691/100000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [43, 35, 34, 70, 71, 69, 42], ⟨579, true, (66453/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [7, 67, 42, 35, 45, 11, 83], ⟨17, true, (161801/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,6, true⟩, [8, 68, 43, 36, 81, 15], ⟨267, false, (231069/1000000)⟩⟩, ⟨.polynomial 60, [88, 1, 73], ⟨14, true, (347801/1000000)⟩⟩, ⟨.polynomial 61, [7, 85, 71], ⟨78, true, (161787/500000)⟩⟩, ⟨.polynomial 62, [84, 14, 32], ⟨124, true, (139313/200000)⟩⟩, ⟨.polynomial 62, [64, 85, 15], ⟨146, false, (131201/250000)⟩⟩, ⟨.polynomial 101, [86, 15, 33], ⟨249, true, (694557/1000000)⟩⟩]
def state68 : List Endpoint := [⟨249, true, (694557/1000000)⟩, ⟨146, false, (131201/250000)⟩, ⟨124, true, (139313/200000)⟩, ⟨78, true, (161787/500000)⟩, ⟨14, true, (347801/1000000)⟩, ⟨267, false, (231069/1000000)⟩, ⟨17, true, (161801/1000000)⟩, ⟨579, true, (66453/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 65, [20, 80, 42], ⟨347, true, (45213/125000)⟩⟩, ⟨.polynomial 87, [63, 0, 50], ⟨379, false, (330953/1000000)⟩⟩, ⟨.polynomial 66, [82, 24, 77], ⟨378, true, (317833/1000000)⟩⟩, ⟨.polynomial 67, [25, 50, 76], ⟨389, true, (397519/1000000)⟩⟩, ⟨.polynomial 70, [80, 11, 78], ⟨569, true, (159453/500000)⟩⟩, ⟨.polynomial 97, [53, 12, 77], ⟨589, true, (381493/1000000)⟩⟩, ⟨.polynomial 0, [102, 9, 50, 98, 73], ⟨37, true, (24391/100000)⟩⟩, ⟨.polynomial 3, [105, 39, 103, 95, 77], ⟨235, true, (160679/1000000)⟩⟩]
def state69 : List Endpoint := [⟨235, true, (160679/1000000)⟩, ⟨37, true, (24391/100000)⟩, ⟨589, true, (381493/1000000)⟩, ⟨569, true, (159453/500000)⟩, ⟨389, true, (397519/1000000)⟩, ⟨378, true, (317833/1000000)⟩, ⟨379, false, (330953/1000000)⟩, ⟨347, true, (45213/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 72, [106, 4, 103, 96, 78], ⟨239, true, (122799/1000000)⟩⟩, ⟨.polynomial 5, [97, 91, 0, 92, 66], ⟨234, true, (32103/250000)⟩⟩, ⟨.polynomial 73, [0, 44, 97, 92, 75], ⟨346, true, (126107/1000000)⟩⟩, ⟨.polynomial 98, [1, 44, 11, 94, 73], ⟨248, true, (36779/250000)⟩⟩, ⟨.polynomial 14, [43, 89, 102, 93, 53], ⟨139, true, (110011/1000000)⟩⟩, ⟨.polynomial 75, [100, 8, 99, 47, 34], ⟨456, true, (37009/250000)⟩⟩, ⟨.polynomial 76, [7, 89, 17, 94, 40], ⟨67, true, (68813/500000)⟩⟩, ⟨.polynomial 92, [14, 40, 61, 93, 38], ⟨479, true, (62119/500000)⟩⟩]
def state70 : List Endpoint := [⟨479, true, (62119/500000)⟩, ⟨67, true, (68813/500000)⟩, ⟨456, true, (37009/250000)⟩, ⟨139, true, (110011/1000000)⟩, ⟨248, true, (36779/250000)⟩, ⟨346, true, (126107/1000000)⟩, ⟨234, true, (32103/250000)⟩, ⟨239, true, (122799/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 19, [15, 88, 13, 0, 14], ⟨478, true, (110477/500000)⟩⟩, ⟨.polynomial 89, [62, 89, 14, 24, 15], ⟨578, true, (39539/250000)⟩⟩, ⟨.polynomial 23, [100, 95, 5, 97, 77], ⟨149, true, (99301/1000000)⟩⟩, ⟨.polynomial 25, [6, 91, 15, 44, 17], ⟨189, true, (74703/500000)⟩⟩, ⟨.polynomial 29, [100, 20, 94, 10, 66, 107, 39], ⟨369, true, (43411/250000)⟩⟩, ⟨.polynomial 99, [94, 60, 15, 108, 16, 9, 86], ⟨568, true, (129199/1000000)⟩⟩, ⟨.polynomial 33, [19, 3, 94, 106, 18, 100, 78], ⟨379, true, (7069/40000)⟩⟩, ⟨.polynomial 102, [121, 32, 111, 117, 67, 110, 33], ⟨28, true, (66119/500000)⟩⟩]
def state71 : List Endpoint := [⟨28, true, (66119/500000)⟩, ⟨379, true, (7069/40000)⟩, ⟨568, true, (129199/1000000)⟩, ⟨369, true, (43411/250000)⟩, ⟨189, true, (74703/500000)⟩, ⟨149, true, (99301/1000000)⟩, ⟨578, true, (39539/250000)⟩, ⟨478, true, (110477/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨28, true, (66119/500000)⟩, ⟨379, true, (7069/40000)⟩, ⟨568, true, (129199/1000000)⟩, ⟨369, true, (43411/250000)⟩, ⟨189, true, (74703/500000)⟩, ⟨149, true, (99301/1000000)⟩, ⟨578, true, (39539/250000)⟩, ⟨478, true, (110477/500000)⟩, ⟨479, true, (62119/500000)⟩, ⟨67, true, (68813/500000)⟩, ⟨456, true, (37009/250000)⟩, ⟨139, true, (110011/1000000)⟩, ⟨346, true, (126107/1000000)⟩, ⟨234, true, (32103/250000)⟩, ⟨239, true, (122799/1000000)⟩, ⟨235, true, (160679/1000000)⟩, ⟨569, true, (159453/500000)⟩, ⟨378, true, (317833/1000000)⟩, ⟨347, true, (45213/125000)⟩, ⟨249, true, (694557/1000000)⟩, ⟨146, false, (131201/250000)⟩, ⟨124, true, (139313/200000)⟩, ⟨14, true, (347801/1000000)⟩, ⟨267, false, (231069/1000000)⟩, ⟨17, true, (161801/1000000)⟩, ⟨579, true, (66453/500000)⟩, ⟨457, false, (23731/100000)⟩, ⟨56, true, (9163/25000)⟩, ⟨157, false, (161767/500000)⟩, ⟨469, false, (258209/500000)⟩, ⟨456, false, (27691/100000)⟩, ⟨269, true, (121703/500000)⟩, ⟨247, false, (66911/125000)⟩, ⟨17, false, (16717/40000)⟩, ⟨357, false, (440877/1000000)⟩, ⟨237, true, (117961/1000000)⟩, ⟨169, true, (14409/125000)⟩, ⟨489, true, (430919/1000000)⟩, ⟨247, true, (7011/20000)⟩, ⟨245, true, (82923/250000)⟩, ⟨467, true, (35653/250000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 36, 37, 38, 39, 40, 43, 48, 51, 52, 54, 57, 62, 63, 66, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 94, [15, 8, 72, 69, 35, 66, 52], ⟨357, true, (1702/15625)⟩⟩, ⟨.polynomial 90, [86, 63, 76, 10, 1, 68, 24], ⟨38, true, (36511/250000)⟩⟩, ⟨.polynomial 35, [15, 63, 21, 69, 16, 42, 51], ⟨267, true, (115369/1000000)⟩⟩, ⟨.polynomial 36, [74, 64, 8, 70, 14, 43, 52], ⟨167, true, (109747/1000000)⟩⟩, ⟨.polynomial 95, [25, 65, 69, 35, 42, 40, 33], ⟨127, true, (61881/250000)⟩⟩, ⟨.polynomial 96, [76, 66, 70, 8, 23, 41, 34], ⟨137, true, (59247/250000)⟩⟩, ⟨.polynomial 91, [45, 67, 79, 14, 80, 31, 36], ⟨279, true, (618/3125)⟩⟩, ⟨.polynomial 41, [19, 66, 74, 44, 25, 67, 51], ⟨467, true, (144437/1000000)⟩⟩]
def state72 : List Endpoint := [⟨467, true, (144437/1000000)⟩, ⟨279, true, (618/3125)⟩, ⟨137, true, (59247/250000)⟩, ⟨127, true, (61881/250000)⟩, ⟨167, true, (109747/1000000)⟩, ⟨267, true, (115369/1000000)⟩, ⟨38, true, (36511/250000)⟩, ⟨357, true, (1702/15625)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 100, [87, 41, 36], ⟨15, false, (648459/1000000)⟩⟩, ⟨.polynomial 44, [18, 85, 71], ⟨78, true, (161813/500000)⟩⟩, ⟨.polynomial 82, [84, 83, 20], ⟨245, true, (83509/250000)⟩⟩, ⟨.polynomial 45, [85, 8, 3], ⟨247, true, (176403/500000)⟩⟩, ⟨.polynomial 49, [24, 79, 4], ⟨347, true, (45443/125000)⟩⟩, ⟨.polynomial 50, [62, 14, 21], ⟨347, false, (514233/1000000)⟩⟩, ⟨.polynomial 52, [79, 6, 10], ⟨146, true, (21699/62500)⟩⟩, ⟨.polynomial 53, [7, 23, 76], ⟨469, true, (14467/40000)⟩⟩]
def state73 : List Endpoint := [⟨469, true, (14467/40000)⟩, ⟨146, true, (21699/62500)⟩, ⟨347, false, (514233/1000000)⟩, ⟨347, true, (45443/125000)⟩, ⟨247, true, (176403/500000)⟩, ⟨245, true, (83509/250000)⟩, ⟨78, true, (161813/500000)⟩, ⟨15, false, (648459/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 93, [23, 24, 75], ⟨489, true, (27387/62500)⟩⟩, ⟨.polynomial 83, [39, 73], ⟨15, true, (154397/1000000)⟩⟩, ⟨.polynomial 55, [35, 52], ⟨358, true, (90429/500000)⟩⟩, ⟨.polynomial 56, [32], ⟨123, true, (32103/250000)⟩⟩, ⟨.polynomial 57, [2], ⟨13, true, (154397/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [75, 23, 97, 48, 98, 85, 25], ⟨169, true, (116587/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [76, 28, 12, 101, 105, 20], ⟨37, true, (244351/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [77, 29, 13, 102, 108, 38, 98], ⟨237, true, (29497/250000)⟩⟩]
def state74 : List Endpoint := [⟨237, true, (29497/250000)⟩, ⟨37, true, (244351/1000000)⟩, ⟨169, true, (116587/1000000)⟩, ⟨13, true, (154397/1000000)⟩, ⟨123, true, (32103/250000)⟩, ⟨358, true, (90429/500000)⟩, ⟨15, true, (154397/1000000)⟩, ⟨489, true, (27387/62500)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [78, 30, 14, 103, 81, 71], ⟨378, false, (76691/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [79, 31, 15, 104, 102, 89, 29], ⟨179, true, (12373/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [79, 91, 21, 14, 84, 81], ⟨17, false, (415987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [80, 92, 22, 15, 7, 77], ⟨137, false, (417063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [60, 20, 25, 102, 103, 98, 45], ⟨368, true, (66031/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [81, 13, 60, 103, 81], ⟨269, false, (21091/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [82, 14, 61, 104, 43, 99], ⟨346, true, (3957/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [81, 96, 25, 18, 44, 84], ⟨247, false, (532881/1000000)⟩⟩]
def state75 : List Endpoint := [⟨247, false, (532881/1000000)⟩, ⟨346, true, (3957/31250)⟩, ⟨269, false, (21091/50000)⟩, ⟨368, true, (66031/500000)⟩, ⟨137, false, (417063/1000000)⟩, ⟨17, false, (415987/1000000)⟩, ⟨179, true, (12373/125000)⟩, ⟨378, false, (76691/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨247, false, (532881/1000000)⟩, ⟨346, true, (3957/31250)⟩, ⟨269, false, (21091/50000)⟩, ⟨368, true, (66031/500000)⟩, ⟨137, false, (417063/1000000)⟩, ⟨17, false, (415987/1000000)⟩, ⟨179, true, (12373/125000)⟩, ⟨378, false, (76691/200000)⟩, ⟨237, true, (29497/250000)⟩, ⟨37, true, (244351/1000000)⟩, ⟨169, true, (116587/1000000)⟩, ⟨13, true, (154397/1000000)⟩, ⟨123, true, (32103/250000)⟩, ⟨358, true, (90429/500000)⟩, ⟨489, true, (27387/62500)⟩, ⟨469, true, (14467/40000)⟩, ⟨146, true, (21699/62500)⟩, ⟨347, false, (514233/1000000)⟩, ⟨347, true, (45443/125000)⟩, ⟨247, true, (176403/500000)⟩, ⟨245, true, (83509/250000)⟩, ⟨78, true, (161813/500000)⟩, ⟨15, false, (648459/1000000)⟩, ⟨467, true, (144437/1000000)⟩, ⟨279, true, (618/3125)⟩, ⟨137, true, (59247/250000)⟩, ⟨127, true, (61881/250000)⟩, ⟨167, true, (109747/1000000)⟩, ⟨38, true, (36511/250000)⟩, ⟨357, true, (1702/15625)⟩, ⟨379, true, (7069/40000)⟩, ⟨369, true, (43411/250000)⟩, ⟨578, true, (39539/250000)⟩, ⟨479, true, (62119/500000)⟩, ⟨239, true, (122799/1000000)⟩, ⟨569, true, (159453/500000)⟩, ⟨249, true, (694557/1000000)⟩, ⟨146, false, (131201/250000)⟩, ⟨124, true, (139313/200000)⟩, ⟨14, true, (347801/1000000)⟩, ⟨17, true, (161801/1000000)⟩, ⟨457, false, (23731/100000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (380177/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 35, 38, 40, 46, 48, 51, 52, 53, 54, 56, 58, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [17, 23, 66, 1, 11, 39, 40], ⟨16, true, (191197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [18, 24, 67, 2, 13, 39, 27], ⟨126, true, (260493/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [19, 25, 68, 3, 36, 38, 26], ⟨269, true, (12233/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [20, 26, 69, 4, 55, 44], ⟨456, false, (138121/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [54, 19, 35, 5, 54], ⟨469, false, (32183/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 5,1, true⟩, [55, 38, 35, 23, 54, 47, 68], ⟨157, false, (320463/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [13, 67, 9, 72, 88, 84, 83], ⟨56, true, (91633/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [14, 68, 10, 73, 16, 28], ⟨67, true, (17219/125000)⟩⟩]
def state76 : List Endpoint := [⟨67, true, (17219/125000)⟩, ⟨56, true, (91633/250000)⟩, ⟨157, false, (320463/1000000)⟩, ⟨469, false, (32183/62500)⟩, ⟨456, false, (138121/500000)⟩, ⟨269, true, (12233/50000)⟩, ⟨126, true, (260493/1000000)⟩, ⟨16, true, (191197/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 3,4, true⟩, [15, 69, 11, 74, 25, 77], ⟨346, false, (121121/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,8, true⟩, [54, 68, 40, 12, 78, 23], ⟨468, true, (56223/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [47, 37, 33, 74, 75, 73, 45], ⟨579, true, (16629/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [6, 71, 44, 34, 50, 10, 87], ⟨17, true, (162711/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,6, true⟩, [7, 72, 45, 35, 85, 14], ⟨267, false, (113533/500000)⟩⟩, ⟨.polynomial 60, [92, 1, 77], ⟨14, true, (348711/1000000)⟩⟩, ⟨.polynomial 61, [6, 89, 75], ⟨78, true, (40469/125000)⟩⟩, ⟨.polynomial 62, [88, 13, 31], ⟨124, true, (700677/1000000)⟩⟩]
def state77 : List Endpoint := [⟨124, true, (700677/1000000)⟩, ⟨78, true, (40469/125000)⟩, ⟨14, true, (348711/1000000)⟩, ⟨267, false, (113533/500000)⟩, ⟨17, true, (162711/1000000)⟩, ⟨579, true, (16629/125000)⟩, ⟨468, true, (56223/500000)⟩, ⟨346, false, (121121/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 62, [70, 89, 14], ⟨146, false, (261501/500000)⟩⟩, ⟨.polynomial 101, [90, 14, 32], ⟨249, true, (139867/200000)⟩⟩, ⟨.polynomial 103, [89, 42, 7], ⟨259, true, (26487/62500)⟩⟩, ⟨.polynomial 65, [20, 85, 42], ⟨347, true, (364061/1000000)⟩⟩, ⟨.polynomial 87, [70, 0, 53], ⟨379, false, (326897/1000000)⟩⟩, ⟨.polynomial 66, [87, 24, 82], ⟨378, true, (159031/500000)⟩⟩, ⟨.polynomial 67, [25, 53, 81], ⟨389, true, (199353/500000)⟩⟩, ⟨.polynomial 70, [85, 12, 83], ⟨569, true, (39879/125000)⟩⟩]
def state78 : List Endpoint := [⟨569, true, (39879/125000)⟩, ⟨389, true, (199353/500000)⟩, ⟨378, true, (159031/500000)⟩, ⟨379, false, (326897/1000000)⟩, ⟨347, true, (364061/1000000)⟩, ⟨259, true, (26487/62500)⟩, ⟨249, true, (139867/200000)⟩, ⟨146, false, (261501/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 97, [56, 13, 82], ⟨589, true, (96047/250000)⟩⟩, ⟨.polynomial 0, [107, 10, 53, 103, 80], ⟨37, true, (6111/25000)⟩⟩, ⟨.polynomial 3, [110, 39, 108, 100, 83], ⟨235, true, (2009/12500)⟩⟩, ⟨.polynomial 72, [111, 4, 108, 101, 84], ⟨239, true, (123037/1000000)⟩⟩, ⟨.polynomial 5, [102, 96, 0, 97, 73], ⟨234, true, (128449/1000000)⟩⟩, ⟨.polynomial 73, [0, 44, 102, 97, 82], ⟨346, true, (126639/1000000)⟩⟩, ⟨.polynomial 98, [1, 44, 12, 99, 80], ⟨248, true, (148827/1000000)⟩⟩, ⟨.polynomial 14, [42, 94, 107, 98, 53], ⟨139, true, (27759/250000)⟩⟩]
def state79 : List Endpoint := [⟨139, true, (27759/250000)⟩, ⟨248, true, (148827/1000000)⟩, ⟨346, true, (126639/1000000)⟩, ⟨234, true, (128449/1000000)⟩, ⟨239, true, (123037/1000000)⟩, ⟨235, true, (2009/12500)⟩, ⟨37, true, (6111/25000)⟩, ⟨589, true, (96047/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨139, true, (27759/250000)⟩, ⟨248, true, (148827/1000000)⟩, ⟨346, true, (126639/1000000)⟩, ⟨234, true, (128449/1000000)⟩, ⟨239, true, (123037/1000000)⟩, ⟨235, true, (2009/12500)⟩, ⟨37, true, (6111/25000)⟩, ⟨589, true, (96047/250000)⟩, ⟨569, true, (39879/125000)⟩, ⟨389, true, (199353/500000)⟩, ⟨378, true, (159031/500000)⟩, ⟨379, false, (326897/1000000)⟩, ⟨347, true, (364061/1000000)⟩, ⟨259, true, (26487/62500)⟩, ⟨249, true, (139867/200000)⟩, ⟨146, false, (261501/500000)⟩, ⟨124, true, (700677/1000000)⟩, ⟨78, true, (40469/125000)⟩, ⟨14, true, (348711/1000000)⟩, ⟨267, false, (113533/500000)⟩, ⟨579, true, (16629/125000)⟩, ⟨468, true, (56223/500000)⟩, ⟨346, false, (121121/500000)⟩, ⟨56, true, (91633/250000)⟩, ⟨157, false, (320463/1000000)⟩, ⟨469, false, (32183/62500)⟩, ⟨456, false, (138121/500000)⟩, ⟨269, true, (12233/50000)⟩, ⟨247, false, (532881/1000000)⟩, ⟨137, false, (417063/1000000)⟩, ⟨17, false, (415987/1000000)⟩, ⟨179, true, (12373/125000)⟩, ⟨378, false, (76691/200000)⟩, ⟨237, true, (29497/250000)⟩, ⟨169, true, (116587/1000000)⟩, ⟨489, true, (27387/62500)⟩, ⟨247, true, (176403/500000)⟩, ⟨245, true, (83509/250000)⟩, ⟨467, true, (144437/1000000)⟩, ⟨137, true, (59247/250000)⟩, ⟨127, true, (61881/250000)⟩, ⟨38, true, (36511/250000)⟩, ⟨357, true, (1702/15625)⟩, ⟨379, true, (7069/40000)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 32, 36, 37, 38, 39, 40, 42, 46, 51, 52, 55, 57, 58, 60, 61, 62, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 76, [6, 60, 17, 64, 32], ⟨67, true, (34451/250000)⟩⟩, ⟨.polynomial 92, [13, 32, 44, 63, 30], ⟨479, true, (31453/250000)⟩⟩, ⟨.polynomial 19, [14, 59, 12, 0, 13], ⟨478, true, (3531/15625)⟩⟩, ⟨.polynomial 89, [45, 60, 13, 23, 14], ⟨578, true, (6417/40000)⟩⟩, ⟨.polynomial 20, [43, 61, 14, 35, 15], ⟨178, true, (16373/100000)⟩⟩, ⟨.polynomial 23, [71, 66, 5, 68, 53], ⟨149, true, (24857/250000)⟩⟩, ⟨.polynomial 25, [6, 63, 15, 37, 17], ⟨189, true, (38079/250000)⟩⟩, ⟨.polynomial 29, [71, 21, 66, 10, 50, 78, 35], ⟨369, true, (175309/1000000)⟩⟩]
def state80 : List Endpoint := [⟨369, true, (175309/1000000)⟩, ⟨189, true, (38079/250000)⟩, ⟨149, true, (24857/250000)⟩, ⟨178, true, (16373/100000)⟩, ⟨578, true, (6417/40000)⟩, ⟨478, true, (3531/15625)⟩, ⟨479, true, (31453/250000)⟩, ⟨67, true, (34451/250000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 99, [66, 45, 15, 79, 16, 9, 60], ⟨568, true, (130377/1000000)⟩⟩, ⟨.polynomial 33, [19, 3, 66, 77, 18, 71, 54], ⟨379, true, (44239/250000)⟩⟩, ⟨.polynomial 102, [91, 31, 82, 87, 51, 81, 32], ⟨28, true, (134941/1000000)⟩⟩, ⟨.polynomial 94, [16, 9, 80, 77, 44, 74, 63], ⟨357, true, (4369/40000)⟩⟩, ⟨.polynomial 104, [49, 43, 75, 52, 25, 74, 64], ⟨157, true, (13619/125000)⟩⟩, ⟨.polynomial 90, [94, 73, 85, 12, 2, 77, 32], ⟨38, true, (149799/1000000)⟩⟩, ⟨.polynomial 35, [17, 73, 28, 78, 18, 52, 64], ⟨267, true, (23247/200000)⟩⟩, ⟨.polynomial 36, [83, 74, 9, 79, 15, 53, 65], ⟨167, true, (11019/100000)⟩⟩]
def state81 : List Endpoint := [⟨167, true, (11019/100000)⟩, ⟨267, true, (23247/200000)⟩, ⟨38, true, (149799/1000000)⟩, ⟨157, true, (13619/125000)⟩, ⟨357, true, (4369/40000)⟩, ⟨28, true, (134941/1000000)⟩, ⟨379, true, (44239/250000)⟩, ⟨568, true, (130377/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 95, [32, 75, 78, 43, 52, 50, 41], ⟨127, true, (50123/200000)⟩⟩, ⟨.polynomial 96, [85, 76, 79, 9, 29, 51, 42], ⟨137, true, (29929/125000)⟩⟩, ⟨.polynomial 91, [55, 77, 88, 16, 89, 38, 44], ⟨279, true, (199599/1000000)⟩⟩, ⟨.polynomial 41, [21, 76, 83, 54, 31, 77, 65], ⟨467, true, (73017/500000)⟩⟩, ⟨.polynomial 100, [96, 50, 44], ⟨15, false, (12869/20000)⟩⟩, ⟨.polynomial 44, [20, 94, 81], ⟨78, true, (80951/250000)⟩⟩, ⟨.polynomial 105, [75, 5, 84], ⟨247, false, (6661/12500)⟩⟩, ⟨.polynomial 45, [94, 8, 3], ⟨247, true, (355269/1000000)⟩⟩]
def state82 : List Endpoint := [⟨247, true, (355269/1000000)⟩, ⟨247, false, (6661/12500)⟩, ⟨78, true, (80951/250000)⟩, ⟨15, false, (12869/20000)⟩, ⟨467, true, (73017/500000)⟩, ⟨279, true, (199599/1000000)⟩, ⟨137, true, (29929/125000)⟩, ⟨127, true, (50123/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨247, true, (355269/1000000)⟩, ⟨247, false, (6661/12500)⟩, ⟨78, true, (80951/250000)⟩, ⟨15, false, (12869/20000)⟩, ⟨467, true, (73017/500000)⟩, ⟨279, true, (199599/1000000)⟩, ⟨137, true, (29929/125000)⟩, ⟨127, true, (50123/200000)⟩, ⟨167, true, (11019/100000)⟩, ⟨267, true, (23247/200000)⟩, ⟨38, true, (149799/1000000)⟩, ⟨157, true, (13619/125000)⟩, ⟨357, true, (4369/40000)⟩, ⟨379, true, (44239/250000)⟩, ⟨568, true, (130377/1000000)⟩, ⟨369, true, (175309/1000000)⟩, ⟨189, true, (38079/250000)⟩, ⟨178, true, (16373/100000)⟩, ⟨578, true, (6417/40000)⟩, ⟨478, true, (3531/15625)⟩, ⟨479, true, (31453/250000)⟩, ⟨346, true, (126639/1000000)⟩, ⟨234, true, (128449/1000000)⟩, ⟨239, true, (123037/1000000)⟩, ⟨569, true, (39879/125000)⟩, ⟨378, true, (159031/500000)⟩, ⟨249, true, (139867/200000)⟩, ⟨146, false, (261501/500000)⟩, ⟨124, true, (700677/1000000)⟩, ⟨14, true, (348711/1000000)⟩, ⟨56, true, (91633/250000)⟩, ⟨269, true, (12233/50000)⟩, ⟨158, false, (51358157237/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (380177/1000000)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (142785194616421/251000000000000)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨35, true, (619823/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 26, 27, 28, 32, 34, 38, 39, 40, 42, 47, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 49, [21, 52, 4], ⟨347, true, (365673/1000000)⟩⟩, ⟨.polynomial 50, [39, 14, 21], ⟨347, false, (128107/250000)⟩⟩, ⟨.polynomial 52, [52, 6, 10], ⟨146, true, (43653/125000)⟩⟩, ⟨.polynomial 53, [7, 23, 50], ⟨469, true, (182423/500000)⟩⟩, ⟨.polynomial 93, [23, 24, 49], ⟨489, true, (111199/250000)⟩⟩, ⟨.polynomial 83, [34, 48], ⟨15, true, (154801/1000000)⟩⟩, ⟨.polynomial 56, [28], ⟨123, true, (128449/1000000)⟩⟩, ⟨.polynomial 57, [1], ⟨13, true, (154801/1000000)⟩⟩]
def state83 : List Endpoint := [⟨13, true, (154801/1000000)⟩, ⟨123, true, (128449/1000000)⟩, ⟨15, true, (154801/1000000)⟩, ⟨489, true, (111199/250000)⟩, ⟨469, true, (182423/500000)⟩, ⟨146, true, (43653/125000)⟩, ⟨347, false, (128107/250000)⟩, ⟨347, true, (365673/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [50, 22, 66, 38, 67, 57, 24], ⟨169, true, (29451/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [51, 27, 11, 70, 72, 19], ⟨37, true, (61219/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [52, 28, 12, 71, 54, 47], ⟨378, false, (191719/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [53, 29, 13, 72, 70, 60, 27], ⟨179, true, (99293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [53, 62, 19, 12, 5, 51], ⟨137, false, (414597/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [14, 17, 22, 69, 70, 68, 38], ⟨368, true, (66139/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [54, 10, 45, 70, 36, 68], ⟨346, true, (1986/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [13, 19, 67, 0, 8, 43, 22], ⟨126, true, (65651/250000)⟩⟩]
def state84 : List Endpoint := [⟨126, true, (65651/250000)⟩, ⟨346, true, (1986/15625)⟩, ⟨368, true, (66139/500000)⟩, ⟨137, false, (414597/1000000)⟩, ⟨179, true, (99293/1000000)⟩, ⟨378, false, (191719/500000)⟩, ⟨37, true, (61219/250000)⟩, ⟨169, true, (29451/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [14, 20, 68, 1, 39, 42, 21], ⟨269, true, (246619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [55, 13, 32, 2, 55], ⟨469, false, (512783/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [7, 66, 4, 70, 8, 20], ⟨67, true, (137929/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [46, 27, 23, 69, 70, 68, 43], ⟨579, true, (16649/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [52, 37, 38, 31, 83, 12, 30], ⟨37, true, (122593/500000)⟩⟩, ⟨.polynomial 61, [2, 79, 69], ⟨78, true, (323929/1000000)⟩⟩, ⟨.polynomial 62, [78, 6, 19], ⟨124, true, (176207/250000)⟩⟩, ⟨.polynomial 101, [79, 6, 19], ⟨249, true, (140893/200000)⟩⟩]
def state85 : List Endpoint := [⟨249, true, (140893/200000)⟩, ⟨124, true, (176207/250000)⟩, ⟨78, true, (323929/1000000)⟩, ⟨37, true, (122593/500000)⟩, ⟨579, true, (16649/125000)⟩, ⟨67, true, (137929/1000000)⟩, ⟨469, false, (512783/1000000)⟩, ⟨269, true, (246619/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨249, true, (140893/200000)⟩, ⟨124, true, (176207/250000)⟩, ⟨78, true, (323929/1000000)⟩, ⟨37, true, (122593/500000)⟩, ⟨579, true, (16649/125000)⟩, ⟨469, false, (512783/1000000)⟩, ⟨269, true, (246619/1000000)⟩, ⟨346, true, (1986/15625)⟩, ⟨368, true, (66139/500000)⟩, ⟨137, false, (414597/1000000)⟩, ⟨179, true, (99293/1000000)⟩, ⟨378, false, (191719/500000)⟩, ⟨169, true, (29451/250000)⟩, ⟨13, true, (154801/1000000)⟩, ⟨123, true, (128449/1000000)⟩, ⟨489, true, (111199/250000)⟩, ⟨469, true, (182423/500000)⟩, ⟨347, true, (365673/1000000)⟩, ⟨247, true, (355269/1000000)⟩, ⟨15, false, (12869/20000)⟩, ⟨467, true, (73017/500000)⟩, ⟨137, true, (29929/125000)⟩, ⟨357, true, (4369/40000)⟩, ⟨379, true, (44239/250000)⟩, ⟨369, true, (175309/1000000)⟩, ⟨479, true, (31453/250000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (37119792582883/62750000000000)⟩, ⟨138, false, (37474021832883/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51358157237/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (463308243703/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (619823/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (26887709272497/125500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 23, 24, 27, 28, 30, 36, 37, 39, 44, 57, 58, 59, 60, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 106, [17, 21, 40], ⟨134, true, (139621/200000)⟩⟩, ⟨.polynomial 65, [8, 43, 21], ⟨347, true, (183069/500000)⟩⟩, ⟨.polynomial 87, [32, 0, 27], ⟨379, false, (161623/500000)⟩⟩, ⟨.polynomial 66, [45, 11, 41], ⟨378, true, (159139/500000)⟩⟩, ⟨.polynomial 67, [12, 28, 40], ⟨389, true, (400587/1000000)⟩⟩, ⟨.polynomial 72, [59, 0, 57, 52, 39], ⟨239, true, (24683/200000)⟩⟩, ⟨.polynomial 107, [20, 51, 53, 5, 34], ⟨234, true, (128717/1000000)⟩⟩, ⟨.polynomial 73, [0, 23, 53, 51, 38], ⟨346, true, (25443/200000)⟩⟩]
def state86 : List Endpoint := [⟨346, true, (25443/200000)⟩, ⟨234, true, (128717/1000000)⟩, ⟨239, true, (24683/200000)⟩, ⟨389, true, (400587/1000000)⟩, ⟨378, true, (159139/500000)⟩, ⟨379, false, (161623/500000)⟩, ⟨347, true, (183069/500000)⟩, ⟨134, true, (139621/200000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 14, [21, 47, 57, 51, 27], ⟨139, true, (111959/1000000)⟩⟩, ⟨.polynomial 76, [12, 47, 11, 51, 20], ⟨67, true, (69017/500000)⟩⟩, ⟨.polynomial 92, [8, 20, 33, 50, 19], ⟨479, true, (127381/1000000)⟩⟩, ⟨.polynomial 19, [9, 46, 7, 0, 8], ⟨478, true, (230763/1000000)⟩⟩, ⟨.polynomial 89, [34, 47, 8, 16, 9], ⟨578, true, (162569/1000000)⟩⟩, ⟨.polynomial 23, [57, 52, 4, 54, 42], ⟨149, true, (49771/500000)⟩⟩, ⟨.polynomial 25, [5, 49, 9, 24, 11], ⟨189, true, (155261/1000000)⟩⟩, ⟨.polynomial 33, [11, 1, 50, 14, 10, 55, 41], ⟨379, true, (44443/250000)⟩⟩]
def state87 : List Endpoint := [⟨379, true, (44443/250000)⟩, ⟨189, true, (155261/1000000)⟩, ⟨149, true, (49771/500000)⟩, ⟨578, true, (162569/1000000)⟩, ⟨478, true, (230763/1000000)⟩, ⟨479, true, (127381/1000000)⟩, ⟨67, true, (69017/500000)⟩, ⟨139, true, (111959/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 35, [9, 53, 16, 58, 10, 36, 46], ⟨267, true, (2929/25000)⟩⟩, ⟨.polynomial 36, [16, 54, 3, 59, 8, 37, 47], ⟨167, true, (55527/500000)⟩⟩, ⟨.polynomial 95, [19, 55, 58, 24, 36, 30, 23], ⟨127, true, (10167/40000)⟩⟩, ⟨.polynomial 41, [11, 54, 61, 34, 17, 55, 46], ⟨467, true, (14749/100000)⟩⟩, ⟨.polynomial 44, [10, 68, 58], ⟨78, true, (162017/500000)⟩⟩, ⟨.polynomial 105, [53, 2, 61], ⟨247, false, (13233/25000)⟩⟩, ⟨.polynomial 49, [14, 64, 2], ⟨347, true, (73541/200000)⟩⟩, ⟨.polynomial 52, [63, 3, 5], ⟨146, true, (43943/125000)⟩⟩]
def state88 : List Endpoint := [⟨146, true, (43943/125000)⟩, ⟨347, true, (73541/200000)⟩, ⟨247, false, (13233/25000)⟩, ⟨78, true, (162017/500000)⟩, ⟨467, true, (14749/100000)⟩, ⟨127, true, (10167/40000)⟩, ⟨167, true, (55527/500000)⟩, ⟨267, true, (2929/25000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨146, true, (43943/125000)⟩, ⟨347, true, (73541/200000)⟩, ⟨247, false, (13233/25000)⟩, ⟨78, true, (162017/500000)⟩, ⟨467, true, (14749/100000)⟩, ⟨267, true, (2929/25000)⟩, ⟨379, true, (44443/250000)⟩, ⟨189, true, (155261/1000000)⟩, ⟨578, true, (162569/1000000)⟩, ⟨478, true, (230763/1000000)⟩, ⟨479, true, (127381/1000000)⟩, ⟨378, true, (159139/500000)⟩, ⟨249, true, (140893/200000)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 20, 24, 57, 59, 61, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 93, [9, 10, 14], ⟨489, true, (56393/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [14, 9, 4, 27, 25, 17, 8], ⟨179, true, (49803/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [4, 6, 7, 23, 24, 22, 13], ⟨368, true, (6629/50000)⟩⟩]
def state89 : List Endpoint := [⟨368, true, (6629/50000)⟩, ⟨179, true, (49803/500000)⟩, ⟨489, true, (56393/125000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor2 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-56393/125000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-159139/500000),[])]
def factor5 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-73541/200000),[])]
def factor6 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-44443/250000),[])]
def factor8 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-43943/125000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5]),(-1,[3])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation20
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-49803/500000),[])]
def factor26 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-140893/200000),[])]
def factor29 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-6629/50000),[])]
def factor30 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (56393/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((56393/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (159139/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((159139/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (73541/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((73541/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (44443/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((44443/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (43943/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((43943/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation20.terms (by simpa [CoordinateRelation20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (49803/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((49803/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (140893/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((140893/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (6629/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((6629/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((100423/500000),(410031/1000000)), ((18097/125000),(402261/1000000)), ((26279/40000),(722673/1000000)), ((26279/40000),(722673/1000000)), ((26279/40000),(722673/1000000)), ((722633/1000000),(168643/200000)), ((8868/15625),(71873/100000)), ((283469/1000000),(116653/250000)), ((51343/125000),(121833/250000)), ((132803/200000),(145737/200000)), ((951141/1000000),1), ((159193/1000000),(290251/1000000)), ((18097/125000),(214689/1000000)), ((852969/1000000),(967531/1000000))]

def box0 : Box := [((31/251),(524323/1000000)), ((31/251),(31657/55000)), ((619823/1000000),(210111/250000)), ((632303/1000000),(220/251)), ((619823/1000000),(220/251)), ((619823/1000000),(220/251)), ((469883/1000000),(80887/100000)), ((43301/200000),(559819/1000000)), ((66957/200000),(28321/50000)), ((550623/1000000),(156699/200000)), ((855039/1000000),1), ((31/251),(382207/1000000)), ((31/251),(13089/50000)), ((779497/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(26121/62500)⟩, ⟨1,3,true,(632303/1000000)⟩, ⟨1,12,false,(13089/50000)⟩, ⟨2,11,false,(382207/1000000)⟩, ⟨3,13,true,(779497/1000000)⟩, ⟨4,2,false,(210111/250000)⟩, ⟨4,8,false,(28321/50000)⟩, ⟨4,9,true,(550623/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(524323/1000000)), ((31/251),(31657/55000)), ((619823/1000000),(210111/250000)), ((632303/1000000),(220/251)), ((619823/1000000),(210111/250000)), ((632303/1000000),(220/251)), ((495239/1000000),(390431/500000)), ((43301/200000),(524951/1000000)), ((21743/62500),(563553/1000000)), ((550623/1000000),(156699/200000)), ((887003/1000000),1), ((31/251),(382207/1000000)), ((31/251),(13089/50000)), ((779497/1000000),1)]
def cutGroup1 : List Cut := [⟨4,10,true,(887003/1000000)⟩, ⟨5,8,false,(563553/1000000)⟩, ⟨6,6,true,(495239/1000000)⟩, ⟨7,8,true,(21743/62500)⟩, ⟨8,7,false,(524951/1000000)⟩, ⟨9,6,false,(390431/500000)⟩, ⟨10,5,true,(632303/1000000)⟩, ⟨11,4,false,(210111/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((64859/500000),(257511/500000)), ((125579/1000000),(31657/55000)), ((619823/1000000),(210111/250000)), ((632303/1000000),(210111/250000)), ((619823/1000000),(210111/250000)), ((632303/1000000),(435141/500000)), ((495239/1000000),(390431/500000)), ((43301/200000),(524951/1000000)), ((21743/62500),(563553/1000000)), ((550623/1000000),(156699/200000)), ((887003/1000000),1), ((64859/500000),(382207/1000000)), ((125579/1000000),(13089/50000)), ((779497/1000000),1)]
def cutGroup2 : List Cut := [⟨12,0,true,(64859/500000)⟩, ⟨13,11,true,(64859/500000)⟩, ⟨14,3,false,(435141/500000)⟩, ⟨15,5,false,(435141/500000)⟩, ⟨16,0,false,(257511/500000)⟩, ⟨16,12,true,(125579/1000000)⟩, ⟨17,1,true,(125579/1000000)⟩, ⟨18,3,false,(210111/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((65047/500000),(257511/500000)), ((125643/1000000),(557377/1000000)), ((632303/1000000),(210111/250000)), ((644027/1000000),(210111/250000)), ((632303/1000000),(210111/250000)), ((632303/1000000),(435141/500000)), ((495239/1000000),(390431/500000)), ((43301/200000),(524951/1000000)), ((21743/62500),(563553/1000000)), ((550623/1000000),(156699/200000)), ((887003/1000000),1), ((65053/500000),(382207/1000000)), ((125643/1000000),(13089/50000)), ((779497/1000000),1)]
def cutGroup3 : List Cut := [⟨18,4,true,(632303/1000000)⟩, ⟨19,1,false,(557377/1000000)⟩, ⟨20,2,true,(632303/1000000)⟩, ⟨21,0,true,(65047/500000)⟩, ⟨22,1,true,(125643/1000000)⟩, ⟨23,12,true,(125643/1000000)⟩, ⟨24,11,true,(65053/500000)⟩, ⟨1,3,true,(644027/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((65047/500000),(257511/500000)), ((125643/1000000),(557377/1000000)), ((632303/1000000),(787321/1000000)), ((644027/1000000),(210111/250000)), ((632303/1000000),(210111/250000)), ((632303/1000000),(434947/500000)), ((495239/1000000),(390431/500000)), ((43301/200000),(524951/1000000)), ((21743/62500),(272411/500000)), ((149667/250000),(156699/200000)), ((45663/50000),1), ((65053/500000),(86273/250000)), ((125643/1000000),(244053/1000000)), ((99741/125000),1)]
def cutGroup4 : List Cut := [⟨1,12,false,(244053/1000000)⟩, ⟨2,11,false,(86273/250000)⟩, ⟨3,5,false,(434947/500000)⟩, ⟨3,13,true,(99741/125000)⟩, ⟨4,2,false,(787321/1000000)⟩, ⟨4,8,false,(272411/500000)⟩, ⟨4,9,true,(149667/250000)⟩, ⟨4,10,true,(45663/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((65047/500000),(257511/500000)), ((125643/1000000),(557377/1000000)), ((632303/1000000),(787321/1000000)), ((644027/1000000),(210111/250000)), ((632303/1000000),(210111/250000)), ((644027/1000000),(434947/500000)), ((269127/500000),(94791/125000)), ((2231/10000),(502499/1000000)), ((358331/1000000),(272411/500000)), ((149667/250000),(383171/500000)), ((45663/50000),1), ((65053/500000),(86273/250000)), ((125643/1000000),(244053/1000000)), ((800059/1000000),1)]
def cutGroup5 : List Cut := [⟨25,13,true,(800059/1000000)⟩, ⟨6,6,true,(269127/500000)⟩, ⟨7,8,true,(358331/1000000)⟩, ⟨8,7,false,(502499/1000000)⟩, ⟨26,9,false,(383171/500000)⟩, ⟨27,7,true,(2231/10000)⟩, ⟨9,6,false,(94791/125000)⟩, ⟨10,5,true,(644027/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((140551/1000000),(95677/200000)), ((32341/250000),(129457/250000)), ((632303/1000000),(787321/1000000)), ((644027/1000000),(210111/250000)), ((632303/1000000),(787321/1000000)), ((644027/1000000),(859449/1000000)), ((269127/500000),(94791/125000)), ((2231/10000),(502499/1000000)), ((358331/1000000),(272411/500000)), ((149667/250000),(383171/500000)), ((45663/50000),1), ((140551/1000000),(86273/250000)), ((32341/250000),(244053/1000000)), ((800059/1000000),1)]
def cutGroup6 : List Cut := [⟨11,4,false,(787321/1000000)⟩, ⟨12,0,true,(140551/1000000)⟩, ⟨13,1,false,(129457/250000)⟩, ⟨13,11,true,(140551/1000000)⟩, ⟨15,5,false,(859449/1000000)⟩, ⟨16,0,false,(95677/200000)⟩, ⟨16,12,true,(32341/250000)⟩, ⟨17,1,true,(32341/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((70673/500000),(95677/200000)), ((129507/1000000),(129457/250000)), ((644027/1000000),(787321/1000000)), ((644027/1000000),(787321/1000000)), ((644027/1000000),(787321/1000000)), ((644027/1000000),(859449/1000000)), ((269127/500000),(94791/125000)), ((2231/10000),(502499/1000000)), ((358331/1000000),(272411/500000)), ((149667/250000),(383171/500000)), ((45663/50000),1), ((141377/1000000),(86273/250000)), ((129507/1000000),(244053/1000000)), ((809271/1000000),1)]
def cutGroup7 : List Cut := [⟨18,3,false,(787321/1000000)⟩, ⟨18,4,true,(644027/1000000)⟩, ⟨20,2,true,(644027/1000000)⟩, ⟨21,0,true,(70673/500000)⟩, ⟨22,1,true,(129507/1000000)⟩, ⟨23,12,true,(129507/1000000)⟩, ⟨24,11,true,(141377/1000000)⟩, ⟨28,13,true,(809271/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((70673/500000),(95677/200000)), ((129507/1000000),(129457/250000)), ((644027/1000000),(722673/1000000)), ((26279/40000),(787321/1000000)), ((644027/1000000),(787321/1000000)), ((644027/1000000),(858623/1000000)), ((269127/500000),(94791/125000)), ((283469/1000000),(502499/1000000)), ((358331/1000000),(272411/500000)), ((149667/250000),(383171/500000)), ((45663/50000),1), ((141377/1000000),(290251/1000000)), ((129507/1000000),(214689/1000000)), ((820703/1000000),1)]
def cutGroup8 : List Cut := [⟨1,3,true,(26279/40000)⟩, ⟨1,12,false,(214689/1000000)⟩, ⟨1,13,true,(811599/1000000)⟩, ⟨2,11,false,(290251/1000000)⟩, ⟨3,5,false,(858623/1000000)⟩, ⟨3,13,true,(820703/1000000)⟩, ⟨29,7,true,(283469/1000000)⟩, ⟨4,2,false,(722673/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((70673/500000),(95677/200000)), ((129507/1000000),(129457/250000)), ((644027/1000000),(722673/1000000)), ((26279/40000),(787321/1000000)), ((644027/1000000),(787321/1000000)), ((644027/1000000),(858623/1000000)), ((8868/15625),(94791/125000)), ((283469/1000000),(243509/500000)), ((359439/1000000),(121833/250000)), ((330579/500000),(383171/500000)), ((951141/1000000),1), ((159193/1000000),(290251/1000000)), ((129507/1000000),(214689/1000000)), ((852969/1000000),1)]
def cutGroup9 : List Cut := [⟨4,8,false,(121833/250000)⟩, ⟨4,9,true,(330579/500000)⟩, ⟨4,10,true,(951141/1000000)⟩, ⟨4,11,true,(159193/1000000)⟩, ⟨25,13,true,(852969/1000000)⟩, ⟨6,6,true,(8868/15625)⟩, ⟨30,7,false,(243509/500000)⟩, ⟨30,8,true,(359439/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((100423/500000),(95677/200000)), ((129507/1000000),(129457/250000)), ((644027/1000000),(722673/1000000)), ((26279/40000),(787321/1000000)), ((644027/1000000),(787321/1000000)), ((722633/1000000),(858623/1000000)), ((8868/15625),(71873/100000)), ((283469/1000000),(116653/250000)), ((201979/500000),(121833/250000)), ((330579/500000),(145737/200000)), ((951141/1000000),1), ((159193/1000000),(290251/1000000)), ((129507/1000000),(214689/1000000)), ((852969/1000000),1)]
def cutGroup10 : List Cut := [⟨7,8,true,(12193/31250)⟩, ⟨8,7,false,(116653/250000)⟩, ⟨26,5,true,(722633/1000000)⟩, ⟨26,9,false,(737803/1000000)⟩, ⟨31,0,true,(100423/500000)⟩, ⟨31,8,true,(201979/500000)⟩, ⟨31,9,false,(145737/200000)⟩, ⟨9,6,false,(71873/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((100423/500000),(410031/1000000)), ((129507/1000000),(402261/1000000)), ((644027/1000000),(722673/1000000)), ((26279/40000),(787321/1000000)), ((644027/1000000),(722673/1000000)), ((722633/1000000),(168643/200000)), ((8868/15625),(71873/100000)), ((283469/1000000),(116653/250000)), ((51343/125000),(121833/250000)), ((132803/200000),(145737/200000)), ((951141/1000000),1), ((159193/1000000),(290251/1000000)), ((18097/125000),(214689/1000000)), ((852969/1000000),(967531/1000000))]
def cutGroup11 : List Cut := [⟨32,8,true,(51343/125000)⟩, ⟨32,9,true,(132803/200000)⟩, ⟨32,13,false,(967531/1000000)⟩, ⟨11,4,false,(722673/1000000)⟩, ⟨13,1,false,(402261/1000000)⟩, ⟨15,5,false,(168643/200000)⟩, ⟨16,0,false,(410031/1000000)⟩, ⟨16,12,true,(18097/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨17,1,true,(18097/125000)⟩, ⟨18,3,false,(722673/1000000)⟩, ⟨18,4,true,(26279/40000)⟩, ⟨20,2,true,(26279/40000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state89, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRppmmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  exact coordinate_bounds p hbox hs hstate89


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-70625486943/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-41909863933/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-239243029467/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-2271668063/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-56761308633/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-80081398043/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((489636203/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-58368313653/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-136618716827/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-61988757731/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-194158946247/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-339772610379/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-131786357607/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((12351/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-169643/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-204621390273/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-4893967369/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-1497707663/31250000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((86650747999/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb20 := (Bracket.fact (8,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
  have hm := p.domain.triangle_checked (t := (3,5,9)) (sg := true)
    (ps := [6, 7]) hs (by decide +kernel)
  have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
      [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((577897/1000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,
    vertices,sixConfig,nConfig,sarea] at hm hcap
  nlinarith only [hm,hcap]


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRppmmmpmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rppmmmpmpm
