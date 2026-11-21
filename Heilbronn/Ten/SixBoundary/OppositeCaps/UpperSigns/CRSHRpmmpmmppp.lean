module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRpmmpmmpp

/-! The scalar contradiction of the CR/SH route Rpmmpmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmmppp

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

open UpperSigns.CR_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,2,9) false, Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,8,1) false, Bracket.fact (7,4,9) true, Bracket.fact (6,8,5) true, Bracket.fact (3,6,5) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((3259069939/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-117741242667/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((21869741839/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-11923610499/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-108621115957/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((48716383047/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((39252434799/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-14923647011/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((8463/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-7598496321/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨5, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 6, .central false, .hull 4, false, true⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (3,9,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb20 := (Bracket.fact (3,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (8,1,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (6,2,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,2,3,9⟩) ht21
      (by decide : Plucker.infer ⟨6,0,2,3,9⟩ tb21 = some (Bracket.fact (6,2,9) false))
  let tb22 := (Bracket.fact (6,2,9) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨159, false, (193306332063/500000000000)⟩, ⟨158, false, (414102259041/500000000000)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (372143/500000)⟩, ⟨358, false, (469189/1000000)⟩, ⟨135, false, (434131/500000)⟩, ⟨134, false, (851611917051/1000000000000)⟩, ⟨129, false, (550922770763/1000000000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨259, false, (372143/500000)⟩, ⟨125, false, (207195451399/250000000000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨18, false, (75011/100000)⟩, ⟨59, false, (162823354647/250000000000)⟩, ⟨58, false, (437527407567/500000000000)⟩, ⟨49, false, (104737752609/125000000000)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨29, false, (275966894947/500000000000)⟩, ⟨28, false, (513057080839/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (333547174481/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (108002749633/250000000000)⟩, ⟨345, true, (65869/500000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (224839156427/500000000000)⟩, ⟨245, true, (185171246111/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (54326100301/250000000000)⟩, ⟨37, true, (117741242667/1000000000000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,9) false (193306332063/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((193306332063/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (414102259041/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((414102259041/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (137540680911/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((137540680911/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141997250367/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141997250367/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (372143/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((372143/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (469189/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((469189/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (434131/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((434131/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (851611917051/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((851611917051/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (550922770763/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((550922770763/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52187473099/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52187473099/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (372143/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((372143/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (207195451399/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((207195451399/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (54691078509/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((54691078509/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (75011/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((75011/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (162823354647/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((162823354647/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (437527407567/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((437527407567/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (104737752609/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((104737752609/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (270265624581/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((270265624581/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (275966894947/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((275966894947/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (513057080839/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((513057080839/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (333547174481/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((333547174481/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (108002749633/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-108002749633/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (65869/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-65869/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (224839156427/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-224839156427/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (185171246111/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-185171246111/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (54326100301/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-54326100301/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (117741242667/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-117741242667/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (530811/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-530811/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(-1,[235, 156]), (1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,4,1,6⟩
def clause : Clause := [[(-1,[245, 156]), (1,[125, 456]), (-1,[256, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(-1,[245, 157]), (1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,4,1,8⟩
def clause : Clause := [[(1,[49, 189]), (-1,[19, 489]), (-1,[89, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 3 6 9
def clause : Clause := [[(1,[36, 259]), (-1,[369, 25]), (-1,[69, 235]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (1,[146, 25]), (-1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 4 6 9
def clause : Clause := [[(-1,[46, 259]), (1,[469, 25]), (-1,[69, 245]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(1,[136, 259]), (-1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 3 5 6 7
def clause : Clause := [[(-1,[356, 127]), (-1,[567, 123]), (-1,[367, 125]), (1,[357, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 4 2 5 1 6
def clause : Clause := [[(1,[125, 346]), (-1,[156, 234]), (-1,[126, 345]), (-1,[256, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 2 5 1 6
def clause : Clause := [[(-1,[125, 369]), (-1,[156, 239]), (1,[126, 359]), (-1,[256, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 1 0 4 8 9
def clause : Clause := [[(-1,[48, 159]), (-1,[489, 15]), (-1,[89, 145]), (1,[49, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(-1,[356, 178]), (1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [[(-1,[235, 167]), (1,[135, 267]), (-1,[125, 367]), (-1,[123, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (1,[135, 269]), (-1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 9 4 5 1 8
def clause : Clause := [[(-1,[145, 89]), (1,[158, 49]), (-1,[148, 59]), (-1,[458, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(1,[136, 257]), (-1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 7 0 2 5 6
def clause : Clause := [[(-1,[25, 367]), (-1,[256, 37]), (-1,[56, 237]), (1,[26, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 9 4 5 1 7
def clause : Clause := [[(-1,[145, 379]), (-1,[157, 349]), (-1,[147, 359]), (1,[457, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (5,4,8,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (-1,[256, 136]), (1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(1,[134, 67]), (-1,[147, 36]), (-1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(1,[36, 257]), (-1,[367, 25]), (-1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 7 2 4 5 6
def clause : Clause := [[(-1,[245, 367]), (-1,[456, 237]), (-1,[256, 347]), (1,[246, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 3 7 2 5 1 6
def clause : Clause := [[(-1,[125, 367]), (-1,[156, 237]), (1,[126, 357]), (-1,[256, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(1,[156]), (1,[568]), (-1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨3,4,5,6,7⟩
def clause : Clause := [[(-1,[345, 367]), (1,[346, 357]), (-1,[347, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (-1,[356, 137]), (1,[357, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(-1,[236, 456]), (1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(-1,[236, 467]), (-1,[246, 367]), (1,[267, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨6,2,3,5,7⟩
def clause : Clause := [[(-1,[236, 567]), (-1,[256, 367]), (1,[267, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(-1,[236, 679]), (-1,[267, 369]), (1,[269, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,2,4,5,7⟩
def clause : Clause := [[(1,[246, 567]), (-1,[256, 467]), (-1,[267, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (-1,[267, 468]), (1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨6,2,5,1,7⟩
def clause : Clause := [[(-1,[256, 167]), (1,[126, 567]), (-1,[267, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(1,[267, 689]), (-1,[268, 679]), (-1,[269, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,0,4,6,8⟩
def clause : Clause := [[(-1,[47, 678]), (-1,[67, 478]), (1,[78, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(1,[457, 167]), (-1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,4,5,6,8⟩
def clause : Clause := [[(-1,[457, 678]), (1,[467, 578]), (-1,[478, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,4,1,6,8⟩
def clause : Clause := [[(-1,[147, 678]), (1,[467, 178]), (-1,[478, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨8,0,4,5,7⟩
def clause : Clause := [[(-1,[48, 578]), (1,[58, 478]), (-1,[78, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨8,0,4,6,9⟩
def clause : Clause := [[(-1,[48, 689]), (-1,[68, 489]), (1,[89, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 0 1 3 5 6 7
def clause : Clause := [[(-1,[356, 17]), (-1,[567, 13]), (-1,[367, 15]), (1,[357, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 0 6 4 5 7 8
def clause : Clause := [[(-1,[457, 68]), (-1,[578, 46]), (1,[478, 56]), (-1,[458, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 0 6 4 1 7 8
def clause : Clause := [[(-1,[147, 68]), (-1,[178, 46]), (-1,[478, 16]), (1,[148, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 0 7 4 5 1 6
def clause : Clause := [[(-1,[145, 67]), (1,[156, 47]), (-1,[146, 57]), (-1,[456, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 0 7 4 1 6 8
def clause : Clause := [[(1,[146, 78]), (-1,[168, 47]), (-1,[468, 17]), (-1,[148, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 0 8 2 5 6 7
def clause : Clause := [[(-1,[256, 78]), (1,[567, 28]), (-1,[267, 58]), (1,[257, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.1
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.2
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 71, 46], ⟨39, true, (303741/1000000)⟩⟩, ⟨.polynomial 1, [17, 74, 27], ⟨69, false, (344529/500000)⟩⟩, ⟨.polynomial 1, [18, 75, 74], ⟨689, false, (251529/500000)⟩⟩, ⟨.polynomial 2, [13, 55, 39], ⟨357, false, (341131/500000)⟩⟩, ⟨.polynomial 3, [92, 67, 90, 72, 28], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [93, 50, 4, 71, 26], ⟨239, true, (50131/500000)⟩⟩, ⟨.polynomial 5, [1, 60, 72, 62, 13], ⟨235, true, (21567/200000)⟩⟩, ⟨.polynomial 6, [66, 58, 64, 63, 18], ⟨358, true, (118947/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (118947/1000000)⟩, ⟨235, true, (21567/200000)⟩, ⟨239, true, (50131/500000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨357, false, (341131/500000)⟩, ⟨689, false, (251529/500000)⟩, ⟨69, false, (344529/500000)⟩, ⟨39, true, (303741/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [1, 45, 70, 64, 23], ⟨356, true, (114177/1000000)⟩⟩, ⟨.polynomial 8, [74, 46, 71, 53, 24], ⟨456, true, (93643/1000000)⟩⟩, ⟨.polynomial 9, [75, 46, 71, 54, 25], ⟨457, true, (1147/10000)⟩⟩, ⟨.polynomial 10, [97, 67, 90, 6, 26], ⟨13, true, (7099/62500)⟩⟩, ⟨.polynomial 11, [98, 56, 91, 76, 27], ⟨14, true, (91343/500000)⟩⟩, ⟨.polynomial 12, [77, 49, 76, 54, 17], ⟨127, true, (9363/50000)⟩⟩, ⟨.polynomial 13, [72, 50, 70, 55, 18], ⟨137, true, (11523/62500)⟩⟩, ⟨.polynomial 14, [88, 45, 87, 46, 12], ⟨16, true, (103157/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (103157/1000000)⟩, ⟨137, true, (11523/62500)⟩, ⟨127, true, (9363/50000)⟩, ⟨14, true, (91343/500000)⟩, ⟨13, true, (7099/62500)⟩, ⟨457, true, (1147/10000)⟩, ⟨456, true, (93643/1000000)⟩, ⟨356, true, (114177/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [96, 49, 86, 59, 35], ⟨489, true, (103409/1000000)⟩⟩, ⟨.polynomial 16, [90, 45, 87, 48, 34], ⟨689, true, (60317/500000)⟩⟩, ⟨.polynomial 17, [92, 1, 88, 58, 18], ⟨49, true, (58911/200000)⟩⟩, ⟨.polynomial 18, [90, 1, 89, 46, 17], ⟨789, true, (27487/250000)⟩⟩, ⟨.polynomial 19, [68, 107, 92, 13, 19, 82, 34], ⟨36, true, (113237/1000000)⟩⟩, ⟨.polynomial 20, [8, 83, 5, 86, 102, 84, 45], ⟨146, true, (29169/200000)⟩⟩, ⟨.polynomial 21, [103, 82, 94, 87, 3, 84, 46], ⟨469, true, (76089/500000)⟩⟩, ⟨.polynomial 22, [53, 16, 71, 86, 73, 85, 37], ⟨136, true, (81/500)⟩⟩]
def state2 : List Endpoint := [⟨136, true, (81/500)⟩, ⟨469, true, (76089/500000)⟩, ⟨146, true, (29169/200000)⟩, ⟨36, true, (113237/1000000)⟩, ⟨789, true, (27487/250000)⟩, ⟨49, true, (58911/200000)⟩, ⟨689, true, (60317/500000)⟩, ⟨489, true, (103409/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [15, 10, 58, 19, 73, 87, 20], ⟨126, true, (140397/1000000)⟩⟩, ⟨.polynomial 24, [84, 0, 69, 92, 83, 87, 35], ⟨246, true, (48729/500000)⟩⟩, ⟨.polynomial 25, [63, 95, 1, 85, 88, 84, 41], ⟨346, true, (102101/1000000)⟩⟩, ⟨.polynomial 26, [109, 3, 17, 15, 108, 83, 38], ⟨56, true, (64807/500000)⟩⟩, ⟨.polynomial 27, [59, 27, 101, 78, 103, 76, 33], ⟨16, true, (116147/1000000)⟩⟩, ⟨.polynomial 28, [92, 77, 66, 23, 91, 79, 37], ⟨126, true, (79581/500000)⟩⟩, ⟨.polynomial 29, [57, 17, 101, 8, 102, 71, 33], ⟨67, true, (102697/1000000)⟩⟩, ⟨.polynomial 30, [111, 66, 14, 110, 101, 75, 51], ⟨158, true, (296483/1000000)⟩⟩]
def state3 : List Endpoint := [⟨158, true, (296483/1000000)⟩, ⟨67, true, (102697/1000000)⟩, ⟨126, true, (79581/500000)⟩, ⟨16, true, (116147/1000000)⟩, ⟨56, true, (64807/500000)⟩, ⟨346, true, (102101/1000000)⟩, ⟨246, true, (48729/500000)⟩, ⟨126, true, (140397/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨158, true, (296483/1000000)⟩, ⟨67, true, (102697/1000000)⟩, ⟨126, true, (79581/500000)⟩, ⟨16, true, (116147/1000000)⟩, ⟨56, true, (64807/500000)⟩, ⟨346, true, (102101/1000000)⟩, ⟨246, true, (48729/500000)⟩, ⟨136, true, (81/500)⟩, ⟨469, true, (76089/500000)⟩, ⟨146, true, (29169/200000)⟩, ⟨36, true, (113237/1000000)⟩, ⟨789, true, (27487/250000)⟩, ⟨489, true, (103409/1000000)⟩, ⟨137, true, (11523/62500)⟩, ⟨127, true, (9363/50000)⟩, ⟨457, true, (1147/10000)⟩, ⟨356, true, (114177/1000000)⟩, ⟨358, true, (118947/1000000)⟩, ⟨235, true, (21567/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨159, false, (193306332063/500000000000)⟩, ⟨158, false, (414102259041/500000000000)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (469189/1000000)⟩, ⟨135, false, (434131/500000)⟩, ⟨129, false, (550922770763/1000000000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨259, false, (372143/500000)⟩, ⟨125, false, (207195451399/250000000000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨18, false, (75011/100000)⟩, ⟨59, false, (162823354647/250000000000)⟩, ⟨49, false, (104737752609/125000000000)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨29, false, (275966894947/500000000000)⟩, ⟨28, false, (513057080839/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (333547174481/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (108002749633/250000000000)⟩, ⟨345, true, (65869/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (185171246111/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 17, 18, 21, 23, 24, 25, 27, 33, 34, 35, 36, 37, 38, 39, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 67, 68, 70, 71, 72, 73, 74, 75, 78, 79, 80, 81, 85, 87, 88, 89, 90, 91, 94, 95, 97, 98, 101, 102, 103, 105, 106, 108, 109, 110, 111, 112, 113, 116, 117, 118, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [79, 44, 12, 75, 71, 53, 36], ⟨178, true, (7467/62500)⟩⟩, ⟨.polynomial 32, [17, 0, 60, 1, 62, 47, 27], ⟨567, true, (48667/500000)⟩⟩, ⟨.polynomial 33, [18, 45, 60, 2, 62, 48, 28], ⟨569, true, (30933/250000)⟩⟩, ⟨.polynomial 34, [21, 50, 70, 62, 22, 1, 31], ⟨267, true, (3911/40000)⟩⟩, ⟨.polynomial 35, [22, 49, 71, 62, 23, 1, 32], ⟨269, true, (124101/1000000)⟩⟩, ⟨.polynomial 36, [87, 9, 71], ⟨25, true, (157807/500000)⟩⟩, ⟨.polynomial 37, [16, 86, 11], ⟨34, true, (154169/500000)⟩⟩, ⟨.polynomial 38, [8, 79, 49], ⟨69, true, (288697/1000000)⟩⟩]
def state4 : List Endpoint := [⟨69, true, (288697/1000000)⟩, ⟨34, true, (154169/500000)⟩, ⟨25, true, (157807/500000)⟩, ⟨269, true, (124101/1000000)⟩, ⟨267, true, (3911/40000)⟩, ⟨569, true, (30933/250000)⟩, ⟨567, true, (48667/500000)⟩, ⟨178, true, (7467/62500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [40, 22, 57], ⟨257, false, (274261/500000)⟩⟩, ⟨.polynomial 40, [75, 5, 7], ⟨257, true, (288109/1000000)⟩⟩, ⟨.polynomial 41, [76, 5, 7], ⟨259, true, (340833/1000000)⟩⟩, ⟨.polynomial 42, [16, 70, 62], ⟨347, true, (288101/1000000)⟩⟩, ⟨.polynomial 43, [17, 70, 20], ⟨349, true, (347279/1000000)⟩⟩, ⟨.polynomial 44, [41, 26, 62], ⟨357, false, (295447/500000)⟩⟩, ⟨.polynomial 45, [30, 73, 12], ⟨357, true, (304511/1000000)⟩⟩, ⟨.polynomial 46, [28, 71, 59], ⟨139, true, (5787/15625)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (5787/15625)⟩, ⟨357, true, (304511/1000000)⟩, ⟨357, false, (295447/500000)⟩, ⟨349, true, (347279/1000000)⟩, ⟨347, true, (288101/1000000)⟩, ⟨259, true, (340833/1000000)⟩, ⟨257, true, (288109/1000000)⟩, ⟨257, false, (274261/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [31, 69, 65], ⟨145, true, (3007/10000)⟩⟩, ⟨.polynomial 48, [16, 61, 28], ⟨189, true, (16121/50000)⟩⟩, ⟨.polynomial 49, [97, 59], ⟨248, true, (19413/200000)⟩⟩, ⟨.polynomial 50, [11, 57], ⟨269, true, (132937/1000000)⟩⟩, ⟨.polynomial 51, [98], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 52, [4], ⟨134, false, (6993/10000)⟩⟩, ⟨.polynomial 53, [84], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [64, 29, 103, 105, 101, 90, 6], ⟨156, true, (8497/25000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (8497/25000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (6993/10000)⟩, ⟨13, true, (279/1000)⟩, ⟨269, true, (132937/1000000)⟩, ⟨248, true, (19413/200000)⟩, ⟨189, true, (16121/50000)⟩, ⟨145, true, (3007/10000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [65, 30, 104, 106, 101, 14, 39], ⟨567, true, (4929/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [66, 31, 105, 107, 101, 14, 79], ⟨569, true, (154723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [67, 32, 106, 108, 101, 40, 79], ⟨167, true, (5307/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,9, false⟩, [67, 93, 31, 109, 65, 62], ⟨69, false, (544847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [68, 94, 32, 110, 107, 9, 83], ⟨468, true, (118833/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 75, 102, 32, 113, 48, 98], ⟨236, true, (4731/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [64, 76, 103, 33, 101, 12], ⟨689, true, (126017/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [3, 73, 103, 32, 110, 2, 43], ⟨478, true, (136013/1000000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (136013/1000000)⟩, ⟨689, true, (126017/1000000)⟩, ⟨236, true, (4731/50000)⟩, ⟨468, true, (118833/1000000)⟩, ⟨69, false, (544847/1000000)⟩, ⟨167, true, (5307/50000)⟩, ⟨569, true, (154723/1000000)⟩, ⟨567, true, (4929/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [64, 8, 34, 98, 70, 67, 106], ⟨69, false, (131757/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [65, 9, 35, 99, 65], ⟨126, false, (197951/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [66, 10, 36, 100, 104, 99, 98], ⟨346, true, (1731/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [67, 11, 37, 101, 53, 97], ⟨356, true, (61049/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [27, 11, 32, 102, 105, 53, 93], ⟨368, true, (3229/25000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 1,9, false⟩, [68, 11, 17, 103, 66, 57], ⟨169, false, (452737/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [66, 14, 45, 2, 119, 17], ⟨36, true, (4321/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [67, 15, 46, 3, 18, 117], ⟨16, true, (161269/1000000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (161269/1000000)⟩, ⟨36, true, (4321/31250)⟩, ⟨169, false, (452737/1000000)⟩, ⟨368, true, (3229/25000)⟩, ⟨356, true, (61049/500000)⟩, ⟨346, true, (1731/12500)⟩, ⟨126, false, (197951/500000)⟩, ⟨69, false, (131757/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨16, true, (161269/1000000)⟩, ⟨36, true, (4321/31250)⟩, ⟨169, false, (452737/1000000)⟩, ⟨368, true, (3229/25000)⟩, ⟨356, true, (61049/500000)⟩, ⟨346, true, (1731/12500)⟩, ⟨126, false, (197951/500000)⟩, ⟨69, false, (131757/250000)⟩, ⟨478, true, (136013/1000000)⟩, ⟨689, true, (126017/1000000)⟩, ⟨236, true, (4731/50000)⟩, ⟨468, true, (118833/1000000)⟩, ⟨167, true, (5307/50000)⟩, ⟨569, true, (154723/1000000)⟩, ⟨567, true, (4929/40000)⟩, ⟨156, true, (8497/25000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (6993/10000)⟩, ⟨13, true, (279/1000)⟩, ⟨269, true, (132937/1000000)⟩, ⟨145, true, (3007/10000)⟩, ⟨139, true, (5787/15625)⟩, ⟨357, true, (304511/1000000)⟩, ⟨357, false, (295447/500000)⟩, ⟨349, true, (347279/1000000)⟩, ⟨347, true, (288101/1000000)⟩, ⟨69, true, (288697/1000000)⟩, ⟨34, true, (154169/500000)⟩, ⟨25, true, (157807/500000)⟩, ⟨56, true, (64807/500000)⟩, ⟨246, true, (48729/500000)⟩, ⟨136, true, (81/500)⟩, ⟨146, true, (29169/200000)⟩, ⟨489, true, (103409/1000000)⟩, ⟨137, true, (11523/62500)⟩, ⟨127, true, (9363/50000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨158, false, (414102259041/500000000000)⟩, ⟨149, false, (137540680911/250000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (469189/1000000)⟩, ⟨135, false, (434131/500000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨259, false, (372143/500000)⟩, ⟨125, false, (207195451399/250000000000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨59, false, (162823354647/250000000000)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨29, false, (275966894947/500000000000)⟩, ⟨28, false, (513057080839/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (333547174481/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (65869/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (185171246111/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 32, 33, 34, 44, 46, 47, 49, 52, 53, 54, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 84, 86, 88, 89, 90, 92, 93, 94, 95, 96, 98, 99, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [44, 59, 34, 22, 87, 28, 86], ⟨27, true, (14027/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [24, 15, 68, 5, 88, 29, 0], ⟨26, true, (34451/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [25, 16, 69, 6, 38, 74, 37], ⟨126, true, (215381/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [45, 60, 6, 34, 73, 23, 67], ⟨456, true, (1371/10000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [46, 61, 7, 35, 29, 66, 12], ⟨467, true, (64697/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [47, 62, 8, 36, 29, 66, 38], ⟨469, true, (169147/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [47, 62, 71, 40, 76, 26, 69], ⟨457, true, (25243/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [46, 66, 69, 0, 34, 92, 25], ⟨37, true, (162517/500000)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (162517/500000)⟩, ⟨457, true, (25243/200000)⟩, ⟨469, true, (169147/1000000)⟩, ⟨467, true, (64697/500000)⟩, ⟨456, true, (1371/10000)⟩, ⟨126, true, (215381/1000000)⟩, ⟨26, true, (34451/250000)⟩, ⟨27, true, (14027/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,5, true⟩, [47, 67, 70, 1, 81, 55], ⟨257, false, (527061/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [48, 68, 71, 2, 25, 26], ⟨347, false, (520403/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [49, 69, 72, 3, 80, 54], ⟨357, false, (281181/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [50, 70, 73, 4, 75, 48], ⟨578, false, (108353/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [50, 68, 72, 74, 96, 12, 38], ⟨67, true, (137621/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [51, 69, 73, 75, 24, 70, 22], ⟨678, true, (25737/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [16, 69, 70, 26, 34, 10, 77], ⟨457, true, (36181/250000)⟩⟩, ⟨.polynomial 54, [13, 44, 86], ⟨25, true, (180209/500000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (180209/500000)⟩, ⟨457, true, (36181/250000)⟩, ⟨678, true, (25737/250000)⟩, ⟨67, true, (137621/1000000)⟩, ⟨578, false, (108353/200000)⟩, ⟨357, false, (281181/500000)⟩, ⟨347, false, (520403/1000000)⟩, ⟨257, false, (527061/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [17, 100, 21], ⟨34, true, (46219/125000)⟩⟩, ⟨.polynomial 0, [9, 94, 82], ⟨39, true, (255517/500000)⟩⟩, ⟨.polynomial 56, [102, 96, 29], ⟨48, true, (304833/1000000)⟩⟩, ⟨.polynomial 57, [19, 97, 76], ⟨18, true, (347269/1000000)⟩⟩, ⟨.polynomial 58, [7, 97, 75], ⟨69, true, (323621/1000000)⟩⟩, ⟨.polynomial 59, [51, 18, 53], ⟨124, true, (114671/250000)⟩⟩, ⟨.polynomial 60, [69, 93, 19], ⟨156, false, (520401/1000000)⟩⟩, ⟨.polynomial 61, [94, 42, 36], ⟨259, true, (19033/50000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (19033/50000)⟩, ⟨156, false, (520401/1000000)⟩, ⟨124, true, (114671/250000)⟩, ⟨69, true, (323621/1000000)⟩, ⟨18, true, (347269/1000000)⟩, ⟨48, true, (304833/1000000)⟩, ⟨39, true, (255517/500000)⟩, ⟨34, true, (46219/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [29, 55, 56], ⟨134, true, (17853/40000)⟩⟩, ⟨.polynomial 63, [30, 92, 20], ⟨347, true, (180437/500000)⟩⟩, ⟨.polynomial 64, [31, 92, 20], ⟨349, true, (400627/1000000)⟩⟩, ⟨.polynomial 65, [31, 94, 41], ⟨357, true, (338323/1000000)⟩⟩, ⟨.polynomial 66, [59, 31, 85], ⟨138, true, (2401/6250)⟩⟩, ⟨.polynomial 67, [96, 32, 15], ⟨378, true, (81277/250000)⟩⟩, ⟨.polynomial 68, [33, 96, 39], ⟨389, true, (348177/1000000)⟩⟩, ⟨.polynomial 69, [16, 93, 90], ⟨145, true, (82681/250000)⟩⟩]
def state12 : List Endpoint := [⟨145, true, (82681/250000)⟩, ⟨389, true, (348177/1000000)⟩, ⟨378, true, (81277/250000)⟩, ⟨138, true, (2401/6250)⟩, ⟨357, true, (338323/1000000)⟩, ⟨349, true, (400627/1000000)⟩, ⟨347, true, (180437/500000)⟩, ⟨134, true, (17853/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨145, true, (82681/250000)⟩, ⟨389, true, (348177/1000000)⟩, ⟨378, true, (81277/250000)⟩, ⟨138, true, (2401/6250)⟩, ⟨357, true, (338323/1000000)⟩, ⟨349, true, (400627/1000000)⟩, ⟨347, true, (180437/500000)⟩, ⟨134, true, (17853/40000)⟩, ⟨259, true, (19033/50000)⟩, ⟨156, false, (520401/1000000)⟩, ⟨124, true, (114671/250000)⟩, ⟨69, true, (323621/1000000)⟩, ⟨18, true, (347269/1000000)⟩, ⟨48, true, (304833/1000000)⟩, ⟨39, true, (255517/500000)⟩, ⟨34, true, (46219/125000)⟩, ⟨25, true, (180209/500000)⟩, ⟨578, false, (108353/200000)⟩, ⟨357, false, (281181/500000)⟩, ⟨347, false, (520403/1000000)⟩, ⟨257, false, (527061/1000000)⟩, ⟨37, true, (162517/500000)⟩, ⟨467, true, (64697/500000)⟩, ⟨456, true, (1371/10000)⟩, ⟨126, true, (215381/1000000)⟩, ⟨16, true, (161269/1000000)⟩, ⟨368, true, (3229/25000)⟩, ⟨346, true, (1731/12500)⟩, ⟨126, false, (197951/500000)⟩, ⟨69, false, (131757/250000)⟩, ⟨236, true, (4731/50000)⟩, ⟨468, true, (118833/1000000)⟩, ⟨167, true, (5307/50000)⟩, ⟨156, true, (8497/25000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (6993/10000)⟩, ⟨13, true, (279/1000)⟩, ⟨139, true, (5787/15625)⟩, ⟨158, false, (414102259041/500000000000)⟩, ⟨145, false, (141997250367/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (469189/1000000)⟩, ⟨135, false, (434131/500000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨259, false, (372143/500000)⟩, ⟨125, false, (207195451399/250000000000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨59, false, (162823354647/250000000000)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨29, false, (275966894947/500000000000)⟩, ⟨28, false, (513057080839/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (333547174481/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (65869/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (185171246111/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 27, 28, 29, 32, 35, 37, 38, 39, 42, 43, 44, 47, 48, 49, 50, 53, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [86, 3, 36, 73, 50], ⟨123, true, (57049/500000)⟩⟩, ⟨.polynomial 71, [87, 3, 22, 74, 51], ⟨237, true, (55929/500000)⟩⟩, ⟨.polynomial 4, [88, 3, 16, 75, 52], ⟨239, true, (147829/1000000)⟩⟩, ⟨.polynomial 72, [77, 70, 2, 72, 38], ⟨235, true, (113789/1000000)⟩⟩, ⟨.polynomial 6, [73, 7, 72, 71, 39], ⟨358, true, (32933/200000)⟩⟩, ⟨.polynomial 73, [12, 68, 73, 5, 39], ⟨148, true, (236161/1000000)⟩⟩, ⟨.polynomial 74, [74, 68, 11, 69, 40], ⟨489, true, (150023/1000000)⟩⟩, ⟨.polynomial 75, [91, 7, 89, 76, 51], ⟨45, true, (244519/1000000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (244519/1000000)⟩, ⟨489, true, (150023/1000000)⟩, ⟨148, true, (236161/1000000)⟩, ⟨358, true, (32933/200000)⟩, ⟨235, true, (113789/1000000)⟩, ⟨239, true, (147829/1000000)⟩, ⟨237, true, (55929/500000)⟩, ⟨123, true, (57049/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 7, [4, 41, 78, 75, 55], ⟨356, true, (6227/50000)⟩⟩, ⟨.polynomial 76, [76, 72, 4, 9, 47], ⟨345, true, (28737/200000)⟩⟩, ⟨.polynomial 77, [46, 10, 92, 17, 54], ⟨14, true, (24969/100000)⟩⟩, ⟨.polynomial 12, [21, 70, 82, 72, 50], ⟨127, true, (37747/200000)⟩⟩, ⟨.polynomial 13, [19, 71, 79, 73, 51], ⟨137, true, (186711/1000000)⟩⟩, ⟨.polynomial 78, [80, 7, 16, 13, 48], ⟨158, true, (208027/500000)⟩⟩, ⟨.polynomial 79, [14, 89, 8, 94, 77, 92, 52], ⟨49, true, (367131/1000000)⟩⟩, ⟨.polynomial 19, [80, 31, 26, 11, 29, 85, 61], ⟨36, true, (31673/200000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (31673/200000)⟩, ⟨49, true, (367131/1000000)⟩, ⟨158, true, (208027/500000)⟩, ⟨137, true, (186711/1000000)⟩, ⟨127, true, (37747/200000)⟩, ⟨14, true, (24969/100000)⟩, ⟨345, true, (28737/200000)⟩, ⟨356, true, (6227/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 20, [5, 86, 41, 88, 99, 87, 69], ⟨146, true, (170471/1000000)⟩⟩, ⟨.polynomial 21, [100, 25, 28, 89, 2, 87, 70], ⟨469, true, (187637/1000000)⟩⟩, ⟨.polynomial 80, [12, 14, 21, 90, 86, 89, 53], ⟨258, true, (116223/500000)⟩⟩, ⟨.polynomial 81, [51, 15, 85, 90, 6, 89, 39], ⟨136, true, (44579/250000)⟩⟩, ⟨.polynomial 24, [10, 44, 20, 50, 27, 90, 64], ⟨246, true, (119489/1000000)⟩⟩, ⟨.polynomial 82, [7, 51, 24, 91, 16, 45, 65], ⟨268, true, (63667/500000)⟩⟩, ⟨.polynomial 26, [14, 2, 45, 58, 105, 89, 57], ⟨56, true, (3271/15625)⟩⟩, ⟨.polynomial 83, [39, 89, 93, 44, 0, 21, 41], ⟨26, true, (30999/200000)⟩⟩]
def state15 : List Endpoint := [⟨26, true, (30999/200000)⟩, ⟨56, true, (3271/15625)⟩, ⟨268, true, (63667/500000)⟩, ⟨246, true, (119489/1000000)⟩, ⟨136, true, (44579/250000)⟩, ⟨258, true, (116223/500000)⟩, ⟨469, true, (187637/1000000)⟩, ⟨146, true, (170471/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [81, 38, 101, 61, 36, 89, 64], ⟨16, true, (165603/1000000)⟩⟩, ⟨.polynomial 28, [96, 90, 58, 22, 95, 62, 53], ⟨359, true, (376937/1000000)⟩⟩, ⟨.polynomial 84, [26, 90, 85, 31, 87, 0, 67], ⟨457, true, (149377/1000000)⟩⟩, ⟨.polynomial 85, [18, 88, 93, 27, 31, 10, 62], ⟨567, true, (143019/1000000)⟩⟩, ⟨.polynomial 86, [112, 89, 110, 34, 64, 1, 72], ⟨47, true, (44163/200000)⟩⟩, ⟨.polynomial 87, [35, 87, 93, 29, 34, 88, 73], ⟨479, true, (29247/250000)⟩⟩, ⟨.polynomial 88, [45, 62, 19, 96, 66, 52, 65], ⟨67, true, (140951/1000000)⟩⟩, ⟨.polynomial 34, [27, 63, 102, 97, 30, 3, 75], ⟨267, true, (53519/500000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (53519/500000)⟩, ⟨67, true, (140951/1000000)⟩, ⟨479, true, (29247/250000)⟩, ⟨47, true, (44163/200000)⟩, ⟨567, true, (143019/1000000)⟩, ⟨457, true, (149377/1000000)⟩, ⟨359, true, (376937/1000000)⟩, ⟨16, true, (165603/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [22, 89, 32, 58, 99, 63, 67], ⟨568, true, (317/1600)⟩⟩, ⟨.polynomial 90, [93, 59, 70, 64, 38, 90, 68], ⟨689, true, (167747/1000000)⟩⟩, ⟨.polynomial 36, [10, 11, 104], ⟨25, true, (457339/1000000)⟩⟩, ⟨.polynomial 37, [19, 118, 62], ⟨34, true, (77969/200000)⟩⟩, ⟨.polynomial 91, [7, 112, 6], ⟨49, true, (430803/1000000)⟩⟩, ⟨.polynomial 92, [12, 114, 94], ⟨18, true, (351603/1000000)⟩⟩, ⟨.polynomial 38, [7, 114, 93], ⟨69, true, (326951/1000000)⟩⟩, ⟨.polynomial 93, [18, 7, 61], ⟨247, true, (355921/1000000)⟩⟩]
def state17 : List Endpoint := [⟨247, true, (355921/1000000)⟩, ⟨69, true, (326951/1000000)⟩, ⟨18, true, (351603/1000000)⟩, ⟨49, true, (430803/1000000)⟩, ⟨34, true, (77969/200000)⟩, ⟨25, true, (457339/1000000)⟩, ⟨689, true, (167747/1000000)⟩, ⟨568, true, (317/1600)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨247, true, (355921/1000000)⟩, ⟨69, true, (326951/1000000)⟩, ⟨18, true, (351603/1000000)⟩, ⟨49, true, (430803/1000000)⟩, ⟨34, true, (77969/200000)⟩, ⟨25, true, (457339/1000000)⟩, ⟨689, true, (167747/1000000)⟩, ⟨568, true, (317/1600)⟩, ⟨267, true, (53519/500000)⟩, ⟨67, true, (140951/1000000)⟩, ⟨479, true, (29247/250000)⟩, ⟨567, true, (143019/1000000)⟩, ⟨457, true, (149377/1000000)⟩, ⟨26, true, (30999/200000)⟩, ⟨56, true, (3271/15625)⟩, ⟨268, true, (63667/500000)⟩, ⟨246, true, (119489/1000000)⟩, ⟨136, true, (44579/250000)⟩, ⟨258, true, (116223/500000)⟩, ⟨469, true, (187637/1000000)⟩, ⟨146, true, (170471/1000000)⟩, ⟨137, true, (186711/1000000)⟩, ⟨127, true, (37747/200000)⟩, ⟨14, true, (24969/100000)⟩, ⟨345, true, (28737/200000)⟩, ⟨356, true, (6227/50000)⟩, ⟨489, true, (150023/1000000)⟩, ⟨358, true, (32933/200000)⟩, ⟨235, true, (113789/1000000)⟩, ⟨239, true, (147829/1000000)⟩, ⟨123, true, (57049/500000)⟩, ⟨378, true, (81277/250000)⟩, ⟨347, true, (180437/500000)⟩, ⟨156, false, (520401/1000000)⟩, ⟨48, true, (304833/1000000)⟩, ⟨578, false, (108353/200000)⟩, ⟨357, false, (281181/500000)⟩, ⟨347, false, (520403/1000000)⟩, ⟨257, false, (527061/1000000)⟩, ⟨126, true, (215381/1000000)⟩, ⟨346, true, (1731/12500)⟩, ⟨69, false, (131757/250000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨158, false, (414102259041/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (469189/1000000)⟩, ⟨128, false, (52187473099/62500000000)⟩, ⟨125, false, (207195451399/250000000000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨59, false, (162823354647/250000000000)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨29, false, (275966894947/500000000000)⟩, ⟨28, false, (513057080839/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (333547174481/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (185171246111/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 33, 35, 36, 37, 39, 42, 46, 49, 53, 57, 58, 59, 60, 64, 67, 69, 74, 76, 78, 80, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 40, [70, 8, 11], ⟨257, true, (343057/1000000)⟩⟩, ⟨.polynomial 94, [41, 18, 21], ⟨134, true, (487267/1000000)⟩⟩, ⟨.polynomial 43, [42, 68, 21], ⟨349, true, (419117/1000000)⟩⟩, ⟨.polynomial 45, [28, 70, 14], ⟨357, true, (360559/1000000)⟩⟩, ⟨.polynomial 47, [16, 66, 65], ⟨145, true, (335377/1000000)⟩⟩, ⟨.polynomial 95, [67, 15, 63], ⟨149, true, (75747/250000)⟩⟩, ⟨.polynomial 49, [40, 62], ⟨248, true, (26513/250000)⟩⟩, ⟨.polynomial 96, [2, 40], ⟨456, true, (16477/100000)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (16477/100000)⟩, ⟨248, true, (26513/250000)⟩, ⟨149, true, (75747/250000)⟩, ⟨145, true, (335377/1000000)⟩, ⟨357, true, (360559/1000000)⟩, ⟨349, true, (419117/1000000)⟩, ⟨134, true, (487267/1000000)⟩, ⟨257, true, (343057/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [3], ⟨134, false, (664623/1000000)⟩⟩, ⟨.polynomial 52, [7], ⟨145, false, (512733/1000000)⟩⟩, ⟨.polynomial 53, [34], ⟨135, false, (171263/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [67, 27, 92, 24, 91, 82, 6], ⟨156, true, (174977/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [68, 28, 93, 25, 90, 34, 74], ⟨167, true, (53173/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [68, 83, 27, 26, 47, 6, 77], ⟨468, true, (125511/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [55, 71, 89, 23, 48, 0, 40], ⟨478, true, (163709/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [65, 21, 16, 91, 99, 88, 44], ⟨236, true, (98827/1000000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (98827/1000000)⟩, ⟨478, true, (163709/1000000)⟩, ⟨468, true, (125511/1000000)⟩, ⟨167, true, (53173/500000)⟩, ⟨156, true, (174977/500000)⟩, ⟨135, false, (171263/200000)⟩, ⟨145, false, (512733/1000000)⟩, ⟨134, false, (664623/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [65, 4, 55, 86, 69, 67, 93], ⟨69, false, (26291/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [66, 5, 56, 87, 66], ⟨126, false, (96457/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [67, 6, 57, 88, 46, 86], ⟨356, true, (125923/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,1, false⟩, [68, 80, 41, 18, 49, 8], ⟨137, false, (392969/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [69, 81, 42, 19, 92, 15], ⟨457, true, (399/2500)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,4, false⟩, [59, 32, 29, 91, 95, 45, 53], ⟨346, true, (150559/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [60, 33, 30, 92, 95, 49, 53], ⟨368, true, (148509/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [71, 82, 38, 62, 23, 85, 8], ⟨467, true, (70261/500000)⟩⟩]
def state20 : List Endpoint := [⟨467, true, (70261/500000)⟩, ⟨368, true, (148509/1000000)⟩, ⟨346, true, (150559/1000000)⟩, ⟨457, true, (399/2500)⟩, ⟨137, false, (392969/1000000)⟩, ⟨356, true, (125923/1000000)⟩, ⟨126, false, (96457/250000)⟩, ⟨69, false, (26291/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [15, 44, 41, 2, 28, 67], ⟨36, true, (41949/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [62, 1, 92, 3, 16, 87], ⟨146, false, (326661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,8, false⟩, [63, 2, 93, 4, 73, 90, 61], ⟨568, false, (408731/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 88, 48, 23, 111, 32, 110], ⟨27, true, (4311/25000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [64, 39, 95, 9, 112, 33, 0], ⟨26, true, (1069/6250)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [65, 40, 96, 10, 59, 100, 51], ⟨126, true, (226711/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [76, 89, 7, 47, 62, 92, 15], ⟨467, true, (73689/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [77, 90, 8, 48, 28, 25, 57], ⟨469, true, (109607/500000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (109607/500000)⟩, ⟨467, true, (73689/500000)⟩, ⟨126, true, (226711/1000000)⟩, ⟨26, true, (1069/6250)⟩, ⟨27, true, (4311/25000)⟩, ⟨568, false, (408731/1000000)⟩, ⟨146, false, (326661/1000000)⟩, ⟨36, true, (41949/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨469, true, (109607/500000)⟩, ⟨467, true, (73689/500000)⟩, ⟨126, true, (226711/1000000)⟩, ⟨26, true, (1069/6250)⟩, ⟨568, false, (408731/1000000)⟩, ⟨146, false, (326661/1000000)⟩, ⟨36, true, (41949/250000)⟩, ⟨368, true, (148509/1000000)⟩, ⟨346, true, (150559/1000000)⟩, ⟨457, true, (399/2500)⟩, ⟨137, false, (392969/1000000)⟩, ⟨356, true, (125923/1000000)⟩, ⟨126, false, (96457/250000)⟩, ⟨69, false, (26291/50000)⟩, ⟨236, true, (98827/1000000)⟩, ⟨468, true, (125511/1000000)⟩, ⟨167, true, (53173/500000)⟩, ⟨156, true, (174977/500000)⟩, ⟨135, false, (171263/200000)⟩, ⟨145, false, (512733/1000000)⟩, ⟨134, false, (664623/1000000)⟩, ⟨456, true, (16477/100000)⟩, ⟨149, true, (75747/250000)⟩, ⟨134, true, (487267/1000000)⟩, ⟨18, true, (351603/1000000)⟩, ⟨49, true, (430803/1000000)⟩, ⟨34, true, (77969/200000)⟩, ⟨689, true, (167747/1000000)⟩, ⟨568, true, (317/1600)⟩, ⟨567, true, (143019/1000000)⟩, ⟨56, true, (3271/15625)⟩, ⟨246, true, (119489/1000000)⟩, ⟨136, true, (44579/250000)⟩, ⟨258, true, (116223/500000)⟩, ⟨146, true, (170471/1000000)⟩, ⟨14, true, (24969/100000)⟩, ⟨345, true, (28737/200000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨158, false, (414102259041/500000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨125, false, (207195451399/250000000000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨38, false, (270265624581/500000000000)⟩, ⟨28, false, (513057080839/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (333547174481/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (185171246111/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (530811/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 30, 34, 35, 36, 38, 39, 43, 46, 48, 49, 50, 52, 55, 56, 74, 75, 76, 77, 78, 81, 82, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 116] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [40, 27, 57, 7, 38, 24, 68], ⟨16, true, (173073/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [20, 53, 54, 10, 27, 73, 39], ⟨37, true, (172389/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [21, 54, 55, 11, 37, 72], ⟨17, true, (47947/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,5, true⟩, [22, 55, 56, 12, 66, 45], ⟨257, false, (98909/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [23, 56, 57, 13, 41, 24], ⟨347, false, (239513/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [24, 57, 58, 14, 41, 23], ⟨357, false, (103923/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [25, 58, 59, 15, 29, 65], ⟨137, true, (214259/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [26, 59, 60, 16, 22, 35, 57], ⟨678, true, (29491/250000)⟩⟩]
def state22 : List Endpoint := [⟨678, true, (29491/250000)⟩, ⟨137, true, (214259/1000000)⟩, ⟨357, false, (103923/200000)⟩, ⟨347, false, (239513/500000)⟩, ⟨257, false, (98909/200000)⟩, ⟨17, true, (47947/500000)⟩, ⟨37, true, (172389/500000)⟩, ⟨16, true, (173073/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 54, [11, 38, 69], ⟨25, true, (59173/125000)⟩⟩, ⟨.polynomial 55, [15, 80, 17], ⟨34, true, (82271/200000)⟩⟩, ⟨.polynomial 0, [8, 76, 66], ⟨39, true, (265389/500000)⟩⟩, ⟨.polynomial 56, [82, 78, 26], ⟨48, true, (311511/1000000)⟩⟩, ⟨.polynomial 97, [81, 9, 64], ⟨15, true, (140947/500000)⟩⟩, ⟨.polynomial 57, [12, 80, 63], ⟨18, true, (359073/1000000)⟩⟩, ⟨.polynomial 59, [45, 16, 48], ⟨124, true, (516671/1000000)⟩⟩, ⟨.polynomial 62, [23, 47, 49], ⟨134, true, (249673/500000)⟩⟩]
def state23 : List Endpoint := [⟨134, true, (249673/500000)⟩, ⟨124, true, (516671/1000000)⟩, ⟨18, true, (359073/1000000)⟩, ⟨15, true, (140947/500000)⟩, ⟨48, true, (311511/1000000)⟩, ⟨39, true, (265389/500000)⟩, ⟨34, true, (82271/200000)⟩, ⟨25, true, (59173/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 63, [24, 74, 17], ⟨347, true, (390937/1000000)⟩⟩, ⟨.polynomial 64, [25, 74, 17], ⟨349, true, (462773/1000000)⟩⟩, ⟨.polynomial 65, [29, 76, 47], ⟨357, true, (180971/500000)⟩⟩, ⟨.polynomial 66, [51, 26, 69], ⟨138, true, (16793/40000)⟩⟩, ⟨.polynomial 98, [13, 76, 69], ⟨139, true, (400259/1000000)⟩⟩, ⟨.polynomial 67, [79, 28, 13], ⟨378, true, (359473/1000000)⟩⟩, ⟨.polynomial 68, [29, 79, 49], ⟨389, true, (51157/125000)⟩⟩, ⟨.polynomial 69, [32, 76, 75], ⟨145, true, (216/625)⟩⟩]
def state24 : List Endpoint := [⟨145, true, (216/625)⟩, ⟨389, true, (51157/125000)⟩, ⟨378, true, (359473/1000000)⟩, ⟨139, true, (400259/1000000)⟩, ⟨138, true, (16793/40000)⟩, ⟨357, true, (180971/500000)⟩, ⟨349, true, (462773/1000000)⟩, ⟨347, true, (390937/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 99, [40, 73, 72], ⟨169, true, (146173/500000)⟩⟩, ⟨.polynomial 100, [98, 58, 16, 89, 70], ⟨235, true, (127943/1000000)⟩⟩, ⟨.polynomial 71, [99, 4, 24, 90, 70], ⟨237, true, (7573/62500)⟩⟩, ⟨.polynomial 4, [100, 4, 16, 91, 71], ⟨239, true, (32347/200000)⟩⟩, ⟨.polynomial 101, [18, 86, 26, 36, 23], ⟨36, true, (94113/500000)⟩⟩, ⟨.polynomial 6, [65, 9, 89, 88, 49], ⟨358, true, (5871/31250)⟩⟩, ⟨.polynomial 102, [20, 6, 65, 66, 50], ⟨45, true, (133941/500000)⟩⟩, ⟨.polynomial 74, [91, 85, 13, 86, 68], ⟨489, true, (168911/1000000)⟩⟩]
def state25 : List Endpoint := [⟨489, true, (168911/1000000)⟩, ⟨45, true, (133941/500000)⟩, ⟨358, true, (5871/31250)⟩, ⟨36, true, (94113/500000)⟩, ⟨239, true, (32347/200000)⟩, ⟨237, true, (7573/62500)⟩, ⟨235, true, (127943/1000000)⟩, ⟨169, true, (146173/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 76, [91, 87, 2, 8, 71], ⟨345, true, (78163/500000)⟩⟩, ⟨.polynomial 77, [71, 9, 20, 17, 51], ⟨14, true, (276983/1000000)⟩⟩, ⟨.polynomial 103, [0, 86, 21, 87, 53], ⟨17, true, (101369/1000000)⟩⟩, ⟨.polynomial 12, [20, 87, 97, 88, 54], ⟨127, true, (27449/125000)⟩⟩, ⟨.polynomial 13, [20, 88, 95, 89, 55], ⟨137, true, (4329/20000)⟩⟩, ⟨.polynomial 104, [51, 54, 98, 69, 49], ⟨356, true, (132619/1000000)⟩⟩, ⟨.polynomial 105, [21, 90, 19, 91, 48], ⟨457, true, (2784/15625)⟩⟩, ⟨.polynomial 106, [92, 10, 2, 110, 22, 38, 59], ⟨67, true, (39607/250000)⟩⟩]
def state26 : List Endpoint := [⟨67, true, (39607/250000)⟩, ⟨457, true, (2784/15625)⟩, ⟨356, true, (132619/1000000)⟩, ⟨137, true, (4329/20000)⟩, ⟨127, true, (27449/125000)⟩, ⟨17, true, (101369/1000000)⟩, ⟨14, true, (276983/1000000)⟩, ⟨345, true, (78163/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨67, true, (39607/250000)⟩, ⟨457, true, (2784/15625)⟩, ⟨356, true, (132619/1000000)⟩, ⟨137, true, (4329/20000)⟩, ⟨127, true, (27449/125000)⟩, ⟨17, true, (101369/1000000)⟩, ⟨14, true, (276983/1000000)⟩, ⟨345, true, (78163/500000)⟩, ⟨489, true, (168911/1000000)⟩, ⟨45, true, (133941/500000)⟩, ⟨239, true, (32347/200000)⟩, ⟨237, true, (7573/62500)⟩, ⟨235, true, (127943/1000000)⟩, ⟨169, true, (146173/500000)⟩, ⟨145, true, (216/625)⟩, ⟨378, true, (359473/1000000)⟩, ⟨139, true, (400259/1000000)⟩, ⟨357, true, (180971/500000)⟩, ⟨349, true, (462773/1000000)⟩, ⟨347, true, (390937/1000000)⟩, ⟨124, true, (516671/1000000)⟩, ⟨18, true, (359073/1000000)⟩, ⟨48, true, (311511/1000000)⟩, ⟨39, true, (265389/500000)⟩, ⟨34, true, (82271/200000)⟩, ⟨25, true, (59173/125000)⟩, ⟨357, false, (103923/200000)⟩, ⟨257, false, (98909/200000)⟩, ⟨37, true, (172389/500000)⟩, ⟨16, true, (173073/1000000)⟩, ⟨467, true, (73689/500000)⟩, ⟨568, false, (408731/1000000)⟩, ⟨146, false, (326661/1000000)⟩, ⟨368, true, (148509/1000000)⟩, ⟨346, true, (150559/1000000)⟩, ⟨69, false, (26291/50000)⟩, ⟨236, true, (98827/1000000)⟩, ⟨468, true, (125511/1000000)⟩, ⟨167, true, (53173/500000)⟩, ⟨156, true, (174977/500000)⟩, ⟨135, false, (171263/200000)⟩, ⟨134, false, (664623/1000000)⟩, ⟨456, true, (16477/100000)⟩, ⟨149, true, (75747/250000)⟩, ⟨49, true, (430803/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨125, false, (207195451399/250000000000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨28, false, (513057080839/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (333547174481/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (185171246111/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 25, 26, 28, 29, 30, 31, 34, 36, 38, 39, 41, 44, 45, 47, 48, 53, 54, 55, 56, 57, 58, 60, 61, 62, 65, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 111, 113] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 107, [64, 25, 0, 12, 28, 67, 27], ⟨36, true, (194843/1000000)⟩⟩, ⟨.polynomial 20, [7, 68, 30, 70, 76, 69, 53], ⟨146, true, (88659/500000)⟩⟩, ⟨.polynomial 81, [40, 14, 66, 70, 5, 69, 29], ⟨136, true, (49681/250000)⟩⟩, ⟨.polynomial 26, [12, 0, 45, 49, 78, 68, 44], ⟨56, true, (30797/125000)⟩⟩, ⟨.polynomial 83, [29, 68, 71, 32, 0, 15, 30], ⟨26, true, (40777/200000)⟩⟩, ⟨.polynomial 108, [74, 69, 47, 16, 72, 24, 31], ⟨246, true, (141533/1000000)⟩⟩, ⟨.polynomial 109, [74, 70, 45, 17, 73, 9, 32], ⟨126, true, (61139/250000)⟩⟩, ⟨.polynomial 27, [63, 30, 80, 23, 28, 70, 54], ⟨16, true, (43471/250000)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (43471/250000)⟩, ⟨126, true, (61139/250000)⟩, ⟨246, true, (141533/1000000)⟩, ⟨26, true, (40777/200000)⟩, ⟨56, true, (30797/125000)⟩, ⟨136, true, (49681/250000)⟩, ⟨146, true, (88659/500000)⟩, ⟨36, true, (194843/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 110, [44, 67, 72, 28, 19, 6, 49], ⟨267, true, (29613/250000)⟩⟩, ⟨.polynomial 85, [11, 68, 73, 23, 26, 7, 50], ⟨567, true, (4087/25000)⟩⟩, ⟨.polynomial 87, [29, 67, 72, 24, 28, 68, 50], ⟨479, true, (521/4000)⟩⟩, ⟨.polynomial 111, [33, 24, 19, 3, 55, 67, 61], ⟨146, true, (183421/1000000)⟩⟩, ⟨.polynomial 112, [19, 68, 73, 9, 78, 51, 44], ⟨358, true, (200713/1000000)⟩⟩, ⟨.polynomial 88, [37, 51, 19, 77, 59, 43, 54], ⟨67, true, (33289/200000)⟩⟩, ⟨.polynomial 89, [21, 70, 28, 47, 79, 51, 55], ⟨568, true, (230157/1000000)⟩⟩, ⟨.polynomial 90, [58, 48, 31, 52, 33, 71, 56], ⟨689, true, (52011/250000)⟩⟩]
def state28 : List Endpoint := [⟨689, true, (52011/250000)⟩, ⟨568, true, (230157/1000000)⟩, ⟨67, true, (33289/200000)⟩, ⟨358, true, (200713/1000000)⟩, ⟨146, true, (183421/1000000)⟩, ⟨479, true, (521/4000)⟩, ⟨567, true, (4087/25000)⟩, ⟨267, true, (29613/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨689, true, (52011/250000)⟩, ⟨568, true, (230157/1000000)⟩, ⟨67, true, (33289/200000)⟩, ⟨358, true, (200713/1000000)⟩, ⟨146, true, (183421/1000000)⟩, ⟨479, true, (521/4000)⟩, ⟨567, true, (4087/25000)⟩, ⟨267, true, (29613/250000)⟩, ⟨126, true, (61139/250000)⟩, ⟨246, true, (141533/1000000)⟩, ⟨26, true, (40777/200000)⟩, ⟨56, true, (30797/125000)⟩, ⟨136, true, (49681/250000)⟩, ⟨36, true, (194843/1000000)⟩, ⟨457, true, (2784/15625)⟩, ⟨356, true, (132619/1000000)⟩, ⟨127, true, (27449/125000)⟩, ⟨17, true, (101369/1000000)⟩, ⟨14, true, (276983/1000000)⟩, ⟨345, true, (78163/500000)⟩, ⟨489, true, (168911/1000000)⟩, ⟨239, true, (32347/200000)⟩, ⟨235, true, (127943/1000000)⟩, ⟨378, true, (359473/1000000)⟩, ⟨349, true, (462773/1000000)⟩, ⟨347, true, (390937/1000000)⟩, ⟨48, true, (311511/1000000)⟩, ⟨257, false, (98909/200000)⟩, ⟨568, false, (408731/1000000)⟩, ⟨346, true, (150559/1000000)⟩, ⟨69, false, (26291/50000)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨125, false, (207195451399/250000000000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨28, false, (513057080839/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (333547174481/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (185171246111/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 22, 23, 24, 26, 28, 31, 34, 35, 38, 43, 47, 50, 51, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 37, [13, 57, 29], ⟨34, true, (219201/500000)⟩⟩, ⟨.polynomial 113, [14, 12, 16], ⟨35, true, (286919/500000)⟩⟩, ⟨.polynomial 114, [58, 19, 43], ⟨15, true, (287369/1000000)⟩⟩, ⟨.polynomial 38, [5, 57, 41], ⟨69, true, (70489/200000)⟩⟩, ⟨.polynomial 115, [37, 53, 12], ⟨156, false, (245613/500000)⟩⟩, ⟨.polynomial 40, [54, 12, 11], ⟨257, true, (93733/250000)⟩⟩, ⟨.polynomial 94, [35, 18, 10], ⟨134, true, (16647/31250)⟩⟩, ⟨.polynomial 45, [22, 53, 13], ⟨357, true, (389099/1000000)⟩⟩]
def state29 : List Endpoint := [⟨357, true, (389099/1000000)⟩, ⟨134, true, (16647/31250)⟩, ⟨257, true, (93733/250000)⟩, ⟨156, false, (245613/500000)⟩, ⟨69, true, (70489/200000)⟩, ⟨15, true, (287369/1000000)⟩, ⟨35, true, (286919/500000)⟩, ⟨34, true, (219201/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 47, [22, 50, 49], ⟨145, true, (22761/62500)⟩⟩, ⟨.polynomial 95, [51, 14, 48], ⟨149, true, (253/800)⟩⟩, ⟨.polynomial 116, [5, 38, 50], ⟨158, false, (806957/1000000)⟩⟩, ⟨.polynomial 49, [37, 48], ⟨248, true, (867/8000)⟩⟩, ⟨.polynomial 96, [3, 7], ⟨456, true, (37861/200000)⟩⟩, ⟨.polynomial 51, [10], ⟨13, true, (287369/1000000)⟩⟩, ⟨.polynomial 52, [5], ⟨134, false, (39739/62500)⟩⟩, ⟨.polynomial 52, [8], ⟨145, false, (14603/31250)⟩⟩]
def state30 : List Endpoint := [⟨145, false, (14603/31250)⟩, ⟨134, false, (39739/62500)⟩, ⟨13, true, (287369/1000000)⟩, ⟨456, true, (37861/200000)⟩, ⟨248, true, (867/8000)⟩, ⟨158, false, (806957/1000000)⟩, ⟨149, true, (253/800)⟩, ⟨145, true, (22761/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 53, [35], ⟨135, false, (421837/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [54, 26, 74, 27, 14, 67, 8], ⟨156, true, (91883/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [55, 27, 75, 28, 35, 34, 60], ⟨167, true, (112423/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [55, 68, 30, 29, 45, 7, 63], ⟨468, true, (127941/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [50, 58, 74, 22, 46, 0, 40], ⟨478, true, (173377/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [55, 21, 17, 76, 79, 73, 42], ⟨236, true, (20061/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,5, false⟩, [55, 4, 30, 71, 58, 19], ⟨56, false, (376723/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 2,1, false⟩, [56, 5, 31, 72, 56], ⟨126, false, (1473/4000)⟩⟩]
def state31 : List Endpoint := [⟨126, false, (1473/4000)⟩, ⟨56, false, (376723/1000000)⟩, ⟨236, true, (20061/200000)⟩, ⟨478, true, (173377/1000000)⟩, ⟨468, true, (127941/1000000)⟩, ⟨167, true, (112423/1000000)⟩, ⟨156, true, (91883/250000)⟩, ⟨135, false, (421837/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [57, 6, 32, 73, 46, 71], ⟨356, true, (134613/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [58, 66, 41, 19, 76, 16], ⟨457, true, (185527/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,4, false⟩, [53, 32, 33, 75, 79, 45, 51], ⟨346, true, (32839/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [54, 33, 34, 76, 79, 30, 50], ⟨368, true, (168909/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [13, 32, 40, 1, 27, 14], ⟨36, true, (21123/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [61, 69, 1, 41, 54, 71, 8], ⟨467, true, (31261/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,9, false⟩, [62, 70, 2, 42, 54, 20, 50], ⟨469, true, (122293/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [15, 72, 73, 5, 30, 29, 17], ⟨37, true, (374439/1000000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (374439/1000000)⟩, ⟨469, true, (122293/500000)⟩, ⟨467, true, (31261/200000)⟩, ⟨36, true, (21123/100000)⟩, ⟨368, true, (168909/1000000)⟩, ⟨346, true, (32839/200000)⟩, ⟨457, true, (185527/1000000)⟩, ⟨356, true, (134613/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨37, true, (374439/1000000)⟩, ⟨469, true, (122293/500000)⟩, ⟨467, true, (31261/200000)⟩, ⟨36, true, (21123/100000)⟩, ⟨346, true, (32839/200000)⟩, ⟨457, true, (185527/1000000)⟩, ⟨356, true, (134613/1000000)⟩, ⟨126, false, (1473/4000)⟩, ⟨56, false, (376723/1000000)⟩, ⟨236, true, (20061/200000)⟩, ⟨468, true, (127941/1000000)⟩, ⟨167, true, (112423/1000000)⟩, ⟨135, false, (421837/500000)⟩, ⟨145, false, (14603/31250)⟩, ⟨134, false, (39739/62500)⟩, ⟨13, true, (287369/1000000)⟩, ⟨456, true, (37861/200000)⟩, ⟨158, false, (806957/1000000)⟩, ⟨357, true, (389099/1000000)⟩, ⟨134, true, (16647/31250)⟩, ⟨15, true, (287369/1000000)⟩, ⟨568, true, (230157/1000000)⟩, ⟨146, true, (183421/1000000)⟩, ⟨567, true, (4087/25000)⟩, ⟨246, true, (141533/1000000)⟩, ⟨136, true, (49681/250000)⟩, ⟨14, true, (276983/1000000)⟩, ⟨345, true, (78163/500000)⟩, ⟨345, false, (153/500)⟩, ⟨125, false, (207195451399/250000000000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨28, false, (513057080839/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (185171246111/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 21, 24, 25, 29, 33, 36, 38, 41, 44, 50, 51, 63, 65, 66, 67, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 87, 88, 89] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [13, 34, 35, 5, 26, 20], ⟨17, true, (22463/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,5, true⟩, [14, 35, 36, 6, 44, 30], ⟨257, false, (231023/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [15, 36, 37, 7, 26, 44, 9], ⟨267, false, (87499/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 37, 38, 8, 31, 17], ⟨347, false, (110911/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [17, 38, 39, 9, 31, 16], ⟨357, false, (476751/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [18, 39, 40, 10, 24, 45], ⟨137, true, (48827/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [19, 40, 41, 11, 19], ⟨457, false, (17581/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [20, 41, 42, 12, 44, 24], ⟨578, false, (116813/250000)⟩⟩]
def state33 : List Endpoint := [⟨578, false, (116813/250000)⟩, ⟨457, false, (17581/62500)⟩, ⟨137, true, (48827/200000)⟩, ⟨357, false, (476751/1000000)⟩, ⟨347, false, (110911/250000)⟩, ⟨267, false, (87499/500000)⟩, ⟨257, false, (231023/500000)⟩, ⟨17, true, (22463/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [21, 42, 43, 13, 18, 29, 41], ⟨678, true, (509/4000)⟩⟩, ⟨.polynomial 55, [12, 55, 13], ⟨34, true, (18737/40000)⟩⟩, ⟨.polynomial 56, [56, 54, 20], ⟨48, true, (313941/1000000)⟩⟩, ⟨.polynomial 97, [56, 10, 45], ⟨15, true, (59663/200000)⟩⟩, ⟨.polynomial 62, [16, 37, 34], ⟨134, true, (27317/50000)⟩⟩, ⟨.polynomial 63, [17, 52, 15], ⟨347, true, (827/2000)⟩⟩, ⟨.polynomial 63, [10, 53, 16], ⟨346, false, (194339/1000000)⟩⟩, ⟨.polynomial 64, [19, 53, 16], ⟨349, true, (501781/1000000)⟩⟩]
def state34 : List Endpoint := [⟨349, true, (501781/1000000)⟩, ⟨346, false, (194339/1000000)⟩, ⟨347, true, (827/2000)⟩, ⟨134, true, (27317/50000)⟩, ⟨15, true, (59663/200000)⟩, ⟨48, true, (313941/1000000)⟩, ⟨34, true, (18737/40000)⟩, ⟨678, true, (509/4000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 2, [34, 10, 50], ⟨135, true, (363117/500000)⟩⟩, ⟨.polynomial 65, [23, 56, 40], ⟨357, true, (391093/1000000)⟩⟩, ⟨.polynomial 69, [23, 53, 52], ⟨145, true, (371527/1000000)⟩⟩, ⟨.polynomial 117, [53, 42, 30], ⟨156, true, (368903/1000000)⟩⟩, ⟨.polynomial 101, [10, 59, 20, 24, 16], ⟨36, true, (29597/125000)⟩⟩, ⟨.polynomial 118, [6, 16, 48, 60, 7], ⟨356, false, (188907/1000000)⟩⟩, ⟨.polynomial 119, [5, 61, 28, 16, 17], ⟨136, true, (210599/1000000)⟩⟩, ⟨.polynomial 120, [13, 58, 49, 9, 37], ⟨47, true, (248647/1000000)⟩⟩]
def state35 : List Endpoint := [⟨47, true, (248647/1000000)⟩, ⟨136, true, (210599/1000000)⟩, ⟨356, false, (188907/1000000)⟩, ⟨36, true, (29597/125000)⟩, ⟨156, true, (368903/1000000)⟩, ⟨145, true, (371527/1000000)⟩, ⟨357, true, (391093/1000000)⟩, ⟨135, true, (363117/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 121, [10, 61, 65, 29, 52], ⟨478, true, (182057/1000000)⟩⟩, ⟨.polynomial 74, [66, 61, 9, 62, 53], ⟨489, true, (90383/500000)⟩⟩, ⟨.polynomial 77, [41, 7, 14, 13, 38], ⟨14, true, (19983/62500)⟩⟩, ⟨.polynomial 122, [42, 7, 15, 4, 39], ⟨16, true, (5003/25000)⟩⟩, ⟨.polynomial 103, [1, 62, 16, 63, 41], ⟨17, true, (123001/1000000)⟩⟩, ⟨.polynomial 123, [75, 9, 1, 45, 37], ⟨146, true, (19163/100000)⟩⟩, ⟨.polynomial 124, [39, 46, 72, 34, 8], ⟨246, true, (3627/20000)⟩⟩, ⟨.polynomial 125, [40, 33, 0, 70, 16], ⟨267, true, (83729/500000)⟩⟩]
def state36 : List Endpoint := [⟨267, true, (83729/500000)⟩, ⟨246, true, (3627/20000)⟩, ⟨146, true, (19163/100000)⟩, ⟨17, true, (123001/1000000)⟩, ⟨16, true, (5003/25000)⟩, ⟨14, true, (19983/62500)⟩, ⟨489, true, (90383/500000)⟩, ⟨478, true, (182057/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨267, true, (83729/500000)⟩, ⟨246, true, (3627/20000)⟩, ⟨146, true, (19163/100000)⟩, ⟨17, true, (123001/1000000)⟩, ⟨489, true, (90383/500000)⟩, ⟨478, true, (182057/1000000)⟩, ⟨47, true, (248647/1000000)⟩, ⟨136, true, (210599/1000000)⟩, ⟨356, false, (188907/1000000)⟩, ⟨36, true, (29597/125000)⟩, ⟨156, true, (368903/1000000)⟩, ⟨145, true, (371527/1000000)⟩, ⟨357, true, (391093/1000000)⟩, ⟨346, false, (194339/1000000)⟩, ⟨347, true, (827/2000)⟩, ⟨15, true, (59663/200000)⟩, ⟨48, true, (313941/1000000)⟩, ⟨678, true, (509/4000)⟩, ⟨578, false, (116813/250000)⟩, ⟨457, false, (17581/62500)⟩, ⟨357, false, (476751/1000000)⟩, ⟨267, false, (87499/500000)⟩, ⟨257, false, (231023/500000)⟩, ⟨37, true, (374439/1000000)⟩, ⟨467, true, (31261/200000)⟩, ⟨126, false, (1473/4000)⟩, ⟨56, false, (376723/1000000)⟩, ⟨236, true, (20061/200000)⟩, ⟨468, true, (127941/1000000)⟩, ⟨167, true, (112423/1000000)⟩, ⟨134, false, (39739/62500)⟩, ⟨13, true, (287369/1000000)⟩, ⟨456, true, (37861/200000)⟩, ⟨89, false, (54691078509/62500000000)⟩, ⟨28, false, (513057080839/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 23, 24, 25, 27, 29, 30, 32, 34, 39, 40, 41, 42, 43, 46, 47, 48, 62, 63, 64, 65, 66, 67, 69, 70, 71, 74, 76, 77, 78] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 125, [21, 13, 1, 41, 27], ⟨467, false, (170913/1000000)⟩⟩, ⟨.polynomial 125, [22, 14, 28, 25, 42], ⟨246, false, (39421/200000)⟩⟩, ⟨.polynomial 125, [23, 15, 29, 26, 3], ⟨367, false, (2527/25000)⟩⟩, ⟨.polynomial 104, [30, 13, 45, 10, 28], ⟨356, true, (38417/250000)⟩⟩, ⟨.polynomial 126, [25, 12, 46, 45, 31], ⟨567, false, (30419/125000)⟩⟩, ⟨.polynomial 127, [32, 40, 5, 45, 2], ⟨269, true, (123179/500000)⟩⟩, ⟨.polynomial 128, [48, 30, 6, 38, 1], ⟨246, true, (19/100)⟩⟩, ⟨.polynomial 128, [49, 31, 7, 39, 5], ⟨567, true, (11729/50000)⟩⟩]
def state37 : List Endpoint := [⟨567, true, (11729/50000)⟩, ⟨246, true, (19/100)⟩, ⟨269, true, (123179/500000)⟩, ⟨567, false, (30419/125000)⟩, ⟨356, true, (38417/250000)⟩, ⟨367, false, (2527/25000)⟩, ⟨246, false, (39421/200000)⟩, ⟨467, false, (170913/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 129, [33, 7, 8, 10, 1], ⟨167, false, (81181/500000)⟩⟩, ⟨.polynomial 129, [34, 8, 2, 38, 9], ⟨146, false, (62073/250000)⟩⟩, ⟨.polynomial 130, [3, 27, 10, 38, 9], ⟨268, true, (53363/200000)⟩⟩, ⟨.polynomial 131, [36, 6, 53, 40, 11], ⟨156, false, (47271/100000)⟩⟩, ⟨.polynomial 132, [1, 47, 6, 29, 33], ⟨689, true, (160467/500000)⟩⟩, ⟨.polynomial 133, [36, 5, 57, 54, 33], ⟨67, true, (10119/50000)⟩⟩, ⟨.polynomial 134, [20, 31, 0, 19, 13], ⟨78, true, (400701/1000000)⟩⟩, ⟨.polynomial 105, [29, 52, 27, 53, 34], ⟨137, true, (33251/125000)⟩⟩]
def state38 : List Endpoint := [⟨137, true, (33251/125000)⟩, ⟨78, true, (400701/1000000)⟩, ⟨67, true, (10119/50000)⟩, ⟨689, true, (160467/500000)⟩, ⟨156, false, (47271/100000)⟩, ⟨268, true, (53363/200000)⟩, ⟨146, false, (62073/250000)⟩, ⟨167, false, (81181/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 135, [54, 8, 40, 53, 7], ⟨457, true, (27987/125000)⟩⟩, ⟨.polynomial 135, [55, 9, 41, 54, 36], ⟨167, true, (129231/1000000)⟩⟩, ⟨.polynomial 136, [1, 35, 23, 10, 17], ⟨578, true, (104143/250000)⟩⟩, ⟨.polynomial 136, [18, 37, 2, 36, 11], ⟨478, false, (109491/500000)⟩⟩, ⟨.polynomial 137, [58, 37, 25, 2, 19], ⟨178, true, (103449/500000)⟩⟩, ⟨.polynomial 138, [37, 2, 6, 60, 1], ⟨58, true, (191847/250000)⟩⟩, ⟨.polynomial 139, [38, 9, 65, 26, 55], ⟨468, true, (134351/1000000)⟩⟩, ⟨.polynomial 140, [19, 26, 15, 54, 64, 38, 43], ⟨16, true, (47847/200000)⟩⟩]
def state39 : List Endpoint := [⟨16, true, (47847/200000)⟩, ⟨468, true, (134351/1000000)⟩, ⟨58, true, (191847/250000)⟩, ⟨178, true, (103449/500000)⟩, ⟨478, false, (109491/500000)⟩, ⟨578, true, (104143/250000)⟩, ⟨167, true, (129231/1000000)⟩, ⟨457, true, (27987/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨16, true, (47847/200000)⟩, ⟨468, true, (134351/1000000)⟩, ⟨58, true, (191847/250000)⟩, ⟨178, true, (103449/500000)⟩, ⟨478, false, (109491/500000)⟩, ⟨578, true, (104143/250000)⟩, ⟨457, true, (27987/125000)⟩, ⟨137, true, (33251/125000)⟩, ⟨156, false, (47271/100000)⟩, ⟨146, false, (62073/250000)⟩, ⟨567, false, (30419/125000)⟩, ⟨267, true, (83729/500000)⟩, ⟨146, true, (19163/100000)⟩, ⟨17, true, (123001/1000000)⟩, ⟨36, true, (29597/125000)⟩, ⟨145, true, (371527/1000000)⟩, ⟨347, true, (827/2000)⟩, ⟨257, false, (231023/500000)⟩, ⟨56, false, (376723/1000000)⟩, ⟨134, false, (39739/62500)⟩, ⟨456, true, (37861/200000)⟩, ⟨28, false, (513057080839/1000000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 8, 12, 14, 19, 24, 26, 27, 33, 35, 38, 46, 50, 54, 56, 58, 60, 62, 63, 66, 67, 68, 69] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 106, [23, 14, 7, 28, 16, 0, 19], ⟨67, true, (57281/250000)⟩⟩, ⟨.polynomial 141, [5, 19, 6, 29, 25, 0, 7], ⟨68, false, (25063/250000)⟩⟩, ⟨.polynomial 141, [8, 28, 7, 30, 26, 1, 20], ⟨478, true, (13417/62500)⟩⟩, ⟨.polynomial 141, [7, 21, 9, 29, 8, 31, 27], ⟨67, false, (246581/1000000)⟩⟩, ⟨.polynomial 142, [27, 30, 7, 32, 1, 4, 0], ⟨148, true, (64277/200000)⟩⟩, ⟨.polynomial 143, [20, 4, 17, 32, 25, 18, 13], ⟨47, true, (267039/1000000)⟩⟩, ⟨.polynomial 144, [28, 0, 7, 19, 1, 5, 15], ⟨78, true, (28947/62500)⟩⟩, ⟨.polynomial 145, [17, 28, 24, 5, 18, 9, 0], ⟨256, false, (2879/31250)⟩⟩]
def state40 : List Endpoint := [⟨256, false, (2879/31250)⟩, ⟨78, true, (28947/62500)⟩, ⟨47, true, (267039/1000000)⟩, ⟨148, true, (64277/200000)⟩, ⟨67, false, (246581/1000000)⟩, ⟨478, true, (13417/62500)⟩, ⟨68, false, (25063/250000)⟩, ⟨67, true, (57281/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  exact false_of_endpoints (index := areaIndex (2,5,6))
    (l := 33) (u := 0) (low := (93/1000)) (high := (2879/31250))
    hstate40 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRpmmpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmpmmppp
